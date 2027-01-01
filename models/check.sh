#!/usr/bin/env bash
# Checks the five models with TLC. Needs Java 11 or later and tla2tools.jar.
#   TLA2TOOLS_JAR=path/to/tla2tools.jar ./check.sh [RestoredServer|ConcurrentEdits|GroupedChanges|LatestEditWins|ClockCorrection]
# TLC_WORKERS limits the processors (default 1). HEAP sets the memory (default 4g).
# Random runs are counted for each worker, so more workers do more of them.
# Every rule is on in the .cfg files. Then each rule is switched off, and its promise must break.
set -uo pipefail
only="${1:-}"
case "$only" in
  ""|RestoredServer|ConcurrentEdits|GroupedChanges|LatestEditWins|ClockCorrection) ;;
  *) echo "no model is called \"$only\": use RestoredServer, ConcurrentEdits, GroupedChanges, LatestEditWins, ClockCorrection or no name" >&2; exit 1 ;;
esac
# A relative path counts from where the script was called. A bare name such as java stays as it is.
from_here() { if [[ "$1" == /* ]]; then echo "$1"; else echo "$PWD/$1"; fi; }
jar="$(from_here "${TLA2TOOLS_JAR:-$HOME/.local/share/tla/tla2tools.jar}")"
META="$(from_here "${META:-${TMPDIR:-/tmp}}")"
# Settings of the caller that could make a check wrong: options that Java adds to every run, where some
# make TLC stop early and still report success, and CDPATH, which can send `cd` to another folder.
unset JAVA_TOOL_OPTIONS JDK_JAVA_OPTIONS _JAVA_OPTIONS CDPATH
java="${JAVA:-java}"; [[ "$java" != */* ]] || java="$(from_here "$java")"
cd "$(dirname "$0")" || exit 1
[[ -f "$jar" ]] || { echo "tla2tools.jar not found: set TLA2TOOLS_JAR" >&2; exit 1; }
meta="$(mktemp -d "$META/tlc.XXXXXX")" || exit 1; trap 'rm -rf "$meta"' EXIT; failed=0

# config MODEL "K=V;K=V" INVARIANT|all  : the model's .cfg with some constants changed
config() {
  local edits=() kv; local IFS=';'
  for kv in $2; do edits+=(-e "s/^    ${kv%%=*} = .*/    ${kv%%=*} = ${kv#*=}/"); done
  if [[ "$3" == all ]]; then sed "${edits[@]:-s/^//}" "$1.cfg"
  else { sed -n '1,/^CHECK_DEADLOCK/p' "$1.cfg" | sed "${edits[@]:-s/^//}"; echo "INVARIANT $3"; }; fi
}
# Prints what TLC prints, and returns its exit status.
tlc() {
  local code
  "$java" -XX:+UseParallelGC "-Xmx${HEAP:-4g}" -jar "$jar" -metadir "$meta/run" -workers "${TLC_WORKERS:-1}" "$@" 2>&1; code=$?
  rm -rf "$meta/run"; return "$code"
}

# Holds only if TLC says that it finished. TLC doesn't print how many random runs it did, but each
# one checks at least one state, so fewer states than runs means that it stopped early.
holds() { # MODEL "K=V" [random runs]
  config "$1" "$2" all > "$meta/c.cfg"
  local out code states=""; out="$(tlc ${3:+-simulate num=$3 -depth 60} -config "$meta/c.cfg" "$1.tla")"; code=$?
  if [[ -n "${3:-}" ]]; then
    grep -q '^Finished in ' <<<"$out" &&
      states="$(sed -nE 's/^Progress: ([0-9,]+) states checked.*/\1/p' <<<"$out" | tail -1 | tr -d ,)"
    [[ -n "$states" ]] && (( states >= $3 )) || states=""
  elif grep -q '^Model checking completed. No error has been found.' <<<"$out"; then
    states="$(sed -nE 's/^[0-9,]+ states generated, ([0-9,]+) distinct states found, 0 states left on queue\.$/\1/p' <<<"$out")"
  fi
  if grep -q "^Error:" <<<"$out"; then echo "BROKEN   $1 $2: $(grep -m1 '^Error:' <<<"$out")"; failed=1
  elif [[ "$code" != 0 || -z "$states" ]]; then
    echo "NOT DONE $1 $2: TLC didn't finish (exit status $code): $(tail -1 <<<"$out")"; failed=1
  elif [[ -n "${3:-}" ]]; then echo "holds    $1 $2: $3 random runs for each worker, $states states"
  else echo "holds    $1 $2: all $states states"; fi
}
breaks() { # MODEL "K=V" INVARIANT [random runs]
  config "$1" "$2" "$3" > "$meta/c.cfg"
  if grep -q "Invariant $3 is violated" <<<"$(tlc ${4:+-simulate num=$4 -depth 60} -config "$meta/c.cfg" "$1.tla")"
  then echo "${5:-breaks}   $1 $2: $3"; else echo "NOT ${5:-BROKEN} $1 $2: $3"; failed=1; fi
}
wanted() { [[ -z "$only" || "$only" == "$1" ]]; }

if wanted ConcurrentEdits; then m=ConcurrentEdits
  holds $m "MaxEdits=2"
  holds $m "MaxEdits=2;POLICY=\"last\""
  holds $m "MaxEdits=5;MaxBack=2;Fields={\"x\", \"y\"}" 30000
  holds $m "MaxEdits=5;MaxBack=2;POLICY=\"last\"" 30000
  breaks $m "NAMES=FALSE" NeverBlind
  breaks $m "AGAIN=FALSE" NothingVanishes
  breaks $m "REPORT=FALSE;POLICY=\"last\"" ClashesReported
  breaks $m "REMEMBER=FALSE" UsedOnlyIfDecided
  breaks $m "CHECKED=FALSE" NeverBlind
  breaks $m "SETTLES=FALSE;MaxEdits=4;MaxBack=2" NeverTwice 60000
  breaks $m "" NotAskedLater "" limit
  for w in Clash Again Used Declined TooLate QuietAfter; do breaks $m "" "WitnessNo$w" "" reached; done
fi
if wanted GroupedChanges; then m=GroupedChanges
  holds $m "MaxChanges=2"
  holds $m "MaxBack=0"
  holds $m "MaxChanges=5;MaxBack=2" 30000
  breaks $m "ONE=FALSE;MaxChanges=4;MaxBack=0" WholeOrNot
  breaks $m "ALLWAIT=FALSE" WholeOrNot
  breaks $m "FOLLOW=FALSE" FollowersKept
  breaks $m "MISSING=FALSE" FollowersKept
  breaks $m "STAYS=FALSE" AcceptedStays
  for w in PartClash Followed Closed QuietAfter; do breaks $m "" "WitnessNo$w" "" reached; done
fi
if wanted LatestEditWins; then m=LatestEditWins
  two="PCs={1, 2}"; windows="PCs={1};Windows={1, 2}"; large="Windows={1, 2};MaxEdits=5;MaxTime=5"
  holds $m ""
  holds $m "$two;Windows={1, 2}"
  holds $m "$two;MaxEdits=2;CLOCKS=TRUE"
  holds $m "$windows;CLOCKS=TRUE"
  holds $m "$two;LATEREADS=TRUE"
  holds $m "$two;MaxValues=2;RESENT=TRUE;MaxBack=1;LATEREADS=TRUE"
  holds $m "$two;MaxEdits=2;CLOCKS=TRUE;RESENT=TRUE;MaxBack=1"
  holds $m "$large" 30000
  holds $m "$large;CLOCKS=TRUE" 10000
  holds $m "$large;RESENT=TRUE;MaxBack=1;LATEREADS=TRUE" 10000
  holds $m "$large;CLOCKS=TRUE;RESENT=TRUE;MaxBack=1" 10000
  breaks $m "$windows;SKIPS=FALSE" NothingSilent
  breaks $m "$windows;SKIPS=FALSE;CLOCKS=TRUE" NothingSilent
  breaks $m "$two;Windows={1, 2};MaxEdits=4;SKIPS=FALSE" SilentOnlyIfTimesFall 500000
  breaks $m "LATER=FALSE" OrderDoesNotMatter
  breaks $m "$two;LATER=FALSE;AFTER=FALSE" KnowingComesFirst
  breaks $m "$two;COVERED=FALSE;RESENT=TRUE" NoFalseAlarm
  for r in INORDER:SkipsAreFew ATREAD:NothingSilent SHOWN:NothingSilent EACHTOLD:NothingSilent \
           REPORT:NothingSilent \
           LATEST:OrderDoesNotMatter TIE:OrderDoesNotMatter LATEST:LatestComesFirst TIE:LatestComesFirst \
           LATEST:ReasonsAreTrue AFTER:NoFalseAlarm BOTH:NoFalseAlarm \
           SAME:NoFalseAlarm DELETION:DeletionWins FORGOOD:DeletedStaysDeleted; do
    breaks $m "$two;${r%%:*}=FALSE" "${r##*:}"; done
  breaks $m "$two;RESENT=TRUE" NothingSilent "" limit
  for w in Tie ThreeApart SameValue EditOfDeleted EarlyDeletion LateArrival OldForm; do
    breaks $m "" "WitnessNo$w" "" reached; done
  for w in TwoWindows Skip; do breaks $m "$windows" "WitnessNo$w" "" reached; done
  breaks $m "PCs={1};CLOCKS=TRUE" WitnessNoPastLimit "" reached
  breaks $m "$two;MaxEdits=2;RESENT=TRUE;MaxBack=1" WitnessNoSecondTime "" reached
fi
if wanted ClockCorrection; then m=ClockCorrection
  # `met` starts just after a perfect contact, which leaves more steps for what comes next.
  one="PCs={1}"; met="MET={1, 2};MaxSteps=2;MaxAsks=2"; three="PCs={1, 2, 3};MaxSteps=5;MaxAsks=8;MaxResets=1"
  reset="$one;MaxResets=1"; ahead="$one;Starts={40};MaxBack=1"; right="$one;Starts={40};Jumps={40};Rates={0};MaxResets=1"
  off="$one;OFFRESET=TRUE;Jumps={48}"; found="$off;MET={1};MaxResets=1;MaxEdits=1;MaxSteps=2;AHEAD=40"
  hidden="$off;MET={1};MaxResets=2;MaxEdits=1"; quick="D=1;PER=1000;Rates={0};MET={1, 2};MaxEdits=4;MaxSteps=1;MaxAsks=2"
  holds $m "MaxSteps=2"
  holds $m "$met;MaxResets=1;Jumps={16}"
  holds $m "$met;MaxBack=1"
  holds $m "$met;MaxEdits=3"
  holds $m "Starts={40};MET={2};Rates={0};MaxSteps=1;MaxAsks=4;MaxBack=1"
  holds $m "$off;MaxResets=1"
  # The settings in which rules are switched off below. With every rule on, they have to hold.
  for s in "$reset" "$ahead" "$right" "$found" "$hidden" "$quick"; do holds $m "$s"; done
  # Nothing here needs LIMIT: it's for devices that lie.
  holds $m "$one;Starts={0, 40};LIMIT=FALSE"
  holds $m "$three;MaxEdits=4;Starts={0, 40};STEADY=FALSE;MaxBack=1" 50000
  holds $m "$three;MaxEdits=5;MET={1, 2, 3};MaxBack=2" 50000
  for r in CLOSE:StaysKnown NOTFUTURE:StaysKnown DISCARD:ErrorIsTrue NOTICE:ErrorIsTrue FROMSEND:ErrorIsTrue \
           WIDER:ErrorIsTrue ONEMORE:ErrorIsTrue BEST:NeverWorse AFTER:KnownIsEarlier; do
    breaks $m "$reset;${r%%:*}=FALSE" "${r##*:}"; done
  for r in ATSEND ONCE; do breaks $m "$ahead;$r=FALSE" SameTimeAgain; done
  breaks $m "$right;CAPPED=FALSE" NotDragged
  for r in DOUBT MEASURED; do breaks $m "$found;$r=FALSE" SentErrorIsTrue; done
  breaks $m "$hidden;BACKWARD=FALSE" NotTooEarly
  # The allowance has to be a little more than the drift.
  breaks $m "$reset;PER=4" ErrorIsTrue
  breaks $m "$quick;ONEMORE=FALSE" OrderWithinError
  breaks $m "MET={1, 2};Rates={0};Jumps={16};OFFRESET=TRUE;MaxResets=1;MaxAsks=6" OrderWithinError 1000000 limit
  breaks $m "MET={1};Rates={0};MaxSteps=0" NotCatching "" limit
  for w in FirstContact Drift Wait Moved; do breaks $m "$one" "WitnessNo$w" "" reached; done
  breaks $m "$reset" WitnessNoJumpInside "" reached
  breaks $m "$one;MET={1};MaxResets=1" WitnessNoDoubt "" reached
  breaks $m "$one;MaxBack=1" WitnessNoAgain "" reached
  breaks $m "MET={1, 2}" WitnessNoOrder "" reached
  breaks $m "MET={1, 2};MaxAsks=6;MaxBack=1" WitnessNoOtherOrder 500000 reached
fi
if wanted RestoredServer; then m=RestoredServer
  large="MaxChanges=4;MaxBackups=3;MaxRestores=2;MaxLost=1"
  # Two computers with two changes and a backup are far too many states to search them all.
  holds $m "MaxChanges=1;MaxBackups=1"
  holds $m "PCs={1};MaxBackups=1;MaxKept=1"
  holds $m "$large" 100000
  for r in KEEP:NothingLost KEEPLONG:NothingLost NEWHISTORY:SameCopy UNIQUE:SameCopy ASIDE:OthersWorkKept \
           INSTEP:SameCopy; do
    breaks $m "$large;${r%%:*}=FALSE" "${r##*:}" 500000; done
  breaks $m "MaxFailovers=0;MaxBackups=1;TOMBSTONES=FALSE" DeletedStaysDeleted 500000
  breaks $m "PCs={1};MaxRestores=0;OLDEST=FALSE" NothingLost 500000
  for w in Again Found Pruned Behind TookOver Twice; do
    breaks $m "$large" "WitnessNo$w" 500000 reached; done
fi
[[ "$failed" == 0 ]] && echo "everything as expected" || { echo "not as expected"; exit 1; }
