------------------------- MODULE LatestEditWins -------------------------
(*****************************************************************************)
(* Several computers edit the same field of one record, online and offline.  *)
(* The latest edit wins, and nothing is dropped without telling its author.  *)
(*                                                                           *)
(* Covers: edits made apart, equal times, equal values, edits that arrive    *)
(*   late, forms that stay open while newer edits arrive, two windows on     *)
(*   one computer, deleting the record, and what an edit says about the      *)
(*   edits that its maker had seen.                                          *)
(* Checked for: every order of events with three computers and three         *)
(*   edits, and with two computers, two windows each and three edits.        *)
(*   Random runs of up to 60 steps with three computers, two windows each    *)
(*   and five edits.                                                         *)
(* Doesn't cover: how clocks are corrected, rules other than "the latest     *)
(*   edit wins", decisions that come later, values that are added up,        *)
(*   changes to several records, or whether everyone catches up in the end.  *)
(*                                                                           *)
(* Abstractions:                                                             *)
(*  - One field of one record. Numbers count only the edits of that field.   *)
(*  - The server decides one edit at a time. An edit that arrives twice      *)
(*    changes nothing, so there is no step for it.                           *)
(*  - The server gives an edit its time when it arrives. It may be any time  *)
(*    later than those of the edits its maker had seen.                      *)
(*  - With CLOCKS, times come from simple clocks: right, or far ahead. A     *)
(*    time that is too far ahead is moved back, but never to before an edit  *)
(*    that its maker had seen.                                               *)
(*  - A computer with edits of its own on the way shows the last of them.    *)
(*  - Each window reads the field for itself, when its form opens.           *)
(*  - Each end is tried again with the same edits in every other order that  *)
(*    could have happened. RESENT adds orders that are possible only when a  *)
(*    server went back and edits are sent again. MaxBack lets it go back     *)
(*    during a run. Then nothing is promised about reports: one that was     *)
(*    lost with the server may not be made again.                            *)
(*  - An edit that arrives again after that keeps the time and ID that it    *)
(*    had. How its computer or the server still knows them is left out.      *)
(*  - A report is what the server notes down for an author. How it reaches   *)
(*    them is left out.                                                      *)
(*                                                                           *)
(* Each constant under "The rules" switches a rule off. With any one off,    *)
(* a promise should break, or numbers should be skipped where none belong.   *)
(*****************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    PCs, Windows, MaxEdits, MaxTime, MaxValues,
    \* What is checked
    RESENT,    \* also try orders in which an edit arrives before others that its maker had seen,
               \* as when edits are sent again to a server that lost them
    CLOCKS,    \* work the times out from clocks. Off: an edit may get any time that the rules allow
    FAR,       \* with CLOCKS: how far ahead a wrong clock is
    AHEAD,     \* with CLOCKS: a time up to this far ahead of the server's is taken as it is
    LATEREADS, \* what a computer receives may be older than what it has, or from before a restore
    MaxBack,   \* how often the server is put back to an earlier state. Needs RESENT
    \* The rules
    INORDER,   \* the server takes the edits of one computer in the order they were made
    SKIPS,     \* a mark also names the numbers that it skips below the highest one
    ATREAD,    \* the mark is taken when the form opens; off: when it's saved
    SHOWN,     \* the mark covers only what the form showed; off: also what the computer has received
               \* but hides behind an edit of its own
    AFTER,     \* an edit whose maker had seen the current one replaces it, and that isn't reported
    EACHTOLD,  \* but if other edits gave the same value, and its maker hadn't seen them, their authors
               \* are told
    LATER,     \* an edit counts as later than everything its maker had seen
    COVERED,   \* an edit that the slot's mark already covers is noted as replaced
    BOTH,      \* once two edits are decided, the slot's mark covers both
    LATEST,    \* of two edits made apart, the later one wins; off: the one that arrives last
    TIE,       \* if they count as equally late, the higher ID wins; off: the current one stays
    SAME,      \* two edits made apart that give the same value aren't a clash
    DELETION,  \* a deletion made apart from an edit wins, whatever the times
    FORGOOD,   \* while the server has a deletion, no edit brings the record back
    REPORT     \* an edit that isn't taken is kept, and its author is told

VARIABLES
    made,      \* the edits, in the order they were made anywhere
    srv,       \* the server's slot
    arrived,   \* the edits that the server has decided
    pc,        \* each computer
    now, ahead,\* the server's time, and how far ahead each clock is. They change only with CLOCKS
    past,      \* with MaxBack: the earlier states that the server can go back to
    late,      \* with LATEREADS: every earlier state, also one that a restore undid. An answer that
               \* shows it may still be on its way
    backs      \* how often the server went back
rest == <<now, ahead, past, late, backs>>
vars == <<made, srv, arrived, pc, rest>>

Max(a, b) == IF a > b THEN a ELSE b
Highest(ts) == IF ts = {} THEN 0 ELSE CHOOSE t \in ts : \A u \in ts : u <= t
Count == Len(made)
MadeBy(p) == {i \in DOMAIN made : made[i].by = p}

\* A mark says which edits someone had seen: for each computer the highest number, and the lower
\* numbers that they hadn't seen. `all` lists the edits that they really had seen, to compare.
NoMark == [top |-> [p \in PCs |-> 0], skip |-> {}, all |-> {}]
Sees(m, p, n) == n <= m.top[p] /\ <<p, n>> \notin m.skip
Join(a, b) ==
    LET top == [p \in PCs |-> Max(a.top[p], b.top[p])] IN
    [top |-> top, all |-> a.all \cup b.all,
     skip |-> {x \in a.skip \cup b.skip : ~Sees(a, x[1], x[2]) /\ ~Sees(b, x[1], x[2])}]
With(m, i) ==
    LET p == made[i].by
        n == made[i].num
    IN [top |-> [m.top EXCEPT ![p] = Max(@, n)], all |-> m.all \cup {i},
        skip |-> (m.skip \cup {<<p, k>> : k \in (m.top[p] + 1)..(n - 1)}) \ {<<p, n>>}]
\* Edit 0 is the value that was there from the start. Everyone has seen it.
Covers(m, i) == i = 0 \/ IF SKIPS THEN Sees(m, made[i].by, made[i].num) ELSE made[i].num <= m.top[made[i].by]

\* `cur` is the edit whose value is there, and `as` is every edit that gave that same value.
\* `told` is what authors are told: <<edit, what happened, because of which edit>>. "lost" means that
\* its value was replaced, "late" that it arrived and didn't win, "gone" that the record was already
\* deleted, and "replaced" that someone who had seen it had already replaced it.
\* `seen` holds edits replaced by someone who was shown them, or who was shown an edit made by
\* someone who was shown them, and so on.
\* `back` says whether a deleted record ever came back.
Blank == [cur |-> 0, as |-> {}, gone |-> FALSE, mark |-> NoMark, told |-> {}, seen |-> {}, back |-> FALSE]
\* What a computer receives. `had` holds the edits that had arrived by then.
Copy(s, had) == [as |-> s.as, gone |-> s.gone, mark |-> s.mark, had |-> had]
NoForm == [open |-> FALSE, mark |-> NoMark, shown |-> {}, had |-> {}]

Init ==
    /\ made = <<>> /\ srv = Blank /\ arrived = {}
    /\ pc = [p \in PCs |-> [copy |-> Copy(Blank, {}), form |-> [w \in Windows |-> NoForm]]]
    /\ now = 1 /\ ahead = [p \in PCs |-> 0] /\ past = {} /\ late = {} /\ backs = 0

-----------------------------------------------------------------------------
(* Deciding one edit of the list m, on the state s. It's all that the server does. *)

Beats(m, i, j) == \* i arrives, j is the current value, and they were made apart
    \/ ~LATEST \/ j = 0
    \/ m[i].time > m[j].time
    \/ TIE /\ m[i].time = m[j].time /\ m[i].id > m[j].id

\* What the maker of i was shown, what the makers of those edits were shown, and so on.
RECURSIVE Chain(_, _)
Chain(m, i) == m[i].shown \cup UNION {Chain(m, j) : j \in m[i].shown}

Decide(m, s, i) ==
    LET e == m[i]
        after == Covers(e.mark, s.cur)
        wins == Beats(m, i, s.cur)
        both == With(Join(s.mark, e.mark), i)
        unseen == {j \in s.as : ~Covers(e.mark, j)}
        Tell(js, how, k) == IF REPORT THEN s.told \cup {<<j, how, k>> : j \in js} ELSE s.told
        new == [s EXCEPT !.seen = @ \cup (Chain(m, i) \cap s.as),
                         !.mark = IF BOTH THEN both ELSE With(e.mark, i)]
        Take(told) == [new EXCEPT !.cur = i, !.as = {i}, !.gone = FALSE, !.back = @ \/ s.gone, !.told = told]
        Stay(told) == [s EXCEPT !.told = told, !.mark = IF BOTH THEN both ELSE @]
    IN CASE s.gone /\ e.del -> Stay(s.told)
         [] s.gone /\ FORGOOD -> Stay(Tell({i}, "gone", 0))
         [] s.gone -> Take(s.told)
         [] e.del /\ (DELETION \/ after \/ wins) ->
                [new EXCEPT !.gone = TRUE, !.told = IF after /\ ~EACHTOLD THEN @ ELSE Tell(unseen, "lost", i)]
         [] ~e.del /\ COVERED /\ Covers(s.mark, i) -> Stay(Tell({i}, "replaced", 0))
         [] ~e.del /\ AFTER /\ after /\ s.cur # 0 /\ m[s.cur].val = e.val ->
                [new EXCEPT !.cur = i, !.as = @ \cup {i}]
         [] AFTER /\ after -> Take(IF EACHTOLD THEN Tell(unseen, "lost", i) ELSE s.told)
         [] ~e.del /\ SAME /\ s.cur # 0 /\ m[s.cur].val = e.val ->
                [Stay(s.told) EXCEPT !.as = @ \cup {i}, !.cur = IF wins THEN i ELSE @]
         [] ~e.del /\ wins -> Take(Tell(IF AFTER THEN unseen ELSE s.as, "lost", i))
         [] OTHER -> Stay(Tell({i}, "late", s.cur))

InOrder(i, done) == INORDER => \A j \in MadeBy(made[i].by) : made[j].num < made[i].num => j \in done
\* What a computer received had arrived before everything else. An edit that was made from it
\* shows that, so not every order could have happened.
CouldBe(i, done) == /\ made[i].had \subseteq done
                    /\ \A j \in DOMAIN made : made[j].had \subseteq done \/ done \cup {i} \subseteq made[j].had

-----------------------------------------------------------------------------
(* An edit arrives, and gets the time that it counts with. *)

\* The edits that have a time. After the server went back, some of them have to arrive again.
Timed == {j \in DOMAIN made : made[j].time > 0}
Older(i) == {j \in Timed : LATER /\ Covers(made[i].mark, j)}
Times(i) ==
    LET least == Highest({made[j].time : j \in Older(i)}) + 1
        stamp == made[i].stamp
        \* Too far ahead: take off how far the clock is ahead now, but stop at the server's time.
        moved == stamp - ahead[made[i].by]
        given == IF stamp <= now + AHEAD THEN stamp ELSE IF moved < now THEN moved ELSE now
    IN IF i \in Timed THEN {made[i].time}
       ELSE IF CLOCKS THEN {Max(given, least)}
       ELSE {t \in least..MaxTime : \A j \in Timed : LATER /\ Covers(made[j].mark, i) => t < made[j].time}

\* IDs are random, so a new one may be above, below or between those of equally late edits.
IdsFor(i, t) ==
    LET used == {made[j].id : j \in {k \in Timed : made[k].time = t}} IN
    IF i \in Timed THEN {made[i].id}
    ELSE IF used = {} THEN {0}
    ELSE {Highest({u + 1000 : u \in used}) - 1000 + 64, -Highest({1000 - u : u \in used}) + 1000 - 64}
         \cup {(a[1] + a[2]) \div 2 : a \in
              {q \in used \X used : q[1] < q[2] /\ \A c \in used : c <= q[1] \/ c >= q[2]}}

\* If an edit arrives again, its number says so, and nothing changes. So there's no step for that.
Arrive(i) ==
    /\ i \notin arrived /\ InOrder(i, arrived)
    /\ \E t \in Times(i) : \E id \in IdsFor(i, t) :
         /\ made' = [made EXCEPT ![i].time = t, ![i].id = id]
         /\ srv' = Decide(made', srv, i)
    /\ arrived' = arrived \cup {i}
    /\ past' = IF backs < MaxBack THEN past \cup {<<srv, arrived>>} ELSE past
    /\ late' = IF LATEREADS THEN late \cup {<<srv, arrived>>} ELSE late
    /\ UNCHANGED <<pc, now, ahead, backs>>

\* The server is put back to an earlier state. The edits that it lost arrive again, in order. Each
\* keeps its time and ID. What it lost is no longer a state that it can go back to, but an answer
\* that shows it can still arrive.
GoBack ==
    /\ backs < MaxBack /\ backs' = backs + 1
    /\ \E x \in past : /\ srv' = x[1] /\ arrived' = x[2]
                       /\ past' = {y \in past : y[2] \subseteq x[2] /\ y # x}
    /\ late' = IF LATEREADS THEN late \cup {<<srv, arrived>>} ELSE late
    /\ UNCHANGED <<made, pc, now, ahead>>

-----------------------------------------------------------------------------
(* A computer *)

Pull(p) ==
    /\ \E x \in {<<srv, arrived>>} \cup late :
         /\ pc[p].copy # Copy(x[1], x[2])
         /\ pc' = [pc EXCEPT ![p].copy = Copy(x[1], x[2])]
    /\ UNCHANGED <<made, srv, arrived, rest>>

\* What the person sees: the last edit of their own that isn't in the copy yet, or else the copy.
Waiting(p) == MadeBy(p) \ pc[p].copy.had
View(p) ==
    LET copy == pc[p].copy
        last == Highest(Waiting(p))
    IN IF last = 0 THEN [gone |-> copy.gone, shown |-> copy.as, mark |-> copy.mark, had |-> copy.had]
       ELSE [gone |-> copy.gone \/ \E i \in Waiting(p) : made[i].del, shown |-> {last}, had |-> made[last].had,
             mark |-> With(IF SHOWN THEN made[last].mark ELSE Join(copy.mark, made[last].mark), last)]

Open(p, w) ==
    /\ Count < MaxEdits /\ ~pc[p].form[w].open /\ ~View(p).gone
    /\ pc' = [pc EXCEPT ![p].form[w] =
         [open |-> TRUE, mark |-> View(p).mark, shown |-> View(p).shown, had |-> View(p).had]]
    /\ UNCHANGED <<made, srv, arrived, rest>>

\* Any value used before, or the next new one.
Values == LET old == {made[i].val : i \in {j \in DOMAIN made : ~made[j].del}} IN
          {v \in 1..MaxValues : v \in old \/ v = Cardinality(old) + 1}

\* Saves an open form, perhaps long after it was opened.
Save(p, w) ==
    /\ pc[p].form[w].open /\ Count < MaxEdits
    /\ LET form == pc[p].form[w]
           mark == IF ATREAD THEN form.mark ELSE View(p).mark
           \* A computer learns the time an edit counts with only from the server.
           Known(i) == IF i \in Waiting(p) THEN made[i].stamp ELSE made[i].time
           older == {i \in DOMAIN made : Covers(mark, i) \/ made[i].by = p}
           stamp == IF CLOCKS THEN Max(now + ahead[p], Highest({Known(i) : i \in older}) + 1) ELSE 0
       IN \E del \in BOOLEAN : \E val \in (IF del THEN {0} ELSE Values) :
            made' = Append(made, [by |-> p, num |-> Cardinality(MadeBy(p)) + 1, del |-> del, val |-> val,
                                  time |-> 0, id |-> 0, stamp |-> stamp, mark |-> mark, shown |-> form.shown,
                                  had |-> form.had])
    /\ pc' = [pc EXCEPT ![p].form[w] = NoForm]
    /\ UNCHANGED <<srv, arrived, rest>>

\* Time passes. A clock is set far ahead, or put right.
Tick == CLOCKS /\ now < MaxTime /\ now' = now + 1 /\ UNCHANGED <<made, srv, arrived, pc, ahead, past, late, backs>>
SetClock(p) == /\ CLOCKS /\ ahead' = [ahead EXCEPT ![p] = FAR - @]
               /\ UNCHANGED <<made, srv, arrived, pc, now, past, late, backs>>

Next == \/ \E i \in DOMAIN made : Arrive(i)
        \/ \E p \in PCs : Pull(p) \/ SetClock(p) \/ \E w \in Windows : Open(p, w) \/ Save(p, w)
        \/ Tick \/ GoBack

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* The same edits, with the same times, in every order in which they could have arrived. *)

Further(runs) == UNION {{<<r[1] \cup {i}, Decide(made, r[2], i)>> :
    i \in {j \in DOMAIN made \ r[1] : InOrder(j, r[1]) /\ (RESENT \/ CouldBe(j, r[1]))}} : r \in runs}
RECURSIVE Runs(_, _)
Runs(runs, n) == IF n = 0 THEN runs ELSE runs \cup Runs(Further(runs), n - 1)
\* Tried once the server has every edit and no form is open. Until then, only the real order.
Orders == IF arrived = DOMAIN made /\ \A p \in PCs, w \in Windows : ~pc[p].form[w].open
          THEN Runs({<<{}, Blank>>}, Count) ELSE {<<arrived, srv>>}

-----------------------------------------------------------------------------
(* Promises. `o` holds the orders. In each one, r[1] is what arrived and r[2] is the slot. *)

\* Once the same edits have arrived with the same times, the value is the same, in whatever order
\* they came.
Result(s) == IF s.gone THEN "gone" ELSE IF s.cur = 0 THEN "start" ELSE ToString(made[s.cur].val)
SameResult(o) == \A a, b \in o : a[1] = b[1] => Result(a[2]) = Result(b[2])
\* The edit that counts as the latest wins: the one with the highest time, and if several have that
\* time, the one with the highest ID. This looks only at the edits, not at how the server decides.
CountsLater(i, j) == \/ made[i].time > made[j].time
                     \/ made[i].time = made[j].time /\ made[i].id > made[j].id
LatestWins(o) == \A r \in o : \/ r[2].gone
                              \/ r[1] = {} /\ r[2].cur = 0
                              \/ r[2].cur \in r[1] /\ \A i \in r[1] \ {r[2].cur} : CountsLater(r[2].cur, i)
\* An edit never wins over one whose maker had been shown it. The same value can still win through
\* another edit.
KnowingWins(o) == \A r \in o : r[2].gone \/ \A i \in r[1] : r[2].cur \notin made[i].shown
\* While the server has a deletion, nothing brings the record back.
NeverBack(o) == \A r \in o : ~r[2].back
\* Once a deletion has arrived, the record is gone. Going back to before that undoes it.
Gone(o) == \A r \in o : r[2].back \/ ((\E i \in r[1] : made[i].del) => r[2].gone)
\* The value of every edit that arrived is there, or was replaced by someone who had seen it, or the
\* edit was reported to its author. This is about a server that never went back. A deletion needs no
\* report, because it always wins.
Reported(o) == \A r \in o : \A i \in r[1] :
    \/ made[i].del
    \/ i \in r[2].as /\ ~r[2].gone /\ made[i].val = made[r[2].cur].val
    \/ i \in r[2].seen
    \/ \E x \in r[2].told : x[1] = i
\* Nobody is told that an edit lost to someone who was shown it, or to the same value. This leaves
\* out "replaced": after a restore, someone can be told that although the same value is there.
NoFalse(o) == \A r \in o : \A x \in r[2].told : x[2] \in {"lost", "late"} =>
    x[1] \notin made[x[3]].shown /\ made[x[1]].val # made[x[3]].val
\* What an author is told is true. The edit isn't there any more, and the reason is right: a deletion
\* had arrived, someone who had seen the edit had arrived, or the edit that it lost to is a deletion
\* or counts as later.
TrueReasons(o) == \A r \in o : \A x \in r[2].told :
    /\ x[1] \in r[1] /\ (r[2].gone \/ x[1] \notin r[2].as)
    /\ CASE x[2] = "gone" -> \E i \in r[1] : made[i].del
         [] x[2] = "replaced" -> \E i \in r[1] : x[1] \in made[i].mark.all
         [] OTHER -> x[3] \in r[1] /\ (made[x[3]].del \/ CountsLater(x[3], x[1]))
\* An edit counts as later than everything its maker had seen. This and the next promise are about
\* every edit that has a time, also if a restore lost it.
TimesRise == \A i, j \in Timed : i # j /\ Covers(made[i].mark, j) => made[j].time < made[i].time
\* With clocks, a time is never further ahead of the server than allowed, plus one tick for each edit.
TimesStayNear == CLOCKS => \A i \in Timed : made[i].time <= now + AHEAD + Cardinality(Timed)

\* The short form of a mark always means exactly the edits that were really seen.
Marks(o) == {made[i].mark : i \in DOMAIN made} \cup {r[2].mark : r \in o}
            \cup UNION {{pc[p].copy.mark, View(p).mark} \cup {pc[p].form[w].mark : w \in Windows} : p \in PCs}
Precise(o) == SKIPS => \A m \in Marks(o) : {i \in DOMAIN made : Covers(m, i)} = m.all
\* An edit skips only edits of its own computer. The server skips nothing, and neither does a form
\* that opens when no edit of that computer waits. With one window, nothing is ever skipped.
FewSkips(o) ==
    /\ \A i \in DOMAIN made : \A x \in made[i].mark.skip : x[1] = made[i].by /\ x[2] < made[i].num
    /\ \A r \in o : r[2].mark.skip = {}
    /\ \A p \in PCs : Waiting(p) = {} => View(p).mark.skip = {}
    /\ Cardinality(Windows) = 1 => \A m \in Marks(o) : m.skip = {}

\* All of them. Working out the orders once saves most of the time.
Promises == LET o == Orders IN
    /\ SameResult(o) /\ LatestWins(o) /\ KnowingWins(o) /\ NeverBack(o) /\ Gone(o)
    /\ NoFalse(o) /\ TrueReasons(o) /\ Precise(o) /\ FewSkips(o)
    /\ RESENT \/ Reported(o)
    /\ TimesRise /\ TimesStayNear

\* One at a time, to see which one breaks.
OrderDoesNotMatter == SameResult(Orders)
LatestComesFirst == LatestWins(Orders)
KnowingComesFirst == KnowingWins(Orders)
DeletedStaysDeleted == NeverBack(Orders)
DeletionWins == Gone(Orders)
NothingSilent == Reported(Orders)
NoFalseAlarm == NoFalse(Orders)
ReasonsAreTrue == TrueReasons(Orders)
ShortFormIsExact == Precise(Orders)
SkipsAreFew == FewSkips(Orders)
\* Breaks only if something is silent although each computer's own edits count as later and later.
SilentOnlyIfTimesFall == NothingSilent \/ \E i, j \in arrived :
    made[i].by = made[j].by /\ made[i].num < made[j].num /\ made[i].time >= made[j].time

(* Witnesses: each must be violated, or the model never gets there. *)
WitnessNoSkip == \A i \in DOMAIN made : made[i].mark.skip = {}
\* Every edit that a restore lost has arrived again.
WitnessNoSecondTime == backs = 0 \/ Timed # arrived \/ Count < MaxEdits
Apart(i, j) == {i, j} \subseteq arrived /\ i # j /\ i \notin made[j].mark.all /\ j \notin made[i].mark.all
Clash(i, j) == Apart(i, j) /\ ~made[i].del /\ ~made[j].del /\ made[i].val # made[j].val
WitnessNoTie == ~\E i, j \in arrived : Clash(i, j) /\ made[i].time = made[j].time
WitnessNoThreeApart == ~\E i, j, k \in arrived :
    Clash(i, j) /\ Clash(j, k) /\ Clash(i, k) /\ Cardinality({made[x].by : x \in {i, j, k}}) = 3
\* Two edits made apart gave the value that is there.
WitnessNoSameValue == ~\E i, j \in srv.as : Apart(i, j)
WitnessNoEditOfDeleted == \A x \in srv.told : x[2] # "gone"
\* A deletion wins over an edit that counts as later.
WitnessNoEarlyDeletion == \A x \in srv.told :
    x[2] = "lost" /\ made[x[3]].del => made[x[1]].time <= made[x[3]].time
\* An edit arrives when one that counts as later is there, and loses.
WitnessNoLateArrival == \A x \in srv.told : x[2] = "late" => made[x[1]].time >= made[x[3]].time
\* A form is open and can still be saved, and since it opened, its computer has received an edit by
\* someone else that isn't a deletion. The form showed no edit of its own computer, so none hid the
\* other one back then.
WitnessNoOldForm == ~\E p \in PCs, w \in Windows :
    LET form == pc[p].form[w] IN
    /\ form.open /\ Count < MaxEdits /\ \A i \in form.shown : made[i].by # p
    /\ \E j \in pc[p].copy.had \ form.had : made[j].by # p /\ ~made[j].del /\ j \notin form.mark.all
WitnessNoTwoWindows == ~\E i, j \in arrived : Clash(i, j) /\ made[i].by = made[j].by
\* A time had to go further ahead of the server than allowed.
WitnessNoPastLimit == ~(CLOCKS /\ \E i \in arrived : made[i].time > now + AHEAD)
=============================================================================
