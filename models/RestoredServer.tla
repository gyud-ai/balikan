------------------------- MODULE RestoredServer -------------------------
(***************************************************************************)
(* An offline-first sync server that goes back in time: a failover to a    *)
(* second server, or a restore from a backup, while computers were online  *)
(* or offline.                                                             *)
(*                                                                         *)
(* Covers: a second server that takes over, restores from a backup,        *)
(*   records that are added and deleted, answers that are late, repeated   *)
(*   or lost, and computers that are lost.                                 *)
(* Checked for: every order of events with two computers and one change in *)
(*   all, and with one computer and two changes, each with one backup, one *)
(*   restore, one failover and no lost computer. Random runs of up to 60   *)
(*   steps with two computers, four changes, three backups, two restores,  *)
(*   one failover and one lost computer.                                   *)
(* Doesn't cover: edits and conflicts, clocks, who may sync, two servers   *)
(*   running at once, history numbers that repeat, or whether everyone     *)
(*   catches up in the end.                                                *)
(*                                                                         *)
(* Abstractions:                                                           *)
(*  - A change adds one record, or deletes one that the computer has.      *)
(*    Edits and conflicts are in ConcurrentEdits.tla.                      *)
(*  - A push carries one change. Answers come late, twice or never. A pull *)
(*    is read at one moment, and its answer may come late.                 *)
(*  - A backup holds the whole server. The newest MaxKept can be restored. *)
(*  - Time isn't modelled. "Kept for as long as a backup that lacks it can *)
(*    be restored" stands for a number of days.                            *)
(*  - A history number is never used twice, and two servers never run at   *)
(*    once. Both are assumed, not shown.                                   *)
(*  - Who may sync, and computers that lose that right, are left out.      *)
(*                                                                         *)
(* Each constant in capitals below switches a rule off. With any one off,  *)
(* some promise should break.                                              *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    PCs, MaxChanges, MaxBackups, MaxKept, MaxRestores, MaxFailovers, MaxLost,
    KEEP,        \* a computer keeps a change that the server accepted
    KEEPLONG,    \* until no backup without it can be restored
    NEWHISTORY,  \* a server that went back gets a new history number before it answers
    UNIQUE,      \* one never used before, even by a history that was itself undone
    ASIDE,       \* a computer sets its copy aside, and compares before it lets go of it
    INSTEP,      \* only a second server that has everything takes over by itself
    TOMBSTONES,  \* deleting a record the server doesn't have still counts
    OLDEST       \* nobody goes back to a second server that lacks what the oldest backup has

Ids == 1..MaxChanges
None == 0

VARIABLES
    srv,      \* [log, hist], in a database
    open,     \* the server answers
    second,   \* the second server's copy
    linked,   \* a commit waits for the second server
    backups,  \* the backups that can be restored, oldest first
    pc,       \* [PCs -> [hist, out, kept, copy, cursor, aside, found, here]]
    answers,
    made,     \* [Ids -> [by, seq, del], or by = None]
    hists, nBackups, nRestores, nFailovers,
    received, seen

vars == <<srv, open, second, linked, backups, pc, answers, made, hists,
          nBackups, nRestores, nFailovers, received, seen>>
counters == <<nBackups, nRestores, nFailovers>>

Range(s) == {s[i] : i \in DOMAIN s}
Count == Cardinality({i \in Ids : made[i].by # None})
MadeBy(p) == {i \in Ids : made[i].by = p}
Log == Range(srv.log)
LastOf(p) == Cardinality(MadeBy(p) \cap Log)
Here == {p \in PCs : pc[p].here}
Sorted(ids) == \* in the order they were made
    LET F[S \in SUBSET Ids] ==
          IF S = {} THEN <<>>
          ELSE LET m == CHOOSE i \in S : \A j \in S : i <= j IN <<m>> \o F[S \ {m}]
    IN F[ids]

Init ==
    /\ srv = [log |-> <<>>, hist |-> 1]
    /\ open = TRUE /\ second = srv /\ linked = TRUE /\ backups = <<>>
    /\ pc = [p \in PCs |-> [hist |-> 1, out |-> <<>>, kept |-> {}, copy |-> {}, cursor |-> 0,
                            aside |-> {}, found |-> {}, here |-> TRUE]]
    /\ answers = {} /\ made = [i \in Ids |-> [by |-> None, seq |-> 0, del |-> None]]
    /\ hists = 1 /\ nBackups = 0 /\ nRestores = 0 /\ nFailovers = 0
    /\ received = [p \in PCs |-> {}] /\ seen = {}

\* A commit also waits for the second server, while the two are linked.
Save(new) == srv' = new /\ second' = IF linked THEN new ELSE second

-----------------------------------------------------------------------------
(* A computer *)

\* Works online and offline alike.
Make(p) ==
    /\ Count < MaxChanges
    /\ \E del \in {None} \cup {i \in pc[p].copy \cup pc[p].aside \cup Range(pc[p].out)
                                    \cup pc[p].kept : made[i].del = None} :
         made' = [made EXCEPT ![Count + 1] =
                    [by |-> p, seq |-> Cardinality(MadeBy(p)) + 1, del |-> del]]
    /\ pc' = [pc EXCEPT ![p].out = Append(@, Count + 1)]
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, hists, counters, received, seen>>

\* The server accepted the oldest change that waits.
ReceiveOk(p, a) ==
    /\ a.kind = "ok" /\ a.to = p /\ a.hist = pc[p].hist
    /\ pc[p].out # <<>> /\ Head(pc[p].out) = a.id
    /\ pc' = [pc EXCEPT ![p].out = Tail(@), ![p].kept = IF KEEP THEN @ \cup {a.id} ELSE @]
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, made, hists, counters, received, seen>>

\* The server isn't the one this computer knew. What it lacks waits again, under the same
\* numbers, and the computer's copy is set aside.
ReceiveNew(p, a) ==
    /\ a.kind = "new" /\ a.to = p /\ a.from = pc[p].hist
    /\ LET again == {i \in pc[p].kept : made[i].seq > a.last} IN
       /\ pc' = [pc EXCEPT ![p].hist = a.hist, ![p].cursor = 0, ![p].copy = {},
                           ![p].out = Sorted(Range(@) \cup again), ![p].kept = @ \ again,
                           ![p].aside = IF ASIDE THEN @ \cup pc[p].copy ELSE {}]
       /\ seen' = seen \cup (IF again # {} THEN {"again"} ELSE {})
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, made, hists, counters, received>>

\* What was set aside goes once the server has it. When the computer has caught up, what the
\* server still lacks is reported.
ReceivePage(p, a) ==
    /\ a.kind = "page" /\ a.to = p /\ a.hist = pc[p].hist /\ a.from = pc[p].cursor
    /\ LET lacking == pc[p].aside \ a.ids IN
       /\ pc' = [pc EXCEPT ![p].copy = @ \cup a.ids, ![p].cursor = a.upto,
                           ![p].aside = {}, ![p].found = @ \cup lacking]
       /\ received' = [received EXCEPT ![p] = @ \cup a.ids]
       /\ seen' = seen \cup (IF lacking # {} THEN {"found"} ELSE {})
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, made, hists, counters>>

\* Kept changes go when every backup that could be restored has them.
Prune(p) ==
    /\ \E i \in pc[p].kept :
         /\ KEEPLONG => backups # <<>> /\ \A b \in Range(backups) : i \in Range(b.log)
         /\ ~KEEPLONG => backups # <<>> /\ i \in Range(backups[Len(backups)].log)
         /\ pc' = [pc EXCEPT ![p].kept = @ \ {i}]
         /\ seen' = seen \cup {"pruned"}
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, made, hists, counters, received>>

\* Stolen, burnt or broken.
Lose(p) ==
    /\ Cardinality(PCs \ Here) < MaxLost
    /\ pc' = [pc EXCEPT ![p].here = FALSE, ![p].out = <<>>, ![p].kept = {}, ![p].copy = {},
                        ![p].aside = {}, ![p].found = {}]
    /\ UNCHANGED <<srv, open, second, linked, backups, answers, made, hists, counters, received, seen>>

-----------------------------------------------------------------------------
(* The server *)

Answer(a) == answers' = answers \cup {a}
NewTo(p) == [kind |-> "new", to |-> p, from |-> pc[p].hist, hist |-> srv.hist, last |-> LastOf(p)]

\* A push arrives and is answered. Sending it again, late, is the same as sending it now: only
\* the oldest change waiting is sent, and its number says whether it was processed.
Push(p) ==
    /\ open /\ pc[p].out # <<>>
    /\ LET i == Head(pc[p].out)
           ok == [kind |-> "ok", to |-> p, hist |-> srv.hist, id |-> i] IN
       IF pc[p].hist # srv.hist
       THEN Answer(NewTo(p)) /\ UNCHANGED <<srv, second>>
       ELSE IF made[i].seq <= LastOf(p)
       THEN Answer(ok) /\ UNCHANGED <<srv, second>>
       ELSE /\ made[i].seq = LastOf(p) + 1
            /\ Answer(ok) /\ Save([srv EXCEPT !.log = Append(@, i)])
    /\ UNCHANGED <<open, linked, backups, pc, made, hists, counters, received, seen>>

Pull(p) ==
    /\ open
    /\ IF pc[p].hist # srv.hist THEN Answer(NewTo(p))
       ELSE Answer([kind |-> "page", to |-> p, hist |-> srv.hist, from |-> pc[p].cursor,
                    upto |-> Len(srv.log),
                    ids |-> {srv.log[k] : k \in (pc[p].cursor + 1)..Len(srv.log)}])
    /\ UNCHANGED <<srv, open, second, linked, backups, pc, made, hists, counters, received, seen>>

Backup ==
    /\ open /\ nBackups < MaxBackups /\ nBackups' = nBackups + 1
    /\ LET all == Append(backups, srv) IN
       backups' = IF Len(all) > MaxKept THEN Tail(all) ELSE all
    /\ UNCHANGED <<srv, open, second, linked, pc, answers, made, hists, nRestores, nFailovers,
                   received, seen>>

-----------------------------------------------------------------------------
(* Trouble *)

\* The second server stops, and the first goes on alone. Or it catches up.
Unlink ==
    /\ linked /\ linked' = FALSE
    /\ UNCHANGED <<srv, open, second, backups, pc, answers, made, hists, counters, received, seen>>
Link ==
    /\ ~linked /\ open /\ linked' = TRUE /\ second' = srv
    /\ UNCHANGED <<srv, open, backups, pc, answers, made, hists, counters, received, seen>>

GoBack(to) == \* the server is put on an older database, and answers nothing yet
    /\ srv' = to /\ second' = to /\ linked' = TRUE /\ open' = ~NEWHISTORY

\* The first server dies. The second takes over by itself if it has everything. Otherwise it counts
\* as a restore.
FailOver ==
    /\ open /\ nFailovers < MaxFailovers /\ nFailovers' = nFailovers + 1
    /\ IF linked \/ ~INSTEP
       THEN srv' = second /\ linked' = TRUE /\ UNCHANGED <<open, second>>
       ELSE /\ OLDEST /\ backups # <<>> => Range(backups[1].log) \subseteq Range(second.log)
            /\ GoBack(second)
    /\ seen' = seen \cup (IF second.log # srv.log THEN {"behind"} ELSE {"tookOver"})
    /\ UNCHANGED <<backups, pc, answers, made, hists, nBackups, nRestores, received>>

Restore ==
    /\ nRestores < MaxRestores /\ nRestores' = nRestores + 1
    /\ \E b \in Range(backups) : GoBack(b)
    /\ seen' = seen \cup (IF ~open THEN {"twice"} ELSE {})
    /\ UNCHANGED <<backups, pc, answers, made, hists, nBackups, nFailovers, received>>

\* It answers again, under a new history.
Open ==
    /\ ~open /\ open' = TRUE /\ hists' = hists + 1
    /\ Save([srv EXCEPT !.hist = IF UNIQUE THEN hists + 1 ELSE @ + 1])
    /\ UNCHANGED <<linked, backups, pc, answers, made, counters, received, seen>>

Next ==
    \/ \E p \in Here : \/ Make(p) \/ Push(p) \/ Pull(p) \/ Prune(p) \/ Lose(p)
                       \/ \E a \in answers : ReceiveOk(p, a) \/ ReceiveNew(p, a) \/ ReceivePage(p, a)
    \/ Backup \/ Unlink \/ Link \/ FailOver \/ Restore \/ Open

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Promises *)

\* What was made on a computer that is still here is on the server or on that computer.
NothingLost ==
    \A p \in Here : \A i \in MadeBy(p) : i \in Log \cup Range(pc[p].out) \cup pc[p].kept

\* What a computer once received from the server is on the server or still on that computer.
OthersWorkKept ==
    \A p \in Here : received[p] \subseteq Log \cup pc[p].copy \cup pc[p].aside \cup pc[p].found

\* Nothing waits for a number that will never come.
NoGap ==
    \A p \in Here : (open /\ pc[p].hist = srv.hist /\ pc[p].out # <<>>) =>
        made[Head(pc[p].out)].seq <= LastOf(p) + 1

\* No change counts twice. A restored server runs again what it lost, so what it lost counts once.
RunOnce == Len(srv.log) = Cardinality(Log)

\* A computer that knows this history has exactly what the server had at its place in it.
SameCopy ==
    \A p \in Here : (open /\ pc[p].hist = srv.hist) =>
        /\ pc[p].cursor <= Len(srv.log)
        /\ pc[p].copy = {srv.log[k] : k \in 1..pc[p].cursor}

\* Once a computer has caught up with this history and nothing waits, all its work is there.
Settled ==
    \A p \in Here : (open /\ pc[p].hist = srv.hist /\ pc[p].out = <<>>) => MadeBy(p) \subseteq Log

Position(i) == CHOOSE k \in DOMAIN srv.log : srv.log[k] = i
Live(i) == \* whether the record that change i added is there
    /\ i \in Log
    /\ \A d \in Log : made[d].del = i => ~TOMBSTONES /\ Position(d) < Position(i)
\* While the server has a deletion, the record is gone. If a restore undoes the deletion, the record
\* can be there again: at once, or when the computer that added it sends it again. The record is
\* gone again when the server receives that deletion again, or a new one. If the computer that
\* deleted it is lost, its deletion can't be sent again.
DeletedStaysDeleted == \A d \in Log : made[d].del # None => ~Live(made[d].del)

(* Witnesses: each must be violated, or the model never gets there. *)
WitnessNoAgain == "again" \notin seen
WitnessNoFound == "found" \notin seen
WitnessNoPruned == "pruned" \notin seen
WitnessNoBehind == "behind" \notin seen
WitnessNoTookOver == "tookOver" \notin seen
WitnessNoTwice == "twice" \notin seen
=============================================================================
