------------------------ MODULE ConcurrentEdits ------------------------
(***************************************************************************)
(* Computers that edit one record, online and offline, while the server    *)
(* may be restored to an earlier state.                                    *)
(*                                                                         *)
(* The engine only finds out that two edits were made without knowing of   *)
(* each other. What happens then is a policy. Two basic ones are here:     *)
(*  - "last": the edit that arrives last wins, and the clash is reported.  *)
(*  - "wait": the edit that arrives last waits for a decision from outside *)
(*    the engine, which may come at any time. The engine doesn't know who  *)
(*    or what decides.                                                     *)
(*                                                                         *)
(* Covers: edits of one record that were made apart, answers that are      *)
(*   lost, edits that are sent again, decisions that come late, and a      *)
(*   server that is restored to an earlier state.                          *)
(* Checked for: two computers. Every order of events with two edits, one   *)
(*   field and one restore, under each policy. Random runs of up to 60     *)
(*   steps with five edits and two restores, with two fields under "wait"  *)
(*   and one under "last".                                                 *)
(* Doesn't cover: clocks, deleting a record while someone else edits it,   *)
(*   who may edit, or whether everyone catches up in the end. "last" means *)
(*   the last edit to arrive, not the latest one made.                     *)
(*                                                                         *)
(* Abstractions:                                                           *)
(*  - One record with a few fields. An edit sets one field, and each edit  *)
(*    gives a value of its own, so an edit's number stands for its value.  *)
(*  - A push carries one edit. Its answer travels apart, and may be lost.  *)
(*    A pull happens at one moment.                                        *)
(*  - GoBack puts the server on any earlier state that led to this one,    *)
(*    under a new history number that was never used before. What an       *)
(*    earlier restore undid can't be restored.                             *)
(*  - A computer keeps what it sent for good. No clocks and no access.     *)
(*  - A decision is made at the server, so a restore can undo it. If the   *)
(*    edit then waits again, the decision is asked for again. But the      *)
(*    edit may also be used without one, as UsedOnlyIfDecided explains.    *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    PCs, Fields, MaxEdits, MaxBack,
    POLICY,    \* "last" or "wait"
    NAMES,     \* an edit names the edits its maker had seen; off: it gives a version number
    AGAIN,     \* a computer keeps what it sent, and sends again what a restored server lacks
    REMEMBER,  \* an edit that is sent again brings the first answer that its computer received:
               \* if that was "waits", it waits again. Later answers aren't kept
    REPORT,    \* a clash that the policy settled by itself is reported
    SETTLES,   \* an edit whose maker had seen one that waits settles it, so nobody is asked any more
    CHECKED    \* a decision counts only while the value it was made about is still there

Ids == 1..MaxEdits
NoMail == [id |-> 0, hist |-> 0, res |-> "none"]
Nothing == [by |-> 0, f |-> CHOOSE f \in Fields : TRUE, saw |-> {}, base |-> 0, first |-> "none"]

VARIABLES
    srv,       \* the server's database
    snaps,     \* every state that led to this one, oldest first
    pc,        \* each computer
    mail,      \* the answer on its way to each computer
    deciding,  \* the decisions being made outside: which edit, and about which value
    made, count, backs,
    needless, blind, turned, seen \* what went wrong or happened

vars == <<srv, snaps, pc, mail, deciding, made, count, backs, needless, blind, turned, seen>>

Range(s) == {s[i] : i \in DOMAIN s}
Mine(p) == {i \in 1..count : made[i].by = p}
Sorted(ids) ==
    LET F[S \in SUBSET Ids] ==
          IF S = {} THEN <<>>
          ELSE LET m == CHOOSE i \in S : \A j \in S : i <= j IN <<m>> \o F[S \ {m}]
    IN F[ids]

\* `w` is the edit whose value is there, `past` the edits it replaced, `n` its version.
Blank == [w |-> 0, past |-> {}, n |-> 0]

Init ==
    /\ srv = [fld |-> [f \in Fields |-> Blank], n |-> 0, done |-> {}, res |-> [i \in Ids |-> "none"],
              clashes |-> {}, used |-> {}, hist |-> 1]
    /\ snaps = <<srv>>
    /\ pc = [p \in PCs |-> [hist |-> 1, copy |-> srv.fld, n |-> 0, out |-> <<>>, ack |-> {},
                            kept |-> {}, waiting |-> {}, clashes |-> {}]]
    /\ mail = [p \in PCs |-> NoMail] /\ deciding = {}
    /\ made = [i \in Ids |-> Nothing] /\ count = 0 /\ backs = 0
    /\ needless = {} /\ blind = {} /\ turned = {} /\ seen = {}

\* `used` holds the edits that a decision put there. Only a promise reads it.
Put(v, i, saw, n) == [w |-> i, past |-> v.past \cup saw \cup ({v.w} \ {0}), n |-> n]
\* The answers, once the values are `fld`.
Settled(res, fld) == [i \in Ids |->
    IF SETTLES /\ res[i] = "waits" /\ i \in fld[made[i].f].past THEN "settled" ELSE res[i]]
Waiting == {i \in srv.done : srv.res[i] = "waits"}

-----------------------------------------------------------------------------
(* A computer *)

\* What the person sees: the copy, with the edits that aren't in it yet on top.
View(p) ==
    LET out == pc[p].out
        F[k \in 0..Len(out)] ==
          IF k = 0 THEN pc[p].copy
          ELSE LET m == made[out[k]] IN [F[k-1] EXCEPT ![m.f] = Put(@, out[k], m.saw, @.n)]
    IN F[Len(out)]

Make(p, f) ==
    /\ count < MaxEdits /\ count' = count + 1
    /\ LET v == View(p)[f] IN
       made' = [made EXCEPT ![count + 1] = [by |-> p, f |-> f, saw |-> v.past \cup ({v.w} \ {0}),
                                            base |-> pc[p].copy[f].n, first |-> "none"]]
    /\ pc' = [pc EXCEPT ![p].out = Append(@, count + 1)]
    /\ UNCHANGED <<srv, snaps, mail, deciding, backs, needless, blind, turned, seen>>

Hear(p) ==
    /\ mail[p] # NoMail /\ mail' = [mail EXCEPT ![p] = NoMail]
    /\ LET a == mail[p] IN
       IF a.hist = pc[p].hist /\ a.id \in Range(pc[p].out)
       THEN /\ pc' = [pc EXCEPT ![p].ack = @ \cup {a.id}]
            /\ made' = [made EXCEPT ![a.id].first = IF @ = "none" THEN a.res ELSE @]
       ELSE UNCHANGED <<pc, made>>
    /\ UNCHANGED <<srv, snaps, deciding, count, backs, needless, blind, turned, seen>>

LoseMail(p) ==
    /\ mail[p] # NoMail /\ mail' = [mail EXCEPT ![p] = NoMail]
    /\ UNCHANGED <<srv, snaps, pc, deciding, made, count, backs, needless, blind, turned, seen>>

Pull(p) ==
    /\ pc[p].hist = srv.hist
    /\ LET done == pc[p].ack \cap srv.done
           new == [pc[p] EXCEPT !.copy = srv.fld, !.n = srv.n, !.ack = @ \ done, !.kept = @ \cup done,
                     !.out = SelectSeq(@, LAMBDA i : i \notin done), !.waiting = Waiting,
                     !.clashes = IF REPORT THEN srv.clashes ELSE @]
       IN new # pc[p] /\ pc' = [pc EXCEPT ![p] = new]
    /\ UNCHANGED <<srv, snaps, mail, deciding, made, count, backs, needless, blind, turned, seen>>

\* The server isn't the one this computer knew. The computer takes the server's copy from the
\* beginning, and what the server lacks waits again, in the order it was made.
Compare(p) ==
    /\ pc[p].hist # srv.hist
    /\ LET again == Range(pc[p].out) \cup (IF AGAIN THEN pc[p].kept \ srv.done ELSE {}) IN
       /\ pc' = [pc EXCEPT ![p].hist = srv.hist, ![p].copy = srv.fld, ![p].n = srv.n, ![p].ack = {},
                           ![p].out = Sorted(again), ![p].kept = @ \ again, ![p].waiting = Waiting,
                           ![p].clashes = IF REPORT THEN srv.clashes ELSE {}]
       /\ seen' = seen \cup (IF pc[p].kept \cap again # {} THEN {"again"} ELSE {})
    /\ UNCHANGED <<srv, snaps, mail, deciding, made, count, backs, needless, blind, turned>>

-----------------------------------------------------------------------------
(* The server *)

Save(new) == srv' = new /\ snaps' = Append(snaps, new)

Process(p, i) ==
    LET m == made[i]
        v == srv.fld[m.f]
        known == i = v.w \/ i \in v.past \* someone who had seen it has already replaced it
        clash == /\ ~known /\ v.w # 0 /\ made[v.w].by # p
                 /\ IF NAMES THEN v.w \notin m.saw ELSE v.n > m.base
        res == CASE known -> "applied"
                 [] REMEMBER /\ m.first = "waits" -> "waits"
                 [] clash /\ POLICY = "wait" -> "waits"
                 [] OTHER -> "applied"
        go == res = "applied" /\ ~known
        fld == IF go THEN [srv.fld EXCEPT ![m.f] = Put(v, i, m.saw, srv.n + 1)] ELSE srv.fld
    IN /\ Save([srv EXCEPT !.fld = fld, !.n = @ + 1, !.done = @ \cup {i},
                           !.res = Settled([@ EXCEPT ![i] = res], fld),
                           !.clashes = IF go /\ v.w # 0 /\ v.w \notin m.saw /\ made[v.w].by # p
                                       THEN @ \cup {<<v.w, i>>} ELSE @])
       /\ mail' = [mail EXCEPT ![p] = [id |-> i, hist |-> srv.hist, res |-> res]]
       /\ needless' = needless \cup (IF clash /\ (v.w \in m.saw \/ i \in made[v.w].saw) THEN {i} ELSE {})
       /\ blind' = blind \cup (IF go /\ POLICY = "wait" /\ v.w # 0 /\ v.w \notin m.saw /\ made[v.w].by # p
                               THEN {<<v.w, i>>} ELSE {})
       /\ turned' = turned \cup (IF m.first = "applied" /\ res = "waits" THEN {i} ELSE {})
       /\ seen' = seen \cup {res} \cup (IF clash THEN {"clash"} ELSE {})

\* Only the oldest edit that wasn't answered is sent. Sending it twice changes nothing.
Push(p) ==
    /\ mail[p] = NoMail /\ pc[p].hist = srv.hist
    /\ LET next == SelectSeq(pc[p].out, LAMBDA i : i \notin pc[p].ack) IN
       /\ next # <<>>
       /\ LET i == Head(next) IN
          IF i \in srv.done
          THEN /\ mail' = [mail EXCEPT ![p] = [id |-> i, hist |-> srv.hist, res |-> srv.res[i]]]
               /\ UNCHANGED <<srv, snaps, needless, blind, turned, seen>>
          ELSE Process(p, i)
    /\ UNCHANGED <<pc, deciding, made, count, backs>>

\* A decision begins outside the engine, about the value that is there now.
Ask(i) ==
    /\ i \in Waiting /\ \A d \in deciding : d.id # i
    /\ deciding' = deciding \cup {[id |-> i, about |-> srv.fld[made[i].f].w, hist |-> srv.hist]}
    /\ UNCHANGED <<srv, snaps, pc, mail, made, count, backs, needless, blind, turned, seen>>

\* It comes back, perhaps much later: use the edit that waited, or keep what is there. If that
\* changed meanwhile, the edit goes on waiting, and may be asked about again.
Decided(d, use) ==
    /\ deciding' = deciding \ {d}
    /\ LET i == d.id m == made[i] v == srv.fld[m.f]
           fld == [srv.fld EXCEPT ![m.f] = IF use THEN Put(v, i, m.saw, srv.n + 1)
                                           ELSE [v EXCEPT !.past = @ \cup {i}]]
           valid == i \in Waiting /\ d.hist = srv.hist /\ (CHECKED => v.w = d.about) IN
       IF valid
       THEN /\ Save([srv EXCEPT !.n = @ + 1, !.fld = fld, !.used = IF use THEN @ \cup {i} ELSE @,
                                !.res = Settled([@ EXCEPT ![i] = IF use THEN "applied" ELSE "declined"], fld)])
            /\ blind' = blind \cup (IF v.w # d.about THEN {<<v.w, i>>} ELSE {})
            /\ seen' = seen \cup {IF use THEN "used" ELSE "declined"}
       ELSE /\ seen' = seen \cup {"tooLate"} /\ UNCHANGED <<srv, snaps, blind>>
    /\ UNCHANGED <<pc, mail, made, count, backs, needless, turned>>

GoBack ==
    /\ backs < MaxBack /\ backs' = backs + 1
    /\ \E k \in 1..(Len(snaps) - 1) :
         srv' = [snaps[k] EXCEPT !.hist = backs + 2] /\ snaps' = SubSeq(snaps, 1, k)
    /\ UNCHANGED <<pc, mail, deciding, made, count, needless, blind, turned, seen>>

Next ==
    \/ \E p \in PCs : \/ \E f \in Fields : Make(p, f)
                      \/ Push(p) \/ Hear(p) \/ LoseMail(p) \/ Pull(p) \/ Compare(p)
    \/ \E i \in Ids : Ask(i)
    \/ \E d \in deciding, use \in BOOLEAN : Decided(d, use)
    \/ GoBack

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Promises. Quiet is a moment when everyone has caught up. *)

Quiet == \A p \in PCs : /\ pc[p].out = <<>> /\ mail[p] = NoMail
                        /\ pc[p].n = srv.n /\ pc[p].hist = srv.hist

\* Every edit reached the server.
NothingVanishes == Quiet => \A p \in PCs : Mine(p) \subseteq srv.done

\* Every computer shows the same.
SameEverywhere == Quiet => \A p \in PCs : \A f \in Fields : pc[p].copy[f].w = srv.fld[f].w

\* Every clash that the server has a report of is reported on every computer. A restore can erase
\* a report that a computer hasn't received. If the edits then arrive in another order, there may
\* be no clash to find, and that computer never hears about it.
ClashesReported == Quiet => \A p \in PCs : srv.clashes \subseteq pc[p].clashes

\* Under "wait", no value is replaced by someone, or by a decision, that didn't know of it.
NeverBlind == blind = {}

\* If the first answer that a computer receives about its edit is that it waits, the value of that edit
\* is there only if someone decided to use it. After a restore, the value can be used without a
\* decision if that answer was lost. The same can happen if the edit was accepted at first, and had to
\* wait only after an earlier restore.
UsedOnlyIfDecided == \A f \in Fields : LET i == srv.fld[f].w IN
    i # 0 /\ made[i].first = "waits" => i \in srv.used

\* What waits on the server is shown on every computer.
WaitingShown == Quiet => \A p \in PCs : Waiting \subseteq pc[p].waiting

\* No clash is found between two edits when the maker of one had seen the other.
NoNeedlessClash == needless = {}

\* While the server knows that an edit was replaced, its value doesn't come back. A restore can undo
\* the replacement, and then the value can be there again.
NeverTwice == \A f \in Fields : srv.fld[f].w \notin srv.fld[f].past

\* NOT a promise under "wait" with a restore: edits can arrive in another order afterwards, so
\* one that was accepted may have to wait. It isn't lost.
NotAskedLater == turned = {}

(* Witnesses: each must be violated, or the model never gets there. *)
WitnessNoClash == "clash" \notin seen
WitnessNoAgain == "again" \notin seen
WitnessNoUsed == "used" \notin seen
WitnessNoDeclined == "declined" \notin seen
WitnessNoTooLate == "tooLate" \notin seen
WitnessNoQuietAfter == ~(Quiet /\ backs > 0 /\ count = MaxEdits)
=============================================================================
