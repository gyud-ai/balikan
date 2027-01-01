------------------------- MODULE GroupedChanges -------------------------
(***************************************************************************)
(* Changes to several records at once, while someone else edits one of     *)
(* those records, and the server may be restored to an earlier state.      *)
(*                                                                         *)
(* The example is files in folders. Files "a" and "b" start in folder 1,   *)
(* which is always open. Folder 2 may be made, filled, emptied and closed. *)
(* "note" is a text on file "a", which moving it rewrites, and which       *)
(* someone else may edit too. The rule that spans records: a file is       *)
(* always in a folder that is open.                                        *)
(*                                                                         *)
(* Covers: changes to several records that belong together, a rule across  *)
(*   records, edits made apart, lost answers, and a server that is         *)
(*   restored to an earlier state.                                         *)
(* Checked for: two computers. Every order of events with two changes and  *)
(*   one restore, and with three changes and no restore. Random runs of up *)
(*   to 60 steps with five changes and two restores.                       *)
(* Doesn't cover: deciding about what waits, clocks, changes that share no *)
(*   record, deleting a record while someone else edits it, or whether     *)
(*   everyone catches up in the end.                                       *)
(*                                                                         *)
(* Abstractions:                                                           *)
(*  - Pushing, lost answers, pulling, comparing and restoring are as in    *)
(*    ConcurrentEdits.tla, with its rules NAMES, AGAIN and REMEMBER on,    *)
(*    under the policy "wait".                                             *)
(*  - No decision is made here, so what waits goes on waiting. Only a      *)
(*    restore can change that: afterwards the change may go in when it's   *)
(*    sent again, unless the first answer that its computer received was   *)
(*    that it waits.                                                       *)
(*  - What the server saves together arrives together at a computer.       *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    PCs, MaxChanges, MaxBack,
    Kinds,     \* what people do: "fill" (make folder 2 and move "a" there), "empty" (move "a"
               \* back and close folder 2), "move" (move "b" to folder 2), "note"
    ONE,       \* what belongs together is sent as one change; off: as several, one after another
    ALLWAIT,   \* if one of its records clashes, all of it waits; off: the rest goes in
    FOLLOW,    \* a change that doesn't fit, but was made on top of one that waits, waits too; off: it is
               \* refused
    MISSING,   \* the same if that change is missing since a restore, because its computer hasn't
               \* sent it again yet; off: it is refused
    STAYS      \* an accepted change that no longer fits after a restore waits; off: it is refused

Files == {"inA", "inB"}        \* the folder each file is in
Fields == {"note", "state"} \cup Files
\* The state of folder 2: 0 not made yet, 1 open, 2 closed.
Ids == 1..MaxChanges
NoMail == [id |-> 0, hist |-> 0, res |-> "none"]
Nothing == [by |-> 0, set |-> <<>>, group |-> 0, saw |-> [f \in Fields |-> {}], on |-> {}, first |-> "none"]

VARIABLES srv, snaps, pc, mail, made, count, backs, blind, turned, dropped, parts, seen
vars == <<srv, snaps, pc, mail, made, count, backs, blind, turned, dropped, parts, seen>>

Range(s) == {s[i] : i \in DOMAIN s}
Mine(p) == {i \in 1..count : made[i].by = p}
Sorted(ids) ==
    LET F[S \in SUBSET Ids] ==
          IF S = {} THEN <<>>
          ELSE LET m == CHOOSE i \in S : \A j \in S : i <= j IN <<m>> \o F[S \ {m}]
    IN F[ids]

\* `w` is the change that set the value, `past` the changes it replaced.
Start == [f \in Fields |-> [val |-> IF f \in Files THEN 1 ELSE 0, w |-> 0, past |-> {}]]

Init ==
    /\ srv = [fld |-> Start, n |-> 0, done |-> {}, res |-> [i \in Ids |-> "none"], hist |-> 1]
    /\ snaps = <<srv>>
    /\ pc = [p \in PCs |-> [hist |-> 1, copy |-> Start, n |-> 0, out |-> <<>>, ack |-> {},
                            kept |-> {}, waiting |-> {}]]
    /\ mail = [p \in PCs |-> NoMail]
    /\ made = [i \in Ids |-> Nothing] /\ count = 0 /\ backs = 0
    /\ blind = {} /\ turned = {} /\ dropped = {} /\ parts = {} /\ seen = {}

-----------------------------------------------------------------------------
With(fld, set) == [f \in Fields |-> IF f \in DOMAIN set THEN set[f] ELSE fld[f].val]
InOpenFolder(v) == \A f \in Files : v[f] = 1 \/ v["state"] = 1

\* The rules that span records. A folder is made once and closed once.
Fits(set, fld) ==
    /\ InOpenFolder(With(fld, set))
    /\ "state" \in DOMAIN set => \/ set["state"] = 1 /\ fld["state"].val \in {0, 1}
                                 \/ set["state"] = 2 /\ fld["state"].val \in {1, 2}

Put(fld, i, m, fs) == [f \in Fields |-> IF f \in fs
    THEN [val |-> m.set[f], w |-> i, past |-> fld[f].past \cup m.saw[f] \cup ({fld[f].w} \ {0})]
    ELSE fld[f]]
Differs(m, fld) == {f \in DOMAIN m.set : m.set[f] # fld[f].val}
Waiting == {i \in srv.done : srv.res[i] \in {"waits", "refused"}}

\* What the person sees: the copy, with the changes that aren't in it yet on top.
View(p) ==
    LET out == pc[p].out
        F[k \in 0..Len(out)] ==
          IF k = 0 THEN pc[p].copy
          ELSE LET m == made[out[k]] IN
               IF Fits(m.set, F[k-1]) THEN Put(F[k-1], out[k], m, DOMAIN m.set) ELSE F[k-1]
    IN F[Len(out)]

\* The steps of what somebody does. Each step sets some fields.
Steps(kind, v, i) ==
    CASE kind = "note" -> <<"note" :> i>>
      [] kind = "fill" /\ v["state"].val = 0 -> <<"state" :> 1, "inA" :> 2, "note" :> i>>
      [] kind = "empty" /\ v["state"].val = 1 /\ v["inA"].val = 2 /\ v["inB"].val = 1 ->
            <<"inA" :> 1, "note" :> i, "state" :> 2>>
      [] kind = "move" /\ v["state"].val = 1 /\ v["inB"].val = 1 -> <<"inB" :> 2>>
      [] OTHER -> <<>>
Join(steps) == LET F[k \in 0..Len(steps)] == IF k = 0 THEN <<>> ELSE steps[k] @@ F[k-1] IN F[Len(steps)]

Make(p, kind) ==
    LET v == View(p)
        all == Steps(kind, v, count + 1)
        steps == IF ONE /\ all # <<>> THEN <<Join(all)>> ELSE all
        k == Len(steps)
        m(j) == [by |-> p, set |-> steps[j], group |-> count + 1, first |-> "none",
                 on |-> Range(pc[p].out) \cup (Mine(p) \cap pc[p].waiting) \cup (count + 1)..(count + j - 1),
                 saw |-> [f \in Fields |-> v[f].past \cup ({v[f].w} \ {0}) \cup (count + 1)..(count + j - 1)]]
    IN /\ k > 0 /\ count + k <= MaxChanges /\ count' = count + k
       /\ made' = [i \in Ids |-> IF i > count /\ i <= count + k THEN m(i - count) ELSE made[i]]
       /\ pc' = [pc EXCEPT ![p].out = @ \o [j \in 1..k |-> count + j]]
       /\ UNCHANGED <<srv, snaps, mail, backs, blind, turned, dropped, parts, seen>>

Hear(p) ==
    /\ mail[p] # NoMail /\ mail' = [mail EXCEPT ![p] = NoMail]
    /\ LET a == mail[p] IN
       IF a.hist = pc[p].hist /\ a.id \in Range(pc[p].out)
       THEN /\ pc' = [pc EXCEPT ![p].ack = @ \cup {a.id}]
            /\ made' = [made EXCEPT ![a.id].first = IF @ = "none" THEN a.res ELSE @]
       ELSE UNCHANGED <<pc, made>>
    /\ UNCHANGED <<srv, snaps, count, backs, blind, turned, dropped, parts, seen>>

LoseMail(p) ==
    /\ mail[p] # NoMail /\ mail' = [mail EXCEPT ![p] = NoMail]
    /\ UNCHANGED <<srv, snaps, pc, made, count, backs, blind, turned, dropped, parts, seen>>

Pull(p) ==
    /\ pc[p].hist = srv.hist
    /\ LET done == pc[p].ack \cap srv.done
           new == [pc[p] EXCEPT !.copy = srv.fld, !.n = srv.n, !.ack = @ \ done, !.kept = @ \cup done,
                     !.out = SelectSeq(@, LAMBDA i : i \notin done), !.waiting = Waiting]
       IN new # pc[p] /\ pc' = [pc EXCEPT ![p] = new]
    /\ UNCHANGED <<srv, snaps, mail, made, count, backs, blind, turned, dropped, parts, seen>>

Compare(p) ==
    /\ pc[p].hist # srv.hist
    /\ LET again == Range(pc[p].out) \cup (pc[p].kept \ srv.done) IN
       pc' = [pc EXCEPT ![p].hist = srv.hist, ![p].copy = srv.fld, ![p].n = srv.n, ![p].ack = {},
                        ![p].out = Sorted(again), ![p].kept = @ \ again, ![p].waiting = Waiting]
    /\ UNCHANGED <<srv, snaps, mail, made, count, backs, blind, turned, dropped, parts, seen>>

-----------------------------------------------------------------------------
Process(p, i) ==
    LET m == made[i] fld == srv.fld
        fs == Differs(m, fld)
        known == \A f \in DOMAIN m.set : i = fld[f].w \/ i \in fld[f].past
        unseen == {f \in fs : fld[f].w # 0 /\ made[fld[f].w].by # p /\ fld[f].w \notin m.saw[f]}
        above == {j \in m.on : srv.res[j] \in {"waits", "refused"}}
        missing == UNION {m.saw[f] : f \in Fields} \ srv.done
        some == ~ALLWAIT /\ unseen # {} /\ fs \ unseen # {}
        writes == IF some THEN fs \ unseen ELSE fs
        fits == Fits([f \in writes |-> m.set[f]], fld)
        res == CASE m.first \in {"waits", "refused"} -> m.first
                 [] known -> "applied"
                 [] unseen # {} /\ ~some -> "waits"
                 [] ~fits /\ FOLLOW /\ above # {} -> "waits"
                 [] ~fits /\ MISSING /\ missing # {} -> "waits"
                 [] ~fits /\ STAYS /\ m.first = "applied" -> "waits"
                 [] ~fits -> "refused"
                 [] OTHER -> "applied"
        go == res = "applied" /\ ~known /\ writes # {}
        new == [srv EXCEPT !.fld = IF go THEN Put(fld, i, m, writes) ELSE fld, !.n = @ + 1,
                           !.done = @ \cup {i}, !.res[i] = res]
    IN /\ srv' = new /\ snaps' = Append(snaps, new)
       /\ mail' = [mail EXCEPT ![p] = [id |-> i, hist |-> srv.hist, res |-> res]]
       /\ blind' = blind \cup (IF go THEN {<<fld[f].w, i>> : f \in writes \cap unseen} ELSE {})
       /\ turned' = turned \cup (IF m.first = "applied" /\ res = "refused" THEN {i} ELSE {})
       /\ dropped' = dropped \cup (IF res = "refused" /\ m.first # "refused" /\ above \cup missing # {} THEN {i} ELSE {})
       /\ parts' = parts \cup (IF go /\ some THEN {i} ELSE {})
       /\ seen' = seen \cup {res} \cup (IF res = "waits" /\ fs \ unseen # {} /\ unseen # {} THEN {"partClash"} ELSE {})
                       \cup (IF res = "waits" /\ unseen = {} THEN {"followed"} ELSE {})

Push(p) ==
    /\ mail[p] = NoMail /\ pc[p].hist = srv.hist
    /\ LET next == SelectSeq(pc[p].out, LAMBDA i : i \notin pc[p].ack) IN
       /\ next # <<>>
       /\ LET i == Head(next) IN
          IF i \in srv.done
          THEN /\ mail' = [mail EXCEPT ![p] = [id |-> i, hist |-> srv.hist, res |-> srv.res[i]]]
               /\ UNCHANGED <<srv, snaps, blind, turned, dropped, parts, seen>>
          ELSE Process(p, i)
    /\ UNCHANGED <<pc, made, count, backs>>

GoBack ==
    /\ backs < MaxBack /\ backs' = backs + 1
    /\ \E k \in 1..(Len(snaps) - 1) :
         srv' = [snaps[k] EXCEPT !.hist = backs + 2] /\ snaps' = SubSeq(snaps, 1, k)
    /\ UNCHANGED <<pc, mail, made, count, blind, turned, dropped, parts, seen>>

Next == \/ \E p \in PCs : \/ \E kind \in Kinds : Make(p, kind)
                          \/ Push(p) \/ Hear(p) \/ LoseMail(p) \/ Pull(p) \/ Compare(p)
        \/ GoBack

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Promises. Quiet is a moment when everyone has caught up. *)

Quiet == \A p \in PCs : /\ pc[p].out = <<>> /\ mail[p] = NoMail
                        /\ pc[p].n = srv.n /\ pc[p].hist = srv.hist

\* What belongs together goes in together: never some of it while the rest waits, was refused or
\* hasn't arrived.
WholeOrNot == parts = {} /\ \A i \in srv.done, j \in 1..count :
    made[i].group = made[j].group /\ srv.res[i] = "applied" => srv.res[j] = "applied"

\* On the server and on every computer, a file is always in an open folder.
AlwaysInOpenFolder ==
    /\ InOpenFolder(With(srv.fld, <<>>))
    /\ \A p \in PCs : InOpenFolder(With(pc[p].copy, <<>>))

\* Every change reached the server.
NothingVanishes == Quiet => \A p \in PCs : Mine(p) \subseteq srv.done

\* Every computer shows the same.
SameEverywhere == Quiet => \A p \in PCs : \A f \in Fields : pc[p].copy[f].val = srv.fld[f].val

\* No value is replaced by someone who hadn't seen it.
NeverBlind == blind = {}

\* What waits or was refused is shown on every computer.
WaitingShown == Quiet => \A p \in PCs : Waiting \subseteq pc[p].waiting

\* Once a computer has received the answer that its change was accepted, that change is never
\* refused later. It may have to wait. If the answer was lost and the server was then restored,
\* the change can still be refused.
AcceptedStays == turned = {}

\* Nothing is refused only because what it was made on waits, or isn't back after a restore. (A
\* change that was refused before for its own reason is refused again.)
FollowersKept == dropped = {}

(* Witnesses: each must be violated, or the model never gets there. *)
WitnessNoPartClash == "partClash" \notin seen
WitnessNoFollowed == "followed" \notin seen
WitnessNoClosed == ~(Quiet /\ srv.fld["state"].val = 2)
WitnessNoQuietAfter == ~(Quiet /\ backs > 0 /\ count = MaxChanges)
=============================================================================
