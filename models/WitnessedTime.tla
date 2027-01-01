--------------------------- MODULE WitnessedTime ---------------------------
(*****************************************************************************)
(* Devices with wrong clocks edit offline. The server's own times say        *)
(* between which two moments an edit was made. The device's clock only       *)
(* places the edit between those two. No offset or error is kept.            *)
(*                                                                           *)
(* Covers: wrong clocks, drift, resets while a device runs or is off, slow   *)
(*   contacts, messages that are lost, late, repeated or out of order, a     *)
(*   server that is put back to an earlier state, and a server whose clock   *)
(*   is wrong or is changed when it's put back.                              *)
(* Checked for: every order of events, in two settings.                      *)
(*   One device and two edits, all promises: with drift, and with drift and  *)
(*   one reset or one restore. With an exact clock: one that starts wrong, a *)
(*   restore with a wrong server clock, and up to three tries. Also three    *)
(*   edits with one reset.                                                   *)
(*   Two devices and two edits, all promises but GoodClock and               *)
(*   NoFalseSuspicion: with drift. With exact clocks: one reset, one restore,*)
(*   and a restore with a wrong server clock.                                *)
(*   Random runs of up to 60 steps with three devices, five edits, two       *)
(*   resets and two restores.                                                *)
(* Doesn't cover: which edit wins, devices or servers that lie, how a        *)
(*   request proves which edits it names, a device that is itself put back   *)
(*   to an earlier state, or whether every edit arrives in the end.          *)
(*                                                                           *)
(* Abstractions:                                                             *)
(*  - `now` is the true time. It moves in steps of 2 * D units, in which a   *)
(*    device's clock gains or loses at most 2 units. Each answer also takes  *)
(*    one unit, so a server whose clock is right never has to give the same  *)
(*    time twice.                                                            *)
(*  - A request names every edit that its device has made, and can carry     *)
(*    those that have a witness. An answer carries a server time and says    *)
(*    which edits the server has. Both can be lost, late or repeated. A      *)
(*    device waits only for the answer to its last request.                  *)
(*  - A change says exactly which edits its maker had seen.                  *)
(*  - Nobody notices a reset. The rules don't ask about it.                  *)
(*                                                                           *)
(* Each constant under "The rules" switches a rule off, except for TRIES     *)
(* and LIMIT, which set how slow answers are handled.                        *)
(*****************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    PCs, MaxEdits, MaxSteps, MaxAsks, MaxAnswers, MaxResets, MaxBack,
    \* The world
    D,         \* a clock drifts by at most 1 in D
    Rates,     \* how a clock may drift: 0 is exact, 1 is as fast or as slow as allowed
    STEADY,    \* each clock keeps drifting in the same way; off: it may change at every step
    Starts,    \* how far ahead or behind a device's clock may be at the start
    Jumps,     \* how far a reset may move a clock, ahead or back
    Skews,     \* how far ahead or behind the server's clock may be
    TAKES,     \* each answer takes this long. 0: the server can answer again before its clock moves
    \* What to check
    ORDERONLY, \* leaves out GoodClock and NoFalseSuspicion, so that there are fewer cases
    \* A number in the check for suspicious clocks
    PER,       \* the allowance for drift is 1 in PER. It must be a little more than 1 in D
    \* The rules
    HELD,      \* a server time is above the witnesses of all edits that the server has
    SHOWN,     \* and above the newest server time that the request shows
    FLOOR,     \* an edit isn't placed before the newest server time that its device had
    NAMED,     \* an answer covers the edits that its request named; off: also those made since
    ONCE,      \* the first witness of an edit is kept for good; off: each answer is a new one
    BACK,      \* edits are placed from newest to oldest, none later than the one after it
    CHAIN,     \* an edit isn't placed before an earlier one of its device that already has a time
    TRIES,     \* after a slow answer the device asks again, until it has this many answers; 1: never
    LIMIT,     \* an answer is slow if it took longer than this by the steady timer
    FASTEST    \* then it uses the fastest of them for the edits that one named; off: the newest

VARIABLES
    now,       \* the true time
    made,      \* the edits, in the order they were made anywhere
    srv,       \* the edits that the server has, in the order they arrived
    skew,      \* how far ahead the server's clock is
    pc,        \* each device
    net,       \* the requests that can still arrive
    asks, answers, resets, backs,
    top,       \* only to compare: the highest server time ever given,
    wrong,     \* whether a server time was ever not the true time,
    first,     \* the first time that each edit ever counted with,
    changed,   \* whether an edit ever counted with another time,
    again      \* and the edits that arrived again after a restore
counts == <<asks, answers, resets, backs>>
notes == <<top, wrong, first, changed, again>>
vars == <<now, made, srv, skew, pc, net, counts, notes>>

START == 1000       \* so that no time is below zero
STEP == 2 * D
Max(a, b) == IF a > b THEN a ELSE b
Min(a, b) == IF a < b THEN a ELSE b
Highest(ts) == IF ts = {} THEN 0 ELSE CHOOSE t \in ts : \A u \in ts : u <= t
Both(s) == s \cup {-x : x \in s}
Edits == 1..MaxEdits
Count == Len(made)
Mine(p) == {i \in DOMAIN made : made[i].by = p}
Has(e) == e.wit # 0                     \* the edit has a witness, and so a time
Timed == {i \in DOMAIN made : Has(made[i])}
On(s) == {s[k].i : k \in DOMAIN s}

\* A request as its device remembers it: the reading when it was sent, the last edit that it named
\* and how long it has taken. Once it's answered, also the server time. The rest is only for the
\* check for suspicious clocks and to compare: the reading and the resets when the answer came,
\* and the true time and the resets when the request was sent.
NoAsk == [n |-> 0, sent |-> 0, upto |-> 0, took |-> 0, time |-> 0,
          back |-> 0, after |-> 0, at |-> 0, resets |-> 0]
Init ==
    /\ now = START /\ made = <<>> /\ srv = <<>> /\ net = {}
    /\ asks = 0 /\ answers = 0 /\ resets = 0 /\ backs = 0 /\ top = 0
    /\ skew \in Both(Skews) /\ wrong = FALSE
    /\ first = [i \in Edits |-> 0] /\ changed = FALSE /\ again = {}
    /\ \E a \in [PCs -> Both(Starts)], r \in [PCs -> Both(Rates)] :
         pc = [p \in PCs |->
            [clk |-> START + a[p], rate |-> r[p],
             last |-> 0,             \* the server time in the newest answer, or 0
             know |-> {},            \* the edits that it received
             ask |-> NoAsk, ans |-> {},
             tries |-> 0,            \* the slow answers since the last edit got its time
             kept |-> NoAsk,         \* the fastest of them. Both survive a restart
             \* Only for the check for suspicious clocks, and to compare: the readings when the
             \* newest answer was asked for and when it came, the resets so far, the resets when
             \* that answer was asked for, and the delay of the last request that was a witness.
             asked |-> 0, got |-> 0, resets |-> 0, was |-> 0, delay |-> 0]]

\* Time passes by u units, and the clock of device p by u + off[p]. So does its steady timer, which
\* never jumps, but which doesn't run on when the device restarts.
Pass(u, off) == [p \in PCs |-> [pc[p] EXCEPT !.clk = @ + u + off[p],
    !.ask.took = IF TRIES > 1 /\ pc[p].ask.n # 0 THEN @ + u + off[p] ELSE @]]

-----------------------------------------------------------------------------
(* Making an edit *)

Edit(p) ==
    /\ Count < MaxEdits
    /\ LET d == pc[p]
           shown == Mine(p) \cup d.know
       IN made' = Append(made,
            [by |-> p, clk |-> d.clk, floor |-> d.last,
             seen |-> shown \cup UNION {made[i].seen : i \in shown},
             wit |-> 0, time |-> 0,
             \* As above, and the true time.
             asked |-> d.asked, got |-> d.got, was |-> IF d.last = 0 THEN d.resets ELSE d.was,
             resets |-> d.resets, at |-> now,
             \* How many answers named it so far, and how long the fastest of those took, and the
             \* one that was used.
             tried |-> 0, least |-> 0, took |-> 0,
             good |-> FALSE, late |-> 0, before |-> 0, drift |-> 0, sus |-> FALSE, honest |-> FALSE])
    /\ UNCHANGED <<now, srv, skew, pc, net, counts, notes>>

-----------------------------------------------------------------------------
(* Placing edits between two server times *)

Allowance(l) == IF l <= 0 THEN 0 ELSE (l + PER - 1) \div PER
\* Derived, never stored by the real thing. The edit's reading should lie between the two readings
\* around it, and the clock should have moved about as far as the server's time did. The edit's
\* floor was given between `asked` and `got`, and its witness q.time between `sent` and `back`.
Suspicious(e, q) ==
    \/ e.clk > q.sent
    \/ /\ e.floor # 0
       /\ \/ e.clk < e.got
          \/ q.time - e.floor < (q.sent - e.got) - Allowance(q.sent - e.got)
          \/ q.time - e.floor > (q.back - e.asked) + Allowance(q.back - e.asked)

\* Places the edits in `is`, with the answer to request q as their witness. `delay` is only to
\* compare: the delay of the device's witness before this one.
RECURSIVE Place(_, _, _, _, _)
Place(m, q, is, bound, delay) ==
    IF is = {} THEN m ELSE
    LET i == IF BACK THEN Highest(is) ELSE CHOOSE i \in is : \A j \in is : i <= j
        e == m[i]
        mine == {m[j].time : j \in {j \in 1..(i - 1) : m[j].by = e.by /\ Has(m[j])}}
        low == Max(IF FLOOR THEN e.floor ELSE 0, IF CHAIN THEN Highest(mine) ELSE 0)
        t == Max(low, Min(bound, q.time - (q.sent - e.clk)))
    IN Place([m EXCEPT ![i].wit = q.time, ![i].time = t, ![i].took = q.took,
                       ![i].good = (e.resets = q.resets), ![i].late = q.time - q.at,
                       ![i].before = delay, ![i].drift = (Max(0, q.at - e.at) + D - 1) \div D,
                       ![i].sus = Suspicious(e, q), ![i].honest = (e.was = q.after),
                       \* Nobody asks about these again, so forgetting them leaves fewer cases.
                       ![i].clk = IF ONCE THEN 0 ELSE @, ![i].asked = IF ONCE THEN 0 ELSE @,
                       ![i].got = IF ONCE THEN 0 ELSE @, ![i].was = IF ONCE THEN 0 ELSE @,
                       ![i].resets = IF ONCE THEN 0 ELSE @],
             q, is \ {i}, IF BACK THEN t ELSE bound, delay)

-----------------------------------------------------------------------------
(* Requests and answers *)

\* Only requests that can still change something are kept.
Clean(ns, s, b, ps) ==
    {IF r.n = ps[r.by].ask.n THEN r ELSE [r EXCEPT !.n = 0, !.shown = 0] : r \in
        {r \in ns : \/ r.n # 0 /\ r.n = ps[r.by].ask.n
                    \/ b < MaxBack /\ r.what # {}
                    \/ ~({x.i : x \in r.what} \subseteq On(s))}}

\* A request has n = 1 while its device waits for the answer, and 0 after that.
\* Every request names all edits of its device so far, and carries those that have a witness.
Ask(p) ==
    /\ asks < MaxAsks /\ asks' = asks + 1
    /\ LET d == pc[p]
           ready == {[i |-> i, time |-> made[i].time, wit |-> made[i].wit] : i \in Mine(p) \cap Timed}
       IN /\ pc' = [pc EXCEPT ![p].ask = [NoAsk EXCEPT !.n = 1, !.sent = d.clk, !.upto = Count,
                                                            !.at = now, !.resets = d.resets],
                           ![p].ans = {}]
          /\ net' = Clean({IF r.by = p THEN [r EXCEPT !.n = 0] ELSE r : r \in net}
                          \cup {[by |-> p, n |-> 1, what |-> ready, shown |-> d.last]}, srv, backs, pc')
    /\ UNCHANGED <<now, made, srv, skew, answers, resets, backs, notes>>

\* An edit that the server already has stays as it is.
RECURSIVE Take(_, _)
Take(s, xs) ==
    IF xs = {} THEN s ELSE
    LET x == CHOOSE x \in xs : \A y \in xs : x.i <= y.i
    IN Take(IF x.i \in On(s) THEN s ELSE Append(s, x), xs \ {x})
At(s, i) == s[CHOOSE k \in DOMAIN s : s[k].i = i].time

\* A request arrives. It can arrive again, also long after its device gave up on it.
Arrive(r) ==
    LET s == Take(srv, r.what)
        high == Highest({0} \cup (IF SHOWN THEN {r.shown} ELSE {})
                            \cup (IF HELD THEN {s[k].wit : k \in DOMAIN s} ELSE {}))
        T == Max(now + TAKES + skew, high + 1)
        on == Pass(TAKES, [p \in PCs |-> 0])
        waiting == r.n # 0 /\ r.n = pc[r.by].ask.n
    IN
    /\ answers < MaxAnswers /\ answers' = answers + 1
    /\ waiting \/ s # srv
    /\ now' = now + TAKES /\ srv' = s /\ top' = Max(top, T) /\ wrong' = (wrong \/ T # now')
    /\ pc' = IF waiting THEN [on EXCEPT ![r.by].ans = @ \cup {[time |-> T, has |-> On(s)]}] ELSE on
    /\ first' = [i \in Edits |-> IF first[i] = 0 /\ i \in On(s) THEN At(s, i) ELSE first[i]]
    /\ changed' = (changed \/ \E i \in On(s) : first[i] # 0 /\ first[i] # At(s, i))
    /\ again' = again \cup {i \in On(s) \ On(srv) : first[i] # 0}
    /\ net' = Clean(net, s, backs, pc')
    /\ UNCHANGED <<made, skew, asks, resets, backs>>

\* The last request of device p once its answer `a` is in, the edits that an answered request can be
\* the witness of, and which answer is used: the kept one, or the newest.
Answered(p, a) == [pc[p].ask EXCEPT !.time = a.time, !.back = pc[p].clk, !.after = pc[p].resets]
Covers(p, x) == {i \in Mine(p) : (ONCE => ~Has(made[i])) /\ (NAMED => i <= x.upto)}
Best(p, q) == IF FASTEST /\ pc[p].tries > 0 /\ pc[p].kept.took <= q.took THEN pc[p].kept ELSE q
AskAgain(p, q) == Covers(p, q) # {} /\ q.took > LIMIT /\ pc[p].tries + 1 < TRIES

\* An answer arrives. It can be the witness of the edits that its request named and that have none.
\* If it was slow, the device keeps the fastest so far and asks again, but only TRIES times. An edit
\* that was made between two tries isn't covered by the earlier one, so it gets the newest answer.
Receive(p) == \E a \in pc[p].ans :
    LET d == pc[p]
        q == Answered(p, a)
        named == Covers(p, q)
        best == Best(p, q)
        covered == Covers(p, best)
        wait == AskAgain(p, q)
        told == [i \in DOMAIN made |-> IF i \notin named THEN made[i] ELSE
                    [made[i] EXCEPT !.tried = @ + 1, !.least = IF @ = 0 THEN q.took ELSE Min(@, q.took)]]
        placed == Place(Place(told, best, covered, best.time, d.delay),
                        q, named \ covered, q.time, best.time - best.at)
    IN /\ made' = IF wait THEN told ELSE placed
       /\ pc' = [pc EXCEPT ![p].last = a.time, ![p].know = @ \cup a.has,
                           ![p].ask = NoAsk, ![p].ans = {},
                           ![p].tries = IF wait THEN @ + 1 ELSE 0,
                           ![p].kept = IF wait /\ FASTEST THEN [best EXCEPT !.n = 0] ELSE NoAsk,
                           ![p].asked = d.ask.sent, ![p].got = d.clk, ![p].was = d.ask.resets,
                           ![p].delay = IF wait \/ named = {} THEN @
                                        ELSE IF named \subseteq covered THEN best.time - best.at
                                        ELSE q.time - q.at]
       /\ net' = Clean(net, srv, backs, pc')
       /\ UNCHANGED <<now, srv, skew, counts, notes>>

-----------------------------------------------------------------------------
(* What goes wrong *)

Tick == /\ now < START + answers * TAKES + MaxSteps * STEP
        /\ now' = now + STEP
        /\ \E r \in (IF STEADY THEN {[p \in PCs |-> pc[p].rate]} ELSE [PCs -> Both(Rates)]) :
             pc' = Pass(STEP, [p \in PCs |-> 2 * r[p]])
        /\ UNCHANGED <<made, srv, skew, net, counts, notes>>

\* Someone sets a clock. If the device was off, it also forgets what it was waiting for.
Reset(p) ==
    /\ resets < MaxResets /\ resets' = resets + 1
    /\ \E j \in Both(Jumps), off \in BOOLEAN :
         pc' = [pc EXCEPT ![p].clk = @ + j, ![p].resets = @ + 1,
                          ![p].ask = IF off THEN NoAsk ELSE @, ![p].ans = IF off THEN {} ELSE @]
    /\ net' = Clean(net, srv, backs, pc')
    /\ UNCHANGED <<now, made, srv, skew, asks, answers, backs, notes>>

\* The server is put back. It forgets what it had since, and its clock may be another one.
GoBack ==
    /\ backs < MaxBack /\ backs' = backs + 1
    /\ \E k \in 0..Len(srv), a \in Both(Skews) :
         /\ k < Len(srv) \/ a # skew
         /\ srv' = SubSeq(srv, 1, k) /\ skew' = a
    /\ net' = Clean(net, srv', backs', pc)
    /\ UNCHANGED <<now, made, pc, asks, answers, resets, notes>>

Next == \/ \E p \in PCs : Edit(p) \/ Ask(p) \/ Receive(p) \/ Reset(p)
        \/ \E r \in net : Arrive(r)
        \/ Tick \/ GoBack
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Promises *)

\* The order of edits: by time, then by stream, then by number.
Before(i, j) == LET a == made[i] b == made[j] IN
    \/ a.time < b.time
    \/ a.time = b.time /\ (a.by < b.by \/ (a.by = b.by /\ i < j))
\* An edit was made between its floor and its witness.
TrueBracket == wrong \/ \A i \in Timed : made[i].floor <= made[i].at /\ made[i].at <= made[i].wit
\* If one edit's witness is below another one's floor, the second counts as later, and it was later.
ApartBrackets == \A i, j \in Timed : made[i].wit < made[j].floor =>
    Before(i, j) /\ (wrong \/ made[i].at < made[j].at)
\* An edit counts as later than all those that its maker had seen. This needs no clock to be right.
KnownIsEarlier == \A j \in Timed : \A i \in made[j].seen \cap Timed : Before(i, j)
\* An edit counts with one time for good, also after a restore.
SameTimeAgain == ~changed
\* No time is above the highest server time given, and every time lies between floor and witness.
NeverAhead == \A i \in Timed : /\ made[i].time <= top
                               /\ made[i].floor <= made[i].time /\ made[i].time <= made[i].wit
\* A clock that wasn't reset between the edit and the request that became its witness gives a good
\* time, whatever it did before, and whatever times the device's earlier edits have. The time is too
\* early by no more than the drift. It's too late by no more than the drift and the delay of that
\* request, or of the device's witness before it: the edit may have been made while that one was
\* under way.
GoodClock == wrong \/ \A i \in Timed : LET e == made[i] IN
    e.good => /\ e.time >= e.at - e.drift
              /\ e.time <= Max(e.at + e.late + e.drift, e.at + e.before)
\* An edit never waits once its device has had TRIES answers that named it.
NeverWaits == \A i \in DOMAIN made : ~Has(made[i]) => made[i].tried < TRIES
\* An edit gets the fastest of all answers that named it. With more than two tries, that isn't so for
\* an edit that was made between tries.
FastestUsed == TRIES > 2 \/ \A i \in Timed : made[i].took <= made[i].least
\* A clock that nobody reset is never suspicious.
NoFalseSuspicion == wrong \/ \A i \in Timed : made[i].honest => ~made[i].sus

\* All of them. With ORDERONLY, only those that don't read what View leaves out. No step depends on
\* that either, so no order of events is missed.
Promises ==
    /\ TrueBracket /\ ApartBrackets /\ KnownIsEarlier /\ SameTimeAgain /\ NeverAhead
    /\ NeverWaits /\ FastestUsed
    /\ ORDERONLY \/ (GoodClock /\ NoFalseSuspicion)
View == IF ~ORDERONLY THEN <<vars>> ELSE
    <<now, srv, skew, net, counts, notes,
      [i \in DOMAIN made |-> LET e == made[i] IN
          <<e.by, e.clk, e.floor, e.seen, e.wit, e.time, e.at, e.tried, e.least, e.took>>],
      [p \in PCs |-> LET d == pc[p] IN
          <<d.clk, d.rate, d.last, d.know, d.ans, d.ask.n, d.ask.sent, d.ask.upto, d.ask.took,
            d.tries, d.kept.time, d.kept.sent, d.kept.upto, d.kept.took>>]>>

\* Not promised: the delay of the edit's own request is enough.
OwnDelayIsEnough == wrong \/ \A i \in Timed : LET e == made[i] IN
    e.good => e.time <= e.at + e.late + e.drift

(* Witnesses: each must be violated, or the model never gets there. *)
Plain(e) == e.time >= e.at - e.drift /\ e.time <= e.at + Max(e.late + e.drift, e.before)
\* An edit was made while a request was under way that became the witness of an earlier one.
WitnessNoUnderWay == ~\E i, j \in Timed : LET a == made[i] b == made[j] IN
    a.by = b.by /\ i < j /\ b.floor < a.wit /\ a.wit < b.wit
WitnessNoChain == ~\E i, j \in Timed : LET a == made[i] b == made[j] IN
    a.by = b.by /\ i < j /\ a.wit < b.wit /\ a.time = b.time /\ b.time > b.floor
\* Someone had seen another device's edit when they made theirs, and both have a time.
WitnessNoAcross == ~\E i, j \in Timed : made[i].by # made[j].by /\ i \in made[j].seen
WitnessNoAgain == again = {}
WitnessNoOtherOrder == ~\E a, b \in DOMAIN srv : a < b /\ srv[b].i \in made[srv[a].i].seen
WitnessNoApart == ~\E i, j \in Timed : made[i].by # made[j].by /\ made[i].wit < made[j].floor
\* A reset gave an edit a wrong time, and it was suspicious, or not.
WitnessNoCaught == ~\E i \in Timed : ~Plain(made[i]) /\ made[i].sus
WitnessNoMissed == ~\E i \in Timed : ~Plain(made[i]) /\ ~made[i].sus
\* The same, for a device that had already had an answer when it made the edit.
WitnessNoMissedLater == ~\E i \in Timed : ~Plain(made[i]) /\ ~made[i].sus /\ made[i].floor # 0
\* The server lost an edit that someone else had seen, they edited on top of it, and it's back.
WitnessNoLostSeen == ~\E i \in again \cap On(srv), j \in Timed :
    made[i].by # made[j].by /\ i \in made[j].seen
\* An edit has to wait although an answer came.
WitnessNoWait == ~\E p \in PCs : pc[p].tries > 0
\* The next two look at a device whose answer is in and is its last try, so it can place edits now.
LastTry(p, a) == pc[p].tries > 0 /\ ~AskAgain(p, Answered(p, a))
\* Two witnesses at once: the kept answer, and the newest for an edit made between the tries.
WitnessNoTwoAtOnce == ~\E p \in PCs : \E a \in pc[p].ans : LET q == Answered(p, a) IN
    /\ LastTry(p, a) /\ Covers(p, Best(p, q)) # {}
    /\ Covers(p, q) \ Covers(p, Best(p, q)) # {}
\* Waiting made it worse: the clock was reset between the tries, the later answer is used, and the
\* kept one would have given an edit a time closer to the true one.
WitnessNoWaitHurt == ~\E p \in PCs : \E a \in pc[p].ans : LET
        q == Answered(p, a)
        k == pc[p].kept
        Off(x, i) == LET t == Place(made, x, Covers(p, x), x.time, 0)[i].time - made[i].at
                     IN Max(t, -t)
    IN /\ LastTry(p, a) /\ Best(p, q) = q /\ k.resets # q.resets
       /\ \E i \in Covers(p, k) \cap Covers(p, q) : Off(q, i) > Off(k, i)
\* The server's clock was behind a time that it had already given.
WitnessNoBehind == top <= now + skew
=============================================================================
