-------------------------- MODULE ClockCorrection --------------------------
(*****************************************************************************)
(* Devices with wrong clocks edit offline. Each edit says when it was made,  *)
(* and how far off that may be. A device works both out for good just before *)
(* it first sends the edit, with an offset that it has just measured.        *)
(*                                                                           *)
(* Covers: wrong clocks, drift, resets while a device runs, slow contacts,   *)
(*   messages that are lost, late, repeated or out of order, and a server    *)
(*   that is put back to an earlier state.                                   *)
(* Checked for: every order of events with two devices and two edits: with   *)
(*   drift alone, with one reset, and with one restore, also when a clock    *)
(*   starts far ahead. Three edits with drift alone. One device, with resets *)
(*   while it's off. Each with two to four requests and up to three steps of *)
(*   time. Random runs of up to 60 steps with three devices and up to five   *)
(*   edits. check.sh has the exact sizes.                                    *)
(* Doesn't cover: which edit wins (LatestEditWins does), a server whose      *)
(*   clock is wrong, devices that lie, edits that a device sends on for      *)
(*   another one, or whether every edit arrives in the end.                  *)
(*                                                                           *)
(* Abstractions:                                                             *)
(*  - The server's clock is right: `now` is the true time. It moves in steps *)
(*    of 2 * D units. Within a step, a device's clock gains or loses at most *)
(*    2 units, so it drifts by at most 1 in D. Real clocks drift far less.   *)
(*    Everything else is counted in single units, so that nothing has to be  *)
(*    rounded except the allowance for drift, which is rounded up.           *)
(*  - A contact is one request and one answer. A request can carry edits.    *)
(*    An answer carries the server's time and every edit that it has, with   *)
(*    its time. Both can be lost, late or repeated. A device waits only for  *)
(*    the answer to its last request.                                        *)
(*  - A device notices when its clock is reset while it runs, because its    *)
(*    steady timer doesn't jump. With OFFRESET a clock can also be reset     *)
(*    while the device is off, and nobody notices.                           *)
(*  - A change says exactly which edits its maker had seen.                  *)
(*  - The server can be put back to an earlier state. Its clock stays right. *)
(*                                                                           *)
(* Each constant under "The rules" switches a rule off. With any one off, a  *)
(* promise should break. LIMIT is the exception: no check here shows that    *)
(* it's needed. It's there for devices that lie, and those aren't modelled.  *)
(*****************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    PCs, MaxEdits, MaxSteps, MaxAsks, MaxResets, MaxBack,
    \* The world
    D,         \* a clock drifts by at most 1 in D
    Rates,     \* how a clock may drift: 0 is exact, 1 is as fast or as slow as allowed
    STEADY,    \* each clock keeps drifting in the same way; off: it may change at every step
    Starts,    \* how far ahead or behind a clock may be at the start
    Jumps,     \* how far a reset may move a clock, ahead or back
    MET,       \* the devices that had a perfect contact just before the start
    OFFRESET,  \* clocks may also be reset while the device is off
    \* Numbers in the rules
    PER,       \* the allowance for drift is 1 in PER. It must be a little more than 1 in D
    AHEAD,     \* a time up to this far ahead of the server's is taken as it is
    \* The rules
    ATSEND,    \* a device works out the final time of an edit when it sends it; off: when it's made
    ONCE,      \* and only the first time that it sends it; off: again each time
    MEASURED,  \* it first sends an edit only after measuring its offset since it last started
    CLOSE,     \* and only if its clock is then known to within AHEAD
    NOTICE,    \* the error is unknown after a reset that the device noticed
    BACKWARD,  \* and if the clock reads earlier than at the last contact
    DISCARD,   \* a contact during which the clock was reset doesn't count as a measurement
    FROMSEND,  \* the allowance counts from when the request was sent; off: from when the answer came
    BEST,      \* a contact doesn't replace a better measurement made since the device last started
    AFTER,     \* an edit counts as later than everything that its maker had seen
    WIDER,     \* an edit that had to move later takes the larger error, if that's another edit's
    ONEMORE,   \* and one unit more
    LIMIT,     \* a time too far ahead of the server's is moved back
    DOUBT,     \* an edit's error becomes unknown if its clock no longer agrees with its offset
    NOTFUTURE, \* no time is later than the device's own best idea of now
    CAPPED     \* an edit with an unknown error comes before the next one that's known

VARIABLES
    now,       \* the server's time, which is the true time
    made,      \* the edits, in the order they were made anywhere
    srv,       \* the edits that the server has, in the order they arrived
    pc,        \* each device
    net,       \* the requests that can still arrive
    asks, resets, backs,
    first,     \* the first time that each edit ever counted with
    changed,   \* whether an edit ever counted with another time
    worse,     \* whether a contact ever made a device's error larger
    again      \* the edits that arrived again after a restore
counts == <<asks, resets, backs>>
notes == <<first, changed, worse, again>>
vars == <<now, made, srv, pc, net, counts, notes>>

Unknown == 100000
START == 1000       \* so that no time is below zero
STEP == 2 * D
Max(a, b) == IF a > b THEN a ELSE b
Min(a, b) == IF a < b THEN a ELSE b
Abs(a) == IF a < 0 THEN -a ELSE a
Highest(ts) == IF ts = {} THEN 0 ELSE CHOOSE t \in ts : \A u \in ts : u <= t
Lowest(ts) == CHOOSE t \in ts : \A u \in ts : t <= u
Both(s) == s \cup {-x : x \in s}
Known(e) == e < Unknown
Plus(e, n) == IF Known(e) THEN e + n ELSE Unknown
None == [time |-> 0, err |-> 0]
Edits == 1..MaxEdits
Count == Len(made)
Mine(p) == {i \in DOMAIN made : made[i].by = p}

NoContact == [had |-> FALSE, sent |-> 0, got |-> 0, off |-> 0, half |-> 0]
NoAsk == [n |-> 0, sent |-> 0, jumped |-> FALSE]
Init ==
    /\ now = START /\ made = <<>> /\ srv = <<>> /\ net = {}
    /\ asks = 0 /\ resets = 0 /\ backs = 0
    /\ first = [i \in Edits |-> 0] /\ changed = FALSE /\ worse = FALSE /\ again = {}
    /\ \E a \in [PCs -> Both(Starts)], r \in [PCs -> Both(Rates)] :
        \* Two devices that started alike can change places, so one order is enough.
        /\ MET \in {{}, PCs} => \A p, q \in PCs : p < q => 1000 * r[p] + a[p] <= 1000 * r[q] + a[q]
        /\ pc = [p \in PCs |->
            [clk |-> START + a[p], rate |-> r[p], jump |-> FALSE, fresh |-> p \in MET,
             ct |-> IF p \notin MET THEN NoContact ELSE
                 [had |-> TRUE, sent |-> START + a[p], got |-> START + a[p], off |-> -a[p], half |-> 0],
             ask |-> NoAsk, ans |-> {}, know |-> [i \in Edits |-> None]]]

-----------------------------------------------------------------------------
(* What a device knows about its clock *)

\* The drift that may have built up while the clock moved by l units.
Allowance(l) == IF l <= 0 THEN 0 ELSE (l + PER - 1) \div PER
\* How far off reading x may be once it's corrected with the offset of contact c.
ErrAt(c, x) == c.half + Allowance(x - (IF FROMSEND THEN c.sent ELSE c.got))
Err(d) == IF \/ ~d.ct.had
             \/ BACKWARD /\ d.clk < d.ct.got
             \/ NOTICE /\ d.jump
          THEN Unknown ELSE ErrAt(d.ct, d.clk)

-----------------------------------------------------------------------------
(* Making an edit *)

\* A time can't be before or equal to what its maker had seen: `top` is the latest of those.
Later(corrected, err, top) ==
    IF AFTER /\ top # None /\ top.time + 1 > corrected
    THEN [time |-> top.time + 1,
          err |-> Plus(IF WIDER THEN Max(err, top.err) ELSE err, IF ONEMORE THEN 1 ELSE 0)]
    ELSE [time |-> corrected, err |-> err]
\* The latest of some times. If several are equal, the one with the largest error.
Top(ts) == IF ts = {} THEN None ELSE
           CHOOSE t \in ts : \A u \in ts : u.time < t.time \/ (u.time = t.time /\ u.err <= t.err)

Stamp(i) == [time |-> made[i].stamp, err |-> made[i].err]
Received(d) == {i \in DOMAIN made : d.know[i] # None}

Edit(p) ==
    /\ Count < MaxEdits
    /\ LET d == pc[p]
           waiting == Mine(p) \ Received(d)
           top == Top({d.know[i] : i \in Received(d)} \cup {Stamp(i) : i \in waiting})
           s == Later(d.clk + d.ct.off, Err(d), top)
           shown == Mine(p) \cup Received(d)
       IN made' = Append(made,
            [by |-> p, clk |-> d.clk, ct |-> d.ct, own |-> Err(d), stamp |-> s.time, err |-> s.err,
             seen |-> shown \cup UNION {made[i].seen : i \in shown},
             sent |-> FALSE,
             \* Only to compare: the true time, whether the device had had contact, and the error of
             \* its clock when it settled the edit.
             at |-> now, had |-> d.ct.had, room |-> 0])
    /\ UNCHANGED <<now, srv, pc, net, counts, notes>>

\* The final times of the edits in `is`. The oldest goes first.
RECURSIVE Settle(_, _, _)
Settle(m, d, is) ==
    IF is = {} THEN m ELSE
    LET i == CHOOSE i \in is : \A j \in is : i <= j
        e == m[i]
        own == e.clk + e.ct.off
        \* The edits after this one whose own time is known. This one came before them.
        next == {m[j].clk + m[j].ct.off - 1 : j \in {j \in is : j > i /\ Known(m[j].own)}}
        latest == Lowest({d.clk + d.ct.off} \cup (IF CAPPED THEN next ELSE {}))
        guess == Min(e.clk + d.ct.off, latest)
        top == Top({IF d.know[j] # None THEN d.know[j] ELSE [time |-> m[j].stamp, err |-> m[j].err] : j \in e.seen})
        \* An edit can't have been made after now, so its own time isn't taken any further.
        s == IF ~Known(e.own) THEN Later(guess, Unknown, top)
             ELSE IF NOTFUTURE /\ own > d.clk + d.ct.off THEN Later(d.clk + d.ct.off, Max(e.own, Err(d)), top)
             ELSE Later(own, e.own, top)
    IN Settle([m EXCEPT ![i].stamp = s.time, ![i].err = s.err, ![i].sent = TRUE, ![i].room = Err(d)], d, is \ {i})

-----------------------------------------------------------------------------
(* Requests and answers *)

On(s) == {s[k].i : k \in DOMAIN s}
At(s, i) == LET k == CHOOSE k \in DOMAIN s : s[k].i = i IN [time |-> s[k].time, err |-> s[k].err]

\* Only requests that can still change something are kept. It makes no difference which old request
\* it was once nobody waits for its answer.
Clean(ns, s, b, ps) ==
    {IF r.n = ps[r.by].ask.n THEN r ELSE [r EXCEPT !.n = 0] : r \in
        {r \in ns : \/ r.n # 0 /\ r.n = ps[r.by].ask.n
                    \/ b < MaxBack /\ r.what # {}
                    \/ ~(r.what \subseteq On(s))}}

\* A request carries nothing, or every edit of this device that it may send. New edits wait for a
\* measurement that's good enough to keep them within AHEAD.
Ready(d) == (MEASURED => d.fresh) /\ (CLOSE => Err(d) <= AHEAD)
New(p) == {i \in Mine(p) : ~made[i].sent}
Ask(p) ==
    /\ asks < MaxAsks /\ asks' = asks + 1
    /\ LET d == pc[p]
           ready == Ready(d)
           is == IF ONCE THEN New(p) ELSE Mine(p)
       IN \E send \in BOOLEAN :
            /\ made' = IF ~send \/ ~ready THEN made
                       ELSE IF ATSEND THEN Settle(made, d, is)
                       ELSE [i \in DOMAIN made |-> IF i \in is THEN [made[i] EXCEPT !.sent = TRUE] ELSE made[i]]
            /\ pc' = [pc EXCEPT ![p].ask = [n |-> asks + 1, sent |-> d.clk, jumped |-> FALSE], ![p].ans = {}]
            /\ net' = Clean(net \cup {[by |-> p, n |-> asks + 1,
                                       what |-> IF ~send THEN {} ELSE IF ready THEN Mine(p) ELSE Mine(p) \ New(p)]},
                            srv, backs, pc')
    /\ UNCHANGED <<now, srv, resets, backs, notes>>

\* The time that edit i counts with when it arrives. Normally that's the time it came with.
Counted(s, i) ==
    LET e == made[i]
        given == IF LIMIT /\ e.stamp > now + AHEAD THEN [time |-> now, err |-> Unknown]
                 ELSE [time |-> e.stamp, err |-> e.err]
    IN Later(given.time, given.err, Top({At(s, j) : j \in On(s) \cap e.seen}))

\* An edit that the server already has keeps its time.
RECURSIVE Take(_, _)
Take(s, is) ==
    IF is = {} THEN s ELSE
    LET i == CHOOSE i \in is : \A j \in is : i <= j
        c == Counted(s, i)
    IN Take(IF i \in On(s) THEN s ELSE Append(s, [i |-> i, time |-> c.time, err |-> c.err]), is \ {i})

\* A request arrives. It can arrive again, also long after its device gave up on it.
Arrive(r) ==
    LET s == Take(srv, r.what) IN
    /\ srv' = s
    /\ pc' = IF r.n = 0 \/ r.n # pc[r.by].ask.n THEN pc ELSE
             [pc EXCEPT ![r.by].ans = @ \cup
                {[at |-> now, copy |-> [i \in Edits |-> IF i \in On(s) THEN At(s, i) ELSE None]]}]
    /\ srv' # srv \/ pc' # pc
    /\ first' = [i \in Edits |-> IF first[i] = 0 /\ i \in On(s) THEN At(s, i).time ELSE first[i]]
    /\ changed' = (changed \/ \E i \in On(s) : first[i] # 0 /\ first[i] # At(s, i).time)
    /\ again' = again \cup {i \in On(s) \ On(srv) : first[i] # 0}
    /\ net' = Clean(net, s, backs, pc')
    /\ UNCHANGED <<now, made, counts, worse>>

\* An answer arrives. The device works out its offset from the middle of its two readings.
Receive(p) == \E a \in pc[p].ans :
    LET d == pc[p]
        c == [had |-> TRUE, sent |-> d.ask.sent, got |-> d.clk,
              off |-> a.at - ((d.ask.sent + d.clk) \div 2), half |-> (d.clk - d.ask.sent) \div 2]
        good == ~DISCARD \/ ~d.ask.jumped
        better == ErrAt(c, d.clk) <= Err(d)
        use == good /\ (~BEST \/ better \/ ~d.fresh)
        \* The device checks each edit that it hasn't sent yet against the new measurement.
        Wrong(e) == /\ DOUBT /\ good /\ ~e.sent /\ e.by = p /\ Known(e.own)
                    /\ Abs(c.off - e.ct.off) > c.half + ErrAt(e.ct, d.clk)
    IN /\ pc' = [pc EXCEPT ![p].ct = IF use THEN c ELSE @,
                           ![p].jump = IF use THEN FALSE ELSE @,
                           ![p].fresh = @ \/ good,
                           ![p].ask = NoAsk, ![p].ans = {},
                           ![p].know = [i \in Edits |-> IF a.copy[i] # None THEN a.copy[i] ELSE @[i]]]
       /\ made' = [i \in DOMAIN made |-> IF Wrong(made[i]) THEN [made[i] EXCEPT !.own = Unknown, !.err = Unknown]
                                         ELSE made[i]]
       /\ worse' = (worse \/ (use /\ ~better))
       /\ net' = Clean(net, srv, backs, pc')
       /\ UNCHANGED <<now, srv, counts, first, changed, again>>

-----------------------------------------------------------------------------
(* What goes wrong *)

Tick == /\ now < START + MaxSteps * STEP /\ now' = now + STEP
        /\ \E r \in (IF STEADY THEN {[p \in PCs |-> pc[p].rate]} ELSE [PCs -> Both(Rates)]) :
             pc' = [p \in PCs |-> [pc[p] EXCEPT !.clk = @ + STEP + 2 * r[p]]]
        /\ UNCHANGED <<made, srv, net, counts, notes>>

\* Someone sets a clock. After it was off, a device starts again without its steady timer.
Reset(p) ==
    /\ resets < MaxResets /\ resets' = resets + 1
    /\ \E j \in Both(Jumps) :
        \/ pc' = [pc EXCEPT ![p].clk = @ + j, ![p].jump = TRUE, ![p].fresh = FALSE,
                            ![p].ask.jumped = (pc[p].ask.n # 0)]
        \/ OFFRESET /\ pc' = [pc EXCEPT ![p].clk = @ + j, ![p].fresh = FALSE, ![p].ask = NoAsk, ![p].ans = {}]
    /\ net' = Clean(net, srv, backs, pc')
    /\ UNCHANGED <<now, made, srv, asks, backs, notes>>

GoBack ==
    /\ backs < MaxBack /\ backs' = backs + 1
    /\ \E k \in 0..(Len(srv) - 1) : srv' = SubSeq(srv, 1, k)
    /\ net' = Clean(net, srv', backs', pc)
    /\ UNCHANGED <<now, made, pc, asks, resets, notes>>

Next == \/ \E p \in PCs : Edit(p) \/ Ask(p) \/ Receive(p) \/ Reset(p)
        \/ \E r \in net : Arrive(r)
        \/ Tick \/ GoBack
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Promises *)

Here == On(srv)
Apart(i, j) == i # j /\ i \notin made[j].seen /\ j \notin made[i].seen
\* Two edits were made apart, and further apart in true time than both errors together. Then the
\* later one counts as later.
OrderWithinError == \A i, j \in Here : LET a == At(srv, i) b == At(srv, j) IN
    (Apart(i, j) /\ made[j].at - made[i].at > a.err + b.err) => a.time < b.time
\* A time is never further from the true time than its error says. The first promise follows.
ErrorIsTrue == /\ \A i \in Here : At(srv, i).err >= Abs(At(srv, i).time - made[i].at)
               /\ \A i \in DOMAIN made : made[i].err >= Abs(made[i].stamp - made[i].at)
\* An edit counts as later than all those that its maker had seen.
KnownIsEarlier == \A j \in Here : \A i \in made[j].seen \cap Here : At(srv, i).time < At(srv, j).time
\* A time isn't further ahead of the server than allowed, plus one unit for each edit.
TimesStayNear == \A i \in Here : At(srv, i).time <= now + AHEAD + Count
\* An edit counts with one time for good, also after a restore.
SameTimeAgain == ~changed
\* If nobody reset a clock, and everyone involved had had contact, every error is known. Without
\* this promise, calling every error unknown would pass.
StaysKnown == resets > 0 \/ \A i \in DOMAIN made :
    (made[i].had /\ \A j \in made[i].seen : made[j].had) =>
        Known(made[i].err) /\ (i \in Here => Known(At(srv, i).err))
\* An edit made with a good clock isn't dragged away from its true time by an earlier one of its own
\* device that had a wrong time.
NotDragged == \A i \in Here : LET all == made[i].seen \cup {i} IN
    (Known(made[i].own) /\ \A j \in all : made[j].by = made[i].by)
        => Abs(At(srv, i).time - made[i].at) <=
           Count + Highest({made[j].room : j \in all} \cup {made[j].own : j \in {j \in all : Known(made[j].own)}})
\* A contact never makes a device's error larger.
NeverWorse == ~worse
\* The next two are about resets while a device is off, by more than the time that passes in the
\* model. Smaller ones can go unnoticed. After one such reset, the error of an edit that the server
\* has is still true. After two, the second may have put the clock right again before the edit was
\* sent. Then an edit still never counts as earlier than its error allows.
SentErrorIsTrue == resets > 1 \/ \A i \in Here : At(srv, i).err >= Abs(At(srv, i).time - made[i].at)
NotTooEarly == \A i \in Here : At(srv, i).time >= made[i].at - At(srv, i).err

\* All of them. With OFFRESET, only what holds when such a reset is large.
Promises ==
    /\ KnownIsEarlier /\ TimesStayNear /\ SameTimeAgain
    /\ IF OFFRESET THEN SentErrorIsTrue /\ NotTooEarly
       ELSE OrderWithinError /\ ErrorIsTrue /\ StaysKnown /\ NotDragged /\ NeverWorse

\* Not promised: the error is known although someone else's wasn't.
NotCatching == resets > 0 \/ \A i \in Here : made[i].had => Known(At(srv, i).err)

(* Witnesses: each must be violated, or the model never gets there. *)
\* Two edits made apart are far enough from each other for the first promise to say something.
WitnessNoOrder == ~\E i, j \in Here : Apart(i, j) /\ made[j].at - made[i].at > At(srv, i).err + At(srv, j).err
\* A new edit has to wait, although its device has just measured its clock.
WitnessNoWait == ~\E p \in PCs : New(p) # {} /\ pc[p].fresh /\ Err(pc[p]) > AHEAD
WitnessNoJumpInside == ~\E p \in PCs : pc[p].ask.jumped /\ pc[p].ans # {}
WitnessNoMoved == ~\E i \in Here : Known(made[i].own) /\ At(srv, i).time # made[i].clk + made[i].ct.off
WitnessNoDoubt == ~\E i \in Here : made[i].had /\ resets > 0 /\ ~Known(At(srv, i).err)
WitnessNoAgain == again = {}
\* An edit arrived again after one whose maker had seen it.
WitnessNoOtherOrder == ~\E a, b \in DOMAIN srv : a < b /\ srv[b].i \in made[srv[a].i].seen
WitnessNoFirstContact == ~\E i \in Here : ~made[i].had
WitnessNoDrift == ~\E i \in Here : Known(At(srv, i).err) /\ Abs(At(srv, i).time - made[i].at) >= 4
=============================================================================
