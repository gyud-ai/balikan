# Models

These are Balikan's first models, written in [TLA+](https://lamport.azurewebsites.net/tla/tla.html). A model describes the rules of syncing, not the code. A tool called TLC then tries out what can happen, such as a lost answer or a restored server, and looks for a case where a promise breaks.

The first three were adapted from earlier private work by gyud.ai, and helped to find out which rules a sync engine needs. **They came before Balikan's own rules, which will differ in places.** LatestEditWins and ClockCorrection are models of rules made for Balikan. None of the models says anything about Balikan's code.

## What each model covers

### ConcurrentEdits

Two computers edit the same record, online and offline. Answers get lost, and the server may be restored to an earlier state. When two edits were made apart, one of two policies applies:

- **`last`:** the edit that arrives last wins, and the clash is reported.
- **`wait`:** the edit that arrives last waits for a decision from outside the engine, which may come much later.

**Promises:**

- Once everyone has caught up, every edit has reached the server, and everyone sees the same values.
- A clash that the `last` policy settled is reported on every computer that catches up while the server still has the report. A restore can erase a report that not everyone has received. If the edits then arrive in another order, there may be no clash to find, and a computer that missed the report never hears about it.
- Under `wait`, nobody's value is replaced by someone who hadn't seen it.
- If the first answer that a computer receives about its edit is that it waits, the value of that edit is used only if someone decides so. This holds even if a restore erased the other edit, and the clash with it. There are two limits. If that answer was lost before the restore, the value can be used without a decision. And if the edit was accepted at first, and had to wait only after a restore, another restore can let it be used without a decision.
- While the server knows that an edit was replaced, its value doesn't come back. A restore can undo the replacement, and then the value can be there again.

**Leaves out:** clocks, deletions and who may edit. A restore can undo a decision. If the edit then waits again, the decision is asked for again. Within the two limits above, the edit can also be used without one, even if the decision was not to use it. After a restore, edits can arrive in another order, so one that was accepted may have to wait. It isn't lost. An edit that waited may also have to wait again, even if nothing clashes with it any more.

### GroupedChanges

One change touches several records, while someone else edits one of them. The example is files in folders, where a file must always be in an open folder.

**Promises:**

- A change goes in whole or not at all.
- The rule about open folders always holds, on the server and on every computer.
- Once a computer has received the answer that its change was accepted, that change is never refused later, though it may have to wait. If the answer was lost and the server was then restored, the change can still be refused.
- Work isn't refused only because it builds on a change that waits, or on one that a restore undid.

**Leaves out:** deciding about what waits, clocks, and changes that share no record. After a restore, a change that had to wait may go in when it's sent again, unless the first answer that its computer received was that it waits.

### RestoredServer

The server goes back in time, because a second server takes over or a backup is restored. Computers may be online or offline when it happens.

**Promises:**

- What was made on a computer that still exists isn't lost.
- What a computer once received from the server isn't lost while that computer exists.
- No change counts twice. A restored server runs again what it lost.
- A computer that has caught up has exactly the server's records.
- A deleted record stays deleted while the server has the deletion. If a restore undoes the deletion, the record can be there again: at once, or when the computer that added it sends it again. The record is gone again when the server receives that deletion again, or a new one. If the computer that deleted it is lost, its deletion can't be sent again.

**Leaves out:** edits and conflicts, clocks, who may sync, two servers running at once, and history numbers that repeat.

### LatestEditWins

Several computers edit the same field, online and offline, and the record may be deleted. Edits arrive late. A form may stay open while newer edits arrive, and one computer may have the same field open in two windows.

**The rules:**

- Each edit says which edits its maker had seen: for each computer the highest number, and the lower numbers that were skipped.
- An edit counts as later than everything its maker had seen, whatever the clocks say.
- If two edits were made apart, the later one wins. If they count as equally late, the one with the higher ID wins.
- If several edits made apart gave the same value, that isn't a clash. When someone replaces that value, everyone whose edit they hadn't seen is told.
- A deletion wins over an edit made apart, even over a later one. Later edits don't bring the record back.

**Promises:**

- Once the same edits have arrived with the same times, the value is the same, in whatever order they came.
- The edit that counts as the latest wins, unless the record is deleted. That's the one with the highest time, or with the highest ID if several have that time.
- An edit never wins over one whose maker had been shown it. The same value can still win through another edit.
- A deleted record stays deleted while the server has the deletion. A restore can undo the deletion, and then the record can be there again until the deletion arrives again.
- Nothing is dropped silently while the server isn't restored. An edit whose value is replaced was either seen by whoever replaced it, directly or through a newer edit, or is reported to its author. An edit that arrives too late, or after a deletion, is reported too. A restore can erase a report, and then it may not be made again.
- The reason in a report is true, and nobody is told that their edit lost while it's still there. After a restore, someone can be told that their edit was replaced although another edit gave the same value.

For example, Ana and Ben each save "5" without knowing of each other. Carla sees only Ana's edit, and changes the value to "6". Ben is told, because Carla never saw Ben's edit.

**Why the skipped numbers are needed:** with only the highest number, "I saw edit 2" also says "I saw edit 1". If edit 2 was made in a second window that never showed edit 1, that's false, and edit 1 can be replaced without a report. The model finds this when `SKIPS` is off. With one window for each computer, it never skipped a number.

**Leaves out:** how clocks are corrected (ClockCorrection covers that), other rules for conflicts, decisions that come later, values that are added up, changes to several records, and how a report reaches its author. After a restore, an edit that arrives again keeps the time and ID it had. The model assumes this, and doesn't show how they are still known. An edit gets its time when it first arrives, so the same edits could get other times if they arrived at other moments. The first promise doesn't compare those cases.

### ClockCorrection

Devices whose clocks are wrong edit offline. Each edit says when it was made, and how far off that may be. The server's clock is taken to be right.

**The rules:**

- At each contact, a device works out its offset: the server's time, minus the middle of its own clock readings when it sent the request and got the answer. That can be off by half the round trip, plus an allowance for drift since the request was sent.
- The error is unknown if the device never had contact, if it noticed a reset, or if its clock reads earlier than at the last contact.
- A contact during which the clock was reset doesn't count as a measurement. While a device keeps running, a slow contact doesn't replace a better measurement.
- An edit counts as later than everything its maker had seen. If it has to move later for that, it takes the larger of the two errors, plus one unit.
- A device works out the final time and error of an edit just before it first sends it, and never changes them after that. It must have measured its offset since it last started, and know its clock to within a limit, `AHEAD`.
- Each time a device measures its offset, it checks whether the offsets of the edits that it hasn't sent yet still agree with it. If one doesn't, the error of that edit becomes unknown.
- No edit gets a time later than the device's best idea of now. An edit with an unknown error comes before the next edit of that device whose error is known.
- The server uses the time as it is. If it's more than `AHEAD` ahead of the server's clock, the edit counts with the server's time, and its error is unknown.

**Promises:**

- If two edits were made apart, and the true time between them is more than both errors together, the later one counts as later.
- An edit's time is never further from the true time than its error says.
- An edit counts as later than all those that its maker had seen, also after a restore.
- An edit counts with the same time for good, also after a restore.
- A time is never further ahead of the server than `AHEAD`, plus one unit for each edit.
- If no clock was ever reset, and everyone involved had had contact before they edited, every error is known.
- An edit made with a good clock isn't dragged away from its true time by an earlier edit of the same device that had a wrong one.
- A contact never makes a device's error larger.

The first two promises and the last three assume that nobody resets a clock while the device is off.

**Limits:**

- **A reset while a device is off can go unnoticed.** If it's small, or if someone puts the clock right again before the edits are sent, an error can be wrong, and edits can count in the wrong order. "Small" means about what the check allows: half the round trips of both contacts, plus the drift since the earlier one. That allowance grows the longer a device is offline.
- **An unknown error can spread.** Someone who has just seen an edit with an unknown error, and edits right after it, can get an unknown error too, even with a good clock.
- **New edits wait** while a device can't measure its clock to within `AHEAD`. They stay on the device until it can.

**Leaves out:** which edit wins (LatestEditWins covers that), a server whose clock is wrong, devices that lie, edits that a device sends on for another one, and whether every edit arrives in the end. The server's `AHEAD` limit is there for devices that lie, so no check here shows that it's needed.

## What they don't show

- **`last` isn't Balikan's default.** In ConcurrentEdits it means the last edit to *arrive*. Balikan's [README](../README.md) promises that the *latest* edit wins, and only LatestEditWins covers that.
- **No model covers** commands that give a different result when they run again.
- **They don't show that everyone catches up in the end.** Some promises only say what is true once everyone has.
- **A result covers only the sizes that were checked.** It says nothing certain about larger sizes, or about any program.

## Running the checks

You need Java 11 or later, and `tla2tools.jar` from the [TLA+ releases](https://github.com/tlaplus/tlaplus/releases).

```sh
TLA2TOOLS_JAR=path/to/tla2tools.jar models/check.sh ConcurrentEdits
```

Name one model, or none to check all five. A relative path counts from the folder you're in. These settings are optional:

| Setting | What it does | If you leave it out |
|---|---|---|
| `TLC_WORKERS` | How many workers TLC uses at once. Each one does the full number of random runs | 1 |
| `HEAP` | How much memory to use | `4g` |
| `META` | The folder for temporary files | The system's own |
| `JAVA` | Which Java to use | `java` |

LatestEditWins took between 30 and 45 minutes with four workers, and ClockCorrection 23 minutes. RestoredServer is much larger than the others. It took about an hour, and needs several gigabytes of disk space for its temporary files.

The script prints one line for each check:

| Line | What it means |
|---|---|
| `holds` | With every rule on, no promise broke. It gives the number of states if it tried every order of events, or the number of random runs for each worker |
| `BROKEN`, `NOT BROKEN`, `NOT reached` or `NOT DONE` | Something isn't as expected, or TLC didn't finish. The script then ends with an error |
| `breaks` | With one rule turned off, a promise broke, as it should. This shows that the rule is needed |
| `reached` | A situation we care about really happens in the model |
| `limit` | Something we don't promise, and that indeed doesn't always hold |

## What was checked

These results come from running `check.sh` on the files in this folder on 31 December 2026 for RestoredServer, and on 1 January 2027 for the others, with TLC 2.19 from TLA+ tools 1.7.4. "Every order of events" means all of them within that size. Random runs only sample a larger size, and each has up to 60 steps.

| Model | Every order of events | Random runs |
|---|---|---|
| ConcurrentEdits, `wait` | 2 edits, 1 restore: holds, 416,651 states | 5 edits in 2 fields, 2 restores: holds, 60,000 runs |
| ConcurrentEdits, `last` | 2 edits, 1 restore: holds, 16,735 states | 5 edits, 2 restores: holds, 60,000 runs |
| GroupedChanges | 2 changes, 1 restore: holds, 56,855 states. 3 changes, no restore: holds, 162,915 states | 5 changes, 2 restores: holds, 60,000 runs |
| RestoredServer | 2 computers, 1 change in all: holds, 106,133,720 states. 1 computer, 2 changes: holds, 20,751,352 states. Both with 1 backup, 1 restore and 1 failover | 2 computers, 4 changes, 3 backups, 2 restores, 1 failover, 1 lost computer: holds, 400,000 runs |
| LatestEditWins | 3 edits, up to 3 different values. 3 computers: holds, 17,538,563 states. 2 computers with 2 windows each: holds, 20,775,752 states | 3 computers with 2 windows each, 5 edits, up to 3 different values: holds, 120,000 runs |
| LatestEditWins, with simple clocks | 2 computers, 2 edits: holds, 260,232 states. 1 computer with 2 windows, 3 edits: holds, 1,200,076 states | The same size as above: holds, 40,000 runs |
| LatestEditWins, with old answers | 2 computers, 3 edits, up to 3 different values: holds, 351,256 states | Only with a restore, as below |
| LatestEditWins, with 1 restore and old answers | 2 computers, 3 edits, 2 different values: holds, 8,070,492 states | The same size as above: holds, 40,000 runs |
| LatestEditWins, with 1 restore and simple clocks | 2 computers, 2 edits: holds, 2,140,920 states | The same size as above: holds, 40,000 runs |
| ClockCorrection, drift | 2 devices, 2 edits, 3 requests: holds, 3,271,438 states. 3 edits, 2 requests: holds, 1,704,792 states | Only with resets and restores, as below |
| ClockCorrection, drift and 1 reset | 2 devices, 2 edits, 2 requests: holds, 3,776,516 states. 1 device, 2 edits, 3 requests: holds, 3,782,683 states | 3 devices, 4 edits, 8 requests, 1 restore, clocks wrong from the start: holds, 200,000 runs |
| ClockCorrection, 1 restore | 2 devices, 2 edits, 2 requests, with drift: holds, 1,253,976 states. 4 requests, clocks far ahead or behind, no drift: holds, 11,272,508 states | 3 devices, 5 edits, 8 requests, 1 reset, 2 restores: holds, 200,000 runs |
| ClockCorrection, drift and large resets while off | 1 device. 2 edits, 1 reset: holds, 2,489,856 states. 1 edit, 2 resets: holds, 1,521,535 states | None |

In ClockCorrection, a clock may drift by 1 in 4, far more than a real one, and a request can take up to the whole run. Every order of events covers 1 to 3 steps of time, and the random runs 5. In the runs with 2 requests, both devices start just after a perfect contact. So does one of the two in the run with 4 requests, and the device in the run with 2 resets. With resets while off, only three of the promises are checked: the order of edits that the maker had seen, the same time for good, and the limit on how far ahead a time may be. Two weaker promises about the error are checked as well. `check.sh` has the exact sizes, and a few smaller runs that aren't listed here.

ConcurrentEdits and GroupedChanges always have two computers. RestoredServer with two computers that make two changes has too many states to try them all, so only random runs cover that.

A promise broke when each of these rules was turned off, so the rules are needed:

- **ConcurrentEdits:** `NAMES`, `AGAIN`, `REMEMBER`, `CHECKED` and `SETTLES` under `wait`, and `REPORT` under `last`.
- **GroupedChanges:** `ONE`, `ALLWAIT`, `FOLLOW`, `MISSING` and `STAYS`.
- **RestoredServer:** `KEEP`, `KEEPLONG`, `NEWHISTORY`, `UNIQUE`, `ASIDE`, `INSTEP`, `TOMBSTONES` and `OLDEST`.
- **LatestEditWins:** `SKIPS`, `ATREAD`, `SHOWN`, `AFTER`, `EACHTOLD`, `LATER`, `COVERED`, `BOTH`, `LATEST`, `TIE`, `SAME`, `DELETION`, `FORGOOD` and `REPORT`. `COVERED` matters only when edits are sent again after a restore.
- **ClockCorrection:** `ATSEND`, `ONCE`, `MEASURED`, `CLOSE`, `NOTICE`, `BACKWARD`, `DISCARD`, `FROMSEND`, `BEST`, `AFTER`, `WIDER`, `ONEMORE`, `DOUBT`, `NOTFUTURE` and `CAPPED`. For `MEASURED`, `BACKWARD` and `DOUBT`, that was in checks where a clock can be reset while the device is off. A promise also broke when the allowance for drift was 1 in 4, exactly the drift itself. It has to be slightly larger, because the device measures the time with the clock that drifts.

`INORDER` in LatestEditWins is different. With it off, no promise about edits broke with two computers and three edits, but the server had to note skipped numbers too.

`LIMIT` in ClockCorrection, the server's `AHEAD` limit, is different too. With it off, no promise broke with one device and two edits. It's there for devices that lie, and the model has none.

Every situation that the script looks for was reached.
