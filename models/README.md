# Models

These are Balikan's first models, written in [TLA+](https://lamport.azurewebsites.net/tla/tla.html). A model describes the rules of syncing, not the code. A tool called TLC then tries out what can happen, such as a lost answer or a restored server, and looks for a case where a promise breaks.

The first three were adapted from earlier private work by gyud.ai, and helped to find out which rules a sync engine needs. **They came before Balikan's own rules, which will differ in places.** LatestEditWins and WitnessedTime are models of rules made for Balikan. None of the models says anything about Balikan's code.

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

**Leaves out:** how an edit gets its time from a clock that may be wrong (WitnessedTime covers that), other rules for conflicts, decisions that come later, values that are added up, changes to several records, and how a report reaches its author. After a restore, an edit that arrives again keeps the time and ID it had. The model assumes this, and doesn't show how they are still known. To keep things simple, an edit in this model gets its time when it first arrives, so the same edits could get other times if they arrived at other moments. The first promise doesn't compare those cases. WitnessedTime covers how an edit gets its time before it's sent.

### WitnessedTime

Devices with wrong clocks edit offline. The model covers how an edit gets its time, from the server's clock and the device's own.

**The rules:**

- Each answer from the server carries a server time. It's higher than the newest one that the device had, and than the witnesses of all edits that the server has.
- An edit notes the newest server time that its device had. It was made after that, so this is its floor.
- A request names all edits that the device has made so far. The server time in the answer shows that they existed by then, so it can be their witness. Edits made after the request was sent aren't covered.
- The device's clock only places an edit between its floor and its witness: as long before the witness as the clock ran between the edit and the request.
- If one answer covers several edits, the newest is placed first, and none is placed later than the one after it. No edit is placed before an earlier edit of its device that already has a time.
- An edit is sent only once it has a witness, and keeps its time and witness for good.
- If an answer was slow, the device asks once more. Then it uses the faster of the two answers, even if both were slow. An edit that was made between the two requests gets the second answer, because the first request didn't name it.

**Promises:**

- An edit was really made between its floor and its witness, and its time lies between them.
- If one edit's witness is below another one's floor, the second counts as later, and really was.
- An edit counts as later than all those that its maker had seen.
- An edit counts with the same time for good, also after a restore.
- If the clock wasn't reset between the edit and the request that gave its witness, the time is good, even if the clock was wrong before, or is wrong by a fixed amount. It's too early by no more than the drift since the edit. It's too late by no more than the drift and the time that the request took to arrive, or the time that the device's request for its witness before that took, if that's longer.
- Once two answers covered an edit, it doesn't wait for another one.
- The model also has a check for suspicious clocks, `Suspicious`. It compares how far the device's clock and the server's times moved. A clock that nobody reset never looks suspicious.

What these say about the true time holds only while the server's clock is right. The rest also holds when it's wrong, or is changed when the server is restored.

For example, Ana edits at 10:00 by her clock, which is an hour ahead. At 10:30 by her clock she's online again, and the answer says 9:30. Her edit was 30 minutes earlier, so it counts as made at 9:00, which is right.

**Limits:**

- **Nothing says how far off a time is.** All that's known is that the edit was made between its floor and its witness.
- **A reset between an edit and its request can move the edit** anywhere between the two server times, so it can win or lose against others wrongly. `Suspicious` notices some resets, but not small ones, or one that's undone before the request.
- **Before a device's first answer there's no floor.** A reset can then make an edit count as far too early.
- **A slow connection makes times later,** by up to the time that a request took to arrive.
- **Asking once more can also hurt.** If the clock is reset between the two requests, the second answer can give a worse time than the first would have.

**Leaves out:** which edit wins (LatestEditWins covers that), devices or servers that lie, a device that is itself restored from a backup, how a request proves which edits it names, and whether every edit arrives in the end. If the server gives times faster than its clock moves, they run ahead of the true time. The promises about the true time don't cover that.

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

LatestEditWins took between 30 and 45 minutes with four workers. WitnessedTime took about 1 hour and 45 minutes with one worker, on a computer that was busy with other work. RestoredServer is much larger than the others. It took about an hour, and needs several gigabytes of disk space for its temporary files.

The script prints one line for each check:

| Line | What it means |
|---|---|
| `holds` | With every rule on, no promise broke. It gives the number of states if it tried every order of events, or the number of random runs for each worker |
| `BROKEN`, `NOT BROKEN`, `NOT reached` or `NOT DONE` | Something isn't as expected, or TLC didn't finish. The script then ends with an error |
| `breaks` | With one rule turned off, a promise broke, as it should. This shows that the rule is needed |
| `reached` | A situation we care about really happens in the model |
| `limit` | Something we don't promise, and that indeed doesn't always hold |

## What was checked

These results come from running `check.sh` on the files in this folder on 31 December 2026 for RestoredServer, 2 January 2027 for WitnessedTime, and 1 January 2027 for the others, with TLC 2.19 from TLA+ tools 1.7.4. "Every order of events" means all of them within that size. Random runs only sample a larger size, and each has up to 60 steps.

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
| WitnessedTime, 1 device | 2 edits, with drift: holds, 2,076,489 states. With drift and 1 reset: 7,809,958. With drift and 1 restore: 3,138,213 | Only with more devices, as below |
| WitnessedTime, 1 device with an exact clock | 2 edits. Clock wrong from the start: holds, 205,404 states. 1 restore, server's clock wrong or changed: 3,569,926. Up to three tries: 690,730. 3 edits, 1 reset: 2,423,658 | Only with more devices, as below |
| WitnessedTime, 2 devices | 2 edits, with drift: holds, 35,767,704 states. With exact clocks: 944,202. Then with 1 restore: 4,884,014. With 1 reset: 11,759,914. With 1 restore and the server's clock wrong or changed: 10,257,218, and 336,519 if it also gives times faster than its clock moves | 3 devices, 5 edits, 2 resets, 2 restores: holds, 40,000 runs each with a right server clock, with a wrong or changed one, and with up to three tries. 2 devices, 5 edits, 3 restores, never asking again: holds, 40,000 runs |

ConcurrentEdits and GroupedChanges always have two computers. RestoredServer with two computers that make two changes has too many states to try them all, so only random runs cover that.

With 2 devices, the search of every order left out two of WitnessedTime's promises: that a clock that wasn't reset gives a good time, and that it never looks suspicious. Both are about one device and its own clock. The random runs checked them with 3 devices too.

A promise broke when each of these rules was turned off, so the rules are needed:

- **ConcurrentEdits:** `NAMES`, `AGAIN`, `REMEMBER`, `CHECKED` and `SETTLES` under `wait`, and `REPORT` under `last`.
- **GroupedChanges:** `ONE`, `ALLWAIT`, `FOLLOW`, `MISSING` and `STAYS`.
- **RestoredServer:** `KEEP`, `KEEPLONG`, `NEWHISTORY`, `UNIQUE`, `ASIDE`, `INSTEP`, `TOMBSTONES` and `OLDEST`.
- **LatestEditWins:** `SKIPS`, `ATREAD`, `SHOWN`, `AFTER`, `EACHTOLD`, `LATER`, `COVERED`, `BOTH`, `LATEST`, `TIE`, `SAME`, `DELETION`, `FORGOOD` and `REPORT`. `COVERED` matters only when edits are sent again after a restore.
- **WitnessedTime:** `NAMED`, `ONCE`, `CHAIN`, `BACK`, `FLOOR`, `FASTEST`, `SHOWN` and `HELD`. In the model, `SHOWN` and `HELD` matter only when the server's clock is wrong or changed.

`INORDER` in LatestEditWins is different. With it off, no promise about edits broke with two computers and three edits, but the server had to note skipped numbers too.

Every situation that the script looks for was reached.
