# Models

These are Balikan's first models, written in [TLA+](https://lamport.azurewebsites.net/tla/tla.html). A model describes the rules of syncing, not the code. A tool called TLC then tries out what can happen, such as a lost answer or a restored server, and looks for a case where a promise breaks.

They were adapted from earlier private work by gyud.ai, and helped to find out which rules a sync engine needs. **They came before Balikan's own rules, which will differ in places.** There is no Balikan code yet, so nothing here says anything about a program.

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

## What they don't show

- **`last` isn't Balikan's default.** In ConcurrentEdits it means the last edit to *arrive*. Balikan's [README](../README.md) promises that the *latest* edit wins, and no model covers that yet.
- **No model covers** a record that is deleted while someone else edits it, clocks, or commands that give a different result when they run again.
- **They don't show that everyone catches up in the end.** Some promises only say what is true once everyone has.
- **A result covers only the sizes that were checked.** It says nothing certain about larger sizes, or about any program.

## Running the checks

You need Java 11 or later, and `tla2tools.jar` from the [TLA+ releases](https://github.com/tlaplus/tlaplus/releases).

```sh
TLA2TOOLS_JAR=path/to/tla2tools.jar models/check.sh ConcurrentEdits
```

Name one model, or none to check all three. A relative path counts from the folder you're in. These settings are optional:

| Setting | What it does | If you leave it out |
|---|---|---|
| `TLC_WORKERS` | How many workers TLC uses at once. Each one does the full number of random runs | 1 |
| `HEAP` | How much memory to use | `4g` |
| `META` | The folder for temporary files | The system's own |
| `JAVA` | Which Java to use | `java` |

RestoredServer is much larger than the others. It took about an hour with four workers, and needs several gigabytes of disk space for its temporary files.

The script prints one line for each check:

| Line | What it means |
|---|---|
| `holds` | With every rule on, no promise broke. It gives the number of states if it tried every order of events, or the number of random runs for each worker |
| `BROKEN`, `NOT BROKEN`, `NOT reached` or `NOT DONE` | Something isn't as expected, or TLC didn't finish. The script then ends with an error |
| `breaks` | With one rule turned off, a promise broke, as it should. This shows that the rule is needed |
| `reached` | A situation we care about really happens in the model |
| `limit` | Something we don't promise, and that indeed doesn't always hold |

## What was checked

These results come from running `check.sh` on the files in this folder on 31 December 2026, and on 1 January 2027 for ConcurrentEdits, with TLC 2.19 from TLA+ tools 1.7.4. "Every order of events" means all of them within that size. Random runs only sample a larger size, and each has up to 60 steps.

| Model | Every order of events | Random runs |
|---|---|---|
| ConcurrentEdits, `wait` | 2 edits, 1 restore: holds, 416,651 states | 5 edits in 2 fields, 2 restores: holds, 60,000 runs |
| ConcurrentEdits, `last` | 2 edits, 1 restore: holds, 16,735 states | 5 edits, 2 restores: holds, 60,000 runs |
| GroupedChanges | 2 changes, 1 restore: holds, 56,855 states. 3 changes, no restore: holds, 162,915 states | 5 changes, 2 restores: holds, 60,000 runs |
| RestoredServer | 2 computers, 1 change in all: holds, 106,133,720 states. 1 computer, 2 changes: holds, 20,751,352 states. Both with 1 backup, 1 restore and 1 failover | 2 computers, 4 changes, 3 backups, 2 restores, 1 failover, 1 lost computer: holds, 400,000 runs |

ConcurrentEdits and GroupedChanges always have two computers. RestoredServer with two computers that make two changes has too many states to try them all, so only random runs cover that.

A promise broke when each of these rules was turned off, so the rules are needed:

- **ConcurrentEdits:** `NAMES`, `AGAIN`, `REMEMBER`, `CHECKED` and `SETTLES` under `wait`, and `REPORT` under `last`.
- **GroupedChanges:** `ONE`, `ALLWAIT`, `FOLLOW`, `MISSING` and `STAYS`.
- **RestoredServer:** `KEEP`, `KEEPLONG`, `NEWHISTORY`, `UNIQUE`, `ASIDE`, `INSTEP`, `TOMBSTONES` and `OLDEST`.

Every situation that the script looks for was reached.
