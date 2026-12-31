# ADR: Adapt the existing sync code in steps, after its models

Type: project
Status: proposed
Classification: process

## Problem

Balikan doesn't start from nothing. gyud.ai has earlier private work on offline sync: about 4,000 lines of Rust with tests, and three TLA+ models. gyud.ai is willing to publish what we adapt from it under Balikan's license, Apache 2.0.

We have to settle how that work comes in, before the first code does. Three things make it more than a copy:

- **Balikan's own design comes first.** Our [testing style guide](../../../TESTING_STYLE.md) asks for the rule in plain words, then the model, then the code. The earlier code was written for other needs, so it doesn't follow Balikan's rules in every place.
- **It has to meet our style guides.** Much of it would need changes to follow the [Rust style guide](../../../RUST_STYLE.md).
- **Publishing can't be undone.** The work was private, so each part has to be checked before anyone else can see it.

## Proposal

We adapt the earlier work piece by piece, in small pull requests. We never copy it in as a whole, and its private history stays out. Each piece waits for the document and the models of the rules it follows.

| Step | What comes in | Where it starts |
|---|---|---|
| 1. Protocol | One document with numbered rules and promises, in `docs/specs/` | New |
| 2. Models | A TLA+ model for each group of rules, such as sending, merging and restores. The first one brings the check script and the first automatic check | Adapted where an earlier model exists, otherwise new |
| 3. Core | Value types, the rules as plain functions, messages, signatures, storage, then the server and the device | Mostly adapted. Messages and signatures are written for Balikan |
| 4. Hard parts | Restores, groups of edits, decisions that come later, and Verus proofs | Adapted where it fits, otherwise new |

In every pull request:

- The code waits for the models of its rules. The message format waits for all the models, because any of them can change what a message has to carry.
- The description says which parts were adapted from earlier private work by gyud.ai, and which are new.
- Results from before the move don't count. We say that a model or test passes only once it has passed here.
- Before the branch is pushed, someone reads the whole change for private details, and a maintainer agrees to publish it.

This record is only about how the work comes in. The sync rules and the message format need records of their own.

## Alternatives considered

- **Publish the earlier code as it is, then change it here.** People could see and try something sooner, and every later change would be public. But the first version would break our own style guides and come before its models, and one large change is hard to check for private details.
- **Write everything new.** This gives the cleanest start, and nothing private could slip through. But we would solve the same problems again, and lose tests and storage work that we can still use.
- **Write all the code first, and the models afterwards.** Working code would exist sooner. But a mistake in a rule costs more to fix in code than in a model, and our testing style guide already rules this out.

## Acceptance criteria

- The protocol document is on `main` before the first model, and each model is on `main` before the code that follows it.
- Every pull request with adapted work says so, and links to the models its code depends on.
- All adapted code passes the same automatic checks as new code, with no exceptions for where it came from.
- No commit contains the private history of the earlier work.

## Risks

- **It's slower at the start.** There will be documents and models for some time before there is code to try.
- **Adapting can cost more than writing.** If a piece needs so many changes that little is left, we write it new and say so.
- **Old assumptions can come along.** Code written for other rules may carry a choice that Balikan doesn't share. The models, and tests that compare the code with them, should catch this, but only in the cases they cover.
- **Something private could still get through.** Reading each change lowers that risk but doesn't remove it.
