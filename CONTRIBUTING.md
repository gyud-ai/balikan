# Contributing

Thank you for helping. Anyone may suggest a change. The maintainers, listed in [CODEOWNERS](.github/CODEOWNERS), decide what gets merged.

## Where things stand

Balikan is still being designed. There is no code to build and there are no automatic checks yet. For now, only maintainers can open pull requests, and issues are the best way to help. We'll open pull requests to everyone once the code is stable. The steps below describe how it will work then.

Everyone here follows the [code of conduct](CODE_OF_CONDUCT.md).

## Before you start

- **Found a security problem?** Don't open an issue. Follow [SECURITY.md](SECURITY.md) to report it privately.
- **Planning something large?** Open an issue first, so you don't build something we can't accept.
- **Changing a sync rule, the message format, encryption or a formal model?** Start with the document and the model. The code comes after.

## Where things go

- **The top folder** holds the documents people look for first, such as the README, this guide and the policies.
- **`.github/`** holds the GitHub templates, the list of maintainers and the automatic checks (CI).
- **`.agents/`** holds instructions for AI agents, called skills. **`.claude/`** links to them.
- **`docs/`** holds all other documents, such as the style guides.
- **`docs/adr/`** holds architecture decision records (ADRs): what we decided, and why.
- **`docs/specs/`** holds specifications and long-term plans.
- **`crates/`** holds the Rust code, with its tests and Verus proofs.
- **`models/`** holds the TLA+ models.

A folder that isn't there yet appears with its first file.

## Sending a change

1. Fork the repository and make your change on a branch.
2. Keep it to one purpose. Add tests for what it changes. Rust code follows the [Rust style guide](docs/RUST_STYLE.md), and tests, models and proofs follow the [testing style guide](docs/TESTING_STYLE.md).
3. Use made-up data only. Never include real people's details, passwords or keys.
4. Run the tests and the checks listed in the README. The README will list them once there is code.
5. Sign off each commit with `git commit -s`. This confirms the [Developer Certificate of Origin](https://developercertificate.org/): that you have the right to submit the work.
6. Open a pull request and fill in the form.

You may have two pull requests open at a time. Drafts don't count.

## Using AI

You may use AI for all of a contribution. You must submit it yourself, understand it and take responsibility for it. Maintainers may use AI to prepare their own changes and to review yours, and a maintainer decides every merge. The full rules are in [AI_POLICY.md](AI_POLICY.md).

## What happens next

1. A maintainer looks at your change, then lets the automatic checks run.
2. Someone may ask for changes. An AI tool may also leave comments, which are advice.
3. When the checks pass and a maintainer approves, they merge it as a single commit.

We can't promise when we'll reply, and we may say no to a good change that doesn't fit the project.

## License

Your contribution is licensed under the project's license, Apache 2.0. You keep your copyright.
