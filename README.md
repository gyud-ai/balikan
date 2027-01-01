# Balikan

Balikan is an open source sync engine, written in Rust, for apps that must keep working without internet. People save their work on their own computer, and Balikan will carry it to a server, and to other computers, when a connection returns.

The name is Filipino for a round trip: each change goes to the server, and an answer comes back.

> **Status: experimental, and still being designed.** There is no code to install yet. The features below are what we plan to build, not what works today. Don't rely on Balikan for real data.

## What we're building

The first release, 0.1, is planned to include:

- **Work offline, sync later.** Each computer keeps its own SQLite database. The server uses PostgreSQL.
- **Safe retries.** Each change counts once, however often it's sent.
- **Your app decides conflicts.** When two people change the same thing, the latest edit wins by default. An app can use its own rule instead, and that rule can give its answer much later while everything else keeps syncing.
- **No silent losses.** An edit that loses is kept and reported to the app.
- **Recovery after a restore.** If the server is restored from an older backup, devices work out what it's missing and send it again. Work that's in neither the backup nor on a device can't be recovered.
- **Only the data a device may have.** Your app decides what each device may receive, and the server sends only that.
- **Encryption and signatures.** The database on each computer is encrypted. Connections use TLS 1.3 only. Both connections and signatures combine today's methods with NIST's quantum-safe standards.

The engine won't know what your data means. Accounts, roles and permissions stay in your app.

## What it isn't for

- Several people typing in the same document at once.
- Syncing between devices without a server.
- Several main servers at once.
- Hiding data from the server. The server has to read a change to check and merge it, so this isn't end-to-end encryption.

Phones and web browsers aren't part of the first release.

If you need end-to-end encryption, phones or browsers, look at [teisync](https://github.com/teispace/teisync). It's also a sync engine in Rust, and was also in design, with no usable release, when we last checked in December 2026.

## How we plan to check it

| What | How | Today |
|---|---|---|
| The sync rules, including crashes, retries and restores | Modeled in TLA+ before we build them | [First models](models/README.md), with their limits. They don't cover every rule yet |
| The most important rules in the code | Proved with Verus | Not started |
| Steps that aren't allowed | Rust's types, so that they don't compile | Not started |
| Reading messages from outside | Fuzzing | Not started |
| Saving and restoring | Tests on real databases | Not started |

Models and proofs have limits. A model covers only the cases it describes, and a proof covers only what it states. We'll publish those limits beside each result, and we won't claim a check before it has passed. The [testing style guide](docs/TESTING_STYLE.md) explains how we use each method.

## Building and checking

The only code so far is a few basic types, such as IDs and version numbers, in `crates/balikan-core`. It doesn't sync anything yet. With the latest stable [Rust](https://rust-lang.org/tools/install/), run:

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
cargo test --workspace --all-features --locked
cargo doc --workspace --all-features --no-deps --locked
```

GitHub runs the same checks on Linux, macOS and Windows.

## Taking part

- **Questions, ideas and problems:** open an issue. Comments on the design are especially useful now.
- **Changes:** read [CONTRIBUTING.md](CONTRIBUTING.md) first. For now, only maintainers can open pull requests.
- **Security problems:** report them privately, as [SECURITY.md](SECURITY.md) explains.
- **AI:** we use AI to prepare much of our work, and a named person takes responsibility for every change. The rules are in [AI_POLICY.md](AI_POLICY.md).
- **Behavior:** everyone here follows the [code of conduct](CODE_OF_CONDUCT.md).

## License

Balikan is licensed under the [Apache License 2.0](LICENSE). The code of conduct is adapted from the Contributor Covenant and has its own license, named at the end of that file.
