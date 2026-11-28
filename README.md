# EOS-Bridge research artifact

This repository accompanies *Native Rights and the Cost of Cross-Chain Settlement*. It includes frozen receipt and audit evidence, Lean sources, and reference implementation files.

## Verify receipts and audits

Extract the archive and run `python verify_artifact.py` at its root with standard Python 3.10 or later. The verifier uses only local files and the standard library and disables network and subprocess access. It checks the manifest, rebuilds the reported receipt comparisons and stock allocations, checks the frozen formal logs, and reruns the read-only fixture and admission predicates on packaged inputs. `manuscript-reference.md` is the audited Markdown numeric reference. The typeset submission numbers its formal summary as Table 1, so subsequent table numbers are one higher.

Host-specific path prefixes were replaced with neutral evidence locators in archive copies. A locator naming an unbundled raw log is for provenance. The implementation import paths and read-only checker paths were adjusted to the archive layout. Receipt values, hashes, identifiers, and frozen verdicts are preserved.

## Check the Lean sources

With Lean and Lake 4.36.0-rc2 already installed, enter the `lean` directory and run `lake build`. Then run `lake env lean --trust=0 -DwarningAsError=true BridgeCore/Report.lean` and compare its theorem and axiom output with `axioms.log`. The bundled `compile.json` and axiom log cover the archived 11-module BridgeCore build. The separate `FixedAckVerificationSchedule.lean` is also a build target. These checks need no mathlib or external Lake dependencies.

## Full native replay prerequisites

The reported measurements came from a prepared five-chain environment. A fresh execution requires the full native runtime and launcher, matching Cosmos SDK and CometBFT source and stock evmd target binaries, a populated Go module cache, the compatible Go and Node toolchains and dependencies, contract and proving assets, and disposable local chain homes and fixture keys. The archived host used PowerShell and WSL and reused the circuit and proving parameters. Use isolated output and test accounts and operate with networking disabled after obtaining all dependencies.

This archive supports offline evidence verification and Lean compilation. Full chain execution also requires the runtime distribution and its manifest. The implementation files here document the measured interfaces, and the archived logs distinguish measured execution from subsequent evidence checks.

