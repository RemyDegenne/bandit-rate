# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)), that this repository proves the results of the paper that it states, without having to read or
trust the Lean development in `BanditRate/`.

The challenges are the sixteen declarations of `BanditRate` that the paper cites, listed in
`targets.txt`. The results of the paper that LMLExplore, Statlib or LML prove have no challenge
here.

## The trust story

For each declaration `BanditRate.<name>` of `targets.txt` there is a challenge file
`Challenge_<name>.lean` and a config `<name>.json`. Each challenge states the theorem with
`sorry`, with every definition of this repository that the statement rests on copied verbatim
from its source by [challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the
definitions of LMLExplore, Statlib, LML, Tau Ceti and Mathlib that it uses are imported. A reader
checks the *statement* (the challenge file) by hand and lets comparator check that the library
proves exactly it, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the
proofs replayed through the kernel. The config also lists the lemmas the definitions use, left
`sorry` in the challenge and proved by the library, and the theorems Lean makes of the proofs
inside definitions.

`Solution.lean` imports the library; `Comparator.lean` is the stub root of the `Comparator`
library, whose modules are globs of `lakefile.toml` so that no library root imports the
challenges.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements). The
workflow `Comparator`, run by hand, does the last step on GitHub.
