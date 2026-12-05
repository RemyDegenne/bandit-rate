# bandit-rate

A Lean 4 formalization of *The optimal rates of sequential testing and bandit identification*
(Rémy Degenne and Gaëtan Serré, [arXiv:2612.05673](https://arxiv.org/abs/2612.05673), 2026), on top
of [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[Statlib](https://github.com/stat-lib/statlib), [LML](https://github.com/LeanMachineLearning/LML),
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[Mathlib](https://github.com/leanprover-community/mathlib4). In the format of
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

Most results of the paper are proved in LMLExplore, and through it in Statlib and LML. This
repository proves the results that these libraries do not have, mainly examples and
counterexamples, in the library `BanditRate`, and records in
[`formalization.yaml`](formalization.yaml) which Lean declaration formalizes each numbered result
of the paper.

- Website: https://RemyDegenne.github.io/bandit-rate/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`.
- The paper: `source/`, the arXiv sources of v1, whose numbering the citations use. Errors found in
  it, with their corrections: `notes/paper-errata.md`.
- The blueprint: `blueprint/`, generated from the paper's sources by
  `scripts/blueprint-from-source.py`. It lists every numbered statement of the paper with the Lean
  declarations that prove it.
- `PAPER_ROADMAP.md` says where each prerequisite of the paper is: in LMLExplore, or in this
  repository, and whether it should be ported to LMLExplore.
- Comparator challenges for the results proved here: `comparator/`.

| File | Results of the paper |
|---|---|
| `BanditRate/ConstraintSlack.lean` | Counterexample 4.12 (1) |
| `BanditRate/ConstraintUnbounded.lean` | Counterexample 4.12 (2) |
| `BanditRate/ConvexUndominatedGap.lean` | Counterexample 4.12 (3) |
| `BanditRate/Envelopes.lean` | Theorem 4.19, two observations against the coset null |
| `BanditRate/DesignTesting.lean` | Counterexample 6.5 |
| `BanditRate/DesignComplements.lean` | Proposition 6.14, the attainment of the minimum |
| `BanditRate/DominatedSeparable.lean` | Counterexample A.1 |
| `BanditRate/UniversalExamples.lean`, `UniversalExamplesAux.lean` | Counterexample A.3 |

`BanditRate/Upstream.lean` declares nothing: it imports the modules of LMLExplore that hold the
other declarations of the paper, so that the library contains all of them.

The paper links each declaration of this repository to its file and line at commit
[`1fc3489`](https://github.com/RemyDegenne/bandit-rate/tree/1fc34899ff0dab7d4f2a8400f634bd525a67a9a1):
the names and paths of these declarations do not change.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`. The LMLExplore modules that the library imports are compiled.

## Verification

Every declaration that the paper cites, in this repository or in its dependencies, uses no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`. The results proved here are
also stated as comparator challenges in [`comparator/`](comparator/README.md): a reader checks the
statement of a challenge by hand, and comparator checks that the library proves exactly it.

## How it was written

The Lean code of this repository and of LMLExplore was written by AI agents (Claude, in Claude
Code), under the supervision of the authors. The core definitions of e-variables, the numeraire
and the reverse information projection, in Statlib, were written by hand.

## License

Apache 2.0, see [LICENSE](LICENSE).
