# bandit-rate

Lean 4 formalization of the paper *The optimal rates of sequential testing and bandit
identification*, by Rémy Degenne and Gaëtan Serré.

Most results of the paper are proved in
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and through it in
[Statlib](https://github.com/stat-lib/statlib) and [LML](https://github.com/LeanMachineLearning/LML).
This repository proves the results that these libraries do not have, mainly examples and
counterexamples, in the library `BanditRate`, and records in
[`formalization.yaml`](formalization.yaml) which Lean declaration formalizes each numbered result
of the paper.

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

The numbers are those of the version of the paper of 2026-12-02.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments
go to `lake build`. The LMLExplore modules that the library imports are compiled.

## Verification

Every declaration that the paper cites, in this repository or in its dependencies, uses no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`. The results proved here are
also stated as [comparator](https://github.com/leanprover/comparator) challenges in
[`comparator/`](comparator/README.md): a reader checks the statement of a challenge by hand, and
comparator checks that the library proves exactly it.

## How it was written

The Lean code of this repository and of LMLExplore was written by AI agents (Claude, in Claude
Code), under the supervision of the authors. The core definitions of e-variables, the numeraire
and the reverse information projection, in Statlib, were written by hand.

## License

Apache 2.0, see [LICENSE](LICENSE).
