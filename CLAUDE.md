# Working in this repository

This repository formalizes a paper in Lean on top of LMLExplore, in the format of
lml-paper-template. The workflow is the `lml:formalize-paper` skill of the `lml` plugin
(https://github.com/LeanMachineLearning/lml-claude): load it before working here.

- The formalization is finished: every numbered result of the paper is proved in LMLExplore or
  here, except Counterexamples A.4 and A.5, and the comparator challenges are frozen. The
  repository was converted to the template's format after the fact, so it has no
  `notes/blueprint-outline.md`, no paper folder and no `ForLMLExplore/` folder: the paper's results
  are the files of `BanditRate/`.
- The paper (arXiv:2612.05673v1, in `source/`) links each declaration of `BanditRate/` to its file
  and line at commit `1fc3489`. Never rename, move or delete these declarations or their files, and
  never rewrite the history of `main`.
- `BanditRate/Upstream.lean` only imports the LMLExplore modules that hold the paper's other
  declarations, so that `lake exe checkdecls blueprint/lean_decls` finds them all.
- The blueprint chapters are generated from `source/` by `scripts/blueprint-from-source.py`:
  regenerate them rather than edit them.
- `PAPER_ROADMAP.md` belongs to the `lml:paper-roadmap` skill: keep its format exactly, since
  scripts parse it.
- Errors found in the paper go to `notes/paper-errata.md`.
- Build with `scripts/build.sh`, and check with `scripts/check-build.sh`, which fails on every
  warning except `declaration uses 'sorry'` (`lake build --wfail` would fail on those too). Never
  require Mathlib, Tau Ceti or LML directly: they come from LMLExplore, at its pins.
