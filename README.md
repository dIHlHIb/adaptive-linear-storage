# Adaptive batches of linear requests

*Written and checked with heavy use of AI systems. An AI reader separate from the author reviewed it and rewrote parts. No human expert or journal has reviewed it.*

A fixed finite tree describes which batches can arrive next. Every batch may ask for arbitrary linear forms of a common source. The controller spends cells irrevocably, then the adversary chooses a child. Can the same matrix work for all histories at the storage cost of the hardest path?

**Yes, up to additive logarithmic storage.** For a fixed finite field, fixed tree, fixed spanning row menus containing zero and fixed positive read fractions, the least length lies between $Ck$ and $Ck+O(\log(k+1))$. Here $k$ is the number of source symbols. A finite convex optimization gives $C$. It equals the largest path coefficient. This maximum alone does not produce a common matrix. A finite collision bound and a sequence of common translations do.

For binary disjoint reads, listing two requests together costs about 1.26185951 cells per source bit. Committing to the first before seeing the second costs about 1.29381537. Both first-order lower bounds have earlier explanations. The main result here is matching the adaptive optimization with one linear layout. Proper refinements of a fixed uncapped disjoint schedule strictly increase $C$. The statement needs its qualifications at branches and under caps.

| File | Contents |
|---|---|
| [PROOF.md](PROOF.md) | Model, theorem, finite certificate, construction, sharp order of excess on successive uncapped paths, strictness and counterexamples |
| [PRIOR.md](PRIOR.md) | Attribution, online versus advance lists, write-once memories, switch and simplex codes |
| [LEAN.md](LEAN.md) | Precise scope of three machine-checked finite arguments and the remaining paper steps |
| [CHECKS.md](CHECKS.md) | Independent constants, exhaustive games, extension fields, conditional expectations and policy replay |

The direct deterministic construction takes singly exponential time. The linear-time version uses implicit repeated blocks on a word RAM and has the larger additive term $O(k\log\log k/\log k)$. Both algorithmic claims assume computable integer budgets as specified in the proof. There is no claim of practical speed or a decoder with small constants.

## Reproduce locally

Run from this directory with Python 3.12, assertions enabled. No Python packages are needed. Each program's output is included in the same-named text file.

```sh
python3 -B constants.py
python3 -B games.py
python3 -B fields.py
python3 -B construction.py
```

Use Lean 4.19.0 on PATH or set `LEAN` to its executable. Set `MATHLIB_ROOT` to a Mathlib v4.19.0 checkout with this version's compiled dependencies and library already present. Run the checks separately. The script invokes Lean offline with one thread and does not build Mathlib.

```sh
sh check-lean.sh Converse.lean
sh check-lean.sh Collision.lean
sh check-lean.sh Adaptive.lean
```

Research draft prepared with AI assistance, 31 December 2026. The scope of the formal checks is limited. This package has not undergone human peer review.
