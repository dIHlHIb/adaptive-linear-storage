# Exact scope of the formal verification

The three independent Lean 4.19.0 files check finite lemmas over arbitrary finite types. Each file imports a small part of Mathlib v4.19.0. All were checked sequentially with one Lean thread. The public proof is [PROOF.md](PROOF.md). It is needed to connect the formal lemmas. No claim of a machine-checked asymptotic storage theorem is made.

## Projected lower bound

[Converse.lean](Converse.lean) proves a rational product version of the entropy inequality in §2. For a fixed projection complete its columns to a basis. Uniform requests then have coordinates $(r,b)\in R\times B$, where $b$ is the projected request and $r$ the remaining coordinates. In particular $|B|=q^{ks}$. Let $I$ index available cells, $A$ the projected alphabet and $w_{rb}$ the projected strategy word.

* `separates` derives injectivity for every fixed $r$ from a decoding identity.
* `projected` proves for **any** probability vector $p$ of nonnegative rational weights that

$$
\prod_{r\in R}\prod_{b\in B}\left(|B|\prod_{i\in I}p(w_{rb}(i))\right)\le1 .
$$

For each $r$ the sum of the unscaled word probabilities is at most one by injectivity and the product expansion. The file proves and applies finite normalized AM–GM.
* `reserve` selects a minimum-size history and proves every reply leaves at least the minimum for each child, given that each extension exists with the stated remaining size.

To translate the product in prose, let $p$ be the empirical law over all triples $(r,b,i)$. It is rational and positive on every factor used. Taking $\log_q$ and dividing by $|R||B|$ gives $ks-|I|H(p)\le0$. This is the projection of one common unprojected empirical law. Completing the basis, instantiating the strategy, averaging the budgets and using real logarithms are paper steps.

## Collision bound

[Collision.lean](Collision.lean) proves the normalized second moment equals the ordered-pair collision expression (`identity`). Its `projectedMean` averages the following pointwise bound over word pairs $w,z$,

$$
\mathbb E_g[D\,1_{g(w)=g(z)}-1]\le\sum_i a_i1_{E_i(w,z)}.
$$

Given this bound and the hypothesis $\Pr_z[E_i(w,z)]=p_i$ for every fixed $w$, it proves $\mathbb E_g Q(g)\le\sum_i a_i p_i$. In §4, $i$ ranges over nonzero subspaces, $a_i=q^{k\dim i}$, $E_i$ means equality after projecting to a basis of $i$, and $p_i=1/T_i$. The hypotheses follow in prose from the kernel dimension and the permutation orbit. The file also proves `sharedCore`, selecting one common seed with the sum of scores below one given small mean budgets. Use weighted history averages as the node scores.

## Adaptive lifting

[Adaptive.lean](Adaptive.lean) works in any finite abelian output group. The correction list stores the negatives of the physical translations. A history type $H$ may be arbitrary, with the word type $W$ forming the next product $H\times W$.

* `discard` proves that the missing fraction is bounded by squared relative error plus twice the discarded fraction. The kept predicate is arbitrary, so it can depend on the entire core.
* `squaring`, `oneShift` and `common` prove the intersection identity, clipped-potential inequality, and existence of **one list** of $j$ shifts outside the failure average, given $D\le c^{2^j}$ and $c\ge0$. The formal proof selects a minimizer at each step. `pool_iff` identifies this recursion with taking a sublist sum.
* `bound` existentially quantifies the entire design parameter before the average over histories. `terminal` gives the empty continuation. `fork` takes the conjunction of two policies on the same histories, adding failure budgets. `lift` takes child policies on the product history type and proves (3) with the request quantifier inside the common design. `initial` turns a strict bound below one into success at a singleton history.

These are composition rules. Applying them once per node and binary fork of an arbitrary finite tree gives the certificate by ordinary induction. The file does not define a recursive data type of storage trees or mechanize this last induction. In particular, layout indexing, implementation of translations by legal rows, the histogram estimates, rounding, asymptotic limits, strictness, runtime and all Python tests lie outside Lean.

The three corresponding text files show the output of `#print axioms` on the main declarations. They use at most propositional extensionality, classical choice and quotient soundness. There are no admitted proofs or custom axioms.
