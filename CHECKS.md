# Independent checks and attempts to falsify the result

The scripts use the Python 3.12 standard library. The text outputs are included. They test finite examples and numerical claims. General correctness rests on the proof.

## 1. Constant calculations

[constants.py](constants.py) works with occupied mass instead of the normalized axis probability. At a candidate size $m$, reserve $r$ and allowance $T$ per answer it substitutes $t=\min\{mb(q-1)/(1+b(q-1)),m-r,bT\}$ in §6. It tests the sign of a sum of rational multiples of natural logarithms. `Decimal.ln` rounds to nearest at 55 significant digits. The adjacent decimals on either side supply rational endpoints. All weighting and comparisons then use fractions. Ambiguous intervals trigger exact factor cancellation for identities such as $\log 9=2\log 3$. An unresolved sign raises an error. At each stage the lower reserve yields the lower bound, and the upper reserve the upper bound. No midpoints from a previous stage are treated as exact.

[Output](constants.txt) includes these enclosures for binary disjoint reads.

| Arrival sizes | Lower | Upper |
|---|---:|---:|
| 2 | 1.26185950714291 | 1.26185950714292 |
| 1, 1 | 1.29381537334040 | 1.29381537334042 |
| 3 | 1.49999999999999 | 1.50000000000000 |
| 1, 2 | 1.52034516645186 | 1.52034516645188 |
| 2, 1 | 1.54824184756074 | 1.54824184756076 |
| 1, 1, 1 | 1.54902662143887 | 1.54902662143889 |
| 4 | 1.72270623229357 | 1.72270623229358 |
| 2, 2 | 1.75612286755540 | 1.75612286755542 |

At a common fraction $1/8$, the binary joint and sequential values are about 1.88452014 and 1.92467715. Exact rational outer brackets appear in the output. For $q=2,3,4,5,27,256$ the program checks every single split for which the two schedules occur in its eight-element test list. These are checks of the scalar reduction, not a solver for arbitrary convex menus.

## 2. Exhaustive finite games

[games.py](games.py) works with binary bit masks, including zero targets and repetitions. For each first target it considers every support producing it. For advance requests, the **union** of the complementary spans must be the whole space. For online requests, **one** of those spans must be the whole space. The first criterion allows the support to depend on both targets. A separate recursive solver enumerates disjoint submasks and requires every child to succeed on the same complement before counting an output as covered. Both solvers agree on all inspected pair candidates through dimension four. The recursive solver also handles the mixed games.

The following reductions preserve completeness of the binary search.

1. Arbitrary requests require full rank. Coordinate changes preserve the game. With $r=n-k$, take a systematic generator $[I_k\mid A]$. No row of $A$ may vanish, since the corresponding target could not be served twice. Every game tested has an adversarial path with at least two requests. The case $n=k$ is thus impossible.
2. Its parity-check matrix is $[A^T\mid I_r]$. Choose a basis from its column multiset, greedily taking the most frequent vector outside the span of previous choices, and change check-row basis so the chosen columns become $1,2,4,\ldots$. Such changes preserve the kernel. At step $j$ the masks outside the previous span are exactly those at least $2^j$. The implemented multiplicity test is therefore necessary for **some** representation of every equivalence class. Sorting the other columns only permutes positions and source coordinates. There is no assumption of distinct storage columns.
3. The search increases length and stops on witnesses. The pair ceiling comes from direct sums of the two-bit layout $(1,2,3)$ and a repeated final bit if needed. The mixed searches find a witness within their declared range. At every smaller length all surviving candidates were exhausted. A printed count for a successful length can be a partial search.

[Binary output](games.txt) gives the common pair optima $2,3,5,6,8,9,11,12$ in dimensions one to eight. In dimension three, $3^4\ge 2^6$ but four positions fail. For three requests in dimension three, simultaneous recovery takes six cells, while $(1,2),(2,1),(1,1,1)$ all take seven. A first singleton followed by the choice of a sequential pair or a simultaneous pair with two reads per answer also takes seven. The last test imposes an **absolute** finite cap and makes no asymptotic claim.

In the optimal dimension-three pair layout $(2,2,3,4,5)$, target 1 can use $2\oplus3$ or $4\oplus5$. There is no one-cell answer. Both moves leave three cells. The first complement spans, the second misses target 4. A policy that accepts every shortest choice is too strong.

[fields.py](fields.py) uses a different enumeration. Normalize extra nonzero columns projectively (axis coefficients are unrestricted), keep one basis fixed and test every partition into two complementary sets by their spans. Zero columns can be dropped in a shortest uncapped layout. [Results](fields.txt) for two requests are the same for both timings.

| Field order | Dimension 2 | Dimension 3 |
|---|---:|---:|
| 2 | 3 | 5 |
| 3 | 4 | 5 |
| 4 | 4 | 6 |

The extension fields use polynomial residues with $X^2=X+1$, $X^4=X+1$ in characteristic two and $X^3=X+2$ in characteristic three. The code checks all nonzero multiplication tables are permutations. For the two restricted menus over fields of orders 16 and 27 it enumerates all projective rank-one maps and tests the full law once, since invertible maps only relabel it. With integer histogram $n_i$ of total $L$, it tests $mH\ge s$ as $L^{mL}\ge q^{sL}\prod_i n_i^{mn_i}$. The unique tight rank-one direction in each example has two and three values respectively.

## 3. Single-core construction

[construction.py](construction.py) fixes binary dimension two. The adversary asks a singleton then chooses a pair or a singleton. The pair uses all residual core positions and the singleton uses a shorter prefix. The five small cases prescribe the first weight and require one core cell per child answer. They test all $2^{2n}$ matrix completions at $n=4,5$ for each tested weight. The resulting literal collision scores are averaged at the empty and all one-row prefixes and compared with the rank formula. Every candidate second row after the minimizing first row is checked too. This includes rank-two differences.

The code selects common shifts by the clipped potential. For each history it checks the sum of intersection sizes over all translations, recomputes the final coverage using every subset sum, intersects the two sets of successful child histories, then checks each winning policy using actual physical columns and disjoint addresses. No choice of first answer is changed between branches. The output score is the left side of (2).

[Output](construction.txt) contains three successful small trials, two with only a proper subset of first words retained. Two trials fail (four cells with first weight two, five with first weight three). Both have score far above one and leave only two core cells for the pair. The score condition is sufficient only. The test attempts correction even above threshold to expose this distinction. A separate 20-column fixed balanced core passes the certificate with score $49616/146205<1$. In total the four successful trials check $4\cdot4\cdot(16+4)=320$ complete continuations. The 20-column example tests the certificate directly without exhaustive matrix search. The code tests specific types and trees. It does not implement the full asymptotic type search, benchmark a RAM controller or establish a practical block size.
