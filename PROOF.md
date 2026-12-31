# One linear layout for a tree of adaptive batches

## 1. Game and theorem

Fix a finite field $F$ of order $q$ and a **fixed finite** rooted tree, possibly with an action-free root representing a choice among initial nodes. At each real node $v$ fix a positive integer $b_v$, a set $S_v\subseteq F^{b_v}$ of row vectors containing zero and spanning the whole row space, and real constants $0<\rho_{vj}\le1$ for $1\le j\le b_v$. These parameters stay fixed as the integer source dimension $k$ grows.

A designer commits to one matrix $G\in F^{k\times N}$ before the game. Cell $i$ holds $g_i^T x$ for an arbitrary source $x\in F^k$. Columns may repeat or be zero. The cost $N$ counts every scalar cell, including padding. It excludes the description of the matrix, controller, routing state and its tables.

1. At a named current node, the adversary gives the entire ordered request matrix $Y\in F^{k\times b_v}$. Every matrix is possible after every past history. This includes repeated, zero and linearly dependent columns.
2. Knowing the past and $Y$, the controller chooses $X$ with rows in $S_v$, one per available cell, such that $G_{\rm available}X=Y$. Column $j$ of $X$ has at most $\lfloor\rho_{vj}N\rfloor$ nonzero entries. The denominator is the **original total length**. The answers are $Y^Tx$, identically for every $x$. Routing is by requests and state, with no source-dependent encoding of answers in the choice of addresses.
3. All cells having nonzero rows are spent permanently. A row may contribute to multiple answers of this batch only when the menu allows that row. It counts once toward each affected cap. There is no use of past data values to answer new requests. After seeing this allocation the adversary may stop or select any child, then give any new batch. There is no advance promise of which child or of its requests.

The winning condition is worst case. At a state it reads “for every current request there exists a legal witness whose residual wins at **every** child.” Strategies can be taken deterministic. A deterministic winning policy need not succeed after an arbitrary alternative legal move.

Ordinary disjoint linear recovery has menu $\{0\}\cup\{a e_j:a\in F^*,1\le j\le b_v\}$. A single such batch is the primitive linear functional multiset batch problem. Restricting to copies of one form gives functional PIR. See [the comparison](PRIOR.md) for conventions and prior claims.

Write $H$ for base-$q$ Shannon entropy, with $0\log 0=0$. Minimize $C\ge0$ over $0\le m_v\le C$ and distributions $p_v$ on $S_v$. Require, for $Z\sim p_v$,

$$
\begin{aligned}
m_v H(ZP)&\ge s
&& (P\in F^{b_v\times s},\ \operatorname{rank}P=s,\ 1\le s\le b_v),\\
m_v\Pr(Z_j\ne0)&\le \rho_{vj}C &&(1\le j\le b_v),\\
m_v\Pr(Z=0)&\ge m_w &&(w\text{ a child of }v).
\end{aligned} \tag{1}
$$

**Theorem.** With $C$ the minimum, the least winning length satisfies

$$
 Ck\le N(k)\le Ck+O(\log(k+1)).
$$

The constants may depend on every fixed parameter. If integer cap values at length $N$ are computable in time polynomial in $N$, a deterministic algorithm constructs this length and a policy in $\exp(O(k))$ bit operations. A different, implicit repeated-block design takes linear word-RAM time to construct, encode and serve each batch. Its length is $Ck+O(k\log\log k/\log k)$ for large $k$.

In masses $a_{vz}=m_v p_v(z)$ the entropy terms are concave perspectives of linear aggregations of the masses. Indeed a convex combination of two mass vectors normalizes to a mixture with weights proportional to their total masses. Thus (1) is finite and convex. The entropy inequalities imply $m_v\ge1$. Choose full-support laws and take $m_v$ large enough from leaves up, then increase $C$ to fit their caps. Every nonzero projection has positive entropy by zero and spanning. Compactness after imposing this feasible upper bound gives a minimum. Lack of span makes an arbitrary request impossible and kills a rank-one test. The empty tree costs zero.

## 2. Necessity without typicality

Fix a winning policy. For each real node take $M_v$ to be the minimum number of cells left before that node over histories under the policy. Fix **one** minimizing history at that node. The remaining matrix is now fixed. Every response must leave at least $M_w$ cells for *each* child $w$ because the adversary can choose it after that response. The minimizing histories for different nodes need not form a single path.

Give an independent uniform $Y$ at this state. Let $p_v$ be the average of the marginal row laws of its selected word $X$. For any full-column-rank $P$, $YP$ is uniform in $F^{k\times s}$, by rowwise surjectivity with equal fibers. It is a function of $XP$. Hence

$$
ks=H(YP)\le H(XP)\le\sum_{i=1}^{M_v} H(X_iP)\le M_v H(ZP).
$$

The second inequality is subadditivity and the last is concavity. The same row law works for every projection. Taking expected counts passes both the cap and zero-row bounds to (1), with $C$ there set to $N/k$ and $m_v=M_v/k$. No assumption of independent rows, a typical empirical type, or a typical surviving matrix occurs here.

**Consequence for branching.** The optimum of (1) is the maximum of the root-to-leaf path optima, even with different menus and caps. Restriction gives one direction. Take this maximum as the ambient $C$. All paths are feasible at that same $C$ because increasing it only relaxes constraints. For a node let $f_v(r)$ be the smallest feasible $m_v\le C$ for that node alone with zero mass at least $r$, taking $+\infty$ for infeasibility. This minimum exists when finite and is nondecreasing in $r$. At a leaf use $f_v(0)$. Inductively the minimum subtree size is $f_v$ of the largest child minimum, since one can install every minimizing child law simultaneously in (1). A nondecreasing function preserves finite maxima. This gives exactly the maximum of the corresponding path minima at each node. The initial sizes therefore fit $C$. This calculation concerns (1). A common physical layout still needs proof.

## 3. A fixed core and its finite certificate

Take integer core length $M$ and at each node prescribe a nonempty set $W_v$ of legal words of a fixed length $M_v$. Require $M_v\le M$ initially and at least $M_w$ zeros in **every** parent word for each child. Use the first $M_v$ core positions at an initial node. At a child take the first $M_w$ zero positions of the parent word in inherited order. Ignore excess permanently. Ignore every correction cell outside its own node.

A history $h$ is a list of ancestor words on the path, irrespective of whether they will ever be used. All histories at a node are weighted equally. The history space at a child is exactly its parent's history space times $W_v$, including multiplicities if residual sets coincide. For a fixed core and fixed history let $g_h(w)$ be the output using word $w$. Let $D_v=q^{kb_v}$ and $\mu_h$ be the output law for uniform $w\in W_v$. Define

$$
Q_h=\frac1{D_v}\sum_y(D_v\mu_h(y)-1)^2
    =D_v\sum_y\mu_h(y)^2-1,\qquad
\overline Q_v=\mathbb E_h Q_h .
$$

Count depth from zero at each initial node. Choose $J_v$ least nonnegative with $2^{2^{J_v}}\ge D_v$.

**Finite certificate.** If

$$
\sum_v 2\cdot4^{\operatorname{depth}(v)}\overline Q_v < 1, \tag{2}
$$

one can add $b_v J_v$ dedicated columns per node and answer all requests on all paths. Reserve up to $b_v J_v$ extra reads per answer at that node. The proof also gives an algorithm.

**Discarding words.** Suppose all child pools have been fixed. At history $h$ keep a word only if its extension succeeds at every child. Write $a_h$ for the discarded fraction and $d_h$ for the fraction of outputs missing from kept words. For missing outputs the entire original mass was discarded. Since $1\le(t-1)^2+2t$ for $t=D_v\mu_h(y)$, summing over missing outputs and dividing by $D_v$ gives

$$
d_h\le Q_h+2a_h.
$$

If $r_w$ bounds the failure fraction of child $w$, the product rule for histories and a union bound give $\mathbb E_h a_h\le \sum_w r_w$. This uses the actual chosen child pools and requires no independence.

**One shift at a time.** In the additive output group, for every history let $A$ be its hole set, of density $d$. Allowing an optional common translation $t$ changes it to $A\cap(A+t)$, of density $d'$. Counting ordered pairs in $A^2$ gives $\mathbb E_t d'=d^2$ for a uniform translation. Use the potential $U_c(d)=\min(1,cd)$ for $c\ge0$. Then

$$
\mathbb E_t U_{c^2}(d')\le\min(1,c^2d^2)\le U_c(d).
$$

Begin at $c=2$. At each step choose a **single** translation minimizing the mean new potential over histories, and replace $c$ by $c^2$. Its mean cannot increase. After $J_v$ steps the potential is exactly the indicator of any hole, by integrality. Failure at this node therefore has fraction at most

$$
r_v=2\overline Q_v+4\sum_{w\text{ child}} r_w . \tag{3}
$$

Translate by a $k\times b_v$ matrix $t$ by storing $tB^{-1}$, where $B$ is an invertible $b_v\times b_v$ matrix of allowed rows. Use the rows of $B$ or skip the whole block. The choice of whether to use each block may depend on the request and history. Its columns may not. The resulting output always comes from a single kept word plus a subset of shifts. Child states depend only on that word. Store one such witness for each output at successful histories.

Apply (3) upwards from the leaves. The sum of the initial bounds equals (2). Each initial node has just one history, so every initial node succeeds. This proves the certificate. [Adaptive.lean](Adaptive.lean) checks the composable finite steps. The clipped potential is an alternative to repeated exceptional-set estimates.

## 4. Getting a core from (1)

Choose a minimizing solution. Let $K=k+A\lceil\log_q(k+1)\rceil$ with a fixed large positive integer $A$, $M=\lceil KC\rceil$ and $M_v=\lceil K m_v\rceil$. At $v$ round each nonzero count $K m_v p_v(z)$ down and fill the balance with zeros. Take all permutations as $W_v$. Zero counts are at least $K m_w$ and hence at least $M_w$. The core count of answer $j$ is at most $K C\rho_{vj}$. Zero padding of the total length will absorb the corrections.

For a rank-$s$ map $P$, the projection of a uniformly random word is uniform on the projected type class. The position permutation group acts transitively on that class and all fibers are the same size. If its cardinality is $T_P$, then

$$
\log_q T_P=K m_v H(ZP)+O(\log(k+1))\ge Ks-O(\log(k+1)).
$$

Indeed $T_P=M_v!/\prod_z n_z!$ for the projected counts $n_z$. Apply $\log(n!)=n\log n-n+O(\log(n+2))$ including zero. Each count and the total differ from their unrounded values by bounded amounts, which change $t\log t$ by $O(\log(k+1))$, also at zero by continuity. The number of bins and maps is fixed. For each fixed $A$, eventually $K\le2k$, so the error coefficient can be selected before $A$.

Draw the core with independent uniform entries. For each **fixed** history the selected indices are predetermined, distinct, and independent of the draw. With $X,X'$ independent uniform current words and $b=b_v$,

$$
\begin{aligned}
\mathbb E_G Q_h
&=q^{kb}\Pr_{G,X,X'}[G_h(X-X')=0]-1\\
&=\mathbb E_{X,X'} q^{k\dim\ker(X-X')}-1\\
&\le\sum_{0\ne U\le F^b} q^{k\dim U}/T_{P_U}.
\end{aligned} \tag{4}
$$

Here $G_h$ is the restricted core. A fresh row kills the difference with probability $q^{-\operatorname{rank}(X-X')}$. For a nonzero exact kernel $U$, upper bound its probability by the probability of containing $U$. This is $\Pr[XP_U=X'P_U]=1/T_{P_U}$ for a basis matrix $P_U$. The zero kernel contributes zero to the expectation of $q^{k\dim\ker}-1$.

Taking $A$ large makes (4) smaller than any prescribed inverse polynomial for sufficiently large $k$. In fact only a sufficiently small constant depending on the tree is needed for (2). Take expectations of the **mean** for each node and the weighted sum in (2). Its expectation is less than one, so an appropriate single core exists. Overlap of histories does not enter (4). No surviving matrix needs to be uniform conditional on its being selected.

There is also a high-probability version. At each node use independent uniform shifts instead of taking minima. The potential inequality holds in conditional expectation given the core, the descendants' pools and previous shifts at this node. Thus (3) holds in expectation over the pools, by induction. The union bound for initial failures is at most the expectation of (2). For any fixed $B>0$ choose $A$ so this is below $k^{-B}$ for large $k$. Since right multiplication by the inverse basis matrix preserves the uniform distribution, and ignored padding may also be random, this gives one iid random layout winning the entire tree with probability at least $1-k^{-B}$.

Use length $M+L$, where $L$ is at least $\sum_v b_vJ_v$ and at least $\max_{vj} b_vJ_v/\rho_{vj}$, rounding up. All these quantities are $O(\log(k+1))$ because field, tree and positive fractions are fixed. Actual read counts are integers at most $KC\rho_{vj}+b_vJ_v\le (M+L)\rho_{vj}$ and thus satisfy the floors. For axis menus $B=I$ saves a factor $b_v$ in the extra read allowance. Unused positions are zeros.

For every dimension a separate fallback is available. For each node and each row of $B$, store each of the $q-1$ nonzero multiples of each source coordinate in separate cells. To form $Y=(YB^{-1})B$, select the cell corresponding to each nonzero entry of $YB^{-1}$ and use the associated row of $B$. At most $b_vk$ reads per answer suffice. Increase length with zeros to fit all floors. This gives length $O(k)$ and takes care of any finite exceptional set of small dimensions. It completes the proof of the length theorem.

## 5. Constructing the layout, and two different time bounds

Use $d$ for dimension in the direct construction. All field operations have fixed cost. Assume only for the algorithms that the integer caps can be computed in time polynomial in the length. For real constants without such access, the existence statement remains valid.

**Direct construction.** Determine the fallback length $N_0=O(d)$ by increasing the length until the explicit requirements fit. Try lengths through $N_0$ in increasing order, defaulting to the fallback at $N_0$. The certified design need not itself fit under this ceiling if the fallback is already shorter. Enumerate the integer core length and each node's histogram for the type, with counts bounded by the trial length. The number of trials is polynomial since there is a fixed number of integer variables. Check the prefix sizes, zero counts, room for all correction columns and the caps including their full read allowance. Compute $J_v$ by integer squaring. The algorithm never needs $C$ or its optimizing masses.

For each trial fix the full core one row at a time, minimizing the conditional expectation of (2) over all possible next rows. At a prefix of $i$ rows and for a fixed history and ordered pair of current words, a collision has conditional probability zero if the outputs already differ and otherwise probability

$$
q^{-(d-i)\operatorname{rank}(X-X')}.
$$

Average over ordered pairs, multiply by $D_v$ and subtract one. Average over histories, then apply the weights of (2). Try every possible next row and take a minimum. This cannot increase the conditional expectation since the previous value is the average over those choices. Reject when the finished score fails (2). For a successful core use §3, enumerating translations and keeping witnesses for covered requests, or reconstructing them from the original word and a subset of the chosen blocks. The trial certified by §4 succeeds for all sufficiently large $d$ unless a shorter solution is found.

There are $q^{O(d)}$ candidate rows per step. Histories are products of a fixed number of type classes of length $O(d)$ over fixed alphabets. Those classes, all ordered pairs, requests and shifts each have size $\exp(O(d))$. One can generate the classes by testing **words** in the full alphabet, avoiding a factorial enumeration of labelled permutations. Enumerating subsets of $J_v$ shifts costs polynomial time per word. Each fixed-depth product of these loop sizes is singly exponential. Probabilities have common denominators built from counts of words squared, histories, and powers of $q$, one set per node. Their bit lengths are polynomial in $d$. The largest potential multiplier is at most $\max(2,D_v^2)$, so potential comparisons are exact at the same cost. Even scans to simulate table accesses on a bit machine keep total cost $\exp(O(d))$. No efficient finite-size claim follows from this estimate.

**Repeated blocks.** Include in preprocessing a table of all $q^d$ encoded block values and indexed routing tables for each reachable node and history, with witness lists and next-state pointers for every possible child. This costs $\exp(O(d))$ as well. Use a word RAM with $\Theta(\log k)$ bits per word sufficient to address linear space, unit-time word and fixed-field operations, and random access. A table can be navigated by a fixed-alphabet trie. A state pointer, the current batch and its child index suffice. One need not copy the whole table for each block.

Try $d=\lfloor\log_2 k\rfloor$ down to one, allowing each entire preprocessing attempt $\lfloor\sqrt k\rfloor$ elementary steps. Use a step counter and reusable scratch space. A fixed algorithm on bits can be simulated within this budget up to constant factors, or the algorithm can count its own RAM steps. The time bound guarantees completion for $d=\lfloor\delta\log_2 k\rfloor$ for some sufficiently small fixed $\delta>0$ and large $k$. The first completion thus has $d=\Theta(\log k)$, without knowing any runtime constants. All attempts together cost $O(\sqrt k\log k)$. Finitely many small sizes can use separate coordinate copies with preselected padding.

Use $a=\lceil k/d\rceil$ disjoint copies of the winning block, padding the last data and query blocks with zeros. If the last matrix is interpreted over only its actual coordinates, this amounts to truncating padded source rows. The same named node is served in every block, answers add, and every residual supports every child. The common floor rule follows from $a\lfloor\rho n_d\rfloor\le\lfloor\rho a n_d\rfloor$ for block length $n_d$. The length is

$$
a n_d=Ck+O\big((k/d)\log(d+1)+d\big).
$$

Navigation, reading or writing each block and emitting its addresses and coefficients take $O(d)$ word steps. Base offsets and state pointers fit a word. The design, encoding and each batch take $O(k)$ word steps in total. This is an implicit repeated layout. Dense matrix output would have $\Theta(k^2)$ entries. Even outputting $\Theta(k)$ machine addresses may require $\Theta(k\log k)$ bits. The linear-time result does **not** include the logarithmic additive error of the direct algorithm.

## 6. Disjoint reads and a scalar calculation

Assume a common cap fraction inside each batch. Write $h=q-1$ and let $u$ be the total probability on each axis. Symmetrize over coordinate permutations and independent nonzero scalings. These maps permute the projection constraints and preserve the rest of (1), so concavity permits averaging. Nonzero letters now have probability $u/h$ and zero has probability $1-bu$. Write

$$
H_s(u)=-(1-su)\log_q(1-su)-su\log_q(u/h).
$$

It suffices to take $u\le h/(1+bh)$ since reducing a larger $u$ to that point maximizes the full entropy and relaxes the other budgets. For the validity of this reduction, the following argument shows that the full entropy test suffices on this smaller interval.

Under any rank-$s$ projection, take $s$ independent images of axes. Their $sh$ nonzero multiples, and also zero, each have probability at least $u/h$. After placing these lower bounds, every distribution of the residual mass is a mixture of choices putting that mass in one bin. Concavity bounds its entropy below by the minimum for these choices. Adding to a bin already at $u/h$ gives no more entropy than adding to an empty bin, by concavity of $-t\log t$. The minimum is $H_s(u)$. For $u>0$ the function of real $s$ on $[0,b]$ is strictly concave since its second derivative is $-u^2/((1-su)\ln q)$, and $H_0=0$. Thus $H_s\ge sH_b/b$. The case $u=0$ is trivial and infeasible.

For ambient length $C$ let $T=\rho C$ be the absolute allowance per answer in units of $k$. With reserve $r$ define $f_{b,T}(r)$ as the least $m\ge r$ satisfying

$$
m H_b\!\left(\min\left\{\frac h{1+bh},\frac{T}{m},\frac{1-r/m}{b}\right\}\right)\ge b. \tag{5}
$$

Take the value at $m=0$ by continuity. One may compute beyond $C$ to detect infeasibility. In the uncapped case omit $T/m$. The right law maximizes full entropy under the budgets, since $H_b$ increases to its uniform maximum. Equivalently maximize at total nonzero mass $t=\min\{bhm/(1+bh),bT,m-r\}$. The value is

$$
m\log_q m-(m-t)\log_q(m-t)-t\log_q(t/(bh)).
$$

For $m>r$ it increases strictly with $m$ since adding zero mass while keeping positive $t$ strictly increases it (derivative $\log_q(m/(m-t))$). It is continuous from zero at $r$ and unbounded, even at fixed $T>0$ by holding a positive $t$ fixed for large $m$. Thus equality holds at the unique minimum, which depends continuously on $r,T>0$ and also at $r=0$ by bracketing the root. Work backwards on the tree, using the largest child value and reserve zero at a leaf. The optimum is the smallest $C$ covering the initial requirements. On a nonempty path the initial requirement equals $C$ at the optimum by continuity and monotonicity in $C$.

Without caps a leaf costs $b/\log_q(1+bh)$. In particular the binary joint pair costs $2/\log_2 3$. For two binary singletons the reserve is one and binds. With $p=1-1/m$, the equation is $-p\log_2 p-(1-p)\log_2(1-p)=1-p$ on $(0,1/2)$. The values and enclosures appear in [constants.txt](constants.txt).

## 7. When splitting is strict

**Path theorem.** For disjoint reads, splitting any batch of a fixed uncapped path into two positive sizes strictly increases $C$. The same holds if each batch has one common fraction, these fractions are nonincreasing along the path and the two new batches inherit the old fraction. This includes a constant positive fraction for the whole schedule.

Fix the ambient $C>0$ during comparison. Use $T=\rho C$, or $T=\infty$ without caps, and abbreviate $s_T=f_{1,T}(0)$. Any batch with this allowance needs size at least $s_T$ by the one-answer test. We show that $f_{b,T}$ is strictly increasing for reserves at least $s_T$.

At the optimum $m_0=f_{b,T}(0)$ let $x>0$ be the mass per axis and $z=m_0-bx$ the idle mass. Either $x=T$ or $x=hz$, and $x\le hz$. If the other $b-1$ axes are exposed first, the entropy contribution of the last answer is $(z+x)H_1(x/(z+x))$. For $b>1$ this is strictly below one, since strict concavity in the number of axes gives $m_0 H_{b-1}(x/m_0)> b-1$. This last law is a maximizing singleton at size $z+x$ under $T$, by the alternatives for $x$. Thus $z+x<s_T$ for $b>1$ and $z+x=s_T$ for $b=1$. In particular $z<s_T$.

For $r\ge s_T$ the zero mass must therefore equal $r$ at the optimum. Indeed the maximizing idle mass without the reserve at size $m$ is $\max(m/(1+bh),m-bT)$. If that mass were at least $r$, equality in (5) would force $m=m_0$, a contradiction. Thus the reserve cuts strictly below the unconstrained peak in nonzero mass. Increasing $r$ further makes the old size infeasible and strictly increases $f_{b,T}(r)$.

Split a batch of size $a+b$ into $a,b>0$ with suffix reserve $r$. Write $l=f_{b,T}(r)$ and $m=f_{a,T}(l)$. Since $l\ge s_T$, the first law leaves exactly $l$. On a zero letter of the first law draw from the second law, otherwise use the first letter alone. The resulting disjoint law fits all merged budgets. Its full entropy times $m$ is exactly $a+b$ by the chain rule. So the maximum merged entropy at $m$ suffices by §6. Equality of minimum sizes would force this combined law to **maximize** full entropy at $m$. Strict concavity of entropy and symmetry under permutations and scalings then give a common positive axis probability $u$ across both parts. But the first law has entropy $a/m$, whereas

$$
mH_a(u)>\frac{a}{a+b}mH_{a+b}(u)=a.
$$

This contradiction proves a strict change at the split. Every preceding node has reserve at least its own $s_T$ because the next allowance is no larger. Thus the change propagates to the beginning at the fixed ambient $C$. Applied at the unsplit optimum, where the initial requirement equals $C$, it makes that $C$ infeasible after splitting. Iteration proves the statement for any proper refinement.

**Limits of strictness.**

* Over the binary field, give the first of two requests fraction $1/16$ and the second no cap. Put $C_0=1/H_1(1/16)> 32/15$ (for instance $H_1(1/16)\le 1/4+(1/16)\log_2 e<3/8$). Even the first projection needs $C_0$, since at a given total size one can add idle mass up to that size. Its maximizing law leaves $15C_0/16>2$. A second singleton fits. Thus both timings have $C_0$. With equal caps *within* batches, take a first singleton at $1/16$ followed by an uncapped pair. Splitting that pair is also a tie because even two separate coordinate copies fit in the reserve.
* At a branch a more expensive alternative can hide a strict increase on another path. For example, allow a choice between a binary pair and three sequential singletons. Splitting the pair does not change the maximum. A split on a maximizing uncapped path does raise the maximum.
* Even **without caps** a restricted shared menu can tie. Over $F_{16}$ allow diagonal pairs $(a,a)$ and the first two units in a batch of two, then an ordinary singleton. In a merged batch of three allow these pairs extended by zero and all third-axis multiples. In either game the sum of the first two components takes only values $0,1$ on each row, so the length coefficient is at least four. Give each unit mass $1/4$, place $1/4$ on the zero pair and spread $1/4$ uniformly over the diagonal. The sum is a fair bit. Any rank-one map killing the diagonal therefore has entropy $1/4$, and every other one contains a uniform component of mass $1/4$. Full entropy is at least $1/4+(1/2)(1/2)=1/2$, by conditioning on the sum and using concavity on the diagonal. Thus size four works for the pair, and its idle mass is at least one. The singleton fits. The merged controller can simulate the split internally, so both constants equal four.
* Strictness concerns the leading coefficient at fixed finite $q$. For a fixed uncapped path of total size $t$, the joint lower bound $t/\log_q(1+t(q-1))$ and the separate-copy upper bound $t$ coalesce as $q$ tends to infinity. Finite optimal lengths can tie even at $q=2$. A zero cap makes arbitrary requests impossible. An absolute cap $L\ge1$ independent of $k$ requires $q^k\le\sum_{i\le L}\binom Ni(q-1)^i$ even for one answer. This excludes linear length. Positive fractions in the theorem cannot silently tend to zero.

## 8. A logarithmic lower bound for successive uncapped batches

For a fixed uncapped disjoint path define $\beta=0$ at a leaf. At an earlier node let $m$ be its optimum, $r$ its suffix optimum, $b$ its batch size, $D=b(q-1)$ and $p=1-r/m$. By §7, $0<p<D/(1+D)$ and $m h(p)=b$, where

$$
h(t)=-(1-t)\log_q(1-t)-t\log_q(t/D).
$$

If $\beta'$ denotes the suffix coefficient, put

$$
\beta=\frac{1/2+\beta'\log_q(D(1-p)/p)}{\log_q(D/p)}.
$$

Then the minimum path length is at least $mk+\beta\log_q k-O(1)$, so any path with two or more stages has additive excess of order $\log k$. This propagates the suffix loss as well as the first counting loss.

Indeed let $R$ be the actual minimum suffix length. The remaining layout after any first answer must suffice for the suffix, with no global cap to carry along. Hence

$$
q^{kb}\le\sum_{i=0}^{N-R}\binom Ni D^i .
$$

By the length theorem $R=rk+O(\log k)$ and $N=mk+O(\log k)$. The maximum backwards ratio tends to $p/(D(1-p))<1$. Thus a constant times the last term bounds the sum for large $k$. Stirling gives $kb\le N h(1-R/N)-\tfrac12\log_q k+O(1)$. The concave perspective $N h(1-R/N)$ at $(mk,rk)$ equals $kb$ and has partial derivatives $\log_q(D/p)$ and $-\log_q(D(1-p)/p)$. Apply its upper tangent and the inductive lower bound on $R$ to obtain the formula. A tree inherits any such lower bound along a path attaining its leading constant. This proof makes no claim that the displayed coefficient is the optimal second-order coefficient.

## 9. Why projections matter

Over $F_{27}$ take one uncapped batch of two with menu all 27 diagonal rows and the two units. Counting all 29 letters alone gives $2/\log_{27}29<2$. Project onto the difference. The only possible outputs are $0,1,-1$, so (1) needs size at least three. Put probability $1/3$ on each unit and distribute the other third uniformly over the diagonal. The full entropy is $\log_{27}3+1/3=2/3$. A nonzero rank-one map killing the diagonal sees three equiprobable values, since the characteristic is three. Every other rank-one map has a uniform component of weight $1/3$, giving entropy at least $1/3$ by concavity. Invertible maps preserve the full entropy. Thus the exact coefficient is three. This uses restricted coefficients and genuine within-batch sharing.
