# Full Schmidt Number for PPT States with One Qutrit

**Peiwei Wu and Qian Peng**

Sole corresponding author and project contact — Qian Peng <qianpeng@student.unimelb.edu.au>

[Paper, v1.1.2](https://doi.org/10.5281/zenodo.25746727) · [All versions](https://doi.org/10.5281/zenodo.25663647) · [Manuscript source](paper/main.tex) · [Statements](QutritChallenge.lean) · [Helper proof](Qutrit/GridProof.lean#L20) · [Numbered proofs](Qutrit/Paper.lean)

For every **n ≥ 1524**, the maximum Schmidt number of a state with
positive partial transpose (PPT) on $\mathbb C^3\otimes\mathbb C^n$ is
**three**. Every finite pure-state decomposition of the constructed
state needs a vector of Schmidt rank three. The state remains
positive semidefinite after transposing its qutrit indices. At the base
dimension the witness also gives a 2-positive indecomposable map
$M_3(\mathbb C)\to M_{1524}(\mathbb C)$.

## Which dimensions are covered?

| Second dimension | Evidence for attaining Schmidt number three |
| --- | --- |
| `n >= 1524` | Unconditional in Lean. The base case uses `alpha = 94/100`. An isometric embedding gives every larger dimension. |
| `1380 <= n <= 1523` | The project reports an external Python witness check with `alpha = 189/200`, outside Lean. The separate script is unavailable in this package and the check is unverified here. |
| `4 <= n <= 1379` | This range remains open in this development. The least possible second dimension is undetermined here. |

The [published verifier](https://zenodo.org/records/25746727/files/verify.py)
uses `94/100` and 1524 columns. Neither it nor the paper establishes the
intermediate range. No Python computation is a hypothesis of the Lean results.

## Six Comparator targets

[Comparator](comparator.json) selects one geometric helper followed by
the five numbered claims of [Wu and Peng, v1.1.2](paper/main.tex).
All six statements are in the `Qutrit` namespace. The [lattice coordinates](paper/main.tex#L185)
are $(h_0,h_1,h_2)=(-x-y,x,y)$ at $(x,y)\in\mathbb Z^2$. The hexagon
$J_r$ consists of the sites with $\max_j |h_j|\le r$. A triangle with
base $p$ has vertices $p+e_i$ for $e_0=(0,0)$, $e_1=(1,0)$ and
$e_2=(0,1)$. The set $U$ consists of the bases with all three vertices
in $J_2$.

1. **[Disjoint triangles after Lemma 1](paper/main.tex#L288) · [`triangle_disjoint`](Qutrit/GridProof.lean#L20).**
   For any finite set of integer pairs $(a,b)$, translate the twelve
   triangle bases $U$ by the corresponding centers $(2a+4b,2a-2b)$.
   Distinct pairs give disjoint sets of bases. Their cells can still
   share boundary sites. This holds even outside the paper's finite grid.
   Applying it to the 127 parameters in $J_6$ gives $127\cdot12=1524$
   distinct columns. Empty and singleton sets satisfy the statement too.
2. **[Theorem 1](paper/main.tex#L92) · [`main_theorem`](Qutrit/Paper.lean#L94).**
   The maximum is attained and bounded above by three for every natural
   $n\ge1524$. At **3 × 1524**, the explicit matrix $R$ has nonnegative
   integer entries. Both $R$ and its partial transpose
   are positive semidefinite, of ranks 1603 and 2286 respectively.
   The normalized state $\rho=R/\operatorname{Tr}R$ is PPT and has Schmidt
   number three. The rational symmetric witness $W$ satisfies
   $\operatorname{Tr}(WR)=-21197/10000$. For every complex $3\times1524$
   matrix $X$ of rank at most two, including zero, it satisfies
   $\langle X,W X\rangle \ge \lVert X\rVert_F^2/(60000\cdot10^{4368})$,
   where $X$ is read as a vector. The same $W$ is the Choi matrix of a
   2-positive indecomposable complex linear map $M_3\to M_{1524}$.
   Only the maximum is quantified over all larger dimensions.
3. **[Lemma 1](paper/main.tex#L261) · [`lemma_cells`](Qutrit/Paper.lean#L17).**
   At each site of a grid cell, the maximum over the 127 planes equals
   that cell's plane.
   If two distinct translates meet at a site, they can be ordered so that
   one signed coordinate there is $2$ in the first cell and $-2$ in the
   second. The slope difference is $\lambda+1$ at that coordinate and
   $\lambda$ at the other two, for some integer $\lambda$. Only the
   overlap clause allows arbitrary integer parameters beyond $J_6$.
4. **[Lemma 2](paper/main.tex#L365) · [`lemma_local`](Qutrit/Paper.lean#L24).**
   Write $m_A(u)=\sum_{s\in A}|u_s|^2$. Given a nonzero complex coefficient
   triple $a$ and complex site values $u$ with
   $\sum_i a_i u_{p+e_i}=0$ on all twelve triangles, the active boundary
   mass is at least $94/100$ of the inner-ring mass. All twelve boundary
   sites are active if all coefficients are nonzero. If only $a_j$ vanishes,
   discard the two sides with $|h_j|=2$. With one nonzero coefficient the
   active set is empty and the inner mass must vanish.
5. **[Lemma 3](paper/main.tex#L450) · [`lemma_repair`](Qutrit/Paper.lean#L45).**
   For the same complex data, suppose $\max_i |a_i|=1$, the Euclidean
   norm on the 19 sites is at most $Y$, and each of the twelve sums
   has modulus at most $r$, with $Y,r$ real. The active mass
   minus $94/100$ of the inner mass is at least $-200Yr-10000r^2$.
   The bounds imply $Y,r\ge0$ and allow zero. In both lemmas Lean uses a
   function on the lattice. Only the cell values enter, so every finite
   assignment extends by zero.
6. **[Proposition 1](paper/main.tex#L481) · [`proposition_sum`](Qutrit/Paper.lean#L57).**
   For any complex $3\times1524$ matrix $X$ of rank at most two, let
   $x$ be its vector of entries, $y=V^+x$, $Y=\lVert y\rVert$,
   $E=\lVert x-Vy\rVert$ and $r=2E+2\cdot10^{-12}Y$. The mass of $y$ on
   the union of the boundaries minus $94/100$ of its mass on the union
   of the inner rings is at least $-127(200Yr+10000r^2)$. This allows
   $x$ outside the range of $V$.

## Reading the proof

**States and rank.** [`ensemble`](Qutrit/Schmidt.lean#L18) expresses a
finite sum of outer products as $AA^*$. Each column absorbs the square
root of its weight and reshapes into a three-row matrix of rank at most
the proposed bound. Conversely, discard zero columns and normalize the
remaining columns. Before normalization, their squared norms sum to
one for a state and give its probabilities.
The empty sum gives zero, which cannot have trace one. [`pptNumbers`](Qutrit/Paper.lean#L65)
takes the least bound for each PPT state. `IsGreatest` includes attainment.
[Gram factorization](Qutrit/Factor.lean) and the row count give the upper
bound. The negative pairing rules out rank-two ensembles, and
[compression after embedding](Qutrit/Embedding.lean#L54) preserves
that obstruction. `gamma` transposes the qutrit indices. `quad` takes the
real part, which equals the quadratic form since $W$ is Hermitian.

**The witness.** The column numbering gives a bijection between `Fin 1524`
and the translated triangle bases. A different ordering permutes both operators together.
For the [height](paper/main.tex#L249) $F$ and steps $e_i$, the incidence
matrix acts by $(Vy)_{i,p}=(10^{26})^{F(p+e_i)}y_{p+e_i}$.
[Incidence](Qutrit/Incidence.lean) gives $R=VV^*$ and a diagonal $V^*V$
with positive entries, so `dual` implements $V^+=(V^*V)^{-1}V^*$.
[Transpose](Qutrit/Transpose.lean) factors the partial transpose using
height gaps. [Classes](Qutrit/Classes.lean) counts the resulting classes.
One row relation works across all cells. [Cutting small coefficients](Qutrit/Boost.lean)
prevents double counting of active boundary sites. The [global estimate](Qutrit/Summation.lean)
and [error bounds](Qutrit/Constants.lean) give the margin for the
[weighted witness](Qutrit/Margin.lean). Its formula is

$$
W=(V^+)^*\operatorname{diag}(w)V^+ + 10^{15}(I-VV^+),\qquad
w_s=\mathbf1_{\mathcal B}(s)-\tfrac{94}{100}\mathbf1_{\mathcal I}(s)+10^{-4}.
$$

The 714 distinct boundary sites and 762 inner sites give
$\operatorname{Tr}(WR)=714-(94/100)\cdot762+1603/10000$.
[Section 5](paper/main.tex#L532) adapts the complementary projection
penalty from [Singh, equation (27)](https://arxiv.org/abs/2612.20617v1).
Here the shift acts on the site weights and the error bound is explicit.

**Finite positivity.** The [local proof](Qutrit/Local.lean) treats one
and two terms separately. For three terms, rotation and phase removal lead
to a recurrence with seven free values. Bernstein interpolation on 64
closed squares uses 5,184 coefficient positions. [Shared endpoints and
reflection](Qutrit/Reduced.lean) reduce these to the origin and 2,144
pairs. The 64 [row proofs](Qutrit/Checks.lean) cover the nonorigin
triangular rows. They are distinct from the 64 squares. [Batch](Qutrit/Batch.lean#L88)
proves the list calculation agrees with the original pivot checks.
[Bridge](Qutrit/Bridge.lean) relates the integer tables to the matrices,
and [completion of squares](Qutrit/Elimination.lean)
justifies retaining positive pivot factors without division.
[`certified_cell`](Qutrit/Paper.lean#L13) supplies this result internally.
The [appendix](paper/main.tex#L683) uses a different elimination procedure.
The separate Python verifier computes 36,288 leading minors and checks
the change of basis at 81 rational nodes per square. Its calculations,
including the tabulated floors of the minima, are outside the comparison.
It also checks lattice counts, partial-transpose blocks, ranks, the trace
pairing, error constants and two small compressions. Lean proves the
facts needed by the six targets independently.

**The map.** [`Channel`](Qutrit/Choi.lean) imposes no trace condition.
The images of matrix units are the blocks of $W$. Positivity at size two
means that applying the map blockwise preserves positivity at that size.
Complete positivity quantifies over every finite size. A decomposition
as a completely positive map plus another after input transposition
would give $W=P+Q^\Gamma$ for positive semidefinite $P,Q$, contrary to
the [negative trace](Qutrit/Obstruction.lean).

## Why a fixed qutrit matters

The ensemble definition follows [Terhal and Horodecki, Definition 1](https://arxiv.org/abs/quant-ph/9911117v4).
For two qutrits, [Yang, Leung and Tang](https://arxiv.org/abs/1603.03534v1)
exclude Schmidt number three for PPT states. After examples in $5\times5$
and $4\times12$, [Krebs and Gachechiladze, p. 2](https://arxiv.org/abs/2402.12966v1)
asked whether **any** $3\times n$ PPT state could attain three.
[Johnston and Lovitz, Theorem 1 and Corollary 3](https://arxiv.org/abs/2609.11849v1)
guarantee at least two for a qutrit when $n\ge5$. Their lower bound never
reaches three in this case. For $n\ge1524$ the witness here rules out
every decomposition into vectors of Schmidt rank at most two, and the
three rows give the matching upper bound.

This gives researchers studying high-dimensional entanglement an example
attaining the smaller local dimension under ordinary PPT. The upper
bounds of [Huber, Lami, Lancien and Müller-Hermes, Theorems V.3–V.4](https://arxiv.org/abs/1802.04975v1)
require invariance under partial transpose on the smaller factor or
absolute PPT. Neither condition is assumed here. Projecting the
[$4\times5$ example](https://arxiv.org/abs/2509.07086v1) or Singh's
$4\times4$ example onto three rows gives a guarantee of only two by
[Chen, Yang and Tang, Lemma 15](https://arxiv.org/abs/1609.05100v1).
The general projection equivalence and the paper's observation that
product vectors span the range are outside the six targets.

For specialists in positive maps, the construction separates 2-positivity
from decomposability with input algebra $M_3$ and output algebra $M_{1524}$.
The output-four problem in Yang, Leung and Tang's Question 3.9 is separate.
[Zhang, Theorem 1](https://github.com/a22886/PPT-Schmidt-bound/blob/268af6f220be202fbb6dfae6f216b7555b9f21a2/SNbound2.pdf)
claims a maximum of two at $3\times4$. We neither assume nor verify this
claim. [Corner](Qutrit/Corner.lean) checks only the two-by-two test
credited to [Neko2333OWO, §VI](https://doi.org/10.5281/zenodo.24092014)
for the [transcriptions of Winda's formulas](paper/main.tex#L622).
Its quadratic-value lemma assumes the specified submatrix. This library
calculation gives no classification. See the [source notes](formalization.yaml)
for the role of each reference. Novelty and priority are unknown.

## Package and provenance

[`QutritSolution`](QutritSolution.lean) publicly imports `QutritFull`,
which exposes [Paper](Qutrit/Paper.lean) and the [geometric helper](Qutrit/GridProof.lean#L20)
through its imports. The separate Challenge imports only Mathlib and has
six intentional theorem holes. Its [column count](QutritChallenge.lean#L104)
uses the first hole, `triangle_disjoint`. The Solution proves that helper
from lattice bounds before deriving the count. There are no definition
holes. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The [v1.1.2 archive](https://zenodo.org/records/25746727/files/qutrit-3x1524-lean4-v112.tar.gz)
supersedes the [v1.1.1 archive](https://doi.org/10.5281/zenodo.25695048)
and [conditional v1.1.0 development](https://doi.org/10.5281/zenodo.25670655).
Of its 47 proof modules, 28 match the archived checksums and 19 under
`Qutrit/` differ. Comparator compatibility work replaced `decide +kernel`
with `decide` and added proved evaluation steps for the finite checks.
These include the list evaluator in `Batch`, proof adjustments in `Bridge`
and `Fast`, the row certificates in `Checks` and the counting proof in
`Owners`. The six theorem statements are unchanged. The two entry points
are new. The archive's non-module audit driver `Audit.lean` is omitted.

The [TeX here](paper/main.tex) matches the published `SHA256SUMS.txt` and the `v1.1.2` archive's `verification.json` manuscript digest.
The statement comparison uses the released text directly. Theorem 1 and
the Lean statement fix the map's output dimension at 1524, despite the
broader wording in the deposit description.

The package pins Lean 4.35.0 and the [manifest](lake-manifest.json).
The default build covers `Qutrit` and `QutritSolution`, including
`QutritDeep` and `QutritFull` through imports. All proof libraries treat
warnings as errors. Only `QutritChallenge` suppresses warnings for its
intentional holes. The archive counts 538 named roots (371 theorems and
167 definitions including abbreviations). Its checks predate the new
entry points.

A separate Colab log for the six targets reports Comparator success
with six kernels. It also reports a disabled sandbox and a Mathlib
manifest warning. The log contains no commit hash. Codex performed a
static pre-audit of the statements, proof sources, literature and metadata
without rerunning the kernels. No protected Palomar verification,
registration or independent peer review is claimed.

Peiwei Wu and Qian Peng shaped the mathematical framework and proof
strategy, reviewed the manuscript and formalization scope, and take
responsibility for the work. Antigravity and Codex assisted with proofs,
Lean formalization, verification scripts and drafting. Codex prepared
the registry files. This repository carries the [MIT License](LICENSE)
included in the release. Zenodo lists CC BY 4.0 for the deposit.
