# Full Schmidt Number for PPT States with One Qutrit

Peiwei Wu and Qian Peng · December 26, 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Lean 4 archive](ppt-full-schmidt-qutrit-lean4-l114.tar.xz)

The paper constructs a rational state with positive partial transpose (PPT)
and Schmidt number three on $\mathbb C^3\otimes\mathbb C^{1524}$.
An isometric embedding on the second factor gives $M_{\mathrm{PPT}}(3,n)=3$
for every $n\ge 1524$. The construction leaves the smallest possible second
dimension open.

Version 1.1.0 adds a partial Lean 4 formalization. The mathematical results
and proofs are unchanged. The [concept DOI](https://doi.org/10.5281/zenodo.25663647)
covers all versions. The hashes in the archive's `origins.json` refer to the
[original paper and verifier](https://doi.org/10.5281/zenodo.25663648).

## What Lean proves

Lean proves that $\rho=R/N$, with $N=\operatorname{Tr}R$, is PPT. It verifies
the ranks of $R$ and $R^\Gamma$ (1603 and 2286), the pairing
$\operatorname{Tr}(W\rho)=-21197/(10000N)$, and the impossibility of
$W=P+Q^\Gamma$ with $P,Q\succeq0$. These results require no additional
hypothesis from the paper.

**The Schmidt number conclusion depends on Lemma 2.** In `Qutrit/Hexagon.lean`,
`ExactCell` states the boundary estimate for one hexagon with
$\max_i |a_i|=1$. Lean takes this estimate as a hypothesis. From it,
`grid_margin` proves the uniform rank-two bound, `full_from_cell` proves
that $\rho$ has Schmidt number three, and `all_dimensions_from_cell` gives
the existence result for every $n\ge 1524$.

**Clarification of `SCOPE.md`, line 17 (P1-1).** The theorem `gram_positive`
concerns the bivariate $7\times7$ Gram matrix polynomial $G(x,y)$ in
equation (12). Its two real variables are $x$ and $y$. The seven free
sites index the rows and columns of the matrix.

In `Qutrit/Net.lean`, `gram_positive` proves $G(x,y)\succ0$ throughout
$[0,1]^2$ assuming positive definiteness of all 5,184 scaled Bernstein
coefficient matrices in (22). The Python verifier checks their 36,288
leading principal minors. The manuscript supplies the reduction from complex
coefficients, the recurrence and mass identity, and the degenerate cases
needed for Lemma 2. The Lean proofs of polynomial positivity and of the
rank-two bound remain separate. The argument for the map $\Phi$ is also
in the manuscript.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later and assertions enabled.
The script uses only the standard library and exact integer and rational
arithmetic.

```sh
python3 verify.py
```

The script reconstructs the lattice and partial transpose, checks the ranks,
witness pairing and constants, and verifies the two compressions in the
$3\times4$ remark. In addition to checking the minors, it compares the
recurrence with the Bernstein representation at 81 rational nodes on each
of the 64 squares. A successful run ends with `PASS`.

## Inspect the Lean archive

```sh
shasum -a 256 -c SHA256SUMS.txt
tar -xJf ppt-full-schmidt-qutrit-lean4-l114.tar.xz
(cd LEAN_BUNDLE && shasum -a 256 -c SHA256SUMS)
```

Start with `LEAN_BUNDLE/Qutrit/Results.lean` for the main statements.
The archive preserves the audited sources and logs, including the original
wording of `SCOPE.md`. The recorded Lean 4.35.0 run covers 27 modules
and 230 named theorems. Nanoda checked 27,946 declarations including
dependencies. See `coverage.json` for the theorem inventory and
`verification.json` for the recorded checks. The bundled `verify_lean.py`
requires the original worker environment.

## Build the paper

The figure and bibliography are included in the source.

```sh
tectonic main.tex
```

[Citation](CITATION.cff) · [MIT License](LICENSE)
