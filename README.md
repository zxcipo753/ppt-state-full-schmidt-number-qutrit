# Full Schmidt Number for PPT States with One Qutrit

Peiwei Wu and Qian Peng · December 26, 2026

[Published manuscript and archive](https://doi.org/10.5281/zenodo.25746727) · [Local paper](main.pdf) · [LaTeX source](main.tex) · [Exact verification](verify.py)

The paper constructs a rational PPT state of Schmidt number three on
$\mathbb C^3\otimes\mathbb C^{1524}$. Local isometric embedding gives
$M_{\mathrm{PPT}}(3,n)=3$ for every $n\ge 1524$. The smallest possible
second dimension remains undetermined by this construction.

## Reproduce the certificate

Run from this directory with Python 3.8 or later and assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 verify.py
```

The script uses only the standard library, generates all data in memory
and prints `PASS` on success. It uses integer and rational arithmetic
throughout. The largest entry of the unnormalized operator is $10^{4368}$.

- The positive operator $R$ and its partial transpose have ranks 1603 and 2286.
- All 5,184 Bernstein coefficient matrices are positive definite. The script
  checks all 36,288 leading principal minors and independently checks the
  polynomial conversion at 81 rational nodes per square.
- For $N=\operatorname{Tr}R$, the witness satisfies
  $\operatorname{Tr}(W R)=-21197/10000$ and
  $\operatorname{Tr}(W\rho)=-21197/(10000N)$.

Sections 3–5 prove how the finite tests imply the uniform lower bound
on every complex matrix of rank at most two. Lemma 2 fixes the order of the seven free sites. The appendix gives the coefficient calculation.

## Lean 4 formalization

The archive `qutrit-3x1524-lean4-v112.tar.gz` contains proofs of Theorem 1,
Lemmas 1–3 and Proposition 1. Theorem 1 gives the maximum for every
$n \ge 1524$ and a 2-positive indecomposable map from $M_3$ to $M_{1524}$.
The proof of the boundary estimate establishes positivity on all 64 squares.
The independent Python calculation also gives the floors of the minima
in the appendix.

See `LEAN_BUNDLE/SCOPE.md` for the correspondence with the manuscript
and `LEAN_BUNDLE/README.md` for reproduction instructions. The recorded
checks cover 538 named declarations (371 theorems and 167 definitions).
The export includes their dependencies. The proofs use only
`propext`, `Classical.choice` and `Quot.sound`.

## Build the paper

Run `tectonic main.tex`. The figure and bibliography are included in the
source. The document can also be compiled with pdfLaTeX in two passes.

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25663647) · [MIT License](LICENSE)
