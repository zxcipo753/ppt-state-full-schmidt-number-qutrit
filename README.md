# Full Schmidt Number for PPT States with One Qutrit

Peiwei Wu and Qian Peng · December 26, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact verification](verify.py)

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
throughout. The entries of the unnormalized operator reach $10^{4368}$.

- The positive operator $R$ and its partial transpose have ranks 1603 and 2286.
- All 5,184 Bernstein coefficient matrices are positive definite. The script
  checks all 36,288 leading principal minors and independently checks the
  polynomial conversion at 81 rational nodes per square.
- For $N=\operatorname{Tr}R$, the witness satisfies
  $\operatorname{Tr}(W R)=-21197/10000$ and
  $\operatorname{Tr}(W\rho)=-21197/(10000N)$.

Sections 3–5 prove how the finite tests imply the uniform lower bound
on every complex matrix of rank at most two. The appendix specifies
the coefficient calculation and the order of the seven free sites.

## Build the paper

Use a standard TeX Live installation with pdfLaTeX and TikZ.
The figure and bibliography are included in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

[MIT License](LICENSE)


## End-to-End Lean 4 Formalization (`v1.1.1`)

The accompanying archive `qutrit-3x1524-lean4-v111.tar.gz` replaces the earlier conditional bundle with a complete, unconditional end-to-end Lean 4 formalization covering all five numbered results of the paper (`Theorem 1` for all `n >= 1524` including the `2`-positive indecomposable Choi map, `Lemmas 1-3`, and `Proposition 1`, plus all 64 Bernstein boundary certificates) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (`38,353` exported declarations across `538` root theorems). See `LEAN_BUNDLE/SCOPE.md` and `LEAN_BUNDLE/README.md` inside the archive for details.

- Zenodo Concept Archive: `https://doi.org/10.5281/zenodo.25663647`
