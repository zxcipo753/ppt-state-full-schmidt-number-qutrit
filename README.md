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
