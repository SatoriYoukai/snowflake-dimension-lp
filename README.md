# The dimension exponent for snowflakes of normed spaces in $L_p$

Siyuan Li

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean project](lean/README.md)

## Result

For $0<\omega<1$ and $2<p<\infty$, the admissible exponents in [Naor's Question 48, page 39](https://arxiv.org/pdf/1905.01280v2#page=39) are exactly $[\omega/2,1]$. In particular the infimum is attained.

Fix $\omega,p$. For every real normed space $X$ of dimension $k\ge1$ there is a single map $f:X\to L_p([0,1],dt;\mathbb R)$ with

$$
\|x-y\|_X^\omega \le \|f(x)-f(y)\|_p \le C_{\omega,p}\, k^{\omega/2}\|x-y\|_X^\omega
\qquad(x,y\in X).
$$

For each $k$, the paper gives a norm on $\mathbb R^k$ for which even an explicit finite integer grid requires distortion at least $c_{\omega,p}(k/\log(2k))^{\omega/2}$. This excludes every smaller exponent. The sharp asymptotic order up to a constant factor is left open.

## Reading the proofs

Section 2 compresses the high moments of uniform signs into a weighted set of polynomial size. Its elements are long in the norm they define, but their moments against any fixed Euclidean unit vector stay bounded. Section 3 constructs the upper embedding. Sections 4 and 5 give two lower-bound arguments, using Gaussian convolution and finite differences respectively. The finite grid is specified in Remark 8.

## Formal scope

The [definitions](lean/Snowflake/Basic.lean) use real dimension, the norm on real $L_p$ for Lebesgue measure restricted to $[0,1]$, and a positive constant chosen before the source space. The [entry point](lean/Snowflake.lean) gives three statements.

- `Snowflake.all_exponents` characterizes the admissible exponents for spaces in each Lean universe.
- `Snowflake.admissible_iff` gives the characterization with the convention used to define the infimum.
- `Snowflake.question48` gives both the least element and the value of the infimum.

The code follows the finite-difference proof. A uniform upper bound can be pulled back from the image of the evaluation map, a space of dimension at most $k$. For each proposed $\beta<\omega/2$ the argument chooses a sufficiently high fixed moment to contradict the bound. This proves the exponent assertion without requiring sharp moment constants. The Gaussian proof, the quantitative logarithmic lower bound and its finite-grid version are proved on paper.

## Reproduction

The [toolchain](lean/lean-toolchain) specifies Lean 4.33.1. The [Lake configuration](lean/lakefile.toml) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lean/lake-manifest.json) pins transitive dependencies. A fresh build with elan requires network access to retrieve them.

From the release directory, verify the supplied bytes before running any builds.

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake build Snowflake
lake env lean Audit.lean
```

The [audit](lean/Audit.lean) prints the definitions, statements and axiom dependencies. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

To typeset the paper in a separate directory, run the following commands from the release directory.

```sh
mkdir -p build
pdflatex -halt-on-error -output-directory=build main.tex
pdflatex -halt-on-error -output-directory=build main.tex
```

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI's Codex, using GPT models, developed the arguments, drafted the text, wrote the Lean code and performed internal checks. No independent human peer review is claimed.

