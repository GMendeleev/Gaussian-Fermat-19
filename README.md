# The Gaussian Fermat equation at exponent 19

[Read the paper](Gaussian19Reviewed.pdf) · [View the Lean source](Gaussian19.lean) · [See the changes](CHANGELOG.md)

**Research draft for independent review.** The manuscript proposes a proof for every positive multiple of 19. The Lean 4 formalization is partial.

## Proposed theorem

For Gaussian integers $a,b,c \in \mathbb{Z}[i]$ and every integer $n \ge 1$,

$$
a^{19n}+b^{19n}=c^{19n} \quad\Longrightarrow\quad abc=0.
$$

It suffices to prove the case $n=1$. Apply that case to $a^n,b^n,c^n$. A nonzero Gaussian integer stays nonzero when raised to a positive power.

## How the argument works

1. Reduction at a fixed Gaussian prime above 1217 forces one entry of a hypothetical primitive solution to be divisible by 19.
2. Bernoulli numbers and a matrix of circular unit reductions give two class number tests. Section 3 uses these tests and Artin reciprocity to show that a particular ratio is a global nineteenth power.
3. Extracting a root produces another solution of an $S$-unit equation in the same number field with the same set of places. Its valuation grows from $m$ to $2m-19$, which is larger whenever $m>19$.
4. The $S$-unit theorem gives only finitely many possible valuations. Applying the construction to a solution with maximum valuation gives a contradiction.

## What Lean checks

Lean checks finite arithmetic certificates, including a right inverse for the matrix modulo 19. It also proves the valuation growth argument and the reduction from exponent 19 to all positive multiples.

**The main theorem `paper19` requires `FieldBridge`.** This hypothesis says that a nonzero counterexample would produce a finite list containing a value above 19 and closed under the growth rule for such values. Sections 3–5 give the number-field argument on paper. Lean does not derive that list from the arithmetic certificates.

The Lean theorem `bridge_iff_base` proves that `FieldBridge` is equivalent to `Holds 19`, the base case itself. The reverse implication holds because the base case rules out every nonzero counterexample.

## Reproduce the checks

Use Python 3.9 or later with assertions enabled and Lean 4.24.0 as specified in [lean-toolchain](lean-toolchain). Run these commands from the repository directory in a Python virtual environment.

```sh
python -m pip install sympy==1.14.0
python verify19.py
python audit19.py
lean Gaussian19.lean
```

| Check | Expected output |
| --- | --- |
| [verify19.py](verify19.py) | [64 nonzero power residues, no consecutive pair, 289 inverse entries checked](verify.log) |
| [audit19.py](audit19.py) | [Polynomial gcd 1 and determinant 17 modulo 19](audit.log) |
| [Gaussian19.lean](Gaussian19.lean) | [Theorem signatures and axiom reports](lean.log), including the explicit assumption in `paper19` |

## Review and corrections

The most useful checks are the Artin map compatibility in Section 3 and the preservation of every admissibility condition in Sections 4–5, especially when a valuation of the input is negative.

To report a possible gap, open a GitHub issue with the release tag or commit, section, disputed inference and your reasoning. A suggested fix is welcome. For a revision, submit a pull request against the [Typst source](Gaussian19Reviewed.typ), Lean file or verification scripts.

This project was developed with assistance from ChatGPT. The draft makes no claim of priority.
