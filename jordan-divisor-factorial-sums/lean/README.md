# The factorial sum of σ₂−J₂ is irrational

**twinheterodox** · [Hexagon 2612.00511v1](https://hexagonmath.org/2612.00511v1) · [Manuscript](../output/pdf/jordan-divisor-factorial-sums.pdf) · [Lean statements](JordanSumsChallenge.lean)

The sum of the squares of the positive divisors of $n$ is $\sigma_2(n)$. The Jordan totient $J_2(n)$ counts primitive ordered pairs modulo $n$. Lean proves that

$$
\sum_{n\ge 1}\frac{\sigma_2(n)-J_2(n)}{n!}
$$

is irrational. The proof works simultaneously for every finite set of degrees and every positive modulus.

## What Lean proves

The names below belong to the namespace `JordanSums`.

| Paper | Lean declarations | Result |
| --- | --- | --- |
| Section 1 | [`jordan_formula`](JordanSums/Arithmetic.lean) | The integer divisor sum equals $n^k\prod_{p\mid n}(1-p^{-k})$ for $k,n>0$. |
| Theorem 1 | [`quadratic`, `difference`](JordanSums/Degrees.lean) | The displayed sum is irrational, as is the difference with any rational multiple of the Jordan sum at any positive degree. |
| Theorem 1 | [`independence`](JordanSums/Fractions.lean) | Joint rational independence with $1$ and $e$, including the divisor count. |
| Corollary 2 | [`dobinski`, `fractions`](JordanSums/Fractions.lean) | The total weight is $B_k e$ for the Bell number $B_k$. The primitive fractions together with $1$ are rationally independent. |
| Theorem 3 | [`classes`](JordanSums/Degrees.lean) | Independence with $1$ for all individual class sums at one modulus. |
| Sections 3 and 4 | [`irrational_weighted_series`, `relation`](JordanSums/Weights.lean) | A nonzero family of periodic rational weights gives an irrational series. |
| End of Section 4 | [`refinement`](JordanSums/Refinement.lean) | Refinement to a common modulus describes all rational relations between classes. |

The index `false` selects $\sigma_k$ and `true` selects $J_k$ for $k>0$. At degree zero these rows give the divisor count and the constant function on positive arguments. Both rows vanish at $n=0$. Thus the unrestricted constant series is $e-1$, and `independence` changes that basis element to $e$ explicitly. The fractions use the Jordan formula for the primitive weight. The combinatorial identification with a count of tuples and the numerical examples are outside the Lean targets.

## Proof

A [simultaneous kernel](JordanSums/Kernel.lean) on a larger grid cancels all early terms in the [factorial expansion](JordanSums/Reduction.lean). At an isolated shift, [three progressions](JordanSums/Isolate.lean) give prime valuations zero, one and two. Passing from one to two changes only the divisor factor. Passing from zero to one then detects the Jordan coefficient. A [telescoping product](JordanSums/Mean.lean) proves that both progression means are positive. The [degree-zero argument](JordanSums/Zero.lean) compares $n$ and $n(m+1)$ in the same residue class modulo $m$.

## Verification

Keep [PeriodicFactorial](../../periodic-factorial-sums/lean/README.md) and [PrimeSigns](../../factorial-sums-of-totients/lean/README.md) in the same checkout. This project extends the [mixed-degree argument](../../mixed-factorial-divisor-sums/lean/README.md). The [signed averages](JordanSums/Mean.lean) use factorial-length intervals. The [source record](formalization.yaml) and [historical attribution](../../periodic-factorial-sums/lean/NOTICE) describe the earlier work.

Run the following commands in this directory with Lean 4.36.0 and the committed Lake manifest.

```sh
lake exe cache get
lake build JordanSums JordanSumsSolution
sh compare.sh
```

The last command requires LeanExport and Comparator. Only the [Challenge](JordanSumsChallenge.lean) has statement placeholders. The [Solution](JordanSumsSolution.lean) uses propositional extensionality, classical choice and quotient soundness.
