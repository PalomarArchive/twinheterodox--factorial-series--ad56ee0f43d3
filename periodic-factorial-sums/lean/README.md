# Factorial divisor sums in residue classes

**twinheterodox** · [Hexagon 2612.00147v1](https://hexagonmath.org/2612.00147v1) · [Manuscript](../output/pdf/periodic-factorial-sums.pdf) · [Lean statements](PeriodicFactorialChallenge.lean)

For every integer $k\ge 0$ and every period $m\ge 1$, let

$$
S_{k,m}(a)=\sum_{\substack{n\ge 1 \\ n\equiv a\pmod m}}\frac{\sigma_k(n)}{n!}.
$$

Theorem 1 says that $1$ and the $m$ numbers $S_{k,m}(a)$ are linearly independent over $\mathbb{Q}$. In the opening example, $E=S_{5,2}(0)$ and $O=S_{5,2}(1)$. The theorem rules out even a rational value for $E-2O$.

## What Lean proves

All seven declarations in the [Comparator configuration](comparator.json) are unconditional. The [definitions](PeriodicFactorial/Defs.lean) use a sum over all natural numbers. Mathlib assigns $\sigma_k(0)=0$, so the term at zero vanishes.

| Declaration in `PeriodicFactorial` | Statement |
| --- | --- |
| [`convergence`](PeriodicFactorial/Series.lean) and [`class_convergence`](PeriodicFactorial/Classes.lean) | The periodic series and each class sum converge. |
| [`irrational_weighted`](PeriodicFactorial/Irrationality.lean) | Every nonzero periodic rational weight gives an irrational sum. |
| [`irrational_classes`](PeriodicFactorial/Classes.lean) | Every nonzero rational combination of the class sums is irrational. |
| [`independent`](PeriodicFactorial/Classes.lean) | In a rational relation including $1$, all coefficients vanish. |
| [`parity` and `example_five`](PeriodicFactorial/Classes.lean) | The two-class statement holds at every degree. In particular $E-2O$ is irrational. |

## How the tails agree

A tail beginning at $n$ has weights $w(n+j+1)$ at depths $j=0,\ldots,k$. [Choose a residue](PeriodicFactorial/Series.lean) $r$ with $w(r+k+1)\ne 0$. The [grid](PeriodicFactorial/Grid.lean) and [Chinese remainder construction](PeriodicFactorial/Progression.lean) make every starting point congruent to $r$ modulo $m$. Each depth now has one common weight. For $F=(k+2)^k-1$ the proof takes spacing $m(F+k+2)!$, a multiple of the paper's $mF!$. This keeps every depth smaller than the spacing, including when $k=0$.

[Finite differences](PeriodicFactorial/Difference.lean) cancel the lower orders after [rescaling](PeriodicFactorial/Reduction.lean). If the series were rational, the [integer combination of tails](PeriodicFactorial/Error.lean) would tend to zero. Its eventual vanishing would force the remaining sum [to tend to zero after rescaling](PeriodicFactorial/Obstruction.lean). The [unique final shift](PeriodicFactorial/Limit.lean) prevents that. Positive degrees use progression means. At degree zero the only remaining divisor count is at least one.

The [factorial tail](FactorialTail.lean) becomes integral once the factorial clears the denominator. An [exact Stirling expansion](StirlingTail.lean) gives a remainder with a [summable bound](Envelope.lean), even when the [weights](Weighted.lean) vary with the starting point. To compare progressions, the proof averages over the first $N!$ terms. Eventually every fixed divisor completes a whole number of periods. This gives [exact averages](Means.lean) and lets a [fresh prime](PrimeStep.lean) distinguish the [isolated shift](Separation.lean).

The argument draws on [Tokengrinder’s work on Erdős 252](https://github.com/tokengr1nder/Erdos252/tree/46b9fd26361faf669bcd7e4495e63678bfa6a735). The current Lean modules use Mathlib directly. The [notice](NOTICE) records the earlier implementation. See the [source record](formalization.yaml) and the [finite numerical checks](../checks/).

## Reproduce the verification

Run these commands in this directory with Lean 4.36.0 and the committed Lake manifest.

```sh
lake exe cache get
lake build PeriodicFactorial PeriodicFactorialSolution
sh compare.sh
```

The last command requires LeanExport and Comparator. It exports the [Challenge](PeriodicFactorialChallenge.lean) and [Solution](PeriodicFactorialSolution.lean) separately. Only the Challenge contains statement placeholders. The seven proofs use propositional extensionality, classical choice and quotient soundness.
