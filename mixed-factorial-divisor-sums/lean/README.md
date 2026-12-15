# Linear independence of factorial divisor sums

**twinheterodox** · [Hexagon 2612.00272v1](https://hexagonmath.org/2612.00272v1) · [Manuscript](../output/pdf/mixed-factorial-divisor-sums.pdf) · [Lean statements](MixedFactorialChallenge.lean)

For $k\ge 0$, put $\alpha_k=\sum_{n\ge 1}\sigma_k(n)/n!$. Theorem 1 rules out any nontrivial rational relation between $1$ and finitely many $\alpha_k$. Theorem 3 allows a separate coefficient in each residue class of any fixed positive modulus. For example, $\alpha_5+\alpha_2$ is irrational.

## Statements

The nine [Comparator targets](comparator.json) are unconditional. Each is in the namespace MixedFactorial. The Lean series include $n=0$, where Mathlib's divisor sums vanish.

| Paper | Lean declarations | Scope |
| --- | --- | --- |
| Theorem 1 | [degrees](MixedFactorial/Degrees.lean) | All degrees through an arbitrary $k$, with the constant $1$. |
| Corollary 2 | [polynomial and example_sum](MixedFactorial/Degrees.lean) | Every nonzero rational polynomial evaluated at the divisors, including $X^5+X^2$. |
| Theorem 3 | [classes](MixedFactorial/Degrees.lean) | All degrees and all classes of a fixed modulus. |
| Theorem 3 | [irrational_combo and irrational_weighted_series](MixedFactorial/Weights.lean) | Arbitrary periodic rational weights, as a finite combination and as one series. |
| Section 1 | [residue_polynomial and alternating](MixedFactorial/Applications.lean) | One polynomial per class, and joint independence of full and alternating sums. |
| Corollary 6 | [refinement](MixedFactorial/Refinement.lean) | A relation among classes of different moduli holds exactly when the constant and every coefficient after refinement vanish. |

## How the proof works

The [fixed-degree proof](../../periodic-factorial-sums/lean/README.md) supplies estimates for the factorial tails and a progression on which all their starting points have the chosen residue. To use the same integer combination of tails in every degree, the new proof imposes a system of rational linear equations.

For highest degree $k>0$ choose $L=(k+1)k^2+1$ possible values per coordinate. There are $L^k$ unknowns and at most $(k+1)k^2L^{k-1}$ equations, even with redundant rows. The [kernel argument](MixedFactorial/Kernel.lean) produces a nonzero solution and clears its denominators. The [grid](MixedFactorial/Grid.lean) uses extra zero digits to fit the earlier progression construction. Its final shifts encode the vertex injectively.

[Reduction](MixedFactorial/Reduction.lean) cancels the lower orders. The [limit estimates](MixedFactorial/Limit.lean) and [integrality argument](MixedFactorial/Obstruction.lean) force the remaining combination to tend to zero. An isolated final shift with a nonzero coefficient contradicts this conclusion. The [series calculation](MixedFactorial/Series.lean) justifies clearing the weights and summing the finite list of tails. Degree zero follows from the fixed-degree theorem. The numerical rank and mean examples are separate checks.

## Verification

Keep both project directories in the same checkout. The [Lake configuration](lakefile.toml) uses the [fixed-degree package](../../periodic-factorial-sums/lean/README.md) for the tail estimates and isolation of shifts. Its [notice](../../periodic-factorial-sums/lean/NOTICE) credits the previous implementation.

Corollary 6 uses labels below their moduli. [The Lean criterion](MixedFactorial/Refinement.lean) compares each label directly with a remainder. An out-of-range label selects no terms and contributes zero on both sides. For example, label 2 modulo 2 gives an empty sum. Use label 0 for the even class.

Run the following here with Lean 4.36.0 and the committed Lake manifest.

~~~sh
lake exe cache get
lake build MixedFactorial MixedFactorialSolution
sh compare.sh
~~~

The last command requires LeanExport and Comparator. The [Challenge](MixedFactorialChallenge.lean) restates the two series definitions without importing the proof. Only that file contains statement placeholders. The [Solution](MixedFactorialSolution.lean) uses propositional extensionality, classical choice and quotient soundness.
