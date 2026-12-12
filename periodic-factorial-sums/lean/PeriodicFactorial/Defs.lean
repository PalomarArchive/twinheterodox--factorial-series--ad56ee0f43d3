module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PeriodicFactorial
open Finset
open scoped ArithmeticFunction.sigma

def weighted (k : ℕ) (w : ℕ → ℚ) : ℝ :=
  ∑' n : ℕ, (w n : ℝ) * ((σ k n : ℝ) / n.factorial)

def classSum (k m a : ℕ) : ℝ :=
  ∑' n : ℕ, if n % m = a then (σ k n : ℝ) / n.factorial else 0

end PeriodicFactorial
