module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimeSigns
open Filter Finset
open scoped Topology ArithmeticFunction.sigma

def sublinear (c : ℕ → ℤ) : Prop := Tendsto (fun n : ℕ => (c n : ℝ) / n) atTop (𝓝 0)

def B (c : ℕ → ℤ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (c d : ℝ) / d

def F (c : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * c d

def factorialSum (u : ℕ → ℝ) : ℝ := ∑' n : ℕ, if n = 0 then 0 else u n / n.factorial

def K (d : ℕ) : ℝ := ∑' j : ℕ, (j : ℝ) / (d*j).factorial

def signed (ε : ℕ → ℤ) (n : ℕ) : ℝ := n * ∏ p ∈ n.primeFactors, (1 + (ε p : ℝ)/p)

def signs (ε : ℕ → ℤ) : Prop := ∀ p, p.Prime → ε p = -1 ∨ ε p = 1

end PrimeSigns
