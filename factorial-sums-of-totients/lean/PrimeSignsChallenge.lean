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

variable {r : ℕ}

theorem independent (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (a b : ℚ) (u : Fin r → ℚ) (c : ℚ)
    (he : (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) = 0) :
    c = 0 ∧ a = 0 ∧ b = 0 ∧ u = 0 := by sorry

theorem adjoin (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (h : ℕ → ℤ) (hh : sublinear h) :
    (∀ (a b z : ℚ) (u : Fin r → ℚ) (c : ℚ),
      (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n) = 0 →
      c = 0 ∧ a = 0 ∧ b = 0 ∧ u = 0 ∧ z = 0) ↔
      ¬ ∃ H : ℤ, ∀ᶠ n in atTop, h n = H := by sorry

theorem rational_relation (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (h : ℕ → ℤ) (hh : sublinear h) (a b z : ℤ) (u : Fin r → ℤ) :
    (¬ Irrational ((a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n))) ↔
      a = 0 ∧ u = 0 ∧ ∀ᶠ n in atTop, z * h n = -b := by sorry

theorem sigma_psi :
    Irrational (factorialSum (fun n => σ 1 n) - factorialSum (signed (fun _ => 1))) := by sorry

theorem integer_parameters (r : ℕ) (t : Fin r → ℤ) (hd : Function.Injective t)
    (a : ℚ) (u : Fin r → ℚ) (c : ℚ)
    (he : (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) +
      (∑ i, (u i : ℝ) * factorialSum (signed (fun _ => t i))) = 0) :
    c = 0 ∧ a = 0 ∧ u = 0 := by sorry

theorem rational_iff (c h : ℕ → ℤ) (hc : sublinear c) (hh : sublinear h) :
    (¬ Irrational (factorialSum (fun n => (F c n : ℝ) + h n))) ↔
      (∀ᶠ d in atTop, c d = 0) ∧ (∀ d : ℕ, 0 < d → (d : ℤ) ∣ c d) ∧
      (∀ᶠ n in atTop, (h n : ℝ) = -B c (n+1)) := by sorry

theorem irrational_F (c : ℕ → ℤ) (hc : sublinear c) (hn : ∃ d > 0, c d ≠ 0) :
    Irrational (factorialSum (fun n => (F c n : ℝ))) := by sorry

theorem collect (c : ℕ → ℤ) (hc : sublinear c) :
    HasSum (fun d => if d = 0 then 0 else (c d : ℝ) * K d)
      (factorialSum fun n => F c n) := by sorry

theorem irrational_kernel (c : ℕ → ℤ) (hc : sublinear c) (hn : ∃ d > 0, c d ≠ 0) :
    Irrational (∑' d, if d = 0 then 0 else (c d : ℝ) * K d) := by sorry

theorem sharp (M : ℕ) (hm : 0 < M) :
    ∃ c : ℕ → ℤ, (∀ d : ℕ, |c d| * (M:ℤ) ≤ d) ∧
      (∀ p : ℕ, p.Prime → |c (M*p)| = (p:ℤ)) ∧
      HasSum (fun d => if d = 0 then 0 else (c d : ℝ) * K d) (1 / (M.factorial : ℝ)) := by sorry

end PrimeSigns
