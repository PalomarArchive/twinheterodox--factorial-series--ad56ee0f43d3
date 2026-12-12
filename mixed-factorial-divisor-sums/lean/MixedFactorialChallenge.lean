module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Polynomial.Eval.Degree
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

namespace MixedFactorial
open Finset PeriodicFactorial
open scoped ArithmeticFunction.sigma
theorem irrational_combo (k m : ℕ) (w : ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (hn : ∃ h ≤ k, w h ≠ 0) :
    Irrational (∑ h ∈ range (k+1), weighted h (w h)) := by sorry

theorem irrational_weighted_series (k m : ℕ) (w : ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (hn : ∃ h ≤ k, w h ≠ 0) :
    Irrational (∑' n : ℕ, (∑ h ∈ range (k+1), (w h n : ℝ) * σ h n) / n.factorial) := by sorry

theorem degrees (k : ℕ) (a : ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), (a h : ℝ) *
      ∑' n : ℕ, (σ h n : ℝ) / n.factorial) = 0 ↔ c = 0 ∧ ∀ h ≤ k, a h = 0 := by sorry

theorem classes (k m : ℕ) (hm : 0 < m) (a : ℕ → Fin m → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), ∑ i : Fin m, (a h i : ℝ) * classSum h m i) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, a h = 0 := by sorry

theorem polynomial (p : Polynomial ℚ) (hp : p ≠ 0) :
    Irrational (∑' n : ℕ, (∑ d ∈ n.divisors, ((p.eval (d : ℚ) : ℚ) : ℝ)) / n.factorial) := by sorry

theorem example_sum :
    Irrational (∑' n : ℕ, ((σ 5 n : ℝ) + σ 2 n) / n.factorial) := by sorry

theorem residue_polynomial (m : ℕ) (hm : 0 < m) (p : Fin m → Polynomial ℚ) (hp : p ≠ 0) :
    Irrational (∑' n : ℕ, (∑ d ∈ n.divisors,
      (((p ⟨n % m, Nat.mod_lt n hm⟩).eval (d : ℚ) : ℚ) : ℝ)) / n.factorial) := by sorry

theorem alternating (k : ℕ) (a b : ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1),
      ((a h : ℝ) * (∑' n : ℕ, (σ h n : ℝ) / n.factorial) +
       (b h : ℝ) * (∑' n : ℕ, (-1 : ℝ)^n * ((σ h n : ℝ) / n.factorial)))) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, a h = 0 ∧ b h = 0 := by sorry

theorem refinement (k l M : ℕ) (hm : 0 < M) (d a : Fin l → ℕ) (hd : ∀ i, d i ∣ M)
    (b : ℕ → Fin l → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), ∑ i, (b h i : ℝ) * classSum h (d i) (a i)) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, ∀ t < M, (∑ i, if t % d i = a i then b h i else 0) = 0 := by sorry

end MixedFactorial
