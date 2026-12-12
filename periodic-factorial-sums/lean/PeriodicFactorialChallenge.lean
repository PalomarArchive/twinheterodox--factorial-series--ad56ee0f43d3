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

theorem convergence (k m : ℕ) (w : ℕ → ℚ) (hm : 0 < m) (hw : Function.Periodic w m) :
    Summable (fun n : ℕ => (w n : ℝ) * ((σ k n : ℝ) / n.factorial)) := by sorry

theorem class_convergence (k m a : ℕ) :
    Summable (fun n : ℕ => if n % m = a then (σ k n : ℝ) / n.factorial else 0) := by sorry

theorem irrational_weighted (k m : ℕ) (w : ℕ → ℚ) (hm : 0 < m)
    (hw : Function.Periodic w m) (hn : w ≠ 0) : Irrational (weighted k w) := by sorry

theorem irrational_classes (k m : ℕ) (hm : 0 < m) (a : Fin m → ℚ) (ha : a ≠ 0) :
    Irrational (∑ i : Fin m, (a i : ℝ) * classSum k m i) := by sorry

theorem independent (k m : ℕ) (hm : 0 < m) (c : ℚ) (a : Fin m → ℚ)
    (h : (c : ℝ) + ∑ i : Fin m, (a i : ℝ) * classSum k m i = 0) :
    c = 0 ∧ a = 0 := by sorry

theorem parity (k : ℕ) (u v : ℚ) (h : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * classSum k 2 0 + (v : ℝ) * classSum k 2 1) := by sorry

theorem example_five : Irrational (classSum 5 2 0 - 2 * classSum 5 2 1) := by sorry

end PeriodicFactorial
