module

public import PeriodicFactorial.Irrationality

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {m : ℕ}

def tab (hm : 0 < m) (a : Fin m → ℚ) (n : ℕ) : ℚ :=
  a ⟨n % m, Nat.mod_lt _ hm⟩

theorem tab_periodic (hm : 0 < m) (a : Fin m → ℚ) : Function.Periodic (tab hm a) m := by
  intro n
  unfold tab
  simp

theorem tab_ne (hm : 0 < m) {a : Fin m → ℚ} (ha : a ≠ 0) : tab hm a ≠ 0 := by
  intro he
  apply ha
  funext i
  simpa [tab, Nat.mod_eq_of_lt i.isLt] using congrFun he i.val

theorem class_convergence (k m a : ℕ) :
    Summable (fun n : ℕ => if n % m = a then (σ k n : ℝ) / n.factorial else 0) := by
  refine (sigma_series k).of_norm_bounded fun n => ?_
  split
  · rw [Real.norm_of_nonneg (by positivity : 0 ≤ (σ k n : ℝ) / n.factorial)]
  · rw [norm_zero]
    positivity

theorem regroup (k : ℕ) (hm : 0 < m) (a : Fin m → ℚ) :
    weighted k (tab hm a) = ∑ i : Fin m, (a i : ℝ) * classSum k m i := by
  have hs := hasSum_sum (s := univ) fun i (_ : i ∈ univ) =>
    (class_convergence k m (i : Fin m)).hasSum.mul_left (a i : ℝ)
  unfold weighted
  apply HasSum.tsum_eq
  refine hs.congr_fun fun n => ?_
  let t : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩
  rw [sum_eq_single_of_mem t (mem_univ t)]
  · simp [t, tab]
  · intro i _ hi
    rw [ite_eq_right (show n % m ≠ i.val from fun h => hi (Fin.ext h.symm)), mul_zero]

theorem irrational_classes (k m : ℕ) (hm : 0 < m) (a : Fin m → ℚ) (ha : a ≠ 0) :
    Irrational (∑ i : Fin m, (a i : ℝ) * classSum k m i) := by
  rw [← regroup k hm a]
  exact irrational_weighted k m _ hm (tab_periodic hm a) (tab_ne hm ha)

theorem independent (k m : ℕ) (hm : 0 < m) (c : ℚ) (a : Fin m → ℚ)
    (h : (c : ℝ) + ∑ i : Fin m, (a i : ℝ) * classSum k m i = 0) :
    c = 0 ∧ a = 0 := by
  by_cases ha : a = 0
  · subst a
    simp at h
    exact ⟨h, rfl⟩
  · exact ((irrational_classes k m hm a ha).ne_rat (-c) (by rw [Rat.cast_neg]; linarith)).elim

theorem parity (k : ℕ) (u v : ℚ) (h : u ≠ 0 ∨ v ≠ 0) :
    Irrational ((u : ℝ) * classSum k 2 0 + (v : ℝ) * classSum k 2 1) := by
  let a : Fin 2 → ℚ := fun i => if i = 0 then u else v
  have ha : a ≠ 0 := by
    intro he
    rcases h with hu | hv
    · exact hu (by simpa [a] using congrFun he 0)
    · exact hv (by simpa [a] using congrFun he 1)
  simpa [Fin.sum_univ_two, a] using irrational_classes k 2 (by decide) a ha

theorem example_five : Irrational (classSum 5 2 0 - 2 * classSum 5 2 1) := by
  simpa [sub_eq_add_neg] using parity 5 1 (-2) (by norm_num)

end PeriodicFactorial
