module

public import MixedFactorial.Obstruction
public import PeriodicFactorial.Classes

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m : ℕ} {w : ℕ → ℕ → ℚ}

theorem clear_all (hm : 0 < m) (hw : ∀ h ≤ k, Function.Periodic (w h) m) :
    ∃ (D : ℕ) (a : ℕ → ℤ), 0 < D ∧
      ∀ n, (a n : ℝ) = D * ∑ h ∈ range (k+1), (w h n : ℝ) * σ h n := by
  let q (i : Fin (k+1) × Fin m) := w i.1 i.2
  obtain ⟨D,b,hD,hb⟩ := clear_vec q
  let t (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  refine ⟨D, fun n => ∑ h : Fin (k+1), b (h,t n) * σ h.val n, hD, fun n => ?_⟩
  rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have he : (b (h,t n) : ℝ) = D * (w h (n % m) : ℝ) := by
    simpa [q, t] using congrArg (Rat.cast : ℚ → ℝ) (hb (h,t n))
  rw [Int.cast_mul, Int.cast_natCast, he, (hw _ (Nat.le_of_lt_succ h.isLt)).map_mod_nat, mul_assoc]

theorem bound_all (hm : 0 < m) (hw : ∀ h ≤ k, Function.Periodic (w h) m) :
    ∃ M : ℝ, 0 < M ∧ ∀ h ≤ k, ∀ n, ‖(w h n : ℝ)‖ ≤ M := by
  let f (i : Fin (k+1) × Fin m) := ‖(w i.1 i.2 : ℝ)‖
  have hn (i) : 0 ≤ f i := norm_nonneg _
  have hs : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hn i
  refine ⟨(∑ i, f i) + 1, by linarith, fun h hh n => ?_⟩
  rw [← (hw h hh).map_mod_nat n]
  let i : Fin (k+1) × Fin m := (⟨h,by omega⟩,⟨n%m,Nat.mod_lt _ hm⟩)
  exact (single_le_sum (f := f) (fun a _ => hn a) (mem_univ i)).trans (by linarith)

theorem sum_formula (hm : 0 < m) (hw : ∀ h ≤ k, Function.Periodic (w h) m) :
    HasSum (fun n : ℕ => (∑ h ∈ range (k+1), (w h n : ℝ) * σ h n) / n.factorial)
      (∑ h ∈ range (k+1), weighted h (w h)) := by
  have hs := hasSum_sum (s := range (k+1)) fun i hi =>
    (convergence i m (w i) hm (hw _ (Nat.le_of_lt_succ (mem_range.mp hi)))).hasSum
  refine hs.congr_fun fun n => ?_
  rw [sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem identity_blocks (k n : ℕ) {a : ℕ → ℤ} (hs : Summable (geometricTerm a 1))
    {C : ℝ} {u : ℕ → ℕ → ℝ} (hb : ∀ h ≤ k, ∀ j, ‖u h j‖ ≤ 1)
    (he : ∀ j, (a (n+(j+1)) : ℝ) = C * ∑ h ∈ range (k+1), u h j * (σ h (n+(j+1)) : ℝ)) :
    geometricTail a 1 n = C * blocks k u n := by
  have ht := hasSum_sum (s := range (k+1)) fun h hh =>
    (summable_weightedBlock h n (u h) (hb h (Nat.le_of_lt_succ (mem_range.mp hh)))).hasSum
  apply (hasSum_geometricBlock a one_ne_zero hs n).unique
  refine (ht.mul_left C).congr_fun fun j => ?_
  rw [he]
  simp only [blockTerm, show n + 1 + j = n + (j+1) by omega, Int.cast_one, inv_one, one_pow,
    one_mul, mul_sum, sum_div]
  exact sum_congr rfl fun h _ => by ring

end MixedFactorial
