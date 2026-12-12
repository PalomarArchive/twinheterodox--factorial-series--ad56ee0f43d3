module

public import JordanSums.Obstruction
public import PeriodicFactorial.Classes

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m : ℕ} {w : Bool → ℕ → ℕ → ℚ}

theorem clear_all (hm : 0 < m) (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) :
    ∃ (D : ℕ) (a : ℕ → ℤ), 0 < D ∧
      ∀ n, (a n : ℝ) = D * ∑ b, ∑ h ∈ range (k+1), (w b h n : ℝ) * term b h n := by
  let q (i : Bool × Fin (k+1) × Fin m) := w i.1 i.2.1 i.2.2
  obtain ⟨D,b,hD,hb⟩ := clear_vec q
  let t (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  refine ⟨D, fun n => ∑ s, ∑ h : Fin (k+1), b (s,h,t n) * term s h.val n, hD, fun n => ?_⟩
  simp only [Int.cast_sum, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun h _ => ?_
  have he : (b (s,h,t n) : ℝ) = D * (w s h (n % m) : ℝ) := by
    simpa [q, t] using congrArg (Rat.cast : ℚ → ℝ) (hb (s,h,t n))
  rw [Int.cast_mul, Int.cast_natCast, he, (hw s _ (Nat.le_of_lt_succ h.isLt)).map_mod_nat, mul_assoc]

theorem bound_all (hm : 0 < m) (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) :
    ∃ M : ℝ, 0 < M ∧ ∀ s, ∀ h ≤ k, ∀ n, ‖(w s h n : ℝ)‖ ≤ M := by
  let f (i : Bool × Fin (k+1) × Fin m) := ‖(w i.1 i.2.1 i.2.2 : ℝ)‖
  have hn (i) : 0 ≤ f i := norm_nonneg _
  have hs : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hn i
  refine ⟨(∑ i, f i) + 1, by linarith, fun s h hh n => ?_⟩
  rw [← (hw s h hh).map_mod_nat n]
  let i : Bool × Fin (k+1) × Fin m := (s,⟨h,by omega⟩,⟨n%m,Nat.mod_lt _ hm⟩)
  exact (single_le_sum (f := f) (fun a _ => hn a) (mem_univ i)).trans (by linarith)

def series (b : Bool) (h : ℕ) (v : ℕ → ℚ) : ℝ :=
  ∑' n : ℕ, (v n : ℝ) * ((term b h n : ℝ) / n.factorial)

theorem summable_series (b : Bool) (h : ℕ) (v : ℕ → ℚ) (hm : 0 < m) (hv : Function.Periodic v m) :
    Summable (fun n : ℕ => (v n : ℝ) * ((term b h n : ℝ) / n.factorial)) := by
  obtain ⟨M, hp, hb⟩ := bounded hm hv
  refine ((summable_sigma_factorial h).mul_left M).of_norm_bounded fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (term b h n : ℝ) / n.factorial)]
  exact mul_le_mul (hb n) (div_le_div_of_nonneg_right (by exact_mod_cast term_bound b h n)
    (by positivity)) (by positivity) hp.le

theorem sum_formula (hm : 0 < m) (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) :
    HasSum (fun n : ℕ => (∑ b, ∑ h ∈ range (k+1), (w b h n : ℝ) * term b h n) / n.factorial)
      (∑ b, ∑ h ∈ range (k+1), series b h (w b h)) := by
  have hs := hasSum_sum (s := univ) fun b _ => hasSum_sum (s := range (k+1)) fun i hi =>
    (summable_series b i (w b i) hm (hw b _ (Nat.le_of_lt_succ (mem_range.mp hi)))).hasSum
  refine hs.congr_fun fun n => ?_
  simp only [sum_div,mul_div_assoc]

theorem identity_blocks (k n : ℕ) {a : ℕ → ℤ} (hs : Summable (geometricTerm a 1))
    {C : ℝ} {u : Bool → ℕ → ℕ → ℝ} (hb : ∀ b, ∀ h ≤ k, ∀ j, ‖u b h j‖ ≤ 1)
    (he : ∀ j, (a (n+(j+1)) : ℝ) = C * ∑ b, ∑ h ∈ range (k+1), u b h j * (term b h (n+(j+1)) : ℝ)) :
    geometricTail a 1 n = C * blocks k u n := by
  have ht := hasSum_sum (s := univ) fun b _ => hasSum_sum (s := range (k+1)) fun h hh =>
    (summable_weightedBlock h n _ (adjust_bound b h n (u b h) (hb b h (Nat.le_of_lt_succ (mem_range.mp hh))))).hasSum
  apply (hasSum_geometricBlock a one_ne_zero hs n).unique
  refine (ht.mul_left C).congr_fun fun j => ?_
  rw [he]
  simp only [blockTerm, show n + 1 + j = n + (j+1) by omega, Int.cast_one, inv_one, one_pow,
    one_mul, mul_sum, sum_div]
  refine sum_congr rfl fun b _ => sum_congr rfl fun h _ => ?_
  rw [← adjusted b h n j (u b h)]
  ring

end JordanSums
