module

public import JordanSums.Weights

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

def classValue (b : Bool) (k m a : ℕ) : ℝ :=
  ∑' n : ℕ, if n % m = a then (term b k n : ℝ) / n.factorial else 0

variable {m : ℕ}
theorem class_conv (b : Bool) (k m a : ℕ) :
    Summable (fun n : ℕ => if n % m = a then (term b k n : ℝ) / n.factorial else 0) := by
  refine (summable_sigma_factorial k).of_norm_bounded fun n => ?_
  split
  · rw [Real.norm_of_nonneg (by positivity : 0 ≤ (term b k n : ℝ) / n.factorial)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast term_bound b k n) (by positivity)
  · rw [norm_zero]
    positivity

theorem group_classes (b : Bool) (k : ℕ) (hm : 0 < m) (a : Fin m → ℚ) :
    series b k (tab hm a) = ∑ i : Fin m, (a i : ℝ) * classValue b k m i := by
  have hs := hasSum_sum (s := univ) fun i (_ : i ∈ univ) =>
    (class_conv b k m (i : Fin m)).hasSum.mul_left (a i : ℝ)
  unfold series
  apply HasSum.tsum_eq
  refine hs.congr_fun fun n => ?_
  let t : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩
  rw [sum_eq_single_of_mem t (mem_univ t)]
  · simp [t, tab]
  · intro i _ hi
    rw [ite_eq_right (show n % m ≠ i.val from fun h => hi (Fin.ext h.symm)), mul_zero]


theorem classes (k m : ℕ) (hm : 0 < m) (a : Bool → ℕ → Fin m → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), ∑ i : Fin m, (a b h i : ℝ) * classValue b h m i) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, a b h = 0 := by
  have he (b : Bool) (h : ℕ) : tab hm (a b h) = 0 ↔ a b h = 0 :=
    ⟨fun hy => Classical.byContradiction fun hn => tab_ne hm hn hy, fun hy => by simp [hy, tab, funext_iff]⟩
  simpa only [group_classes, he] using
    relation k m (fun b h => tab hm (a b h)) hm (fun b h _ => tab_periodic hm (a b h)) c

def value (b : Bool) (k : ℕ) := ∑' n : ℕ, (term b k n : ℝ) / n.factorial

theorem degrees (k : ℕ) (a : Bool → ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * value b h) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, a b h = 0 := by
  have he (b : Bool) (h : ℕ) : (fun _ : ℕ => a b h) = 0 ↔ a b h = 0 := by simp [funext_iff]
  have hs (b : Bool) (h : ℕ) : series b h (fun _ => a b h) = (a b h : ℝ) * value b h := tsum_mul_left
  simpa only [hs,he] using relation k 1 (fun b h _ => a b h) one_pos (fun _ _ _ _ => rfl) c

theorem difference (k : ℕ) (r : ℚ) :
    Irrational (value false k - (r:ℝ) * value true k) := by
  let a (b : Bool) (h : ℕ) : ℚ := if h = k then (if b then -r else 1) else 0
  rintro ⟨c,hc⟩
  have he : ((-c : ℚ):ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * value b h) = 0 := by
    simp [a,apply_ite (Rat.cast : ℚ → ℝ),ite_mul];linarith
  have := ((degrees k a (-c)).mp he).2 false k le_rfl
  simp [a] at this

theorem quadratic :
    Irrational (∑' n : ℕ, ((σ 2 n : ℝ) - jordan 2 n) / n.factorial) := by
  have h := difference 2 1
  have H (b : Bool) : Summable (fun n : ℕ => (term b 2 n : ℝ) / n.factorial) := by
    simpa using summable_series b 2 (fun _ => 1) (m := 1) one_pos (fun _ => rfl)
  rw [Rat.cast_one,one_mul,value,value,← (H false).tsum_sub (H true)] at h
  simpa only [term,sub_div, Bool.false_eq_true,ite_false,ite_true,show (2:ℕ) ≠ 0 by decide] using h

end JordanSums
