module

public import PeriodicFactorial.Reduction
public import Separation

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m Q : ℕ}

theorem divided (k s : ℕ) :
    Tendsto (fun N : ℕ => normalized k (N+s) / (N+s : ℕ)) atTop (𝓝 0) :=
  (normalized_decay k).comp (tendsto_add_atTop_nat s)

theorem reduced_limit (k m : ℕ) (w : ℕ → ℝ) : Tendsto (reduced k m w) atTop (𝓝 0) := by
  unfold reduced
  simpa only [mul_zero, sum_const_zero] using
    tendsto_finsetSum univ fun e _ => tendsto_finsetSum (range (k+1)) fun j _ =>
      (divided k (shift m e j)).const_mul (coeff (k := k) m w e j)

theorem remainder (k s : ℕ) (c : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) * (c * (normalized k (N+s) / (N+s : ℕ))) -
      c * normalized k (N+s)) atTop (𝓝 0) := by
  have h := (divided k s).const_mul (-(s : ℝ)*c)
  rw [mul_zero] at h
  refine h.congr (fun N => ?_)
  have hne : ((N+s : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem raw_limit (k m : ℕ) (w : ℕ → ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * reduced k m w N - raw k m w N) atTop (𝓝 0) := by
  simp only [reduced, raw, mul_sum, ← sum_sub_distrib]
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ fun e _ => tendsto_finsetSum (range (k+1)) fun j _ =>
      remainder k _ (coeff (k := k) m w e j) (shift_pos m e j)

theorem last_ne (m : ℕ) {w : ℕ → ℝ} (hw : w k ≠ 0) :
    coeff m w (basePoint k) k ≠ 0 := by
  simp [coeff, weight, basePoint, multiplier, hw, Nat.stirlingSecond_self,
    (slope_pos m (basePoint k)).ne']

theorem nonvanish (hm : 0 < m) {w : ℕ → ℝ} (hw : w k ≠ 0) (hQ : 0 < Q) (A : ℕ) :
    ¬ Tendsto (fun t : ℕ => raw k m w (Q*t+A)) atTop (𝓝 0) := by
  rcases k.eq_zero_or_pos with h|hk
  · subst k
    intro ht
    have he (N : ℕ) : raw 0 m w N =
        coeff m w (basePoint 0) 0 * normalized 0 (N + shift m (basePoint 0) 0) := by
      rw [raw, sum_eq_single_of_mem (basePoint 0) (mem_univ _)]
      · simp
      · exact fun e _ hn => (hn (Subsingleton.elim _ _)).elim
    simp only [he] at ht
    have hh := ht.div_const (coeff m w (basePoint 0) 0)
    simp only [mul_div_cancel_left₀ _ (last_ne m hw), zero_div] at hh
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hh <| Eventually.of_forall fun t => by
      rw [normalized, pow_zero, div_one]
      exact_mod_cast (show 1 ≤ σ 0 (Q*t+A + shift m (basePoint 0) 0) from
        ArithmeticFunction.sigma_pos 0 _ (Nat.add_pos_right _ (shift_pos m _ _)).ne')
    exact one_ne_zero (le_antisymm hle zero_le_one)
  · let z : (Point k × Fin (k+1)) := (basePoint k, Fin.last k)
    have hu (i : (Point k × Fin (k+1))) (h : shift m i.1 i.2 = shift m z.1 z.2) : i = z := by
      obtain ⟨he, hj⟩ := unique_shift hm i.1 (Nat.le_of_lt_succ i.2.isLt) h
      exact Prod.ext he (Fin.ext hj)
    have h := FactorialTail.separation hk (fun i : (Point k × Fin (k+1)) => shift m i.1 i.2)
      (fun i => coeff m w i.1 i.2) z Q A hQ (fun _ => shift_pos _ _ _) hu (last_ne m hw)
    simpa only [raw, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range] using h

end PeriodicFactorial
