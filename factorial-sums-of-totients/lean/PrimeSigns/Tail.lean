module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PeriodicFactorial.ThirdParty.FactorialWeights

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

def quiet (u : ℕ → ℤ) : Prop :=
  Tendsto (fun n : ℕ => (u (n+2) : ℝ) / (n+2 : ℕ) / (n+1 : ℕ)) atTop (𝓝 0)

theorem exp_summable : Summable (fun n : ℕ => 1 / (n.factorial : ℝ)) := by
  simpa only [one_pow] using Real.summable_pow_div_factorial 1

theorem spaced (u : ℕ → ℤ) (n : ℕ) :
    geometricTerm u 1 (n+2) = (u (n+2) : ℝ) / (n+2 : ℕ) / (n+1 : ℕ) / n.factorial := by
  simp only [geometricTerm, Nat.factorial_succ, Nat.cast_mul, Int.cast_one, one_pow, one_mul,
    div_div, mul_assoc]

theorem summable {u : ℕ → ℤ} (hu : quiet u) : Summable (geometricTerm u 1) := by
  apply (summable_nat_add_iff 2).mp
  refine exp_summable.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hu.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < 1 by simp))] with n h
  rw [spaced, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  exact div_le_div_of_nonneg_right (le_of_lt h) (by positivity)

theorem asc_lower (n j : ℕ) (hn : 1 ≤ n) : 2^j ≤ (n+1).ascFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem remain (u : ℕ → ℤ) (n j : ℕ) :
    (u (n+(j+2)) : ℝ) / (n+1).ascFactorial (j+2) =
    (u (n+j+2) : ℝ) / (n+j+2 : ℕ) / (n+j+1 : ℕ) / (n+1).ascFactorial j := by
  rw [← add_assoc, Nat.ascFactorial_succ, Nat.ascFactorial_succ,
    show n+1+j = n+j+1 by omega, show n+1+(j+1) = n+j+2 by omega]
  simp only [Nat.cast_mul, div_div, mul_assoc]

theorem tail_bound {u : ℕ → ℤ} (hu : quiet u) :
    Tendsto (fun n : ℕ => geometricTail u 1 n - (u (n+1) : ℝ) / (n+1 : ℕ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := hu.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < ε/4 by rw [norm_zero]; positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  have ht := hasSum_geometricBlock u one_ne_zero (summable hu) n
  simp only [Int.cast_one, inv_one, one_pow, one_mul] at ht
  rw [dist_zero_right, ← ht.tsum_eq, ht.summable.tsum_eq_zero_add]
  simp only [zero_add, show (n+1).ascFactorial 1 = n+1 by simp [Nat.ascFactorial_succ], add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (ε/4)
  have hs := ((summable_nat_add_iff 1).mpr ht.summable).norm
  refine (norm_tsum_le_tsum_norm hs).trans_lt ((hs.tsum_le_tsum ?_ hg.summable).trans_lt ?_)
  · intro j
    rw [remain, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((n+1).ascFactorial j : ℝ))]
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hd : (2:ℝ)^j ≤ (n+1).ascFactorial j := by exact_mod_cast asc_lower n j hn'
    exact (div_le_div_of_nonneg_right (le_of_lt (hN (n+j) (by omega))) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
  · rw [hg.tsum_eq]
    norm_num
    linarith

end PrimeSigns
