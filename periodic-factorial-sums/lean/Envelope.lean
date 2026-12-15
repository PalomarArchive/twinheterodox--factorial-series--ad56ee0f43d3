module
public import StirlingTail
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Nat Filter
open scoped Topology ArithmeticFunction.sigma

def amplitude (k : ℕ) : ℝ := ∑ r ∈ range (k+1), (stirlingSecond k r : ℝ) * 2^r

theorem asc_floor (n m : ℕ) (hn : 1 ≤ n) : 2^m ≤ (n+1).ascFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem scaled_bound (n j k : ℕ) (hn : 1 ≤ n) :
    ‖((n+1:ℕ):ℝ) * residual n j k‖ ≤ amplitude k * (1/2)^j := by
  rw [Real.norm_of_nonneg (by unfold residual; positivity), residual,mul_sum]
  have clamp : (∑ r ∈ range (j+1), (stirlingSecond k r : ℝ) * 2^r) ≤ amplitude k := by
    by_cases h : j ≤ k
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    · exact le_of_eq (sum_subset (range_mono (by omega)) (fun r _ hr => by
        simp only [mem_range] at hr
        rw [stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero,zero_mul])).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right clamp (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hrj := le_of_lt_succ (mem_range.mp hr)
  have hd : ((n+1:ℕ) : ℝ) * (2:ℝ)^(j-r) ≤ ((n+1).ascFactorial (j+1-r) : ℝ) := by
    rw [show j+1-r = (j-r)+1 by omega,ascFactorial_succ]
    exact_mod_cast Nat.mul_le_mul (Nat.le_add_right (n+1) (j-r)) (asc_floor n (j-r) hn)
  have ht : (2:ℝ)^r * (1/2)^j = 1/2^(j-r) := by
    conv => lhs; rhs; arg 2; rw [← Nat.add_sub_of_le hrj]
    rw [pow_add,one_div, inv_pow,inv_pow]
    field_simp
  rw [mul_assoc,ht,← mul_div_assoc,mul_one_div]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq ?_
  rw [mul_div_mul_left _ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]

def error (k : ℕ) (w : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ :=
  w n j * (((n+1:ℕ):ℝ) * residual n j (k+1)) *
    (normalized k (n+(j+1)) / (n+(j+1):ℕ))

theorem error_limit (k : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ n j, ‖w n j‖ ≤ 1) :
    Tendsto (fun n => ∑' j, error k w n j) atTop (𝓝 0) := by
  let b (j : ℕ) := amplitude (k+1) * (1/2)^j
  have hs : Summable b :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hb (n j : ℕ) (hn : 1 ≤ n) : ‖error k w n j‖ ≤ b j *
      ‖normalized k (n+(j+1)) / (n+(j+1):ℕ)‖ := by
    rw [error,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (hw n j)).trans
      (scaled_bound n j (k+1) hn)) (norm_nonneg _)
  have h0 (j : ℕ) : Tendsto (fun n => error k w n j) atTop (𝓝 0) := by
    have hh := (((normalized_decay k).comp (tendsto_add_atTop_nat (j+1))).norm).const_mul (b j)
    rw [norm_zero,mul_zero] at hh
    exact squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn => hb n j hn) hh
  have hu : ∀ᶠ n in atTop, ∀ j, ‖error k w n j‖ ≤ b j := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((normalized_decay k).norm.eventually
      (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1)))
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with n hn hn' j
    have hj : 0 ≤ b j := by unfold b amplitude; positivity
    exact (hb n j hn).trans (mul_le_of_le_one_right hj (hN (n+(j+1)) (by omega)).le)
  simpa using (tendsto_tsum_of_dominated_convergence (f := error k w)
    (g := fun _ => (0:ℝ)) hs h0 hu)

end FactorialTail
