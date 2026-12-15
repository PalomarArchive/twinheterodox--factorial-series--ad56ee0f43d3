module
public import Envelope

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Nat Filter
open scoped Topology ArithmeticFunction.sigma

def row (k n : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j * (σ k (n+(j+1)) : ℝ) / (n+1).ascFactorial (j+1)

def series (k : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j, row k n u j

def polynomialRow (k n : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), u j * (stirlingSecond i j : ℝ) *
    (σ k (n+(j+1)) : ℝ) / (n+(j+1):ℕ)^(i+1)

def polynomialPart (k : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), ∑ i ∈ range (k+1), u j * (stirlingSecond i j : ℝ) *
    (σ k (n+(j+1)) : ℝ) / (n+(j+1):ℕ)^(i+1)

theorem row_summable (k n : ℕ) (u : ℕ → ℝ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    Summable (row k n u) := by
  refine (((summable_nat_add_iff (n+1)).mpr (sigma_series k)).mul_left (n.factorial:ℝ)).of_norm_bounded
    fun j => ?_
  rw [row, norm_div, norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (σ k (n+(j+1)) : ℝ)),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (n+1).ascFactorial (j+1)),
    show j+(n+1) = n+(j+1) by omega, ← factorial_mul_ascFactorial, Nat.cast_mul,
    ← div_div, mul_div_assoc', mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hu j)) (by positivity)

theorem row_difference (k : ℕ) (w : ℕ → ℕ → ℝ) (n j : ℕ) :
    error k w n j = ((n+1:ℕ):ℝ) * (row k n (w n) j - polynomialRow k n (w n) j) := by
  let x := n+(j+1)
  have h : polynomialRow k n (w n) j = w n j * (σ k x : ℝ) *
      ∑ i ∈ range (k+1), (stirlingSecond i j : ℝ) / (x : ℝ)^(i+1) := by
    rw [polynomialRow,mul_sum]
    exact sum_congr rfl fun i _ => by unfold x; ring
  rw [h,row,div_eq_mul_one_div (w n j * _), expansion n j (k+1), Nat.add_assoc n j 1,
    mul_add, add_sub_cancel_left, error, normalized, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The weights may vary with the starting point as well as the depth. -/
theorem weighted_estimate (k : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ n j, ‖w n j‖ ≤ 1) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * (series k (w n) n - polynomialPart k (w n) n)) atTop (𝓝 0) := by
  refine (error_limit k w hw).congr fun n => ?_
  have hp : HasSum (polynomialRow k n (w n)) (polynomialPart k (w n) n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [polynomialRow]
    refine sum_eq_zero fun i hi => ?_
    have hil : i < j := by simp only [mem_range] at hi hj; omega
    simp [stirlingSecond_eq_zero_of_lt hil]
  have h := (((row_summable k n (w n) (hw n)).hasSum.sub hp).mul_left ((n+1:ℕ):ℝ))
  simpa only [Nat.cast_add,Nat.cast_one,series] using
    (h.congr_fun (f := _) (g := error k w n) (row_difference k w n)).tsum_eq

end FactorialTail
