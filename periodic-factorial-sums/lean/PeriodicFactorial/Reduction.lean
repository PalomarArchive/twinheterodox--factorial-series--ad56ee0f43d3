module

public import PeriodicFactorial.Difference
public import PeriodicFactorial.Progression
public import PeriodicFactorial.ThirdParty.FactorialWeights

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open Erdos252 Filter Finset Erdos252.Generalizations
open scoped Topology ArithmeticFunction.sigma

variable {k m N r : ℕ}

def coeff (m : ℕ) (w : ℕ → ℝ) (e : GridVertex k) (j : ℕ) : ℝ :=
  (gridWeight k e : ℝ) * (slope m e : ℝ) ^ (k+1) * w j * Nat.stirlingSecond k j

def reduced (k m : ℕ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e : GridVertex k, ∑ j ∈ range (k+1),
    coeff m w e j * (phase k (N + shift m e j) / (N + shift m e j : ℕ))

def raw (k m : ℕ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e : GridVertex k, ∑ j ∈ range (k+1),
    coeff m w e j * phase k (N + shift m e j)

def combine (k m : ℕ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e : GridVertex k, (gridWeight k e : ℝ) * (σ k (slope m e) : ℝ) * f (idx m N e)

def core (k m : ℕ) (w : ℕ → ℝ) (N j i : ℕ) (e : GridVertex k) : ℝ :=
  (gridWeight k e : ℝ) * ((slope m e : ℝ) ^ (i+1) *
    (w j * Nat.stirlingSecond i j * (σ k (N + shift m e j) : ℝ) /
      (N + shift m e j : ℕ) ^ (i+1)))

theorem early (m N j : ℕ) (w : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    ∑ e, core k m w N j i e = 0 := by
  by_cases hj : i < j
  · simp [core, Nat.stirlingSecond_eq_zero_of_lt hj]
  · exact cancellation m (by omega : j < k) hi
      (fun s => w j * Nat.stirlingSecond i j * (σ k (N+s) : ℝ) / (N+s : ℕ) ^ (i+1))

theorem order_sum (k m N j : ℕ) (w : ℕ → ℝ) :
    (∑ e, ∑ i ∈ range (k+1), core k m w N j i e) =
      ∑ e : GridVertex k, coeff m w e j * (phase k (N + shift m e j) / (N + shift m e j : ℕ)) := by
  rw [sum_comm, sum_range_succ, sum_eq_zero (fun i hi => early m N j w (mem_range.mp hi)), zero_add]
  refine sum_congr rfl fun e _ => ?_
  unfold core coeff phase
  rw [pow_succ (↑(N + shift m e j) : ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem scaled_row (ha : Aligned k m r N) (w : ℕ → ℝ) (e : GridVertex k) (he : offset m e ≤ N)
    {j : ℕ} (hj : j ≤ k) (i : ℕ) :
    (gridWeight k e : ℝ) * (σ k (slope m e) : ℝ) *
      (w j * (Nat.stirlingSecond i j : ℝ) * (σ k (idx m N e + (j+1)) : ℝ) /
        (idx m N e + (j+1) : ℕ) ^ (i+1)) = core k m w N j i e := by
  have hp : (slope m e : ℝ) ≠ 0 := by exact_mod_cast (slope_pos m e).ne'
  rw [core, ← factor_shift ha e he j, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (cop_idx ha e hj), Nat.cast_mul, Nat.cast_mul, mul_pow]
  rw [← mul_div_assoc ((slope m e : ℝ) ^ (i+1)), mul_div_mul_left _ _ (pow_ne_zero _ hp)]
  ring

theorem reduction (ha : Aligned k m r N) (w : ℕ → ℝ) (he : ∀ e : GridVertex k, offset m e ≤ N) :
    combine k m (weightedExpansion k w) N = reduced k m w N := by
  unfold combine weightedExpansion reduced
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := range (k+1))]
  refine sum_congr rfl fun j hj => ?_
  rw [← order_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ =>
    scaled_row ha w e (he e) (Nat.le_of_lt_succ (mem_range.mp hj)) i

end PeriodicFactorial
