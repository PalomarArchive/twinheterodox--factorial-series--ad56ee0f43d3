module

public import Sigma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Nat

def residual (n j k : ℕ) : ℝ :=
  ∑ r ∈ range (j+1), (stirlingSecond k r : ℝ) / (n+1).ascFactorial (j+1-r)

theorem advance (n j k : ℕ) :
    ((n+j+1 : ℕ) : ℝ) * residual n j k = stirlingSecond k j + residual n j (k+1) := by
  let D (r : ℕ) := ((n+1).ascFactorial (j+1-r) : ℝ)
  let f (r : ℕ) := (stirlingSecond k r : ℝ)
  have step (r : ℕ) (hr : r ≤ j) :
      ((n+j+1 : ℕ) : ℝ) * (f r / D r) = r * f r / D r + f r / D (r+1) := by
    have h : D r = ((n+1+(j-r) : ℕ) : ℝ) * D (r+1) := by
      unfold D
      rw [show j+1-r = (j-r)+1 by omega, show j+1-(r+1) = j-r by omega,
        ascFactorial_succ,Nat.cast_mul]
    rw [show n+j+1 = r + (n+1+(j-r)) by omega, Nat.cast_add, add_mul, ← mul_div_assoc, h]
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity : ((n+1+(j-r):ℕ):ℝ) ≠ 0)]
  have next : residual n j (k+1) =
      (∑ r ∈ range (j+1), r * f r / D r) + ∑ r ∈ range j, f r / D (r+1) := by
    unfold residual
    rw [sum_range_succ', sum_range_succ' (fun r => (r:ℝ) * f r / D r)]
    simp only [stirlingSecond_succ_zero, Nat.cast_zero,zero_mul,zero_div,add_zero,
      ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [stirlingSecond_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_div,f,D]
  rw [next, residual, mul_sum]
  calc
    _ = ∑ r ∈ range (j+1), ((r:ℝ) * f r / D r + f r / D (r+1)) :=
      sum_congr rfl fun r hr => step r (le_of_lt_succ (mem_range.mp hr))
    _ = _ := by
      rw [sum_add_distrib, sum_range_succ (fun r => f r / D (r+1))]
      simp only [D,Nat.sub_self,ascFactorial_zero, Nat.cast_one, div_one,f]
      ring

theorem expansion (n j k : ℕ) :
    1 / ((n+1).ascFactorial (j+1) : ℝ) =
    (∑ i ∈ range k, (stirlingSecond i j : ℝ) / (n+j+1:ℕ)^(i+1)) +
      residual n j k / (n+j+1:ℕ)^k := by
  induction k with
  | zero =>
    simp [residual, sum_range_succ']
  | succ k ih =>
    rw [ih, sum_range_succ,add_assoc (G := ℝ),← add_div,← advance,pow_succ]
    have h : ((n+j+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp

end FactorialTail
