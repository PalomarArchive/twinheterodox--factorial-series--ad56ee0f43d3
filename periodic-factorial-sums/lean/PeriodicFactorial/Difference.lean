module

public import PeriodicFactorial.Grid

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open Erdos252 Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k : ℕ}

def delta (m : ℕ) (i : Fin k) : ℝ := (step k m : ℝ) * (k + 2 : ℝ) ^ i.val

theorem affine_slope (m : ℕ) (e : GridVertex k) :
    (slope m e : ℝ) = origin k m + ∑ i : Fin k, delta m i * (e i).val := by
  rw [slope, gridIndex]
  push_cast
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by unfold delta; ring

theorem affine_shift (m j : ℕ) (e : GridVertex k) :
    (shift m e j : ℝ) = ((j : ℝ) + 1) * origin k m +
      ∑ i : Fin k, ((j : ℝ) - i.val) * delta m i * (e i).val := by
  have hs : (shift m e j : ℝ) + offset m e = ((j : ℝ) + 1) * slope m e := by
    exact_mod_cast shift_eq m e j
  rw [← add_left_inj (offset m e : ℝ), hs, affine_slope, mul_add, add_assoc, add_right_inj]
  unfold offset gridWeightedIndex
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold delta; ring

theorem cancellation (m : ℕ) {j i : ℕ} (hj : j < k) (hi : i < k) (g : ℕ → ℝ) :
    (∑ e : GridVertex k, (gridWeight k e : ℝ) *
      ((slope m e : ℝ) ^ (i+1) * g (shift m e j))) = 0 := by
  have h := cube_core (order := k+1) (ell := i+1) (by omega)
    (delta (k := k) m) (fun a => ((j : ℝ) - a.val) * delta m a)
    ⟨j, hj⟩ (by simp) (fun x => g ⌊x⌋₊) (origin k m) (((j : ℝ)+1)*origin k m)
  simp only [← affine_slope, ← affine_shift, Nat.floor_natCast] at h
  exact h

end PeriodicFactorial
