module

public import PeriodicFactorial.Grid
public import Line

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k : ℕ}

def delta (m : ℕ) (i : Fin k) : ℝ := (step k m : ℝ) * (k + 2 : ℝ) ^ i.val

theorem affine_slope (m : ℕ) (e : Point k) :
    (slope m e : ℝ) = origin k m + ∑ i : Fin k, delta m i * (e i).val := by
  rw [slope, encode]
  push_cast
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by unfold delta; ring

theorem affine_shift (m j : ℕ) (e : Point k) :
    (shift m e j : ℝ) = ((j : ℝ) + 1) * origin k m +
      ∑ i : Fin k, ((j : ℝ) - i.val) * delta m i * (e i).val := by
  have hs : (shift m e j : ℝ) + offset m e = ((j : ℝ) + 1) * slope m e := by
    exact_mod_cast shift_eq m e j
  rw [← add_left_inj (offset m e : ℝ), hs, affine_slope, mul_add, add_assoc, add_right_inj]
  unfold offset moment
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold delta; ring

theorem cancellation (m : ℕ) {j i : ℕ} (hj : j < k) (hi : i < k) (g : ℕ → ℝ) :
    (∑ e : Point k, (weight k e : ℝ) *
      ((slope m e : ℝ) ^ (i+1) * g (shift m e j))) = 0 := by
  have h := DigitGrid.cancel (d:=i+1) (⟨j,hj⟩ : Fin k) (by omega) (delta m)
    (fun a => ((j : ℝ) - a.val) * delta m a) (by simp)
    (origin k m) (((j : ℝ)+1)*origin k m) (fun x => g ⌊x⌋₊)
  simpa only [← affine_slope, ← affine_shift, Nat.floor_natCast] using h

end PeriodicFactorial
