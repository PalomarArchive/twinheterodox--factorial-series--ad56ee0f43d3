module

public import DigitGrid

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid Filter Finset
open scoped Topology ArithmeticFunction.sigma

/- A spacing divisible by the period, every nonzero index difference
   and all the depths. The extra factorial factors simplify isolation. -/
def step (k m : ℕ) := m * (cap k + k + 2).factorial
def origin (k m : ℕ) := 1 + step k m * (k * cap k)
def slope {k : ℕ} (m : ℕ) (e : Point k) := origin k m + step k m * encode k e
def offset {k : ℕ} (m : ℕ) (e : Point k) := step k m * moment k e
def shift {k : ℕ} (m : ℕ) (e : Point k) (j : ℕ) := (j+1) * slope m e - offset m e

variable {k m : ℕ}

theorem period_dvd (k m : ℕ) : m ∣ step k m := dvd_mul_right _ _

theorem depth_lt (k : ℕ) (hm : 0 < m) : k + 1 < step k m :=
  lt_of_lt_of_le (show k + 1 < cap k + k + 2 by omega)
    ((Nat.self_le_factorial _).trans (Nat.le_mul_of_pos_left _ hm))

theorem small_dvd {i : ℕ} (hi : 0 < i) (hb : i ≤ cap k + k + 2) :
    i ∣ step k m := dvd_mul_of_dvd_right (Nat.dvd_factorial hi hb) m

theorem slope_pos (m : ℕ) (e : Point k) : 0 < slope m e := by
  unfold slope origin; omega

theorem cop_step (m : ℕ) (e : Point k) : (slope m e).Coprime (step k m) := by
  simp only [slope, origin, Nat.coprime_add_mul_left_left, Nat.coprime_one_left_eq_true]

theorem slope_mod (m : ℕ) (e : Point k) : slope m e ≡ 1 [MOD step k m] := by
  simp [slope, origin, Nat.ModEq, Nat.add_mod]

private theorem ordered_cop (m : ℕ) {e f : Point k} (h : encode k e < encode k f) :
    (slope m e).Coprime (slope m f) := by
  let d := encode k f - encode k e
  have hd : d ∣ step k m := small_dvd (Nat.sub_pos_of_lt h)
    ((Nat.sub_le _ _).trans ((encode_le k f).trans (by omega)))
  have heq : slope m f = slope m e + step k m * d := by
    unfold slope
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le h.le]
  rw [heq, Nat.coprime_self_add_right]
  exact (cop_step m e).mul_right ((cop_step m e).coprime_dvd_right hd)

theorem slope_pairwise (m : ℕ) {e f : Point k} (hne : e ≠ f) :
    (slope m e).Coprime (slope m f) := by
  rcases lt_or_gt_of_ne ((encode_inj k).ne hne) with h|h
  · exact ordered_cop m h
  · exact (ordered_cop m h).symm

theorem offset_lt (m : ℕ) (e : Point k) : offset m e < slope m e := by
  have h := Nat.mul_le_mul_left (step k m) ((moment_le k e).trans
    (Nat.mul_le_mul_left k (encode_le k e)))
  unfold offset slope origin; omega

theorem shift_eq (m : ℕ) (e : Point k) (j : ℕ) :
    shift m e j + offset m e = (j+1) * slope m e :=
  Nat.sub_add_cancel ((offset_lt m e).le.trans (Nat.le_mul_of_pos_left _ j.succ_pos))

theorem shift_pos (m : ℕ) (e : Point k) (j : ℕ) : 0 < shift m e j :=
  Nat.sub_pos_of_lt ((offset_lt m e).trans_le (Nat.le_mul_of_pos_left _ j.succ_pos))

theorem shift_mod (m : ℕ) (e : Point k) (j : ℕ) :
    shift m e j ≡ j+1 [MOD step k m] := by
  have hz : offset m e ≡ 0 [MOD step k m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have h := (hz.add_left (shift m e j)).symm.trans
    ((shift_eq m e j) ▸ (show (j+1)*slope m e ≡ (j+1)*1 [MOD step k m] from
      (slope_mod m e).mul_left _))
  simpa using h

theorem unique_shift (hm : 0 < m) (e : Point k) {j : ℕ} (hj : j ≤ k)
    (h : shift m e j = shift m (basePoint k) k) : e = basePoint k ∧ j = k := by
  have he := shift_mod m e j
  rw [h] at he
  have hd := depth_lt k hm
  have hjk := (he.symm.trans (shift_mod m (basePoint k) k)).eq_of_lt_of_lt (by omega) hd
  obtain rfl : j = k := by omega
  refine ⟨encode_inj _ ?_, rfl⟩
  have ht := shift_eq m e j
  rw [h] at ht
  have h0 : shift m (basePoint j) j = (j+1)*origin j m := by
    simp [shift, slope, offset, basePoint, encode, moment]
  rw [h0, slope, Nat.mul_add, Nat.add_left_cancel_iff, offset, mul_left_comm] at ht
  have heq := Nat.eq_of_mul_eq_mul_left (show 0 < step j m by omega) ht
  rw [encode_zero]
  have := moment_le j e
  nlinarith

end PeriodicFactorial
