module

public import PeriodicFactorial.Grid
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m N r : ℕ}

def idx {k : ℕ} (m N : ℕ) (e : Point k) := (N - offset m e) / slope m e

structure Aligned (k m r N : ℕ) : Prop where
  residue : N ≡ r [MOD m]
  square : ∀ e : Point k, N ≡ offset m e [MOD (slope m e)^2]

theorem progression (k r : ℕ) (hm : 0 < m) :
    ∃ Q A : ℕ, 0 < Q ∧ ∀ t : ℕ, Aligned k m r (Q*t+A) := by
  classical
  let P := ∏ e : Point k, slope m e ^ 2
  have hp : 0 < P := prod_pos fun e _ => pow_pos (slope_pos _ _) _
  have hc : m.Coprime P :=
    Nat.Coprime.prod_right fun e _ =>
      ((cop_step m e).symm.coprime_dvd_left (period_dvd k m)).pow_right _
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset (offset m : Point k → ℕ)
    (fun e => slope m e ^ 2) univ (fun e _ => (pow_pos (slope_pos _ _) _).ne')
    (fun _ _ _ _ h => ((slope_pairwise m h).pow_left _).pow_right _)
  obtain ⟨A, ha, ha'⟩ := Nat.chineseRemainder hc r b
  refine ⟨m*P, A, Nat.mul_pos hm hp, fun t => ?_⟩
  have h : m*P*t+A ≡ A [MOD m*P] := by simp [Nat.ModEq]
  refine ⟨(h.of_dvd (dvd_mul_right _ _)).trans ha, fun e => ?_⟩
  have hpe : slope m e ^ 2 ∣ P := dvd_prod_of_mem _ (mem_univ e)
  exact (((h.of_dvd (dvd_mul_left _ _)).trans ha').of_dvd hpe).trans (hb e (mem_univ e))

theorem factored (ha : Aligned k m r N) (e : Point k) (he : offset m e ≤ N) :
    slope m e * idx m N e + offset m e = N := by
  have hd := (dvd_pow_self _ two_ne_zero).trans (ha.square e).symm.dvd'
  rw [idx, Nat.mul_div_cancel' hd, Nat.sub_add_cancel he]

theorem factor_shift (ha : Aligned k m r N) (e : Point k) (he : offset m e ≤ N) (j : ℕ) :
    slope m e * (idx m N e + (j+1)) = N + shift m e j := by
  rw [Nat.mul_add, Nat.mul_comm _ (j+1), ← shift_eq]
  have := factored ha e he
  omega

theorem idx_mod (ha : Aligned k m r N) (e : Point k) (he : offset m e ≤ N) :
    idx m N e ≡ r [MOD m] := by
  have hc := ((slope_mod m e).mul_right (idx m N e)).add
    (show offset m e ≡ 0 [MOD step k m] from Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  rw [factored ha e he, one_mul, Nat.add_zero] at hc
  exact (hc.symm.of_dvd (period_dvd k m)).trans ha.residue

theorem cop_idx (ha : Aligned k m r N) (e : Point k) {j : ℕ} (hj : j ≤ k) :
    (slope m e).Coprime (idx m N e + (j+1)) := by
  have hd : slope m e ∣ idx m N e := Nat.dvd_div_of_mul_dvd
    (by simpa only [sq] using (ha.square e).symm.dvd')
  exact (Nat.coprime_add_iff_right hd).mpr
    ((cop_step m e).coprime_dvd_right (small_dvd j.succ_pos (by omega)))

theorem idx_limit (m : ℕ) (e : Point k) :
    Tendsto (fun N => idx m N e) atTop atTop :=
  (Nat.tendsto_div_const_atTop (slope_pos m e).ne').comp (tendsto_sub_atTop_nat _)

end PeriodicFactorial
