module

public import MixedFactorial.Series

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem top (k m : ℕ) (w : ℕ → ℕ → ℚ) (hk : 0 < k) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (hn : w k ≠ 0) :
    Irrational (∑ h ∈ range (k+1), weighted h (w h)) := by
  obtain ⟨D,a,hd,he⟩ := clear_all hm hw
  obtain ⟨M,hM,hb⟩ := bound_all hm hw
  obtain ⟨r,hr⟩ := choose_shift k hm (hw _ le_rfl) hn
  let u (h j : ℕ) : ℝ := (w h (r+(j+1)) : ℝ) / M
  have hu (h : ℕ) (hh : h ≤ k) (j : ℕ) : ‖u h j‖ ≤ 1 := by
    unfold u
    rw [norm_div, Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).mpr (hb h hh _)
  have hlast : u k k ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr hr) hM.ne'
  have hs : HasSum (geometricTerm a 1) ((D : ℝ) * ∑ h ∈ range (k+1), weighted h (w h)) := by
    refine ((sum_formula hm hw).mul_left (D : ℝ)).congr_fun fun n => ?_
    simp only [geometricTerm, he, Int.cast_one, one_pow, one_mul]
    ring
  intro hrat
  have hi := geometricTail_integral a 1 (by
    rw [hs.tsum_eq]
    exact fun h => (Irrational.of_natCast_mul D h) hrat)
  refine obstruction (r := r) hk hm hu hlast (C := (D : ℝ)*M) (by positivity) ?_
  filter_upwards [hi] with n hnt
  intro hnr
  have hid : geometricTail a 1 n = ((D : ℝ)*M) * blocks k u n := by
    refine identity_blocks k n hs.summable hu fun j => ?_
    rw [he, mul_sum, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    have ht := hw h (Nat.le_of_lt_succ (mem_range.mp hh))
    have hp : w h (n+(j+1)) = w h (r+(j+1)) := by
      rw [← ht.map_mod_nat (n+(j+1)), ← ht.map_mod_nat (r+(j+1)),
        (hnr.add_right (j+1) : (n+(j+1)) % m = (r+(j+1)) % m)]
    rw [hp]
    unfold u
    field_simp
  exact hid ▸ hnt

theorem irrational_combo (k m : ℕ) (w : ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (hn : ∃ h ≤ k, w h ≠ 0) :
    Irrational (∑ h ∈ range (k+1), weighted h (w h)) := by
  induction k with
  | zero =>
    obtain ⟨h,hh,hn⟩ := hn
    obtain rfl : h = 0 := by omega
    simpa using PeriodicFactorial.irrational_weighted 0 m (w 0) hm (hw _ hh) hn
  | succ k ih =>
    by_cases he : w (k+1) = 0
    · rw [sum_range_succ, he, show weighted (k+1) 0 = 0 by simp [weighted], add_zero]
      apply ih (fun i hi => hw i (by omega))
      obtain ⟨h,hh,hn⟩ := hn
      exact ⟨h,by have : h ≠ k+1 := fun e => hn (e ▸ he); omega,hn⟩
    · exact top (k+1) m w (by omega) hm hw he

theorem irrational_weighted_series (k m : ℕ) (w : ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (hn : ∃ h ≤ k, w h ≠ 0) :
    Irrational (∑' n : ℕ, (∑ h ∈ range (k+1), (w h n : ℝ) * σ h n) / n.factorial) := by
  rw [(sum_formula hm hw).tsum_eq]
  exact irrational_combo k m w hm hw hn

theorem relation (k m : ℕ) (w : ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ h ≤ k, Function.Periodic (w h) m) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), weighted h (w h)) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, w h = 0 := by
  have vanish (hh : ∀ h ≤ k, w h = 0) : ∑ h ∈ range (k+1), weighted h (w h) = 0 := by
    refine sum_eq_zero fun h hmem => ?_
    simp [hh h (Nat.le_of_lt_succ (mem_range.mp hmem)), weighted]
  constructor
  · intro H
    have hz : ∀ h ≤ k, w h = 0 := by
      by_contra! hn
      apply (irrational_combo k m w hm hw hn).ne_rat (-c)
      rw [Rat.cast_neg]
      linarith
    exact ⟨by simpa [vanish hz] using H, hz⟩
  · rintro ⟨rfl, hh⟩
    simp [vanish hh]

end MixedFactorial
