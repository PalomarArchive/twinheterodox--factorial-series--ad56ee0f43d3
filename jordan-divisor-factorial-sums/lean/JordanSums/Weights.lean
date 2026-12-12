module

public import JordanSums.Zero

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem top (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (b₀ : Bool) (hk : 0 < k) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (hn : w b₀ k ≠ 0) :
    Irrational (∑ b, ∑ h ∈ range (k+1), series b h (w b h)) := by
  obtain ⟨D,a,hd,he⟩ := clear_all hm hw
  obtain ⟨M,hM,hb⟩ := bound_all hm hw
  obtain ⟨r,hr⟩ := choose_shift k hm (hw b₀ _ le_rfl) hn
  let u (b : Bool) (h j : ℕ) : ℝ := (w b h (r+(j+1)) : ℝ) / M
  have hu (b : Bool) (h : ℕ) (hh : h ≤ k) (j : ℕ) : ‖u b h j‖ ≤ 1 := by
    unfold u
    rw [norm_div, Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).mpr (hb b h hh _)
  have hlast : u b₀ k k ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr hr) hM.ne'
  have hs : HasSum (geometricTerm a 1) ((D : ℝ) * ∑ b, ∑ h ∈ range (k+1), series b h (w b h)) := by
    refine ((sum_formula hm hw).mul_left (D : ℝ)).congr_fun fun n => ?_
    simp only [geometricTerm, he, Int.cast_one, one_pow, one_mul]
    ring
  intro hrat
  have hi := geometricTail_integral a 1 (by
    rw [hs.tsum_eq]
    exact fun h => (Irrational.of_natCast_mul D h) hrat)
  refine obstruction (r := r) (b₀ := b₀) hk hm hu hlast (C := (D : ℝ)*M) (by positivity) ?_
  filter_upwards [hi] with n hnt
  intro hnr
  have hid : geometricTail a 1 n = ((D : ℝ)*M) * blocks k u n := by
    refine identity_blocks k n hs.summable hu fun j => ?_
    simp only [he,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun h hh => ?_
    have ht := hw b h (Nat.le_of_lt_succ (mem_range.mp hh))
    have hp : w b h (n+(j+1)) = w b h (r+(j+1)) := by
      rw [← ht.map_mod_nat (n+(j+1)), ← ht.map_mod_nat (r+(j+1)),
        (hnr.add_right (j+1) : (n+(j+1)) % m = (r+(j+1)) % m)]
    rw [hp]
    unfold u
    field_simp
  exact hid ▸ hnt


theorem irrational_combo (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (hn : ∃ b, ∃ h ≤ k, w b h ≠ 0) :
    Irrational (∑ b, ∑ h ∈ range (k+1), series b h (w b h)) := by
  induction k with
  | zero =>
    obtain ⟨b,h,hh,hn⟩ := hn
    obtain rfl : h = 0 := by omega
    exact Classical.byContradiction fun hr => hn (base_case m w hm hw hr b)
  | succ k ih =>
    by_cases he : ∀ b, w b (k+1) = 0
    · simp only [sum_range_succ (n := k+1), he, show ∀ b, series b (k+1) 0 = 0 by simp [series], add_zero]
      apply ih (fun b i hi => hw b i (by omega))
      obtain ⟨b,h,hh,hn⟩ := hn
      exact ⟨b,h,by have : h ≠ k+1 := fun e => hn (e ▸ he b); omega,hn⟩
    · push Not at he
      obtain ⟨b,hb⟩ := he
      exact top (k+1) m w b (by omega) hm hw hb

theorem irrational_weighted_series (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (hn : ∃ b, ∃ h ≤ k, w b h ≠ 0) :
    Irrational (∑' n : ℕ, (∑ b, ∑ h ∈ range (k+1), (w b h n : ℝ) * term b h n) / n.factorial) := by
  rw [(sum_formula hm hw).tsum_eq]
  exact irrational_combo k m w hm hw hn

theorem relation (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), series b h (w b h)) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, w b h = 0 := by
  have vanish (hh : ∀ b, ∀ h ≤ k, w b h = 0) :
      ∑ b, ∑ h ∈ range (k+1), series b h (w b h) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun h hmem => ?_
    simp [hh b h (Nat.le_of_lt_succ (mem_range.mp hmem)), series]
  constructor
  · intro H
    have hz : ∀ b, ∀ h ≤ k, w b h = 0 := by
      by_contra! hn
      apply (irrational_combo k m w hm hw hn).ne_rat (-c)
      rw [Rat.cast_neg]
      linarith
    exact ⟨by rw [vanish hz,add_zero] at H;exact Rat.cast_eq_zero.mp H, hz⟩
  · rintro ⟨rfl, hh⟩
    rw [vanish hh]; simp

end JordanSums
