module

public import PeriodicFactorial.Series

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open Erdos252 Filter Finset Erdos252.Generalizations
open scoped Topology ArithmeticFunction.sigma

/-- All residues are allowed, with arbitrary signs and arbitrary rational denominators. -/
theorem irrational_weighted (k m : ℕ) (w : ℕ → ℚ) (hm : 0 < m)
    (hw : Function.Periodic w m) (hn : w ≠ 0) : Irrational (weighted k w) := by
  obtain ⟨D, a, hd, he⟩ := clear k hm hw
  obtain ⟨M, hM, hb⟩ := bounded hm hw
  obtain ⟨r, hr⟩ := choose_shift k hm hw hn
  let u (j : ℕ) : ℝ := (w (r+(j+1)) : ℝ) / M
  have hu (j : ℕ) : ‖u j‖ ≤ 1 := by
    unfold u
    rw [norm_div, Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).mpr (hb _)
  have hlast : u k ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr hr) hM.ne'
  have hs : HasSum (geometricTerm a 1) ((D : ℝ) * weighted k w) := by
    refine ((convergence k m w hm hw).hasSum.mul_left (D : ℝ)).congr_fun fun n => ?_
    simp only [geometricTerm, he, Int.cast_one, one_pow, one_mul]
    ring
  intro hrat
  have hi := geometricTail_integral a 1 (by
    rw [hs.tsum_eq]
    exact fun h => (Irrational.of_natCast_mul D h) hrat)
  refine block_obstruction (r := r) hm hu hlast (C := (D : ℝ)*M) (by positivity) ?_
  filter_upwards [hi] with n hnt
  intro hnr
  have hid : geometricTail a 1 n = ((D : ℝ)*M) * weightedBlockTail k u n := by
    refine block_identity k n hs.summable fun j => ?_
    have hp : w (n+(j+1)) = w (r+(j+1)) := by
      rw [← hw.map_mod_nat (n+(j+1)), ← hw.map_mod_nat (r+(j+1)),
        (hnr.add_right (j+1) : (n+(j+1)) % m = (r+(j+1)) % m)]
    rw [he, hp]
    unfold u
    field_simp
  exact hid ▸ hnt

end PeriodicFactorial
