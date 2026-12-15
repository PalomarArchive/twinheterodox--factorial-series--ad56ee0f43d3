module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Filter
open scoped Topology

/-- Count small divisors directly and large divisors by their complementary factors. -/
theorem split_bound (n k : ℕ) (hk : 0 < k) :
    #n.divisors ≤ k + (n/k+1) := by
  have hs : n.divisors ⊆ range k ∪ (range (n/k+1)).image (fun d => n/d) := by
    intro d hd
    by_cases hdk : d < k
    · exact mem_union_left _ (mem_range.mpr hdk)
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
    exact mem_union_right _ (mem_image.mpr ⟨n/d,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_left (le_of_not_gt hdk) hk)),Nat.div_div_self h h0⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_range k).le (card_image_le.trans (card_range _).le)))

theorem divisor_density :
    Tendsto (fun n : ℕ => (#n.divisors : ℝ) / n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have h := tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+2)
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds (half_pos hε))] with n hn hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hu : (#n.divisors : ℝ) ≤ (k+1:ℕ) + (↑(n/(k+1) : ℕ) + (1:ℝ)) := by
    exact_mod_cast split_bound n (k+1) (by omega)
  have hb : (↑(n/(k+1) : ℕ) : ℝ) ≤ (n:ℝ) / (k+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_div_le (m := n) (n := k+1) (α := ℝ))
  rw [Nat.cast_add, Nat.cast_one] at hu
  calc
    _ ≤ ((k:ℝ)+2 + n/(k+1:ℝ)) / n := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = ((k:ℝ)+2) / n + 1 / (k+1:ℝ) := by field_simp
    _ < ε := by linarith

end FactorialTail
