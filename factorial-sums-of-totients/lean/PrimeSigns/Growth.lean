module

public import PrimeSigns.Criterion
public import PrimeSigns.Defs

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {c h : ℕ → ℤ}

def pert (c h : ℕ → ℤ) (n : ℕ) := F c n + if n = 0 then 0 else h n

theorem formula (c : ℕ → ℤ) (n : ℕ) : (F c n : ℝ) = n * B c n := by
  simp only [F,B,Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne' :
    (d : ℝ) ≠ 0)]
  ring

theorem bounded (hc : sublinear c) : ∃ C : ℝ, ∀ n : ℕ, ‖(c n : ℝ)/n‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.norm.bddAbove_range
  exact ⟨C,fun n => hC (Set.mem_range_self n)⟩

theorem growth (hc : sublinear c) : Tendsto (fun n : ℕ => B c n / n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded hc
  have hl := (tendsto_phase_div_nat 0).const_mul C
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine (sum_le_sum (fun d (_ : d ∈ n.divisors) => hC d)).trans ?_
  simp [phase,ArithmeticFunction.sigma_apply,mul_comm]

theorem close (c : ℕ → ℤ) (hh : sublinear h) : near (pert c h) (B c) := by
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pert, ite_eq_right hn.ne', Int.cast_add, formula, add_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  ring

theorem decay {u : ℕ → ℤ} {b : ℕ → ℝ} (h : near u b)
    (hb : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0)) : quiet u := by
  have hh := (h.div_atTop tendsto_natCast_atTop_atTop).add hb
  rw [zero_add] at hh
  have hl : Tendsto (fun n : ℕ => (u n : ℝ) / n / n) atTop (𝓝 0) := by
    simpa only [sub_div, sub_add_cancel] using hh
  have ht := (hl.comp (tendsto_add_atTop_nat 2)).mul
    (tendsto_const_nhds (x := (1 : ℝ)) |>.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  rw [zero_mul] at ht
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply]
  push_cast
  field_simp
  ring

theorem pert_quiet (hc : sublinear c) (hh : sublinear h) : quiet (pert c h) :=
  decay (close c hh) (growth hc)

theorem as_sum (c h : ℕ → ℤ) : factorialSum (fun n => (F c n : ℝ) + h n) =
    ∑' n, geometricTerm (pert c h) 1 n := by
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0 <;> simp [pert, hn, F, geometricTerm]

end PrimeSigns
