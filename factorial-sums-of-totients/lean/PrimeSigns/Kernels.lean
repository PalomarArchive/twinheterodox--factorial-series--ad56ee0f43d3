module

public import PrimeSigns.Algebra

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

def slot (c : ℕ → ℤ) (n d : ℕ) : ℝ :=
  if d ∈ n.divisors then ((n/d : ℕ) : ℝ) * c d / n.factorial else 0

theorem row (c : ℕ → ℤ) (n : ℕ) : HasSum (slot c n) (ft (fun i => F c i) n) := by
  have hs : HasSum (slot c n) (∑ d ∈ n.divisors,slot c n d) :=
    hasSum_sum_of_ne_finset_zero (fun d hd => by simp [slot,hd])
  convert hs using 1
  by_cases hn : n = 0
  · simp [ft,hn]
  · simp only [ft,ite_eq_right hn,F,Int.cast_sum, Int.cast_mul, Int.cast_natCast,sum_div]
    exact sum_congr rfl fun d hd => by rw [slot,ite_eq_left hd]

def limited (c : ℕ → ℤ) := ∃ C : ℝ, ∀ n : ℕ, ‖(c n : ℝ)/n‖ ≤ C

theorem growth_limit {c : ℕ → ℤ} (hc : limited c) : Tendsto (fun n : ℕ => B c n / n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc
  have hl := (tendsto_phase_div_nat 0).const_mul C
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine (sum_le_sum (fun d (_ : d ∈ n.divisors) => hC d)).trans ?_
  simp [phase,ArithmeticFunction.sigma_apply,mul_comm]

theorem slots {c : ℕ → ℤ} (hc : limited c) : Summable (Function.uncurry (slot c)) := by
  let g (n : ℕ) := |c n|
  have hg : limited g := by
    obtain ⟨C,hC⟩ := hc
    exact ⟨C,fun n => by simpa [g,Real.norm_eq_abs,abs_div] using hC n⟩
  have hsg : Summable (ft fun n => F g n) := by
    have hl := summable (decay (close g sublinear_zero) (growth_limit hg))
    refine hl.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [geometricTerm,pert,ft,hn,F]
  have hp : 0 ≤ Function.uncurry (slot g) := by
    rintro ⟨n,d⟩
    change 0 ≤ slot g n d
    unfold slot g
    split <;> positivity
  have h : Summable (Function.uncurry (slot g)) := by
    rw [summable_prod_of_nonneg hp]
    exact ⟨fun n => (row g n).summable,
      hsg.congr fun n => (row g n).tsum_eq.symm⟩
  refine h.of_norm_bounded ?_
  rintro ⟨n,d⟩
  change ‖slot c n d‖ ≤ slot g n d
  simp [slot,g,apply_ite (fun x : ℝ => ‖x‖),norm_div,norm_mul]

theorem column {c : ℕ → ℤ} (hc : limited c) (d : ℕ) :
    HasSum (fun n => slot c n d) (if d = 0 then 0 else (c d : ℝ) * K d) := by
  by_cases hd : d = 0
  · simp [hd,slot]
  have hi : Function.Injective (fun j => d*j) := fun _ _ => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
  have hg : ∀ n ∉ Set.range (fun j => d*j), slot c n d = 0 := by
    intro n hn
    have hh : d ∉ n.divisors := fun h => by
      obtain ⟨j,hj⟩ := Nat.dvd_of_mem_divisors h
      exact hn ⟨j,hj.symm⟩
    simp [slot,hh]
  have ht : Summable (fun n => slot c n d) := (slots hc).prod_symm.prod_factor d
  have he (j : ℕ) : slot c (d*j) d = (c d : ℝ) * (j / ((d*j).factorial : ℝ)) := by
    by_cases hj : j = 0
    · simp [slot,hj]
    rw [slot,ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero hd hj⟩),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    ring
  rw [ite_eq_right hd,K,← tsum_mul_left]
  have hs := (hi.hasSum_iff hg).mpr ht.hasSum
  simp only [Function.comp_def,he] at hs
  rw [hs.tsum_eq]
  exact ht.hasSum

theorem collect_limited (c : ℕ → ℤ) (hc : limited c) :
    HasSum (fun d => if d = 0 then 0 else (c d : ℝ) * K d)
      (factorialSum fun n => F c n) := by
  have hs := slots hc
  have hr := hs.hasSum.prod_fiberwise (row c)
  have hl := hr.tsum_eq.symm
  have hh := hs.prod_symm.hasSum.prod_fiberwise (column hc)
  rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (Function.uncurry (slot c))] at hl
  change HasSum _ (∑' n, ft (fun i => F c i) n)
  rw [← hl]
  exact hh

theorem collect (c : ℕ → ℤ) (hc : sublinear c) :
    HasSum (fun d => if d = 0 then 0 else (c d : ℝ) * K d)
      (factorialSum fun n => F c n) := collect_limited c (bounded hc)

theorem irrational_kernel (c : ℕ → ℤ) (hc : sublinear c) (hn : ∃ d > 0, c d ≠ 0) :
    Irrational (∑' d, if d = 0 then 0 else (c d : ℝ) * K d) := by
  rw [(collect c hc).tsum_eq]
  exact irrational_F c hc hn

end PrimeSigns
