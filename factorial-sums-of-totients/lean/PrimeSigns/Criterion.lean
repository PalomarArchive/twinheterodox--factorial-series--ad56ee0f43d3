module

public import PrimeSigns.Tail

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {u : ℕ → ℤ} {b : ℕ → ℝ}

def near (u : ℕ → ℤ) (b : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (u n : ℝ)/n - b n) atTop (𝓝 0)

theorem tail_close (hu : quiet u) (hb : near u b) :
    Tendsto (fun n : ℕ => geometricTail u 1 n - b (n+1)) atTop (𝓝 0) := by
  have H := (tail_bound hu).add (hb.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_apply, sub_add_sub_cancel, zero_add] using H

theorem subsequence (hu : quiet u) (hb : near u b) (hr : ¬ Irrational (∑' n, geometricTerm u 1 n))
    {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) {x : ℝ} (hx : Tendsto (fun n => b (g n)) atTop (𝓝 x)) :
    ∃ z : ℤ, x = z := by
  have hpred : Tendsto (fun n => g n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hg
  have ht : Tendsto (fun n => geometricTail u 1 (g n - 1)) atTop (𝓝 x) := by
    have he := ((tail_close hu hb).comp hpred).add hx
    rw [zero_add] at he
    refine he.congr' ?_
    filter_upwards [hg.eventually (eventually_ge_atTop 1)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, sub_add_cancel]
  have hc := Int.isClosedEmbedding_coe_real.isClosed_range
  have hm : x ∈ Set.range (Int.cast : ℤ → ℝ) := by
    refine hc.mem_of_tendsto ht ?_
    filter_upwards [hpred.eventually (geometricTail_integral u 1 hr)] with n hn
    obtain ⟨z,hz⟩ := hn
    exact ⟨z,hz.symm⟩
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,hz.symm⟩

theorem recurrence (u : ℕ → ℤ) (n : ℕ) :
    geometricTail u 1 (n+1) = (n+1 : ℕ) * geometricTail u 1 n - (u (n+1) : ℝ) := by
  unfold geometricTail
  rw [sum_range_succ, Nat.factorial_succ]
  simp only [Int.cast_one, one_pow, one_mul, geometricTerm, Nat.factorial_succ, Nat.cast_mul]
  have hp : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem rational_of_int {n : ℕ} {z : ℤ} (hz : geometricTail u 1 n = z) :
    ¬ Irrational (∑' j, geometricTerm u 1 j) := by
  intro hi
  apply hi.ne_rat (↑z / (n.factorial : ℚ) +
    ∑ j ∈ range (n+1), (u j : ℚ) / j.factorial)
  simp only [geometricTail, Int.cast_one, one_pow, one_mul] at hz
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_sum]
  rw [← hz, mul_div_cancel_left₀ _ (by positivity : (n.factorial : ℝ) ≠ 0)]
  simp only [geometricTerm, Int.cast_one, one_pow, one_mul, sub_add_cancel]

theorem stable_zero {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, x (n+1) = ((n+1 : ℕ) : ℝ) * x n) :
    ∀ᶠ n in atTop, x n = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop N] with n hn
  have hl (j : ℕ) : ‖x n‖ ≤ ‖x (n+j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hN _ (by omega), norm_mul, Real.norm_of_nonneg (by positivity :
        0 ≤ ((n+j+1 : ℕ) : ℝ))]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity))
  have h := ge_of_tendsto (hx.norm.comp (tendsto_add_atTop_nat n))
    (Eventually.of_forall fun j => by simpa [Function.comp_apply, add_comm] using hl j :
      ∀ᶠ j in atTop, ‖x n‖ ≤ (fun j => ‖x j‖) (j+n))
  simpa using h

theorem criterion (hu : quiet u) (hb : near u b) (hi : ∀ n, ∃ z : ℤ, b n = z) :
    (¬ Irrational (∑' n, geometricTerm u 1 n)) ↔
    ∀ᶠ n in atTop, (u n : ℝ) = n * b n - b (n+1) := by
  constructor
  · intro hr
    have hz : ∀ᶠ n in atTop, geometricTail u 1 n - b (n+1) = 0 := by
      refine eventually_zero_of_int (tail_close hu hb) ?_
      filter_upwards [geometricTail_integral u 1 hr] with n hn
      obtain ⟨z,hz⟩ := hn
      obtain ⟨a,ha⟩ := hi (n+1)
      exact ⟨z-a,by rw [hz,ha,Int.cast_sub]⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 hz
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    obtain _|n := n
    · omega
    have h := recurrence u n
    rw [sub_eq_zero.mp (hN n (by omega)),sub_eq_zero.mp (hN (n+1) (by omega))] at h
    linarith
  · intro he
    have hz := stable_zero (tail_close hu hb) (by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
      rw [recurrence, hn]
      ring)
    obtain ⟨n,hn⟩ := hz.exists
    obtain ⟨z,hz⟩ := hi (n+1)
    exact rational_of_int ((sub_eq_zero.mp hn).trans hz)

end PrimeSigns
