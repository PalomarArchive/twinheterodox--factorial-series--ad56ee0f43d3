module

public import PeriodicFactorial.Error

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open Erdos252 Filter Finset Erdos252.Generalizations
open scoped Topology ArithmeticFunction.sigma

variable {k m r : ℕ}

theorem block_obstruction (hm : 0 < m) {w : ℕ → ℝ} (hb : ∀ j, ‖w j‖ ≤ 1)
    (hw : w k ≠ 0) {C : ℝ} (hc : C ≠ 0)
    (hi : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD m] → ∃ z : ℤ, C * weightedBlockTail k w n = z) :
    False := by
  obtain ⟨Q, A, hQ, ha⟩ := progression k r hm
  let x (t : ℕ) := Q*t+A
  let E (n : ℕ) := weightedBlockTail k w n - weightedExpansion k w n
  let U (t : ℕ) := combine k m (weightedBlockTail k w) (x t)
  have hx : Tendsto x atTop atTop := grows A hQ
  have hsplit : ∀ᶠ t in atTop, U t = reduced k m w (x t) + combine k m E (x t) := by
    have hoff : ∀ᶠ t in atTop, ∀ e : GridVertex k, offset m e ≤ x t :=
      eventually_all.mpr fun e => hx.eventually (eventually_ge_atTop _)
    filter_upwards [hoff] with t ht
    rw [← reduction (ha t) w ht]
    simp only [U, E, combine, x, mul_sub, sum_sub_distrib, add_sub_cancel]
  have hE : Tendsto (fun t => (x t : ℝ) * combine k m E (x t)) atTop (𝓝 0) :=
    error_limit hQ ha (tendsto_weightedBlock_error k w hb)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := ((reduced_limit k m w).comp hx).add (unscale hx hE)
    rw [zero_add] at h
    exact h.congr' (hsplit.mono fun _ h => h.symm)
  have hCU : Tendsto (fun t => C * U t) atTop (𝓝 0) := by simpa using hU.const_mul C
  have hz := eventually_zero_of_int hCU (integral_limit hQ ha hi)
  apply nonvanish hm hw hQ A
  have h := (((raw_limit k m w).comp hx).add hE).neg
  rw [zero_add, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [hz, hsplit] with t ht hs
  have hu := (mul_eq_zero.mp ht).resolve_left hc
  rw [hs] at hu
  simp only [Function.comp_apply, show Q*t+A = x t from rfl]
  rw [eq_neg_of_add_eq_zero_left hu]
  ring

end PeriodicFactorial
