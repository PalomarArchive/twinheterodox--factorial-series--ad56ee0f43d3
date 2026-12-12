module

public import JordanSums.Limit

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m r : ℕ}

def adjust (b : Bool) (h : ℕ) (w : ℕ → ℝ) (n j : ℕ) : ℝ :=
  w j * ((term b h (n+(j+1)) : ℝ) / (σ h (n+(j+1)) : ℝ))

theorem adjusted (b : Bool) (h n j : ℕ) (w : ℕ → ℝ) :
    adjust b h w n j * σ h (n+(j+1)) = w j * term b h (n+(j+1)) := by
  have hs := ArithmeticFunction.sigma_pos h (n+(j+1)) (by omega)
  rw [adjust,mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem adjust_bound (b : Bool) (h n : ℕ) (w : ℕ → ℝ) (hw : ∀ j, ‖w j‖ ≤ 1) (j : ℕ) :
    ‖adjust b h w n j‖ ≤ 1 := by
  have hs := ArithmeticFunction.sigma_pos h (n+(j+1)) (by omega)
  rw [adjust,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (term b h (n+(j+1)) : ℝ) / σ h (n+(j+1)))]
  exact (mul_le_of_le_one_left (by positivity) (hw j)).trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast term_bound b h (n+(j+1))))

theorem approx_limit (b : Bool) (h : ℕ) (w : ℕ → ℝ) (hw : ∀ j, ‖w j‖ ≤ 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (weightedBlockTail h (adjust b h w n) n - approx b h w n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_tailErr_mul h)
  filter_upwards [eventually_ge_atTop (h+1)] with n hn
  have he : approx b h w n = weightedExpansion h (adjust b h w n) n := by
    unfold approx weightedExpansion
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_right_comm _ _ (σ h (n+(j+1)) : ℝ), adjusted]
    ring
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left (weightedBlock_error_bound h n _ (adjust_bound b h n w hw) hn) (by positivity)

def blocks (k : ℕ) (w : Bool → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ b, ∑ h ∈ range (k+1), weightedBlockTail h (adjust b h (w b h) n) n

theorem obstruction (hk : 0 < k) (hm : 0 < m) {w : Bool → ℕ → ℕ → ℝ} {b₀ : Bool}
    (hb : ∀ b, ∀ h ≤ k, ∀ j, ‖w b h j‖ ≤ 1) (hw : w b₀ k k ≠ 0) {C : ℝ} (hc : C ≠ 0)
    (hi : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD m] → ∃ z : ℤ, C * blocks k w n = z) :
    False := by
  obtain ⟨u, ⟨e,he⟩,hu⟩ := kernel k m
  let v : Vertex k → ℝ := fun e => u e
  obtain ⟨Q,A,hQ,ha⟩ := progression (dim k) r hm
  let x (t : ℕ) := Q*t+A
  let F (n : ℕ) := ∑ b, ∑ h ∈ range (k+1), approx b h (w b h) n
  let E (n : ℕ) := blocks k w n - F n
  let U (t : ℕ) := mix m v (blocks k w) (x t)
  let W (b : Bool) := w b k
  let S (N : ℕ) := ∑ b, small b m v (W b) N
  have hx : Tendsto x atTop atTop := grows A hQ
  have hsplit : ∀ᶠ t in atTop, U t = S (x t) + mix m v E (x t) := by
    have hoff : ∀ᶠ t in atTop, ∀ e : Vertex k, offset m (embed e) ≤ x t :=
      eventually_all.mpr fun e => hx.eventually (eventually_ge_atTop _)
    filter_upwards [hoff] with t ht
    have heq : mix m v F (x t) = S (x t) := by
      simp only [mix,F,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => by simpa only [mix,mul_sum] using reduce b (ha t) ht hu (w b)
    rw [← heq]
    simp only [U,E,mix,mul_sub,sum_sub_distrib,add_sub_cancel]
  have hE : Tendsto (fun t => (x t : ℝ) * mix m v E (x t)) atTop (𝓝 0) := by
    apply error hQ ha
    simp only [E, blocks, F, ← sum_sub_distrib, mul_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum univ fun b _ =>
      tendsto_finsetSum (range (k+1)) fun h hh =>
        approx_limit b h (w b h) (hb b h (Nat.le_of_lt_succ (mem_range.mp hh)))
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa only [S,sum_const_zero] using tendsto_finsetSum univ fun b _ => shrinks b m v (W b)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hS.comp hx).add (unscale hx hE)
    rw [zero_add] at h
    exact h.congr' (hsplit.mono fun _ h => h.symm)
  have hCU : Tendsto (fun t => C * U t) atTop (𝓝 0) := by simpa using hU.const_mul C
  have hz := eventually_zero_of_int hCU (integer hQ ha u hi)
  apply survives hk hm (u := v) (e := e) (w := W) (b₀ := b₀) (Int.cast_ne_zero.mpr he) hw hQ A
  have h₁ : Tendsto (fun N : ℕ => (N:ℝ) * S N - ∑ b, leading b m v (W b) N) atTop (𝓝 0) := by
    simpa only [S,mul_sum,← sum_sub_distrib,sum_const_zero] using
      tendsto_finsetSum univ fun b _ => scaled b m v (W b)
  have h := ((h₁.comp hx).add hE).neg
  rw [zero_add, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [hz, hsplit] with t ht hs
  have hv := (mul_eq_zero.mp ht).resolve_left hc
  rw [hs] at hv
  simp only [Function.comp_apply, show Q*t+A = x t from rfl]
  rw [eq_neg_of_add_eq_zero_left hv]
  ring

end JordanSums
