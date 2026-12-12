module

public import JordanSums.Isolate

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m Q r A : ℕ}

theorem divided_phi (b : Bool) (k s : ℕ) :
    Tendsto (fun N : ℕ => phi b k (N+s) / (N+s : ℕ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by unfold phi;positivity) ?_ (divided k s)
  intro N
  unfold phi phase
  gcongr
  exact term_bound _ _ _

theorem remainder_phi (b : Bool) (k s : ℕ) (c : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) * (c * (phi b k (N+s) / (N+s : ℕ))) -
      c * phi b k (N+s)) atTop (𝓝 0) := by
  have h := (divided_phi b k s).const_mul (-(s : ℝ)*c)
  rw [mul_zero] at h
  refine h.congr (fun N => ?_)
  have hne : ((N+s : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem shrinks (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) :
    Tendsto (small b m u w) atTop (𝓝 0) := by
  unfold small
  simpa only [mul_zero, sum_const_zero] using
    tendsto_finsetSum univ fun e _ => tendsto_finsetSum (range (k+1)) fun j _ =>
      (divided_phi b k (shift m (embed e) j)).const_mul (weight b m u w e j)

theorem scaled (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * small b m u w N - leading b m u w N) atTop (𝓝 0) := by
  simp only [small, leading, mul_sum, ← sum_sub_distrib]
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ fun e _ => tendsto_finsetSum (range (k+1)) fun j _ =>
      remainder_phi b k _ (weight b m u w e j) (shift_pos m (embed e) j)

theorem survives (hk : 0 < k) (hm : 0 < m) {u : Vertex k → ℝ} {e : Vertex k}
    (he : u e ≠ 0) {w : Bool → ℕ → ℝ} {b₀ : Bool} (hw : w b₀ k ≠ 0) (hQ : 0 < Q) (A : ℕ) :
    ¬ Tendsto (fun t : ℕ => ∑ b, leading b m u (w b) (Q*t+A)) atTop (𝓝 0) := by
  let z : Vertex k × Fin (k+1) := (e, Fin.last k)
  have hu (i : Vertex k × Fin (k+1)) (h : shift m (embed i.1) i.2 = shift m (embed z.1) z.2) :
      i = z := by
    obtain ⟨he',hj⟩ := isolated hm (Nat.le_of_lt_succ i.2.isLt) h
    exact Prod.ext he' (Fin.ext hj)
  have hf : weight b₀ m u (w b₀) e k ≠ 0 := by
    have hp := slope_pos m (embed e)
    have hs := term_pos b₀ k hp
    rw [weight, ratio, Nat.stirlingSecond_self]
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero he (by positivity)) hw) one_ne_zero
  intro h
  apply hf
  refine isolated_pair hk hQ A
    (fun i : Vertex k × Fin (k+1) => shift m (embed i.1) i.2)
    (fun b i => weight b m u (w b) i.1 i.2) z (fun _ => shift_pos _ _ _) hu ?_ b₀
  simpa only [leading, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range] using h

theorem error (hQ : 0 < Q) (ha : ∀ t, Aligned (dim k) m r (Q*t+A)) (u : Vertex k → ℝ)
    {E : ℕ → ℝ} (hE : Tendsto (fun n : ℕ => ((n : ℝ)+1) * E n) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => ((Q*t+A : ℕ) : ℝ) * mix m u E (Q*t+A)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum univ fun e _ =>
    (vertex_limit hQ ha (embed e) hE).const_mul (u e)
  simp only [mix, mul_sum]
  simpa only [mul_zero, zero_mul, sum_const_zero, mul_assoc, mul_left_comm, mul_comm] using h

theorem integer (hQ : 0 < Q) (ha : ∀ t, Aligned (dim k) m r (Q*t+A)) (u : Vertex k → ℤ)
    {T : ℕ → ℝ} {C : ℝ}
    (hi : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD m] → ∃ z : ℤ, C * T n = z) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℤ, C * mix m (fun e => u e) T (Q*t+A) = z := by
  classical
  have hz : ∀ᶠ t : ℕ in atTop, ∀ e : Vertex k, ∃ z : ℤ,
      C * T (idx m (Q*t+A) (embed e)) = z := by
    refine eventually_all.mpr fun e => ?_
    filter_upwards [(grows A hQ).eventually (eventually_ge_atTop (offset m (embed e))),
      ((idx_limit m (embed e)).comp (grows A hQ)).eventually hi] with t ht ht'
    exact ht' (idx_mod (ha t) _ ht)
  filter_upwards [hz] with t ht
  choose z he using ht
  refine ⟨∑ e, u e * z e, ?_⟩
  simp only [mix, mul_sum, Int.cast_sum, Int.cast_mul, ← he]
  exact sum_congr rfl fun e _ => by ring

end JordanSums
