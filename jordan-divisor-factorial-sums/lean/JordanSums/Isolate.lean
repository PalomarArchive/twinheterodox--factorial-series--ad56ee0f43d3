module

public import JordanSums.Refine

@[expose] public section
noncomputable section
namespace JordanSums
open FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k Q A L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem both_zero (hk : 0 < k) (hp : L.Prime) (D P : ℝ)
    (h : ∀ a : ℕ, 0 < a → D * (phi false k (L^a) - 1) + P * (phi true k (L^a) - 1) = 0) :
    D = 0 ∧ P = 0 := by
  have h₁ := h 1 one_pos
  have h₂ := h 2 (by decide)
  rw [p_sigma k hp,p_jordan hk hp one_pos] at h₁
  rw [p_sigma k hp,p_jordan hk hp (by decide : 0 < 2),sum_range_succ] at h₂
  have hL := hp.pos
  have hd : D * (1 / ((L^2:ℕ):ℝ)^k) = 0 := by linarith
  obtain rfl := (mul_eq_zero.mp hd).resolve_right (by positivity)
  have he : P * (1 / (L:ℝ)^k) = 0 := by linarith
  exact ⟨rfl, (mul_eq_zero.mp he).resolve_right (by positivity)⟩

theorem isolated_pair (hk : 0 < k) (hQ : 0 < Q) (A : ℕ) (r : ι → ℕ) (c : Bool → ι → ℝ)
    (z : ι) (hr : ∀ i, 0 < r i) (hu : ∀ i, r i = r z → i = z)
    (hz : Tendsto (fun t : ℕ => ∑ b, ∑ i, c b i * phi b k (Q*t + A + r i)) atTop (𝓝 0)) :
    ∀ b, c b z = 0 := by
  obtain ⟨L,w,hp,hm,hw⟩ := FactorialTail.select r z Q A hQ hr
  have hc : Q.Coprime L := (hp.coprime_iff_not_dvd.mpr fun hh =>
    hm z ((Nat.dvd_add_right (dvd_mul_of_dvd_left hh w)).mp ((hw z).mpr rfl))).symm
  let M (b : Bool) (i : ι) := mean b k (Q*L) (A+r i)
  have eq (p v : ℕ) (h : 0 < p) (u : Bool → ι → ℝ)
      (hl : ∀ b i, Tendsto (fun N : ℕ =>
       (∑ n ∈ range N.factorial, phi b k (Q*(p*n+v)+A+r i)) / (N.factorial:ℝ)) atTop (𝓝 (u b i))) :
      (∑ b, ∑ i, c b i * u b i) = 0 := by
    have ht := tendsto_finsetSum univ fun b _ => tendsto_finsetSum univ fun i _ =>
      (hl b i).const_mul (c b i)
    have hf : Tendsto Nat.factorial atTop atTop :=
      tendsto_atTop_mono Nat.self_le_factorial tendsto_id
    have hx : Tendsto (fun t : ℕ => p*t+v) atTop atTop :=
      (tendsto_add_atTop_nat v).comp (tendsto_id.const_mul_atTop' h)
    refine tendsto_nhds_unique ht (((hz.comp hx).cesaro.comp hf).congr fun n => ?_)
    simp only [Function.comp_apply,← mul_div_assoc,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun t _ => by ring
  have h₀ : (∑ b, ∑ i, c b i * M b i) = 0 := by
    apply eq L 0 hp.pos
    intro b i
    have h := mean_limit b hk (Nat.mul_pos hQ hp.pos) (by have := hr i; omega : 0 < A+r i)
    simpa [M,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h
  have jump (a : ℕ) (ha : 0 < a) :
      c false z * M false z * (phi false k (L^a) - 1) +
      c true z * M true z * (phi true k (L^a) - 1) = 0 := by
    have hzpos : 0 < A + r z := by have := hr z;omega
    obtain ⟨v,B,hB,hpB,hb⟩ := locate hp hc (A+r z) a hzpos
    have hl : L ∣ Q*v + (A+r z) := by rw [hB]; exact dvd_mul_of_dvd_left (dvd_pow_self L ha.ne') _
    have he : v ≡ w [MOD L] := Nat.ModEq.cancel_left_of_coprime hc.symm
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (A+r z))
        ((Nat.modEq_zero_iff_dvd.mpr hl).trans (Nat.modEq_zero_iff_dvd.mpr ((hw z).mpr rfl)).symm))
    let u (b : Bool) (i : ι) := if i = z then phi b k (L^a) * M b i else M b i
    have hu' : (∑ b, ∑ i, c b i * u b i) = 0 := by
      apply eq (L^(a+1)) v (pow_pos hp.pos _)
      intro b i
      by_cases hi : i = z
      · subst i
        simpa only [u,M,ite_true,add_assoc] using
          hit_limit b hk hp hc hQ hzpos (hm z) hB hpB hb
      have hv : ¬ L ∣ Q*v+(A+r i) := fun h => hi (hu i ((hw i).mp
        ((((he.mul_left Q).add_right (A+r i)).dvd_iff (dvd_refl L)).mp h)))
      have heq := away b k hp (hm i) (a := a+1) (by omega) hv
      have ht := mean_limit b hk (Nat.mul_pos hQ (pow_pos hp.pos (a+1)))
        (by have := hr i;omega : 0 < Q*v+(A+r i))
      rw [heq] at ht
      simpa only [u,M,ite_eq_right hi,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using ht
    have hdiff := sub_eq_zero.mpr (hu'.trans h₀.symm)
    rw [← sum_sub_distrib] at hdiff
    have ident (b : Bool) : (∑ i, c b i * u b i) - (∑ i, c b i * M b i) =
        c b z * M b z * (phi b k (L^a) - 1) := by
      rw [← sum_sub_distrib,sum_eq_single z]
      · simp [u];ring
      · intro i _ hi; simp [u,hi]
      · simp
    simp_rw [ident] at hdiff
    rw [Fintype.sum_bool,add_comm] at hdiff
    exact hdiff
  have h := both_zero hk hp _ _ jump
  have hm' (b : Bool) : M b z ≠ 0 :=
    (mean_pos b hk (Nat.mul_pos hQ hp.pos) (by have := hr z;omega)).ne'
  intro b
  cases b
  · exact (mul_eq_zero.mp h.1).resolve_right (hm' _)
  · exact (mul_eq_zero.mp h.2).resolve_right (hm' _)

end JordanSums
