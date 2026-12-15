module

public import JordanSums.Reduction

@[expose] public section
noncomputable section
namespace JordanSums
open FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k Q A n : ℕ}

def coeff (b : Bool) (d : ℕ) : ℝ :=
  if b then (PrimeSigns.chi (fun _ => -1) d : ℝ) else 1

def mean (b : Bool) (k Q A : ℕ) : ℝ := ∑' d, coeff b d * avg k Q A d d

theorem phi_sum (b : Bool) (hk : 0 < k) (hn : 0 < n) :
    HasSum (fun d => coeff b d * visit k d n) (phi b k n) := by
  cases b
  · simpa [phi,term,coeff,normalized] using normalized_sum k hn
  have h := expand_prod (fun _ => -1) k hn
  simp only [prodPhase, Int.cast_neg, Int.cast_one, neg_div, ← sub_eq_add_neg] at h
  simp only [phi,term,ite_true,ite_eq_right hk.ne',jordan_formula hk hn,h,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^k ≠ 0)]
  have he : (∑ d ∈ n.divisors, coeff true d * visit k d n) =
      ∑ d ∈ n.divisors, (PrimeSigns.chi (fun _ => -1) d : ℝ) / (d : ℝ)^k := by
    exact sum_congr rfl fun d hd => by simp [coeff,visit,Nat.pos_of_mem_divisors hd,Nat.dvd_of_mem_divisors hd,div_eq_mul_inv]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro d hd
  simp [visit,show ¬ d ∣ n from fun h => hd (Nat.mem_divisors.mpr ⟨h,hn.ne'⟩)]

theorem mean_limit (b : Bool) (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N.factorial, phi b k (Q*n+A)) / (N.factorial:ℝ)) atTop
      (𝓝 (mean b k Q A)) := by
  have hs : Summable (fun d : ℕ => ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1)) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left ((Q + A : ℕ) : ℝ)
  have hc (d : ℕ) : ‖coeff b d‖ ≤ 1 := by
    cases b
    · simp [coeff]
    exact PrimeSigns.chi_bound (ε := fun _ => -1) (fun _ _ => Or.inl rfl) d
  have ht (d : ℕ) : Tendsto (fun N : ℕ => coeff b d * avg k Q A d N.factorial)
      atTop (𝓝 (coeff b d * avg k Q A d d)) :=
    (tendsto_const_nhds.congr' ((avg_factorial k Q A d).mono fun _ h => h.symm)).const_mul _
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun N : ℕ => fun d => coeff b d * avg k Q A d N.factorial)
    (g := fun d => coeff b d * avg k Q A d d) hs ht
    (.of_forall fun N d => ?_)).congr fun N => ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc d)).trans (avg_bound _ _ _ hQ hA)
  · have he := ((hasSum_sum (s := range N.factorial) fun n _ =>
      phi_sum b hk (by omega : 0 < Q*n+A)).div_const (N.factorial:ℝ))
    apply HasSum.tsum_eq
    refine he.congr_fun fun d => ?_
    rw [avg, ← mul_div_assoc, mul_sum]

theorem telescope (m : ℕ) :
    (∏ d ∈ Icc 2 (m+1), (1 - 1 / (d:ℝ)^2)) = (m+2:ℝ)/(2*(m+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have he : Icc 2 (m+1+1) = insert (m+1+1) (Icc 2 (m+1)) := by
      ext d; simp;omega
    rw [he,prod_insert (by simp),ih]
    push_cast
    field_simp
    ring

theorem lower (hk : 0 < k) (hn : 0 < n) : (1:ℝ)/2 ≤ phi true k n * phi false k n := by
  let f (d : ℕ) := (1 - 1/(d:ℝ)^2)
  have hsub : n.primeFactors ⊆ Icc 2 (n+1) := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).trans (Nat.le_succ _)⟩
  have hf (d) (hd : d ∈ Icc 2 (n+1)) : 0 ≤ f d := by
    have h : 1 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have h' := one_lt_pow₀ h (by decide : 2 ≠ 0)
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)< (d:ℝ)^2)).mpr h'.le)
  have ha : (1:ℝ)/2 ≤ ∏ p ∈ n.primeFactors, f p := by
    refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ hsub hf (fun d _ _ => sub_le_self _ (by positivity)))
    unfold f
    rw [telescope]
    field_simp
    linarith
  have hb : prodPhase (fun _ => 1) k n ≤ phi false k n := by
    rw [expand_prod _ k hn, ← (phi_sum false hk hn).tsum_eq,
      tsum_eq_sum (s := n.divisors) (fun d hd => by
        simp [visit,show ¬ d ∣ n from fun h => hd (Nat.mem_divisors.mpr ⟨h,hn.ne'⟩)])]
    refine sum_le_sum fun d hd => ?_
    simp only [coeff, Bool.false_eq_true, ite_false, one_mul, visit, Nat.pos_of_mem_divisors hd, Nat.dvd_of_mem_divisors hd, and_self, ite_true]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_abs_self _).trans (PrimeSigns.chi_bound (ε := fun _ => 1) (fun _ _ => Or.inr rfl) d)
  refine ha.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb (by unfold phi;positivity)))
  simp only [phi,term,ite_true,ite_eq_right hk.ne',jordan_formula hk hn,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^k ≠ 0), prodPhase,Int.cast_one, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun p hp => hf p (hsub hp))
  intro p hp
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have h2 : (p:ℝ) ≤ (p:ℝ)^k := le_self_pow₀ h hk.ne'
  have h3 : 1 / (p:ℝ)^k ≤ 1 / (p:ℝ) := one_div_le_one_div_of_le (by linarith) h2
  unfold f
  rw [← one_div_pow]
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2]


theorem mean_pos (b : Bool) (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) : 0 < mean b k Q A := by
  let D := mean false k Q A
  let P := mean true k Q A
  have hd := mean_limit false hk hQ hA
  have hp := mean_limit true hk hQ hA
  have h (y : ℝ) : y ≤ P + y^2 * D := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hp.add (hd.const_mul (y^2))) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have he : y = (∑ _i ∈ range N.factorial, y) / (N.factorial:ℝ) := by
      simp [mul_div_cancel_left₀ _ (by positivity : (N.factorial:ℝ) ≠ 0)]
    conv_lhs => rw [he]
    rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
    have hn : 0 < Q*i + A := by omega
    have ht : 0 < phi true k (Q*i+A) :=
      div_pos (Nat.cast_pos.mpr (term_pos _ _ hn)) (by positivity)
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [mul_le_mul_of_nonneg_left (lower hk hn) (sq_nonneg y),
      sq_nonneg (phi true k (Q*i+A) - y)]
  cases b
  · have h1 : 1 ≤ mean false k Q A := by
      simp only [mean,coeff,Bool.false_eq_true,ite_false,one_mul]
      have hh := (avg_series hk hQ hA).le_tsum 1 (fun d _ => by
        unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => by unfold visit; split <;> positivity) (by positivity))
      simpa [avg,visit] using hh
    exact lt_of_lt_of_le one_pos h1
  · have hd₀ : 0 ≤ D := ge_of_tendsto hd
      (Eventually.of_forall fun _ => by unfold phi;positivity)
    have ht := h (1/(D+1))
    change 0 < P
    by_contra! h0
    have hx : 1/(D+1) ≤ (1/(D+1))^2 * D := by linarith
    field_simp at hx
    linarith
end JordanSums
