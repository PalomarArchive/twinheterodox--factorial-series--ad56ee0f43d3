module

public import PrimeSigns.Expansion

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {r : ℕ} {ε : Fin r → ℕ → ℤ}

def coeff (ε : Fin r → ℕ → ℤ) (a b : ℤ) (u : Fin r → ℤ) (d : ℕ) : ℤ :=
  a + (if d = 1 then b else 0) + ∑ i, u i * chi (ε i) d

theorem orthogonal (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    {u : Fin r → ℤ} (h : ∀ᶠ d in atTop, ∑ i, u i * chi (ε i) d = 0) :
    u = 0 := by
  funext j
  have diff (i : Fin r) : ∃ p, Nat.Prime p ∧ (i ≠ j → ε i p ≠ ε j p) := by
    by_cases hh : i = j
    · exact ⟨2,Nat.prime_two,fun h => (h hh).elim⟩
    · obtain ⟨p,hp,he⟩ := hd i j hh
      exact ⟨p,hp,fun _ => he⟩
  choose f hf ne using diff
  let S := univ.image f
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hf i
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (N+S.sup id+1)
  have hn : q ∉ S := fun h => by
    have ht : q ≤ S.sup id := le_sup (f := id) h
    omega
  let V (i : Fin r) (T : Finset ℕ) := ∏ p ∈ T, ε i p
  have hz (T : Finset ℕ) (ht : T ∈ S.powerset) :
      ∑ i, (u i * ε i q) * V i T = 0 := by
    have hsub := mem_powerset.mp ht
    have hpr : ∀ p ∈ insert q T, Nat.Prime p := by
      intro p h
      rcases mem_insert.mp h with h|h
      · rwa [h]
      · exact hp p (hsub h)
    have h0 : 0 < ∏ p ∈ T, p := prod_pos fun p h => (hp p (hsub h)).pos
    have hd' : N ≤ ∏ p ∈ insert q T, p := by
      rw [prod_insert (fun h => hn (hsub h))]
      exact (show N ≤ q by omega).trans (Nat.le_mul_of_pos_right _ h0)
    have hw := hN _ hd'
    simp only [chi_prod hpr] at hw
    simpa only [prod_insert (show q ∉ T from fun h => hn (hsub h)), V, mul_assoc]
      using hw
  have H : ∑ i, (u i * ε i q) * ∏ p ∈ S, (1 + ε i p * ε j p) = 0 := by
    simp only [prod_one_add,prod_mul_distrib,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun T ht => ?_
    have he := congrArg (fun a => a * V j T) (hz T ht)
    simpa only [sum_mul,V,mul_assoc,zero_mul] using he
  rw [sum_eq_single_of_mem j (mem_univ _)] at H
  · have hnz : ε j q ≠ 0 := by rcases hs j q hqp with h|h <;> simp [h]
    have hne : (∏ p ∈ S, (1 + ε j p * ε j p)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun p h => ?_
      rcases hs j p (hp p h) with hh|hh <;> norm_num [hh]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hne)).resolve_right hnz
  · intro i _ hij
    have hf' : f i ∈ S := mem_image_of_mem f (mem_univ i)
    have h0 : 1 + ε i (f i) * ε j (f i) = 0 := by
      have hne := ne i hij
      rcases hs i (f i) (hf i) with ha|ha <;> rcases hs j (f i) (hf i) with hb|hb <;>
        (rw [ha,hb] at hne ⊢; norm_num at *)
    rw [prod_eq_zero hf' h0,mul_zero]

theorem identify (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    {u : Fin r → ℤ} {a b : ℤ} (h : ∀ᶠ d in atTop, coeff ε a b u d = 0) :
    a = 0 ∧ u = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨p,hp,ht⟩ := Nat.exists_infinite_primes N
  have hl : 1 < p*p := ht.one_lt.trans_le (Nat.le_mul_of_pos_right _ ht.pos)
  have ha : a = 0 := by
    simpa [coeff,hl.ne',chi_sq ht] using hN (p*p) (hp.trans (Nat.le_mul_of_pos_right _ ht.pos))
  refine ⟨ha,orthogonal hs hd ?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with d he hd'
  simpa [coeff,hd'.ne',ha] using he

end PrimeSigns
