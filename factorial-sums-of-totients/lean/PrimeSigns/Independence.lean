module

public import PrimeSigns.Combination

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {r : ℕ}

theorem int_clear (q : ℚ) {D : ℕ} (hd : q.den ∣ D) : ∃ t : ℤ, (t : ℝ) = D * (q : ℝ) := by
  obtain ⟨k,rfl⟩ := hd
  refine ⟨k*q.num,?_⟩
  have ht : (q.den : ℝ) * q = q.num := by exact_mod_cast q.den_mul_eq_num
  push_cast
  rw [← ht]
  ring

theorem scaled_relation (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (h : ℕ → ℤ) (hh : sublinear h) (a b z : ℚ) (u : Fin r → ℚ) (c : ℚ)
    (he : (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n) = 0) :
    a = 0 ∧ u = 0 ∧ ∀ᶠ n in atTop, (z : ℝ) * h n = -(b : ℝ) := by
  let L := ∏ i, (u i).den
  let D := a.den*b.den*z.den*L
  have hl : 0 < L := prod_pos (fun i _ => (u i).pos)
  have hp : 0 < D := mul_pos (mul_pos (mul_pos a.pos b.pos) z.pos) hl
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨A,hA⟩ := int_clear a (D := D) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨B,hB⟩ := int_clear b (D := D) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨Z,hZ⟩ := int_clear z (D := D) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  choose U hU using fun i => int_clear (u i) (D := D)
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (u j).den) (mem_univ i)) _)
  have hr := (rational_relation ε hs hd h hh A B Z U).mp
  have hz : A = 0 ∧ U = 0 ∧ ∀ᶠ n in atTop, Z * h n = -B := by
    apply hr
    intro H
    apply H.ne_rat (-((D : ℚ)*c))
    simp only [hA,hB,hZ,hU, Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast, mul_assoc,
      ← mul_sum]
    linear_combination (D : ℝ) * he
  obtain ⟨ha,hu,hz⟩ := hz
  have cancel (y : ℚ) (hy : ((0:ℤ) : ℝ) = D * (y : ℝ)) : y = 0 := by
    simp [hd'] at hy
    exact hy
  refine ⟨cancel a (ha ▸ hA),?_,?_⟩
  · funext i
    apply cancel
    simpa only [hu,Pi.zero_apply] using hU i
  · filter_upwards [hz] with n hn
    have ht := congrArg (Int.cast : ℤ → ℝ) hn
    rw [Int.cast_mul,hZ,Int.cast_neg,hB,mul_assoc,← mul_neg] at ht
    exact mul_left_cancel₀ hd' ht

theorem independent (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (a b : ℚ) (u : Fin r → ℚ) (c : ℚ)
    (he : (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) = 0) :
    c = 0 ∧ a = 0 ∧ b = 0 ∧ u = 0 := by
  obtain ⟨ha,hu,h⟩ := scaled_relation ε hs hd 0 sublinear_zero a b 0 u c (by simpa using he)
  obtain ⟨n,hn⟩ := h.exists
  have hb : b = 0 := by simpa using hn
  exact ⟨by simpa [ha,hb,hu] using he,ha,hb,hu⟩

theorem adjoin (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (h : ℕ → ℤ) (hh : sublinear h) :
    (∀ (a b z : ℚ) (u : Fin r → ℚ) (c : ℚ),
      (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n) = 0 →
      c = 0 ∧ a = 0 ∧ b = 0 ∧ u = 0 ∧ z = 0) ↔
      ¬ ∃ H : ℤ, ∀ᶠ n in atTop, h n = H := by
  constructor
  · rintro hind ⟨H,hH⟩
    have hr := (rational_relation ε hs hd h hh 0 (-H) 1 0).mpr ⟨rfl,rfl,by simpa using hH⟩
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hr
    have hne := hind 0 (-H) 1 0 (-q) (by simp at hq ⊢; linarith)
    exact one_ne_zero hne.2.2.2.2
  · intro hn a b z u c he
    have hz : z = 0 := by
      by_contra hz
      obtain ⟨_,_,ht⟩ := scaled_relation ε hs hd h hh a b z u c he
      obtain ⟨m,hm⟩ := ht.exists
      apply hn
      refine ⟨h m,?_⟩
      filter_upwards [ht] with n hh'
      exact Int.cast_injective (α := ℝ)
        (mul_left_cancel₀ (Rat.cast_ne_zero.mpr hz) (hh'.trans hm.symm))
    obtain ⟨hc,ha,hb,hu⟩ := independent ε hs hd a b u c (by simpa [hz] using he)
    exact ⟨hc,ha,hb,hu,hz⟩

end PrimeSigns
