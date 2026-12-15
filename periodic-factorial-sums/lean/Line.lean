module
public import DigitGrid
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace DigitGrid
open Finset Polynomial

def multiplier (n t : ℕ) : ℤ := (-1 : ℤ)^(n-t) * n.choose t

def weight (k : ℕ) (e : Point k) : ℤ := ∏ a, multiplier (k+1) (e a).val

theorem line_sum {d n : ℕ} (hd : d < n) (A B : ℝ) :
    ∑ t : Fin (n+1), (multiplier n t.val : ℝ) * (A + B * t.val)^d = 0 := by
  let P : ℝ[X] := (C A + C B * X)^d
  have hdeg : P.natDegree ≤ d := by
    rw [show P = (C A + C B * X)^d from rfl, natDegree_pow]
    suffices (C A + C B * X).natDegree ≤ 1 by simpa using Nat.mul_le_mul_left d this
    exact natDegree_add_le _ _ |>.trans (by
      simp only [natDegree_C, max_le_iff]
      exact ⟨by omega, (natDegree_mul_le).trans (by simp)⟩)
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hdeg.trans_lt hd)) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range] at h
  simpa [P, multiplier, zsmul_eq_mul] using h

/-- Hold the other coordinates fixed and take the forward difference in
the coordinate that the second linear form ignores. -/
theorem cancel {k d : ℕ} (r : Fin k) (hd : d < k+1) (s t : Fin k → ℝ)
    (ht : t r = 0) (A B : ℝ) (G : ℝ → ℝ) :
    (∑ e : Point k, (weight k e : ℝ) *
      ((A + ∑ i, s i * (e i).val)^d * G (B + ∑ i, t i * (e i).val))) = 0 := by
  rw [← (Equiv.funSplitAt r (Fin (k+2))).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun y _ => ?_
  let E : Fin (k+2) → Point k := fun a => (Equiv.funSplitAt r (Fin (k+2))).symm (a,y)
  have self (a) : E a r = a := by simp [E]
  let I := (univ : Finset (Fin k)).erase r
  have fixed (a) (i : Fin k) (hi : i ∈ I) : E a i = E 0 i := by
    simp [E,(mem_erase.mp hi).1]
  let F (u : Fin k → ℝ) := ∑ i ∈ I, u i * (E 0 i).val
  have split (u : Fin k → ℝ) (a) :
      (∑ i, u i * (E a i).val) = F u + u r * a.val := by
    rw [← sum_erase_add _ _ (mem_univ r), self]
    exact congrArg (· + u r * a.val) (sum_congr rfl fun i hi => by rw [fixed a i hi])
  let W := ∏ i ∈ I, multiplier (k+1) (E 0 i).val
  have splitW (a) : weight k (E a) = W * multiplier (k+1) a.val := by
    rw [weight, ← prod_erase_mul _ _ (mem_univ r),self]
    exact congrArg (· * multiplier (k+1) a.val) (prod_congr rfl fun i hi => by rw [fixed a i hi])
  calc
    _ = (W : ℝ) * G (B + F t) *
        ∑ a : Fin (k+2), (multiplier (k+1) a.val : ℝ) * ((A + F s) + s r * a.val)^d := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change (weight k (E a) : ℝ) *
        ((A + ∑ i, s i * (E a i).val)^d * G (B + ∑ i, t i * (E a i).val)) = _
      rw [splitW, Int.cast_mul, split, split, ht, zero_mul, add_zero, ← add_assoc]
      ring
    _ = 0 := by rw [line_sum hd, mul_zero]

end DigitGrid
