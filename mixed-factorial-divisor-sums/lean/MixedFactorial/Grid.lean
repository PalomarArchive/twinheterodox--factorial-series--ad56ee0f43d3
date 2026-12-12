module

public import PeriodicFactorial.Grid

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Filter Finset
open scoped Topology ArithmeticFunction.sigma

def width (k : ℕ) := (k+1) * (k*k) + 1
def dim (k : ℕ) := k * width k + k
abbrev Vertex (k : ℕ) := Fin k → Fin (width k)
variable {k m : ℕ}

theorem fits (k : ℕ) : k ≤ dim k := by unfold dim; omega

def embed (e : Vertex k) : GridVertex (dim k) := fun a =>
  if h : a.val < k then
    ⟨(e ⟨a.val, h⟩).val, by
      have := (e ⟨a.val,h⟩).isLt
      have := Nat.le_mul_of_pos_left (width k) (by omega : 0 < k)
      unfold dim; omega⟩
  else 0

def coded (e : Vertex k) : GridVertex (dim k) := fun a =>
  ⟨(k - a.val) * (embed e a).val, by
    by_cases h : a.val < k
    · have hv : (embed e a).val ≤ width k := by
        simp only [embed, dite_eq_left h]
        exact (e ⟨a.val,h⟩).isLt.le
      have := Nat.mul_le_mul (Nat.sub_le k a.val) hv
      unfold dim; omega
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]⟩

theorem coded_inj : Function.Injective (@coded k) := by
  intro e f he
  funext j
  have h := congrArg Fin.val (congrFun he (⟨j.val, lt_of_lt_of_le j.isLt (fits k)⟩ : Fin (dim k)))
  simp only [coded, embed, dite_eq_left j.isLt, Fin.eta] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt j.isLt) h)

theorem identity (e : Vertex k) :
    gridIndex (dim k) (coded e) + gridWeightedIndex (dim k) (embed e) =
    (k+1) * gridIndex (dim k) (embed e) := by
  simp only [gridIndex, gridWeightedIndex, coded, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a.val < k
  · rw [← add_mul, ← add_mul, show k - a.val + (a.val + 1) = k+1 by omega, mul_assoc]
  · simp [embed, h]

theorem isolated (hm : 0 < m) {e f : Vertex k} {j : ℕ} (hj : j ≤ k)
    (h : shift m (embed e) j = shift m (embed f) k) : e = f ∧ j = k := by
  have he := shift_mod m (embed e) j
  rw [h] at he
  have hd := depth_lt (dim k) hm
  have hk := fits k
  have heq := (he.symm.trans (shift_mod m (embed f) k)).eq_of_lt_of_lt (by omega) (by omega)
  obtain rfl : j = k := by omega
  have aux (a : Vertex j) :
      shift m (embed a) j = (j+1)*origin (dim j) m + step (dim j) m * gridIndex (dim j) (coded a) := by
    apply Nat.add_right_cancel (m := offset m (embed a))
    rw [shift_eq, slope, offset, Nat.add_assoc, ← Nat.mul_add, identity, Nat.mul_add, mul_left_comm]
  rw [aux, aux, Nat.add_left_cancel_iff] at h
  exact ⟨coded_inj (gridIndex_injective _ (Nat.eq_of_mul_eq_mul_left (by omega) h)), rfl⟩

theorem line {j : Fin k} {e f : Vertex k} (h : ∀ a, a ≠ j → e a = f a) (m : ℕ) :
    shift m (embed e) j.val = shift m (embed f) j.val := by
  have hi : (j.val + 1) * gridIndex (dim k) (embed e) + gridWeightedIndex (dim k) (embed f) =
      (j.val + 1) * gridIndex (dim k) (embed f) + gridWeightedIndex (dim k) (embed e) := by
    simp only [gridIndex, gridWeightedIndex, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < k
    · by_cases he : (⟨a.val, ha⟩ : Fin k) = j
      · have hh : a.val = j.val := congrArg Fin.val he
        rw [hh]
        ring
      · simp [embed, ha, h _ he]
    · simp [embed, ha]
  have hs := congrArg (fun n => step (dim k) m * n) hi
  have h1 := shift_eq m (embed e) j.val
  have h2 := shift_eq m (embed f) j.val
  unfold slope offset at h1 h2
  rw [mul_add, mul_add, mul_left_comm (step _ _) (j.val+1), mul_left_comm (step _ _) (j.val+1)] at hs
  rw [mul_add] at h1 h2
  omega

end MixedFactorial
