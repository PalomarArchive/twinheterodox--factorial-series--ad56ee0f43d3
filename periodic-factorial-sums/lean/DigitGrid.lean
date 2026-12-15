module
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace DigitGrid
open Finset

/-- Encode a fixed-length word by its value in base b, least significant digit first. -/
def value {b n : ℕ} (x : Fin n → Fin b) : ℕ :=
  ∑ i : Fin n, (x i).val * b ^ i.val

theorem peel {b n : ℕ} (x : Fin (n+1) → Fin b) :
    value x = (x 0).val + b * value (fun i : Fin n => x i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem unique_word {b n : ℕ} (hb : 0 < b) :
    Function.Injective (value (b:=b) (n:=n)) := by
  induction n with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro x y he
    rw [peel, peel] at he
    have hz := congrArg (fun m => m % b) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
      Nat.mod_eq_of_lt (y 0).isLt] at hz
    rw [hz] at he
    have ht := ih (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he))
    funext i
    exact Fin.cases (Fin.ext hz) (fun j => congrFun ht j) i

theorem fits_word {b n : ℕ} (x : Fin n → Fin b) :
    value x < b^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h : b * (value (fun i : Fin n => x i.succ) + 1) ≤ b * b^n :=
      Nat.mul_le_mul_left b (ih _)
    rw [peel, pow_succ']
    rw [mul_add,mul_one] at h
    have := (x 0).isLt
    omega

abbrev Point (k : ℕ) := Fin k → Fin (k+2)
def basePoint (k : ℕ) : Point k := fun _ => 0
def cap (k : ℕ) := (k+2)^k - 1
def encode (k : ℕ) (e : Point k) := ∑ i : Fin k, (e i).val * (k+2)^i.val
def moment (k : ℕ) (e : Point k) := ∑ i : Fin k, (i.val+1) * (e i).val * (k+2)^i.val

theorem encode_inj (k : ℕ) : Function.Injective (encode k) := unique_word (by omega)
theorem encode_le (k : ℕ) (e : Point k) : encode k e ≤ cap k :=
  Nat.le_sub_one_of_lt (fits_word e)
theorem encode_zero (k : ℕ) : encode k (basePoint k) = 0 := by simp [encode, basePoint]

theorem moment_le (k : ℕ) (e : Point k) : moment k e ≤ k * encode k e := by
  rw [moment,encode,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ i.isLt)

end DigitGrid
