module

public import JordanSums.Degrees

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem exp_sum : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
  simpa [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div] using PrimeSigns.exp_summable.hasSum

theorem constant : value true 0 = Real.exp 1 - 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr exp_sum
  refine HasSum.tsum_eq ((hasSum_nat_add_iff' 1).mp ?_)
  simpa [term] using h

def family (b : Bool) (h : ℕ) := if b = true ∧ h = 0 then Real.exp 1 else value b h

theorem independence (k : ℕ) (a : Bool → ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * family b h) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, a b h = 0 := by
  have he : (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * family b h) =
      ((c + a true 0 : ℚ) : ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * value b h) := by
    simp [sum_range_succ',family,constant]
    ring
  rw [he,degrees]
  constructor <;> rintro ⟨hh,h⟩ <;> refine ⟨?_,h⟩
  · simpa [h true 0 (Nat.zero_le _)] using hh
  · simp [hh,h true 0 (Nat.zero_le _)]

def bell (k : ℕ) := ∑ j ∈ range (k+1), Nat.stirlingSecond k j

theorem bell_pos (k : ℕ) : 0 < bell k :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,mem_range.mpr (Nat.lt_succ_self k),by rw [Nat.stirlingSecond_self]; exact one_pos⟩

theorem falling (j : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial j : ℝ) / n.factorial) (Real.exp 1) := by
  apply (hasSum_nat_add_iff' j).mp
  rw [sum_eq_zero (fun n hn => by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hn),Nat.cast_zero,zero_div]),sub_zero]
  refine exp_sum.congr_fun fun n => ?_
  have h := Nat.factorial_mul_descFactorial (show j ≤ n+j by omega)
  rw [Nat.add_sub_cancel] at h
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

theorem dobinski (k : ℕ) :
    (∑' n : ℕ, (n : ℝ)^k / n.factorial) = (bell k : ℝ) * Real.exp 1 := by
  have h := hasSum_sum (s := range (k+1)) fun j _ =>
    (falling j).mul_left (Nat.stirlingSecond k j : ℝ)
  rw [bell,Nat.cast_sum,sum_mul]
  refine (h.congr_fun ?_).tsum_eq
  intro n
  rw [← Nat.cast_pow,Nat.pow_eq_sum_stirlingSecond_mul_descFactorial,Nat.cast_sum,sum_div]
  simp only [Nat.cast_mul,mul_div_assoc]

def fraction (k : ℕ) := value true k / ∑' n : ℕ, (n : ℝ)^k / n.factorial

theorem fractions (k : ℕ) (u : ℕ → ℚ) (c : ℚ) :
    (c:ℝ) + (∑ h ∈ range k, (u h : ℝ) * fraction (h+1)) = 0 ↔
      c = 0 ∧ ∀ h < k, u h = 0 := by
  let v : ℕ → ℚ := fun h => if h = 0 then c else u (h-1) / (bell h : ℚ)
  let a (b : Bool) (h : ℕ) : ℚ := if b then v h else 0
  have he : (Real.exp 1) * ((c:ℝ) + (∑ h ∈ range k, (u h : ℝ) * fraction (h+1))) =
      ((0:ℚ):ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * family b h) := by
    simp [a,v,family,sum_range_succ',mul_add,mul_sum]
    rw [mul_comm (Real.exp 1),add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hp := bell_pos (i+1)
    rw [fraction,dobinski]
    have := Real.exp_pos 1
    field_simp
  rw [← mul_eq_zero_iff_left (Real.exp_pos 1).ne',he,independence]
  constructor
  · rintro ⟨_,ha⟩
    refine ⟨by simpa [a,v] using ha true 0 (Nat.zero_le _), fun i hi => ?_⟩
    have ht : (bell (i+1) : ℚ) ≠ 0 := by exact_mod_cast (bell_pos (i+1)).ne'
    exact (div_eq_zero_iff.mp (show u i / (bell (i+1) : ℚ) = 0 from
      by simpa [a,v] using ha true (i+1) hi)).resolve_right ht
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,fun b i hi => ?_⟩
    cases i with
    | zero => simp [a,v]
    | succ i => simp [a,v,h i hi]

end JordanSums
