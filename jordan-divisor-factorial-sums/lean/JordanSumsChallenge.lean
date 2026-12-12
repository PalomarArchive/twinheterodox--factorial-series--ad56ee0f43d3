module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section
noncomputable section
open Finset
open scoped ArithmeticFunction.sigma

namespace PrimeSigns
def chi (ε : ℕ → ℤ) (d : ℕ) : ℤ :=
  if (∏ p ∈ d.primeFactors, p) = d then ∏ p ∈ d.primeFactors, ε p else 0
end PrimeSigns

namespace JordanSums
open PrimeSigns
variable {k n : ℕ}

def jordan (k n : ℕ) : ℕ :=
  (∑ d ∈ n.divisors, chi (fun _ => -1) d * ((n/d : ℕ) : ℤ)^k).toNat

def term (b : Bool) (k n : ℕ) : ℕ :=
  if b then if k = 0 then if n = 0 then 0 else 1 else jordan k n else σ k n

def series (b : Bool) (h : ℕ) (v : ℕ → ℚ) : ℝ :=
  ∑' n : ℕ, (v n : ℝ) * ((term b h n : ℝ) / n.factorial)

def classValue (b : Bool) (k m a : ℕ) : ℝ :=
  ∑' n : ℕ, if n % m = a then (term b k n : ℝ) / n.factorial else 0

def value (b : Bool) (k : ℕ) := ∑' n : ℕ, (term b k n : ℝ) / n.factorial

def family (b : Bool) (h : ℕ) := if b = true ∧ h = 0 then Real.exp 1 else value b h

def bell (k : ℕ) := ∑ j ∈ range (k+1), Nat.stirlingSecond k j

def fraction (k : ℕ) := value true k / ∑' n : ℕ, (n : ℝ)^k / n.factorial

theorem quadratic :
    Irrational (∑' n : ℕ, ((σ 2 n : ℝ) - jordan 2 n) / n.factorial) := by sorry

theorem difference (k : ℕ) (r : ℚ) :
    Irrational (value false k - (r:ℝ) * value true k) := by sorry

theorem independence (k : ℕ) (a : Bool → ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), (a b h : ℝ) * family b h) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, a b h = 0 := by sorry

theorem classes (k m : ℕ) (hm : 0 < m) (a : Bool → ℕ → Fin m → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), ∑ i : Fin m, (a b h i : ℝ) * classValue b h m i) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, a b h = 0 := by sorry

theorem fractions (k : ℕ) (u : ℕ → ℚ) (c : ℚ) :
    (c:ℝ) + (∑ h ∈ range k, (u h : ℝ) * fraction (h+1)) = 0 ↔
      c = 0 ∧ ∀ h < k, u h = 0 := by sorry

theorem dobinski (k : ℕ) :
    (∑' n : ℕ, (n : ℝ)^k / n.factorial) = (bell k : ℝ) * Real.exp 1 := by sorry

theorem jordan_formula (hk : 0 < k) (hn : 0 < n) :
    (jordan k n : ℝ) = (n : ℝ)^k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^k) := by sorry

theorem irrational_weighted_series (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (hn : ∃ b, ∃ h ≤ k, w b h ≠ 0) :
    Irrational (∑' n : ℕ, (∑ b, ∑ h ∈ range (k+1), (w b h n : ℝ) * term b h n) / n.factorial) := by sorry

theorem relation (k m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ k, Function.Periodic (w b h) m) (c : ℚ) :
    (c : ℝ) + (∑ b, ∑ h ∈ range (k+1), series b h (w b h)) = 0 ↔
      c = 0 ∧ ∀ b, ∀ h ≤ k, w b h = 0 := by sorry

theorem refinement (k l M : ℕ) (hm : 0 < M) (d a : Fin l → ℕ) (hd : ∀ i, d i ∣ M)
    (b : Bool → ℕ → Fin l → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ s, ∑ h ∈ range (k+1), ∑ i, (b s h i : ℝ) * classValue s h (d i) (a i)) = 0 ↔
      c = 0 ∧ ∀ s, ∀ h ≤ k, ∀ t < M, (∑ i, if t % d i = a i then b s h i else 0) = 0 := by sorry

end JordanSums
