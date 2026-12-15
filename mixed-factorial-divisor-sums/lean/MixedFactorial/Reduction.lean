module

public import MixedFactorial.Kernel
public import PeriodicFactorial.Obstruction

@[expose] public section
noncomputable section
namespace MixedFactorial
open PeriodicFactorial Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m N r : ℕ} {u : Vertex k → ℝ}

def mix (m : ℕ) (u : Vertex k → ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, u e * f (idx m N (embed e))

def weight (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (e : Vertex k) (j : ℕ) : ℝ :=
  u e * ratio m k k e * w j * Nat.stirlingSecond k j

def small (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, ∑ j ∈ range (k+1),
    weight m u w e j * (FactorialTail.normalized k (N + shift m (embed e) j) / (N + shift m (embed e) j : ℕ))

def leading (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, ∑ j ∈ range (k+1), weight m u w e j * FactorialTail.normalized k (N + shift m (embed e) j)

def piece (m : ℕ) (u : Vertex k → ℝ) (h : ℕ) (w : ℕ → ℝ) (N j i : ℕ) (e : Vertex k) : ℝ :=
  u e * ratio m h i e * (w j * Nat.stirlingSecond i j * (σ h (N + shift m (embed e) j) : ℝ) /
    (N + shift m (embed e) j : ℕ) ^ (i+1))

theorem cancel (hu : Kills m u) {h i : ℕ} (hh : h ≤ k) (hi : i < k)
    (w : ℕ → ℝ) (N j : ℕ) : ∑ e, piece m u h w N j i e = 0 := by
  by_cases hj : i < j
  · simp [piece, Nat.stirlingSecond_eq_zero_of_lt hj]
  · exact hu h hh i hi j (by omega) (fun s =>
      w j * Nat.stirlingSecond i j * (σ h (N+s) : ℝ) / (N+s : ℕ) ^ (i+1))

theorem single (ha : Aligned (dim k) m r N) (w : ℕ → ℝ) (e : Vertex k)
    (he : offset m (embed e) ≤ N) {j : ℕ} (hj : j ≤ k) (h i : ℕ) :
    u e * (w j * (Nat.stirlingSecond i j : ℝ) * (σ h (idx m N (embed e) + (j+1)) : ℝ) /
        (idx m N (embed e) + (j+1) : ℕ) ^ (i+1)) = piece m u h w N j i e := by
  have hp : (slope m (embed e) : ℝ) ≠ 0 := by exact_mod_cast (slope_pos m (embed e)).ne'
  have hs : (σ h (slope m (embed e)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos h _ (slope_pos _ _).ne').ne'
  rw [piece, ratio, ← factor_shift ha (embed e) he j,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop_idx ha _ (hj.trans (fits k))),
    Nat.cast_mul, Nat.cast_mul, mul_pow]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem expand (ha : Aligned (dim k) m r N)
    (he : ∀ e : Vertex k, offset m (embed e) ≤ N) (h : ℕ) (hh : h ≤ k)
    (w : ℕ → ℝ) :
    mix m u (FactorialTail.polynomialPart h w) N =
      ∑ j ∈ range (h+1), ∑ i ∈ range (h+1), ∑ e, piece m u h w N j i e := by
  simp only [mix, FactorialTail.polynomialPart, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ =>
    single ha w e (he e) ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hh) h i

theorem reduce (ha : Aligned (dim k) m r N)
    (he : ∀ e : Vertex k, offset m (embed e) ≤ N) (hu : Kills m u) (w : ℕ → ℕ → ℝ) :
    mix m u (fun n => ∑ h ∈ range (k+1), FactorialTail.polynomialPart h (w h) n) N =
      small m u (w k) N := by
  have hin : mix m u (fun n => ∑ h ∈ range (k+1), FactorialTail.polynomialPart h (w h) n) N =
      ∑ h ∈ range (k+1), mix m u (FactorialTail.polynomialPart h (w h)) N := by
    simp only [mix, mul_sum]; rw [sum_comm]
  rw [hin, sum_range_succ]
  have hz : ∑ h ∈ range k, mix m u (FactorialTail.polynomialPart h (w h)) N = 0 := by
    refine sum_eq_zero fun h hh => ?_
    have ht := mem_range.mp hh
    rw [expand ha he _ ht.le]
    exact sum_eq_zero fun j _ => sum_eq_zero fun i hi =>
      cancel hu ht.le (by have := mem_range.mp hi; omega) (w h) N j
  rw [hz, zero_add, expand ha he _ le_rfl, small, sum_comm (s := univ) (t := range (k+1))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_succ, sum_eq_zero (fun i hi => cancel hu le_rfl (mem_range.mp hi) (w k) N j),
    zero_add]
  refine sum_congr rfl fun e _ => ?_
  unfold piece weight FactorialTail.normalized
  rw [pow_succ (↑(N + shift m (embed e) j) : ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end MixedFactorial
