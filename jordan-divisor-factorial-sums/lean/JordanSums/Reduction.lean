module

public import JordanSums.Kernel
public import PeriodicFactorial.Obstruction

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m N r : ℕ} {u : Vertex k → ℝ}

def mix (m : ℕ) (u : Vertex k → ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, u e * f (idx m N (embed e))

def phi (b : Bool) (k n : ℕ) : ℝ := (term b k n : ℝ) / (n:ℝ)^k

def approx (b : Bool) (h : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (h+1), ∑ i ∈ range (h+1),
    w j * (Nat.stirlingSecond i j : ℝ) * (term b h (n+(j+1)) : ℝ) / (n+(j+1) : ℕ)^(i+1)

def weight (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (e : Vertex k) (j : ℕ) : ℝ :=
  u e * ratio b m k k e * w j * Nat.stirlingSecond k j

def small (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, ∑ j ∈ range (k+1),
    weight b m u w e j * (phi b k (N + shift m (embed e) j) / (N + shift m (embed e) j : ℕ))

def leading (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ e, ∑ j ∈ range (k+1), weight b m u w e j * phi b k (N + shift m (embed e) j)

def piece (b : Bool) (m : ℕ) (u : Vertex k → ℝ) (h : ℕ) (w : ℕ → ℝ) (N j i : ℕ) (e : Vertex k) : ℝ :=
  u e * ratio b m h i e * (w j * Nat.stirlingSecond i j * (term b h (N + shift m (embed e) j) : ℝ) /
    (N + shift m (embed e) j : ℕ) ^ (i+1))

theorem cancel (b : Bool) (hu : Kills m u) {h i : ℕ} (hh : h ≤ k) (hi : i < k)
    (w : ℕ → ℝ) (N j : ℕ) : ∑ e, piece b m u h w N j i e = 0 := by
  by_cases hj : i < j
  · simp [piece, Nat.stirlingSecond_eq_zero_of_lt hj]
  · exact hu b h hh i hi j (by omega) (fun s =>
      w j * Nat.stirlingSecond i j * (term b h (N+s) : ℝ) / (N+s : ℕ) ^ (i+1))

theorem single (b : Bool) (ha : Aligned (dim k) m r N) (w : ℕ → ℝ) (e : Vertex k)
    (he : offset m (embed e) ≤ N) {j : ℕ} (hj : j ≤ k) (h i : ℕ) :
    u e * (w j * (Nat.stirlingSecond i j : ℝ) * (term b h (idx m N (embed e) + (j+1)) : ℝ) /
        (idx m N (embed e) + (j+1) : ℕ) ^ (i+1)) = piece b m u h w N j i e := by
  have hp : (slope m (embed e) : ℝ) ≠ 0 := by exact_mod_cast (slope_pos m (embed e)).ne'
  have hs : (term b h (slope m (embed e)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (term_pos b h (slope_pos _ _)).ne'
  rw [piece, ratio, ← factor_shift ha (embed e) he j,
    term_mul b h (slope_pos _ _) (by omega) (cop_idx ha _ (hj.trans (fits k))),
    Nat.cast_mul, Nat.cast_mul, mul_pow]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem expand (b : Bool) (ha : Aligned (dim k) m r N)
    (he : ∀ e : Vertex k, offset m (embed e) ≤ N) (h : ℕ) (hh : h ≤ k)
    (w : ℕ → ℝ) :
    mix m u (approx b h w) N =
      ∑ j ∈ range (h+1), ∑ i ∈ range (h+1), ∑ e, piece b m u h w N j i e := by
  simp only [mix, approx, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ =>
    single b ha w e (he e) ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hh) h i

theorem reduce (b : Bool) (ha : Aligned (dim k) m r N)
    (he : ∀ e : Vertex k, offset m (embed e) ≤ N) (hu : Kills m u) (w : ℕ → ℕ → ℝ) :
    mix m u (fun n => ∑ h ∈ range (k+1), approx b h (w h) n) N =
      small b m u (w k) N := by
  have hin : mix m u (fun n => ∑ h ∈ range (k+1), approx b h (w h) n) N =
      ∑ h ∈ range (k+1), mix m u (approx b h (w h)) N := by
    simp only [mix, mul_sum]; rw [sum_comm]
  rw [hin, sum_range_succ]
  have hz : ∑ h ∈ range k, mix m u (approx b h (w h)) N = 0 := by
    refine sum_eq_zero fun h hh => ?_
    have ht := mem_range.mp hh
    rw [expand b ha he _ ht.le]
    exact sum_eq_zero fun j _ => sum_eq_zero fun i hi =>
      cancel b hu ht.le (by have := mem_range.mp hi; omega) (w h) N j
  rw [hz, zero_add, expand b ha he _ le_rfl, small, sum_comm (s := univ) (t := range (k+1))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_succ, sum_eq_zero (fun i hi => cancel b hu le_rfl (mem_range.mp hi) (w k) N j),
    zero_add]
  refine sum_congr rfl fun e _ => ?_
  unfold piece weight phi
  rw [pow_succ (↑(N + shift m (embed e) j) : ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end JordanSums
