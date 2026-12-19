import QuadraticTarget

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma pair_trace_orthogonal (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1) :
    Matrix.trace ((proj x + proj y) * (proj x - proj y)) = 0 := by
  rw [add_mul, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (proj y) (proj x), proj_trace x x, proj_trace y y, hx, hy]
  simp

lemma equal_purities_of_constant_difference (w : κ → ℝ) (x y : κ → ι → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hx : ∀ k, inner (x k) (x k) = 1)
    (hy : ∀ k, inner (y k) (y k) = 1) (A B : Matrix ι ι ℂ)
    (ha : (∑ k, (w k : ℂ) • proj (x k)) = A)
    (hb : (∑ k, (w k : ℂ) • proj (y k)) = B)
    (hd : ∀ k, 0 < w k → proj (x k) - proj (y k) = A - B) :
    Matrix.trace (A * A) = Matrix.trace (B * B) := by
  have h : Matrix.trace ((A+B)*(A-B)) = 0 := by
    have hsum : A+B = ∑ k, (w k : ℂ) • (proj (x k) + proj (y k)) := by
      rw [← ha, ← hb]
      simp [smul_add, Finset.sum_add_distrib]
    rw [hsum, Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro k _
    rcases (hw k).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [Matrix.smul_mul, Matrix.trace_smul, ← hd k hp,
        pair_trace_orthogonal _ _ (hx k) (hy k), smul_zero]
  rw [add_mul, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm B A] at h
  linear_combination h

end TsallisEquality
