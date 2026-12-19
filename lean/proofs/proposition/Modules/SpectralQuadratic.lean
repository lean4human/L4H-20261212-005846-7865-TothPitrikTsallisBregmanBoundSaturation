import Quadratic

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
lemma orthogonal_proj_mul (v : κ → ι → ℂ)
    (hv : ∀ i j, inner (v i) (v j) = if i = j then 1 else 0) (i j : κ) :
    proj (v i) * proj (v j) = if i = j then proj (v i) else 0 := by
  rw [proj_mul, hv]
  split_ifs with h
  · subst j
    simp [proj]
  · simp

lemma square_spectral (v : κ → ι → ℂ) (e : κ → ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i = j then 1 else 0) :
    (∑ k, (e k : ℂ) • proj (v k)) * (∑ k, (e k : ℂ) • proj (v k)) =
      ∑ k, (Real.rpow (e k) 2 : ℂ) • proj (v k) := by
  classical
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, orthogonal_proj_mul v hv]
  simp only [smul_ite, smul_zero]
  have heq : (∑ x, if i = x then (e x : ℂ) • (e i : ℂ) • proj (v i) else 0) =
      (e i : ℂ) • (e i : ℂ) • proj (v i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Ne.symm hbi]
    · simp
  rw [heq, smul_smul, ← Complex.ofReal_mul]
  have hp : e i * e i = Real.rpow (e i) 2 := by
    exact (pow_two (e i)).symm.trans (Real.rpow_two (e i)).symm
  rw [hp]

omit [Fintype ι] [DecidableEq κ] in
lemma first_spectral (v : κ → ι → ℂ) (e : κ → ℝ) :
    (∑ k, (Real.rpow (e k) 1 : ℂ) • proj (v k)) = ∑ k, (e k : ℂ) • proj (v k) := by
  simp

lemma trace_difference (A B : Matrix ι ι ℂ) :
    (Matrix.trace (A*A)).re / 2 + (Matrix.trace (B*B)).re / 2 -
      (Matrix.trace (A*B)).re = (Matrix.trace ((A-B)*(A-B))).re / 2 := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm B A]
  simp only [Complex.sub_re]
  ring

end TsallisEquality
