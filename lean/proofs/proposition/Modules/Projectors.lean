import Mathlib

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι]

noncomputable def inner (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i
noncomputable def proj (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (star x)

lemma inner_symm (x y : ι → ℂ) : star (inner x y) = inner y x := by
  rw [inner, inner, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star]

lemma proj_mul (x y : ι → ℂ) :
    proj x * proj y = inner x y • Matrix.vecMulVec x (star y) := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, inner]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma proj_trace (x y : ι → ℂ) :
    Matrix.trace (proj x * proj y) = (Complex.normSq (inner x y) : ℂ) := by
  rw [proj_mul, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  have h : (x ⬝ᵥ star y) = inner y x := by
    simp only [dotProduct, inner, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  have hconj : inner y x = star (inner x y) := (inner_symm x y).symm
  rw [hconj]
  exact Complex.mul_conj _

lemma difference_trace (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1) :
    (Matrix.trace ((proj x - proj y) * (proj x - proj y))).re =
      2 * (1 - Complex.normSq (inner x y)) := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
  rw [proj_trace, proj_trace, proj_trace, proj_trace, hx, hy]
  have hn : Complex.normSq (inner y x) = Complex.normSq (inner x y) := by
    rw [← inner_symm x y]
    exact Complex.normSq_conj _
  rw [hn]
  simp
  ring

omit [Fintype ι] in
lemma proj_hermitian (x : ι → ℂ) : (proj x).conjTranspose = proj x := by
  ext i j
  simp [proj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

lemma hermitian_trace_sq (A : Matrix ι ι ℂ) (h : A.conjTranspose = A) :
    (Matrix.trace (A * A)).re = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : star (A i j) = A j i := by
    exact congrArg (fun M : Matrix ι ι ℂ => M j i) h
  rw [← hij]
  exact congrArg Complex.re (Complex.mul_conj _)

end TsallisEquality
