import Necessity
import ScalarTaylor

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basisMat (v : ι → ι → ℂ) : Matrix ι ι ℂ := fun i j => v j i

lemma basis_left_unitary (v : ι → ι → ℂ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0) :
    (basisMat v).conjTranspose * basisMat v = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basisMat,Matrix.one_apply]
  exact hv i j

lemma basis_right_unitary (v : ι → ι → ℂ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0) :
    basisMat v * (basisMat v).conjTranspose = 1 :=
  mul_eq_one_comm.mp (basis_left_unitary v hv)

lemma proj_sum_eq_one (v : ι → ι → ℂ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0) :
    ∑ k, proj (v k) = 1 := by
  rw [← basis_right_unitary v hv]
  ext i j
  simp [Matrix.sum_apply,proj,Matrix.vecMulVec_apply,basisMat,Matrix.mul_apply,Matrix.conjTranspose_apply]

lemma spectral_sum_matrix (v : ι → ι → ℂ) (e : ι → ℂ) :
    ∑ k, e k • proj (v k) = basisMat v * Matrix.diagonal e * (basisMat v).conjTranspose := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.sum_apply,proj,Matrix.vecMulVec_apply,basisMat,Matrix.conjTranspose_apply,Matrix.smul_apply,Pi.star_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma eigen_on_basis (v : ι → ι → ℂ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (e : ι → ℂ) (i : ι) :
    (∑ k, e k • proj (v k)).mulVec (v i) = e i • v i := by
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec,proj_mulVec_eq,hv]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

omit [DecidableEq ι] in
lemma trace_proj (v : ι → ℂ) (h : inner v v = 1) : Matrix.trace (proj v) = 1 := by
  rw [← proj_idem v h,proj_trace,h]
  simp

lemma trace_spectral (v : ι → ι → ℂ) (e : ι → ℂ)
    (hv : ∀ i, inner (v i) (v i) = 1) :
    Matrix.trace (∑ k, e k • proj (v k)) = ∑ k, e k := by
  rw [Matrix.trace_sum]
  simp [Matrix.trace_smul, trace_proj, hv]

lemma trace_two_spectral (v u : ι → ι → ℂ) (e f : ι → ℝ) :
    (Matrix.trace ((∑ k, (e k : ℂ) • proj (v k)) * (∑ k, (f k : ℂ) • proj (u k)))).re =
      ∑ i, ∑ j, e i * f j * Complex.normSq (inner (v i) (u j)) := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,proj_trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_mul,Complex.mul_re]
  ring

end TsallisEquality
