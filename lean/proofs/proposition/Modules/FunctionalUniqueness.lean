import SpectralBasis

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma spectral_functions_unique (v u : ι → ι → ℂ) (e f : ι → ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0)
    (h : (∑ k, (e k : ℂ) • proj (v k)) = ∑ k, (f k : ℂ) • proj (u k))
    (F : ℝ → ℂ) :
    (∑ k, F (e k) • proj (v k)) = ∑ k, F (f k) • proj (u k) := by
  let V := basisMat v
  let U := basisMat u
  let E := Matrix.diagonal (fun k => (e k : ℂ))
  let D := Matrix.diagonal (fun k => (f k : ℂ))
  have hVL : V.conjTranspose * V = 1 := basis_left_unitary v hv
  have hVR : V * V.conjTranspose = 1 := basis_right_unitary v hv
  have hUL : U.conjTranspose * U = 1 := basis_left_unitary u hu
  have hUR : U * U.conjTranspose = 1 := basis_right_unitary u hu
  simp_rw [spectral_sum_matrix] at h ⊢
  change V*E*V.conjTranspose = U*D*U.conjTranspose at h
  have hw : E * (V.conjTranspose*U) = (V.conjTranspose*U)*D := by
    calc
      E * (V.conjTranspose*U) = V.conjTranspose * (V*E*V.conjTranspose) * U := by
        simp only [← Matrix.mul_assoc,hVL,Matrix.one_mul]
      _ = V.conjTranspose * (U*D*U.conjTranspose) * U := by rw [h]
      _ = (V.conjTranspose*U)*D := by
        simp only [Matrix.mul_assoc,hUL,Matrix.mul_one]
  have hF : Matrix.diagonal (fun i => F (e i)) * (V.conjTranspose*U) =
      (V.conjTranspose*U) * Matrix.diagonal (fun i => F (f i)) := by
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hw
    change (E*(V.conjTranspose*U)) i j = ((V.conjTranspose*U)*D) i j at hij
    simp only [E,D,Matrix.diagonal_mul,Matrix.mul_diagonal] at hij
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : e i = f j
    · rw [he,mul_comm]
    · have hne : (e i : ℂ) - (f j : ℂ) ≠ 0 := by
        exact sub_ne_zero.mpr (by exact_mod_cast he)
      have hzero : ((V.conjTranspose*U) i j) = 0 := by
        apply (mul_eq_zero.mp (show ((e i : ℂ)-(f j : ℂ))*((V.conjTranspose*U) i j)=0 by
          rw [sub_mul,mul_comm (f j : ℂ),hij,sub_self])).resolve_left hne
      simp [hzero]
  change V * Matrix.diagonal (fun k => F (e k)) * V.conjTranspose =
      U * Matrix.diagonal (fun k => F (f k)) * U.conjTranspose
  calc
    _ = V * (Matrix.diagonal (fun k => F (e k)) * (V.conjTranspose*U)) * U.conjTranspose := by
      simp only [Matrix.mul_assoc,hUR,Matrix.mul_one]
    _ = V * ((V.conjTranspose*U) * Matrix.diagonal (fun k => F (f k))) * U.conjTranspose := by rw [hF]
    _ = _ := by simp only [← Matrix.mul_assoc,hVR,Matrix.one_mul]

end TsallisEquality
