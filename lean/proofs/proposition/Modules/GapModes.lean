import ModeSolution

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma overlap_entry (v u : ι → ι → ℂ) (i j : ι) :
    ((basisMat v).conjTranspose * basisMat u) i j = inner (v i) (u j) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basisMat,inner]

lemma difference_modes (v u : ι → ι → ℂ) (e f : ι → ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0) (i j : ι) :
    basisTransform (basisMat v) (basisMat u)
      ((∑ i, (e i : ℂ) • proj (v i)) - ∑ j, (f j : ℂ) • proj (u j)) i j =
      ((e i - f j : ℝ) : ℂ) * inner (v i) (u j) := by
  let U := basisMat v
  let V := basisMat u
  let E := Matrix.diagonal (fun i => (e i : ℂ))
  let F := Matrix.diagonal (fun j => (f j : ℂ))
  have hUL : U.conjTranspose * U = 1 := basis_left_unitary v hv
  have hVL : V.conjTranspose * V = 1 := basis_left_unitary u hu
  rw [spectral_sum_matrix,spectral_sum_matrix]
  change (U.conjTranspose*(U*E*U.conjTranspose-V*F*V.conjTranspose)*V) i j = _
  have h1 : U.conjTranspose*(U*E*U.conjTranspose)*V = E*(U.conjTranspose*V) := by
    simp only [←Matrix.mul_assoc,hUL,Matrix.one_mul]
  have h2 : U.conjTranspose*(V*F*V.conjTranspose)*V = (U.conjTranspose*V)*F := by
    simp only [Matrix.mul_assoc,hVL,Matrix.mul_one]
  rw [mul_sub,sub_mul,h1,h2]
  simp only [Matrix.sub_apply,E,F,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  change (e i : ℂ)*((basisMat v).conjTranspose*basisMat u) i j -
    ((basisMat v).conjTranspose*basisMat u) i j*(f j : ℂ) = _
  rw [overlap_entry]
  ring

lemma difference_mode_norm (v u : ι → ι → ℂ) (e f : ι → ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0) (i j : ι) :
    Complex.normSq (basisTransform (basisMat v) (basisMat u)
      ((∑ i, (e i : ℂ) • proj (v i)) - ∑ j, (f j : ℂ) • proj (u j)) i j) =
      (e i-f j)^2 * Complex.normSq (inner (v i) (u j)) := by
  rw [difference_modes v u e f hv hu,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

noncomputable def resolventModes (v u : ι → ι → ℂ) (e f : ι → ℝ) (s t : ℝ) : ℝ :=
  ∑ i, ∑ j, (e i-f j)^2 * Complex.normSq (inner (v i) (u j)) / modeDenom s t (e i) (f j)

lemma resolvent_modes_energy (v u : ι → ι → ℂ) (e f : ι → ℝ) (s t : ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0) :
    let D := (∑ i, (e i : ℂ) • proj (v i)) - ∑ j, (f j : ℂ) • proj (u j)
    hsInner D (modeSolution (basisMat v) (basisMat u) e f s t D) = resolventModes v u e f s t := by
  dsimp only
  rw [modeSolution_energy _ _ _ _ _ _ _ (basis_left_unitary v hv) (basis_right_unitary v hv)
    (basis_left_unitary u hu) (basis_right_unitary u hu)]
  simp_rw [difference_mode_norm v u e f hv hu]
  rfl

end TsallisEquality
