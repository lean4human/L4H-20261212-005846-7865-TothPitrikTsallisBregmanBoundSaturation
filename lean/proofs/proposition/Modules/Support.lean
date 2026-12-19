import Geometry

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι]

lemma proj_idem (x : ι → ℂ) (hx : inner x x = 1) : proj x * proj x = proj x := by
  rw [proj_mul, hx, one_smul]
  rfl

lemma inner_mul (x y : ι → ℂ) : inner x y * inner y x = (Complex.normSq (inner x y) : ℂ) := by
  have h : inner y x = star (inner x y) := (inner_symm x y).symm
  rw [h]
  exact Complex.mul_conj _

lemma proj_sandwich (x y : ι → ℂ) :
    proj x * proj y * proj x = (Complex.normSq (inner x y) : ℂ) • proj x := by
  rw [proj_mul, Matrix.smul_mul]
  change inner x y • (Matrix.vecMulVec x (star y) * Matrix.vecMulVec x (star x)) = _
  rw [Matrix.vecMulVec_mul_vecMulVec]
  change inner x y • Matrix.vecMulVec x ((star y ⬝ᵥ x) • star x) = _
  have h : star y ⬝ᵥ x = inner y x := rfl
  rw [h]
  have h' : Matrix.vecMulVec x (inner y x • star x) = inner y x • proj x := by
    ext i j
    simp [proj, Matrix.vecMulVec_apply, mul_left_comm]
  rw [h', smul_smul, inner_mul]

lemma difference_sq_mul_proj (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1) :
    let D := proj x - proj y
    D * D * proj x = (1 - (Complex.normSq (inner x y) : ℂ)) • proj x := by
  dsimp only
  rw [sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul]
  rw [proj_idem x hx, proj_idem y hy, proj_idem x hx, proj_sandwich]
  rw [Matrix.mul_assoc (proj y) (proj x) (proj x), proj_idem x hx]
  rw [sub_smul, one_smul]
  abel

lemma norm_overlap_ne_one (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1)
    (hd : proj x - proj y ≠ 0) : Complex.normSq (inner x y) ≠ 1 := by
  intro h
  have htrace := difference_trace x y hx hy
  rw [h] at htrace
  have hherm : (proj x - proj y).conjTranspose = proj x - proj y := by
    simp [Matrix.conjTranspose_sub, proj_hermitian]
  rw [hermitian_trace_sq _ hherm] at htrace
  simp only [sub_self, mul_zero] at htrace
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => Complex.normSq_nonneg ((proj x - proj y) i j)))).mp htrace
  apply hd
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg
    ((proj x - proj y) i j))).mp (h1 i (Finset.mem_univ i))
  simpa using Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))

lemma supported_by_difference (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1)
    (R : Matrix ι ι ℂ) (hd : proj x - proj y ≠ 0)
    (hR : R * (proj x - proj y) = proj x - proj y) : R * proj x = proj x := by
  let D := proj x - proj y
  let c : ℂ := 1 - (Complex.normSq (inner x y) : ℂ)
  have hc : c ≠ 0 := by
    have hne := norm_overlap_ne_one x y hx hy hd
    intro hh
    apply hne
    have hq := congrArg Complex.re hh
    simp [c] at hq
    linarith
  have h := difference_sq_mul_proj x y hx hy
  change D * D * proj x = c • proj x at h
  have hh : c • (R * proj x) = c • proj x := by
    rw [← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, h]
  apply (smul_right_injective _ hc) hh

end TsallisEquality
