import Support

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι]

lemma inner_sub_right (x y z : ι → ℂ) : inner x (y-z) = inner x y - inner x z := by
  simp [inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma inner_smul_right (x y : ι → ℂ) (c : ℂ) : inner x (c • y) = c * inner x y := by
  rw [inner, inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma inner_sub_left (x y z : ι → ℂ) : inner (x-y) z = inner x z - inner y z := by
  rw [← inner_symm z (x-y),inner_sub_right,star_sub,inner_symm,inner_symm]

lemma inner_smul_left (x y : ι → ℂ) (c : ℂ) : inner (c • x) y = star c * inner x y := by
  rw [← inner_symm y (c • x), inner_smul_right, star_mul, inner_symm]
  ring

lemma inner_self_re_nonneg (x : ι → ℂ) : 0 ≤ (inner x x).re := by
  rw [inner, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj _
  rw [h, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma proj_mulVec_eq (x y : ι → ℂ) : (proj x).mulVec y = inner x y • x := by
  funext i
  simp only [proj,Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,inner]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma proj_act (R : Matrix ι ι ℂ) (v : ι → ℂ) (h : R.mulVec v = v) : R * proj v = proj v := by
  rw [proj, Matrix.mul_vecMulVec, h]

theorem orthonormal_pair_support (x y : ι → ℂ) (hx : inner x x = 1) (hy : inner y y = 1)
    (hd : proj x - proj y ≠ 0) :
    ∃ z : ι → ℂ, inner z z = 1 ∧ inner x z = 0 ∧
      (proj x + proj z) * (proj x - proj y) = proj x - proj y := by
  let c := inner x y
  let v := y - c • x
  have hvx : inner x v = 0 := by
    simp [v,c,inner_sub_right,inner_smul_right,hx]
  have hvv : inner v v = (1 - Complex.normSq c : ℝ) := by
    dsimp only [v]
    rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_left,
        inner_smul_left,inner_smul_right,hx,hy]
    have hc : inner y x = star c := (inner_symm x y).symm
    change 1 - c * inner y x - (star c * c - star c * (c * 1)) = _
    rw [hc]
    have hmul : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj _
    push_cast
    linear_combination -hmul
  have hnonneg : 0 ≤ 1 - Complex.normSq c := by
    have h := inner_self_re_nonneg v
    rw [hvv, Complex.ofReal_re] at h
    exact h
  have hne := norm_overlap_ne_one x y hx hy hd
  have hp : 0 < 1 - Complex.normSq c := by
    apply lt_of_le_of_ne hnonneg
    intro he
    apply hne
    dsimp [c] at he
    linarith
  let r := Real.sqrt (1 - Complex.normSq c)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hr2 : r*r = 1 - Complex.normSq c := by
    dsimp only [r]
    rw [← pow_two, Real.sq_sqrt hnonneg]
  let z := (↑r : ℂ)⁻¹ • v
  have hxz : inner x z = 0 := by simp [z,inner_smul_right,hvx]
  have hzx : inner z x = 0 := by rw [← inner_symm x z, hxz,star_zero]
  have hzz : inner z z = 1 := by
    dsimp only [z]
    rw [inner_smul_left,inner_smul_right,hvv,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
    have hr2C : (r : ℂ) * (r : ℂ) = ((1 - Complex.normSq c : ℝ) : ℂ) := by exact_mod_cast hr2
    rw [← hr2C]
    field_simp
  refine ⟨z,hzz,hxz,?_⟩
  let R := proj x + proj z
  have hRx : R.mulVec x = x := by
    simp [R,Matrix.add_mulVec,proj_mulVec_eq,hx,hzx]
  have hRz : R.mulVec z = z := by
    simp [R,Matrix.add_mulVec,proj_mulVec_eq,hxz,hzz]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hydecomp : y = c • x + (r : ℂ) • z := by
    dsimp only [z,v]
    rw [smul_smul,mul_inv_cancel₀ hrC,one_smul]
    abel
  have hRy : R.mulVec y = y := by
    rw [hydecomp,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hRx,hRz]
  change R * (proj x - proj y) = proj x - proj y
  rw [mul_sub,proj_act R x hRx,proj_act R y hRy]

end TsallisEquality
