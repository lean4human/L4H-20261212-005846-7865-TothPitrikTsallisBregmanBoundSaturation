import BregmanSpectral

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι]

noncomputable def hsInner (X Y : Matrix ι ι ℂ) : ℝ := (Matrix.trace (X.conjTranspose * Y)).re

lemma hsInner_coords (X Y : Matrix ι ι ℂ) : hsInner X Y = dotProduct (coords X) (coords Y) := by
  simp only [hsInner,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,coords,Bool.false_eq_true,↓reduceIte]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.mul_re]
  simp

lemma hsInner_symm (X Y : Matrix ι ι ℂ) : hsInner X Y = hsInner Y X := by
  rw [hsInner_coords,hsInner_coords,dotProduct_comm]

lemma hsInner_add_right (X Y Z : Matrix ι ι ℂ) : hsInner X (Y+Z) = hsInner X Y + hsInner X Z := by
  simp [hsInner,mul_add,Matrix.trace_add]

lemma hsInner_sub_right (X Y Z : Matrix ι ι ℂ) : hsInner X (Y-Z) = hsInner X Y - hsInner X Z := by
  simp [hsInner,mul_sub,Matrix.trace_sub]

lemma hsInner_smul_right (c : ℝ) (X Y : Matrix ι ι ℂ) :
    hsInner X ((c : ℂ) • Y) = c * hsInner X Y := by
  simp [hsInner,Matrix.mul_smul,Matrix.trace_smul,Complex.mul_re]

lemma hsInner_add_left (X Y Z : Matrix ι ι ℂ) : hsInner (X+Y) Z = hsInner X Z + hsInner Y Z := by
  rw [hsInner_symm,hsInner_add_right,hsInner_symm Z X,hsInner_symm Z Y]

lemma hsInner_sub_left (X Y Z : Matrix ι ι ℂ) : hsInner (X-Y) Z = hsInner X Z - hsInner Y Z := by
  rw [hsInner_symm,hsInner_sub_right,hsInner_symm Z X,hsInner_symm Z Y]

lemma hsInner_smul_left (c : ℝ) (X Y : Matrix ι ι ℂ) :
    hsInner ((c : ℂ) • X) Y = c * hsInner X Y := by
  rw [hsInner_symm,hsInner_smul_right,hsInner_symm Y X]

lemma hsInner_self (X : Matrix ι ι ℂ) : hsInner X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [hsInner_coords,← coords_energy]
  simp [dotProduct,energy,pow_two]

lemma hsInner_self_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsInner X X := by
  rw [hsInner_self]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))

lemma hsInner_self_eq_zero (X : Matrix ι ι ℂ) : hsInner X X = 0 ↔ X = 0 := by
  constructor
  · rw [hsInner_self]
    intro h
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => Complex.normSq_nonneg (X i j)))).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg
      (X i j))).mp (hs i (Finset.mem_univ i))
    simpa using Complex.normSq_eq_zero.mp (hj j (Finset.mem_univ j))
  · intro h
    simp [h,hsInner]

lemma hsInner_left_matrix (A X Y : Matrix ι ι ℂ) (hA : A.conjTranspose=A) :
    hsInner X (A*Y) = hsInner (A*X) Y := by
  simp [hsInner,Matrix.conjTranspose_mul,hA,Matrix.mul_assoc]

lemma hsInner_right_matrix (B X Y : Matrix ι ι ℂ) (hB : B.conjTranspose=B) :
    hsInner X (Y*B) = hsInner (X*B) Y := by
  unfold hsInner
  rw [Matrix.conjTranspose_mul,hB,←Matrix.mul_assoc,Matrix.trace_mul_cycle]

variable [DecidableEq ι]

lemma hsInner_basis_invariant (U V X Y : Matrix ι ι ℂ)
    (hU : U*U.conjTranspose=1) (hV : V*V.conjTranspose=1) :
    hsInner (U.conjTranspose*X*V) (U.conjTranspose*Y*V) = hsInner X Y := by
  unfold hsInner
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h : (V.conjTranspose * (X.conjTranspose * U)) * (U.conjTranspose * Y * V) =
      V.conjTranspose * (X.conjTranspose*Y) * V := by
    simp only [Matrix.mul_assoc]
    conv_lhs => rw [← Matrix.mul_assoc U U.conjTranspose (Y*V),hU,Matrix.one_mul]
  rw [h,Matrix.trace_mul_cycle,← Matrix.mul_assoc,hV,Matrix.one_mul]

end TsallisEquality
