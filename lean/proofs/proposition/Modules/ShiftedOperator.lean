import HSInner

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev CMat := Matrix ι ι ℂ

noncomputable def shifted (A B : CMat (ι := ι)) (s u : ℝ) (X : CMat (ι := ι)) : CMat (ι := ι) :=
  (s : ℂ) • X + (u : ℂ) • (A*X) + ((1-u : ℝ) : ℂ) • (X*B)

noncomputable def basisTransform (U V X : CMat (ι := ι)) := U.conjTranspose * X * V

lemma shifted_add (A B : CMat (ι := ι)) (s u : ℝ) (X Y : CMat (ι := ι)) :
    shifted A B s u (X+Y) = shifted A B s u X + shifted A B s u Y := by
  simp only [shifted,mul_add,add_mul,smul_add]
  abel

lemma shifted_sub (A B : CMat (ι := ι)) (s u : ℝ) (X Y : CMat (ι := ι)) :
    shifted A B s u (X-Y) = shifted A B s u X - shifted A B s u Y := by
  simp only [shifted,mul_sub,sub_mul,smul_sub]
  abel

lemma shifted_symm (A B X Y : CMat (ι := ι)) (s u : ℝ)
    (hA : A.conjTranspose=A) (hB : B.conjTranspose=B) :
    hsInner X (shifted A B s u Y) = hsInner (shifted A B s u X) Y := by
  simp only [shifted,hsInner_add_left,hsInner_add_right,hsInner_smul_left,hsInner_smul_right,
    hsInner_left_matrix A X Y hA,hsInner_right_matrix B X Y hB]

lemma shifted_modes (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (X : CMat (ι := ι))
    (hUL : U.conjTranspose*U=1) (hVL : V.conjTranspose*V=1) (i j : ι) :
    basisTransform U V (shifted (U*Matrix.diagonal (fun i => (e i : ℂ))*U.conjTranspose)
      (V*Matrix.diagonal (fun j => (f j : ℂ))*V.conjTranspose) s u X) i j =
      ((s + u*e i + (1-u)*f j : ℝ) : ℂ) * basisTransform U V X i j := by
  let E := Matrix.diagonal (fun i => (e i : ℂ))
  let F := Matrix.diagonal (fun j => (f j : ℂ))
  let Y := basisTransform U V X
  have hA : U.conjTranspose * ((U*E*U.conjTranspose)*X) * V = E*Y := by
    simp only [Y,basisTransform,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.conjTranspose U, hUL, Matrix.one_mul]
  have hB : U.conjTranspose * (X*(V*F*V.conjTranspose)) * V = Y*F := by
    simp only [Y,basisTransform,Matrix.mul_assoc]
    rw [hVL, Matrix.mul_one]
  change (U.conjTranspose * ((s : ℂ) • X + (u : ℂ) • ((U*E*U.conjTranspose)*X) +
    ((1-u : ℝ) : ℂ) • (X*(V*F*V.conjTranspose))) * V) i j = _
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,hA,hB]
  change (((s : ℂ) • Y + (u : ℂ) • (E*Y) + ((1-u : ℝ) : ℂ) • (Y*F)) i j) = _
  simp only [Matrix.add_apply,Matrix.smul_apply,E,F,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  change _ = (↑s + ↑u * ↑(e i) + (1-↑u) * ↑(f j)) * Y i j
  ring

lemma basisTransform_inj (U V : CMat (ι := ι)) (hUR : U*U.conjTranspose=1) (hVR : V*V.conjTranspose=1) :
    Function.Injective (basisTransform U V) := by
  intro X Y h
  have h' := congrArg (fun Z => U*Z*V.conjTranspose) h
  simp only [basisTransform] at h'
  have transform (Z : CMat (ι := ι)) : U*(U.conjTranspose*Z*V)*V.conjTranspose=Z := by
    simp only [Matrix.mul_assoc]
    rw [hVR,Matrix.mul_one,← Matrix.mul_assoc U U.conjTranspose Z,hUR,Matrix.one_mul]
  simpa only [transform] using h'

end TsallisEquality
