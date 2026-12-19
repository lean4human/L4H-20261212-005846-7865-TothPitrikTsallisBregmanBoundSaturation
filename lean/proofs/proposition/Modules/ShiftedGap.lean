import GapModes

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def average (w : κ → ℝ) (A : κ → CMat (ι := ι)) : CMat (ι := ι) := ∑ k, (w k : ℂ) • A k

lemma hsInner_average_right (w : κ → ℝ) (A : κ → CMat (ι := ι)) (X : CMat (ι := ι)) :
    hsInner X (average w A) = ∑ k, w k * hsInner X (A k) := by
  unfold hsInner average
  rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_smul,Matrix.trace_smul,Complex.mul_re]

omit [Fintype ι] in
lemma average_const (w : κ → ℝ) (hw : ∑ k, w k = 1) (X : CMat (ι := ι)) :
    average w (fun _ => X) = X := by
  unfold average
  rw [← Finset.sum_smul]
  have hw' : ∑ k, (w k : ℂ) = 1 := by exact_mod_cast hw
  rw [hw', one_smul]

lemma shifted_average (w : κ → ℝ) (hw : ∑ k, w k = 1) (A B : κ → CMat (ι := ι))
    (s t : ℝ) (X : CMat (ι := ι)) :
    shifted (average w A) (average w B) s t X = average w (fun k => shifted (A k) (B k) s t X) := by
  have h0 := average_const w hw ((s : ℂ) • X)
  unfold shifted average at *
  rw [Matrix.sum_mul,Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_add,Finset.sum_add_distrib]
  rw [h0]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul,smul_smul,mul_comm]
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul,smul_smul,mul_comm]

lemma shifted_quad_sub (A B X Y : CMat (ι := ι)) (s t : ℝ)
    (hA : A.conjTranspose=A) (hB : B.conjTranspose=B) :
    hsInner (X-Y) (shifted A B s t (X-Y)) = hsInner X (shifted A B s t X) -
      2 * hsInner Y (shifted A B s t X) + hsInner Y (shifted A B s t Y) := by
  classical
  rw [shifted_sub,hsInner_sub_left,hsInner_sub_right,hsInner_sub_right,
    shifted_symm A B X Y s t hA hB,hsInner_symm (shifted A B s t X) Y]
  ring

theorem shifted_ensemble_gap (w : κ → ℝ) (hw : ∑ k, w k = 1)
    (A B D X : κ → CMat (ι := ι)) (Y : CMat (ι := ι)) (s t : ℝ)
    (hA : ∀ k, (A k).conjTranspose=A k) (hB : ∀ k, (B k).conjTranspose=B k)
    (hx : ∀ k, shifted (A k) (B k) s t (X k) = D k)
    (hy : shifted (average w A) (average w B) s t Y = average w D) :
    (∑ k, w k * hsInner (D k) (X k)) - hsInner (average w D) Y =
      ∑ k, w k * hsInner (X k-Y) (shifted (A k) (B k) s t (X k-Y)) := by
  simp_rw [shifted_quad_sub _ _ _ _ s t (hA _) (hB _),hx,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hcross : (∑ k, w k * (2*hsInner Y (D k))) = 2 * hsInner Y (average w D) := by
    rw [hsInner_average_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hlast : (∑ k, w k * hsInner Y (shifted (A k) (B k) s t Y)) = hsInner Y (average w D) := by
    rw [← hsInner_average_right,← shifted_average w hw A B s t Y,hy]
  rw [hcross,hlast,hsInner_symm (average w D) Y]
  have hsym : (∑ k, w k * hsInner (D k) (X k)) = ∑ k, w k * hsInner (X k) (D k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hsInner_symm (D k)]
  rw [hsym]
  ring

end TsallisEquality
