import ShiftedOperator

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def modeDenom (s u a b : ℝ) : ℝ := s + u*a + (1-u)*b

noncomputable def modeSolution (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (D : CMat (ι := ι)) : CMat (ι := ι) :=
  U * Matrix.of (fun i j => ((modeDenom s u (e i) (f j) : ℝ) : ℂ)⁻¹ * basisTransform U V D i j) * V.conjTranspose

lemma modeDenom_pos (s u a b : ℝ) (hs : 0 < s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < modeDenom s u a b := by
  unfold modeDenom
  positivity

lemma modeSolution_transform (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (D : CMat (ι := ι))
    (hUL : U.conjTranspose*U=1) (hVL : V.conjTranspose*V=1) (i j : ι) :
    basisTransform U V (modeSolution U V e f s u D) i j =
      ((modeDenom s u (e i) (f j) : ℝ) : ℂ)⁻¹ * basisTransform U V D i j := by
  unfold basisTransform modeSolution
  simp only [Matrix.mul_assoc]
  rw [hVL,Matrix.mul_one,← Matrix.mul_assoc U.conjTranspose U,hUL,Matrix.one_mul]
  simp only [Matrix.of_apply,basisTransform,Matrix.mul_assoc]

lemma modeSolution_solves (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (D : CMat (ι := ι))
    (hUL : U.conjTranspose*U=1) (hUR : U*U.conjTranspose=1)
    (hVL : V.conjTranspose*V=1) (hVR : V*V.conjTranspose=1)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hs : 0 < s) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    shifted (U*Matrix.diagonal (fun i => (e i : ℂ))*U.conjTranspose)
      (V*Matrix.diagonal (fun j => (f j : ℂ))*V.conjTranspose) s u (modeSolution U V e f s u D) = D := by
  apply basisTransform_inj U V hUR hVR
  ext i j
  rw [shifted_modes U V e f s u _ hUL hVL, modeSolution_transform U V e f s u D hUL hVL]
  change (↑(modeDenom s u (e i) (f j)) : ℂ) *
    ((↑(modeDenom s u (e i) (f j)) : ℂ)⁻¹ * _) = _
  have hn : (↑(modeDenom s u (e i) (f j)) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (modeDenom_pos s u (e i) (f j) hs hu hu' (he i) (hf j)))
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

omit [DecidableEq ι] in
lemma hsInner_entrywise (X Y : CMat (ι := ι)) :
    hsInner X Y = ∑ i, ∑ j, (star (X i j) * Y i j).re := by
  simp only [hsInner,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  exact Finset.sum_comm

lemma modeSolution_energy (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (D : CMat (ι := ι))
    (hUL : U.conjTranspose*U=1) (hUR : U*U.conjTranspose=1)
    (hVL : V.conjTranspose*V=1) (hVR : V*V.conjTranspose=1) :
    hsInner D (modeSolution U V e f s u D) =
      ∑ i, ∑ j, Complex.normSq (basisTransform U V D i j) / modeDenom s u (e i) (f j) := by
  rw [← hsInner_basis_invariant U V D (modeSolution U V e f s u D) hUR hVR]
  change hsInner (basisTransform U V D) (basisTransform U V (modeSolution U V e f s u D)) = _
  rw [hsInner_entrywise]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [modeSolution_transform U V e f s u D hUL hVL]
  let z := basisTransform U V D i j
  let c := modeDenom s u (e i) (f j)
  change (star z * ((c : ℂ)⁻¹*z)).re = Complex.normSq z / c
  have h : star z * z = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
  rw [mul_left_comm, h, ← Complex.ofReal_inv, ← Complex.ofReal_mul,Complex.ofReal_re]
  ring

lemma shifted_positive (U V : CMat (ι := ι)) (e f : ι → ℝ) (s u : ℝ) (X : CMat (ι := ι))
    (hUL : U.conjTranspose*U=1) (hUR : U*U.conjTranspose=1)
    (hVL : V.conjTranspose*V=1) (hVR : V*V.conjTranspose=1)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hs : 0 < s) (hu : 0 ≤ u) (hu' : u ≤ 1) (hX : X ≠ 0) :
    0 < hsInner X (shifted (U*Matrix.diagonal (fun i => (e i : ℂ))*U.conjTranspose)
      (V*Matrix.diagonal (fun j => (f j : ℂ))*V.conjTranspose) s u X) := by
  rw [← hsInner_basis_invariant U V X _ hUR hVR]
  change 0 < hsInner (basisTransform U V X) (basisTransform U V (shifted _ _ s u X))
  rw [hsInner_entrywise]
  have hentry : ∀ i j, (star (basisTransform U V X i j) * basisTransform U V (shifted
      (U*Matrix.diagonal (fun i => (e i : ℂ))*U.conjTranspose)
      (V*Matrix.diagonal (fun j => (f j : ℂ))*V.conjTranspose) s u X) i j).re =
      modeDenom s u (e i) (f j)*Complex.normSq (basisTransform U V X i j) := by
    intro i j
    rw [shifted_modes U V e f s u X hUL hVL]
    let z := basisTransform U V X i j
    let c := modeDenom s u (e i) (f j)
    change (star z * ((c : ℂ)*z)).re = c * Complex.normSq z
    have h : star z * z = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
    rw [mul_left_comm,h,← Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [hentry]
  have hn : ∀ i j, 0 ≤ modeDenom s u (e i) (f j)*Complex.normSq (basisTransform U V X i j) := by
    intro i j
    exact mul_nonneg (modeDenom_pos s u (e i) (f j) hs hu hu' (he i) (hf j)).le (Complex.normSq_nonneg _)
  have hnz : ∃ i j, basisTransform U V X i j ≠ 0 := by
    by_contra! h
    apply hX
    apply basisTransform_inj U V hUR hVR
    ext i j
    rw [h i j]
    simp [basisTransform]
  obtain ⟨i,j,hij⟩ := hnz
  have hp : 0 < modeDenom s u (e i) (f j)*Complex.normSq (basisTransform U V X i j) :=
    mul_pos (modeDenom_pos s u (e i) (f j) hs hu hu' (he i) (hf j)) (Complex.normSq_pos.mpr hij)
  have hi : 0 < ∑ j, modeDenom s u (e i) (f j)*Complex.normSq (basisTransform U V X i j) :=
    lt_of_lt_of_le hp (Finset.single_le_sum (fun j _ => hn i j) (Finset.mem_univ j))
  exact lt_of_lt_of_le hi (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) (Finset.mem_univ i))

end TsallisEquality
