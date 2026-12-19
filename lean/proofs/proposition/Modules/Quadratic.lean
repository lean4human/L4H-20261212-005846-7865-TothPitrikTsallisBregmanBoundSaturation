import Variance
import Projectors

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def coords (A : Matrix ι ι ℂ) : (ι × ι) × Bool → ℝ := fun p =>
  if p.2 then (A p.1.1 p.1.2).re else (A p.1.1 p.1.2).im

omit [Fintype ι] in
lemma coords_inj {A B : Matrix ι ι ℂ} (h : coords A = coords B) : A = B := by
  ext i j
  apply Complex.ext
  · simpa [coords] using congrFun h ((i,j),true)
  · simpa [coords] using congrFun h ((i,j),false)

lemma coords_energy (A : Matrix ι ι ℂ) :
    energy (coords A) = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [energy, Fintype.sum_prod_type, Fintype.sum_bool, coords, Bool.false_eq_true,
    ↓reduceIte, Complex.normSq_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
lemma coords_mean (w : κ → ℝ) (M : κ → Matrix ι ι ℂ) :
    mean w (fun k => coords (M k)) = coords (∑ k, (w k : ℂ) • M k) := by
  funext p
  rcases p with ⟨⟨i,j⟩,b⟩
  cases b <;> simp [mean, coords, Matrix.sum_apply, Matrix.smul_apply,
    Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]

omit [Fintype ι] in
lemma weighted_hermitian (w : κ → ℝ) (M : κ → Matrix ι ι ℂ)
    (hM : ∀ k, (M k).conjTranspose = M k) :
    (∑ k, (w k : ℂ) • M k).conjTranspose = ∑ k, (w k : ℂ) • M k := by
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.conjTranspose_smul, hM]

theorem quadratic_equality (w : κ → ℝ) (M : κ → Matrix ι ι ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hM : ∀ k, (M k).conjTranspose = M k) :
    let D := ∑ k, (w k : ℂ) • M k
    ((∑ k, w k * (Matrix.trace (M k * M k)).re) =
      (Matrix.trace (D * D)).re) ↔
      ∀ k, 0 < w k → M k = D := by
  let D := ∑ k, (w k : ℂ) • M k
  have hD := weighted_hermitian w M hM
  change ((∑ k, w k * (Matrix.trace (M k * M k)).re) =
      (Matrix.trace (D * D)).re) ↔ _
  simp_rw [hermitian_trace_sq _ (hM _)]
  rw [hermitian_trace_sq D hD]
  simp_rw [← coords_energy]
  have he := vector_variance_eq_iff w (fun k => coords (M k)) hw hs
  rw [coords_mean] at he
  rw [he]
  constructor
  · intro h k hk
    exact coords_inj (h k hk)
  · intro h k hk
    exact congrArg coords (h k hk)

theorem pure_pair_equality (w : κ → ℝ) (x y : κ → ι → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hx : ∀ k, inner (x k) (x k) = 1) (hy : ∀ k, inner (y k) (y k) = 1) :
    let D := ∑ k, (w k : ℂ) • (proj (x k) - proj (y k))
    ((∑ k, w k * (1 - Complex.normSq (inner (x k) (y k)))) =
      (Matrix.trace (D * D)).re / 2) ↔
      ∀ k, 0 < w k → proj (x k) - proj (y k) = D := by
  let M := fun k => proj (x k) - proj (y k)
  let D := ∑ k, (w k : ℂ) • M k
  have hm : ∀ k, (M k).conjTranspose = M k := by
    intro k
    simp [M, Matrix.conjTranspose_sub, proj_hermitian]
  have he := quadratic_equality w M hw hs hm
  dsimp only [M] at he
  simp_rw [difference_trace _ _ (hx _) (hy _)] at he
  have hf : (∑ k, w k * (2 * (1 - Complex.normSq (inner (x k) (y k))))) =
    2 * ∑ k, w k * (1 - Complex.normSq (inner (x k) (y k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hf] at he
  change (_ = (Matrix.trace (D * D)).re / 2) ↔ _
  constructor
  · intro h
    apply he.mp
    linarith
  · intro h
    have h' := he.mpr h
    change 2 * (∑ k, w k * (1 - Complex.normSq (inner (x k) (y k)))) =
      (Matrix.trace (D * D)).re at h'
    linarith

end TsallisEquality
