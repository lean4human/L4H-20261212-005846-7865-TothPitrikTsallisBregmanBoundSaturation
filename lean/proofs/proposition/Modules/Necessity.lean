import ConstantSupport

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d n : ℕ}

theorem quadratic_saturation_necessary {A B : Mat d} (w : Fin n → ℝ)
    (x y : Fin n → Fin d → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hx : ∀ k, inner (x k) (x k) = 1) (hy : ∀ k, inner (y k) (y k) = 1)
    (ha : (∑ k, (w k : ℂ) • proj (x k)) = A)
    (hb : (∑ k, (w k : ℂ) • proj (y k)) = B)
    {z : ℝ} (hz : scaledBregman A B 2 z)
    (he : ∑ k, w k * (1 - Complex.normSq (inner (x k) (y k))) = z) :
    A = B ∨ (Matrix.trace (A*A)).re = (Matrix.trace (B*B)).re ∧
      ∃ u v : Fin d → ℂ, inner u u = 1 ∧ inner v v = 1 ∧ inner u v = 0 ∧
        let P := proj u + proj v
        P*A*P=A ∧ P*B*P=B := by
  have hd := (quadratic_ensemble w x y hw hs hx hy ha hb hz).mp he
  rcases common_support_of_constant_difference w x y hw hs hx hy A B ha hb hd with h | h
  · exact Or.inl h
  · exact Or.inr ⟨congrArg Complex.re (equal_purities_of_constant_difference w x y hw hx hy A B ha hb hd), h⟩

end TsallisEquality
