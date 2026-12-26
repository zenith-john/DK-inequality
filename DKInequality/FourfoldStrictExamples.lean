module

public import DKInequality.FourfoldAbelianCanonical
public import DKInequality.FourfoldExceptionalNonempty

/-! Strict K-inequality on the actual fourfold and on all projective products. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- One resolution gives all of the strict inequalities. The extra assertion
that the specified exceptional divisor is prime is treated in `prime_difference`. -/
theorem strict_inequalities (B : AbelianFourfoldModel) :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (hq : q ≫ B.Y.toBase = B.W.toBase),
      IsModification B.p ∧ IsModification q ∧ q ≫ B.π = B.μ ≫ B.bZ ∧
      (∃ (F : Scheme.CartierDivisor B.W.scheme) (hF : F.IsEffective),
        hF.sectionsIdealSheaf = B.F ∧
        Nonempty ((Scheme.Modules.pullback q).obj B.Y.canonicalSheaf ≅
          (Scheme.Modules.pullback B.p).obj B.X.canonicalSheaf ⊗ F.sheaf) ∧
        ¬ Nonempty ((Scheme.Modules.pullback q).obj B.Y.canonicalSheaf ≅
          (Scheme.Modules.pullback B.p).obj B.X.canonicalSheaf)) ∧
      ∀ m : ℕ,
        let Xm := projectiveProductVariety B.X m (projectiveProductGeometry B.X m)
        let Ym := projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
        let Wm := projectiveProductVariety B.W m (projectiveProductGeometry B.W m)
        let pm := projectiveProductVarietyMap B.p B.p_over m
        let qm := projectiveProductVarietyMap q hq m
        IsModification pm ∧ IsModification qm ∧
        ∃ (F : Scheme.CartierDivisor Wm.scheme) (hF : F.IsEffective),
          hF.sectionsIdealSheaf = B.F.comap (pullback.fst B.W.toBase (projectiveSpaceMap ℂ m)) ∧
          Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
            (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf ⊗ F.sheaf) ∧
          ¬ Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
            (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf) := by
  obtain ⟨q, hp, hq, _, ho, hc, h⟩ := B.canonical_comparison
  have := B.F_nonempty
  exact ⟨q, ho, hp, hq, hc, strict_discrepancy_of_class B.X B.Y B.W B.p q B.F_effective h,
    strict_product_of_class B.X B.Y B.W B.p q B.p_over ho B.F_effective h⟩

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
