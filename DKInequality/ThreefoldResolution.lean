module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-! The first blowup in the threefold construction, and its exceptional divisor. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

@[expose] public section

namespace DKInequality

universe u

variable {k : Type u} [Field k]

local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)

/-- The product with the projective line over the ground field. -/
noncomputable abbrev threefoldProduct {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback s pLine

variable {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (I : S.IdealSheafData)

/-- For the ideal of a point this is the scheme-theoretic fiber over that point in
`S × ℙ¹`. The construction works for any closed center. -/
theorem threefold_center_cartesian :
    IsPullback
      (Scheme.IdealSheafData.subschemeMap _ I (pullback.fst s pLine)
        (I.le_map_comap (pullback.fst s pLine)))
      ((I.comap (pullback.fst s pLine)).subschemeι ≫ pullback.snd s pLine)
      (I.subschemeι ≫ s) pLine :=
  I.isPullback_subschemeMap_comap s (IsPullback.of_hasPullback s pLine)

/-- The projection of the product with the projective line is flat, so blowing up
the product center gives the base change of the blowup of the surface. -/
theorem threefold_product_blowup_cartesian :
    IsPullback (I.blowupMap (pullback.fst s pLine))
      (I.comap (pullback.fst s pLine)).blowupToBase I.blowupToBase
      (pullback.fst s pLine) := by
  have : Flat pLine := inferInstance
  exact (I.isPullback_blowupMap_of_flat (pullback.fst s pLine)).flip

/-- The scheme underlying the blowup of the product center is the product
`Bl_I S × ℙ¹`. The cartesian diagram uses the natural map to the blowup of the base. -/
theorem threefold_product_blowup_over_line :
    IsPullback (I.blowupMap (pullback.fst s pLine))
      ((I.comap (pullback.fst s pLine)).blowupToBase ≫ pullback.snd s pLine)
      (I.blowupToBase ≫ s) pLine :=
  (threefold_product_blowup_cartesian s I).paste_vert (IsPullback.of_hasPullback s pLine)

/-- The identification of the blowup of `S × ℙ¹` along the product center with
`Bl_I S × ℙ¹`. -/
noncomputable def threefoldProductBlowupIso :
    (I.comap (pullback.fst s pLine)).blowup ≅ threefoldProduct (I.blowupToBase ≫ s) :=
  (threefold_product_blowup_over_line s I).isoPullback

/-- Under this identification the blowup morphism is `g × id`. -/
theorem threefoldProductBlowupIso_hom_comp :
    (threefoldProductBlowupIso s I).hom ≫
      pullback.lift (pullback.fst (I.blowupToBase ≫ s) pLine ≫ I.blowupToBase)
        (pullback.snd (I.blowupToBase ≫ s) pLine) (by
          rw [Category.assoc, pullback.condition]) =
      (I.comap (pullback.fst s pLine)).blowupToBase := by
  apply pullback.hom_ext
  · simp [threefoldProductBlowupIso]
  · simp [threefoldProductBlowupIso]

/-- The exceptional divisor of the blowup of the product center is the product of the
exceptional divisor on the base with the projective line. -/
theorem threefold_exceptional_product :
    let E := I.comap I.blowupToBase
    let J := I.comap (pullback.fst s pLine)
    let b := I.blowupMap (pullback.fst s pLine)
    IsPullback
      (Scheme.IdealSheafData.subschemeMap (J.comap J.blowupToBase) E b
        (by
          rw [← Scheme.IdealSheafData.comap_comp, ← I.blowupMap_blowupToBase,
            Scheme.IdealSheafData.comap_comp]
          exact E.le_map_comap b))
      ((J.comap J.blowupToBase).subschemeι ≫ J.blowupToBase ≫ pullback.snd s pLine)
      (E.subschemeι ≫ I.blowupToBase ≫ s) pLine := by
  dsimp only
  apply Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    _ (threefold_product_blowup_over_line s I)
  rw [← Scheme.IdealSheafData.comap_comp, ← I.blowupMap_blowupToBase,
    Scheme.IdealSheafData.comap_comp]

end DKInequality
