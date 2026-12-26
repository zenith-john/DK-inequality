module

public import DKInequality.TwistTraceDual
public import DKInequality.TwistTraceGeneric

/-! Detection of infinitesimal twists on smooth projective complex curves. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Tensoring with a coherent sheaf having nonzero generic stalk detects
splittings of morphisms out of the structure sheaf on a smooth projective
complex curve. Transposing the retraction passes to the dual bundle. -/
theorem splitMono_of_tensor (E : SmoothProjectiveComplex 1) {V : E.scheme.Modules}
    (a : 𝟙_ E.scheme.Modules ⟶ V) (M : E.scheme.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint E.scheme)))
    (ha : IsSplitMono (a ▷ M)) : IsSplitMono a :=
  splitMono_of_tensor_bundle E a ⟨_, dual_isFiniteLocallyFree E M⟩
    (dual_not_isZero M hm) (splitMono_tensor_dual M a ha)

/-- If a nonsplit inclusion acquires a retraction after tensoring, the
generic stalk of the sheaf is zero. -/
theorem generic_subsingleton_of_nonsplit (E : SmoothProjectiveComplex 1) {V : E.scheme.Modules}
    (a : 𝟙_ E.scheme.Modules ⟶ V) (ha : ¬ IsSplitMono a)
    (M : E.scheme.Modules) [M.IsFinitePresentation] (hs : IsSplitMono (a ▷ M)) :
    Subsingleton (M.presheaf.stalk (genericPoint E.scheme)) :=
  not_nontrivial_iff_subsingleton.mp fun hm ↦ ha (splitMono_of_tensor E a M hm hs)

section Transpose

variable {C : Type*} [Category* C] [MonoidalCategory C] {V W : C}
    (p : ExactPairing V W) (b : V ⟶ 𝟙_ C)

local notation "q₀" => (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C))

/-- Transpose a section of the twisted quotient into a retraction of
the twisted inclusion of its dual. No dualizability of M is needed. -/
private theorem splitMono_mate (M : C) (hb : IsSplitEpi (b ▷ M)) :
    IsSplitMono (ExactPairing.rightMate p q₀ b ▷ M) := by
  let a := ExactPairing.rightMate p q₀ b
  have he : a ▷ V ≫ ε_ V W = (λ_ V).hom ≫ b := by
    unfold a
    rw [ExactPairing.rightMate_comp_evaluation, TauCeti.ExactPairing.unit_evaluation,
      ← unitors_equal, leftUnitor_naturality]
  let s := (λ_ M).inv ≫ section_ (b ▷ M)
  change IsSplitMono (a ▷ M)
  refine IsSplitMono.mk' ⟨W ◁ s ≫ (α_ W V M).inv ≫ (ε_ V W) ▷ M, ?_⟩
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, he, comp_whiskerRight, ← leftUnitor_tensor_hom_assoc,
    leftUnitor_naturality_assoc]
  unfold s
  rw [Category.assoc, IsSplitEpi.id, Category.comp_id, Iso.hom_inv_id]

/-- A retraction of the transpose yields a section of the quotient. -/
private theorem splitEpi_of_mate
    (ha : IsSplitMono (ExactPairing.rightMate p q₀ b)) : IsSplitEpi b := by
  let r := retraction (ExactPairing.rightMate p q₀ b)
  refine IsSplitEpi.mk' ⟨η_ V W ≫ V ◁ r ≫ (ρ_ V).hom, ?_⟩
  rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    ← ExactPairing.coevaluation_comp_rightMate_assoc p q₀ b, ← whiskerLeft_comp_assoc]
  unfold r
  rw [IsSplitMono.id, whiskerLeft_id, Category.id_comp,
    TauCeti.ExactPairing.unit_coevaluation, Iso.inv_hom_id]

end Transpose

/-- Tensoring with a coherent sheaf of positive generic rank also detects
splittings of a vector bundle quotient onto the structure sheaf. -/
theorem splitEpi_of_tensor (E : SmoothProjectiveComplex 1)
    (V : FiniteLocallyFreeSheaf E.scheme) (b : V.obj ⟶ 𝟙_ E.scheme.Modules)
    (M : E.scheme.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint E.scheme)))
    (hb : IsSplitEpi (b ▷ M)) : IsSplitEpi b :=
  splitEpi_of_mate V.exactPairingObjDual b
    (splitMono_of_tensor E _ M hm (splitMono_mate V.exactPairingObjDual b M hb))

end DKInequality.TwistTrace
