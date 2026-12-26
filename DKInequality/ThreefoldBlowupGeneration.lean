module

public import DKInequality.ExceptionalLineGeneration
public import DKInequality.ThreefoldExceptionalConormal
public import DKInequality.ThreefoldProjective
import all DKInequality.ThreefoldTarget
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! Generation on the blowup by pullbacks from the original surface and
the two opposite twists by the exceptional divisor. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace CoherentLocalization

variable {X : Scheme.{0}} [HasDerivedCategory X.Modules]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
local notation "S" => singleFunctor X.Modules 0

theorem of_exceptional_curve [IsLocallyNoetherian X] [CompactSpace X]
    (i : projectiveLine ℂ ⟶ X) [IsClosedImmersion i] (K : InvertibleSheaf X)
    (hk : i.ker.sheaf = K.obj)
    (d : (Scheme.Modules.pullback i).obj K.obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1)
    (ho : P ((S).obj (𝟙_ X.Modules))) (hn : P ((S).obj K.obj)) (he : P ((S).obj K.dual.obj))
    (M : X.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → x ∈ Set.range i) : P ((S).obj M) := by
  apply of_supported_sheaf i P _ M hs
  intro N hN
  have hi := CoherentDerived.closedSequence_shortExact i
  apply of_projective_line P i K d _ _ N
  · exact P.ext_of_isTriangulatedClosed₃ _ hi.singleTriangle_distinguished
      (P.prop_of_iso ((S).mapIso (eqToIso hk.symm)) hn) ho
  · let E := (InvertibleSheaf.toFiniteLocallyFree X).obj K.dual
    have hw := shortExact_map_tensorLeft E.obj hi
    let e : E.obj ⊗ i.ker.sheaf ≅ 𝟙_ X.Modules :=
      (tensorLeft E.obj).mapIso (eqToIso hk) ≪≫ β_ _ _ ≪≫ (K.tensorProductObjIso K.dual).symm ≪≫
        K.tensorDualIsoSheaf ≪≫ InvertibleSheaf.trivialObjIsoUnit X
    exact P.prop_of_iso ((S).mapIso (CoherentDerived.tensorClosedIso i E))
      (P.ext_of_isTriangulatedClosed₃ _ hw.singleTriangle_distinguished
        (P.prop_of_iso ((S).mapIso e.symm) ho) (P.prop_of_iso ((S).mapIso (ρ_ E.obj).symm) he))

end CoherentLocalization

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [HasDerivedCategory (threefoldBlownUpBase o).Modules]
    (P : ObjectProperty (DerivedCategory (threefoldBlownUpBase o).Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "B" => threefoldBlownUpBase o
local notation "Y" => threefoldSurface σ
local notation "g" => threefoldBaseBlowupMap o
local notation "S" => singleFunctor (B).Modules 0
local notation "K" => threefoldExceptionalIdealLine o

theorem threefoldBlowup_generation
    (hp : ∀ E : FiniteLocallyFreeSheaf (Y), P ((S).obj ((Scheme.Modules.pullback (g)).obj E.obj)))
    (hn : P ((S).obj (K).obj)) (he : P ((S).obj (K).dual.obj))
    (M : (B).Modules) [M.IsFinitePresentation] : P ((S).obj M) := by
  let _ : (Y).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
  have : (Y).IsProjectiveOver ℂ := threefoldSurface_projective σ
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(g) ≫ threefoldSurfaceToComplex σ⟩
  have : (B).IsProjectiveOver ℂ :=
    blowup_projective _ (threefoldSurface_projective σ) (threefoldPointIdeal o)
  have : IsProper ((B) ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian ((B) ↘ Spec (.of ℂ))
  have : CompactSpace (B) := QuasiCompact.compactSpace_of_compactSpace ((B) ↘ Spec (.of ℂ))
  have : AlgebraicGeometry.IsNoetherian (B) := ⟨⟩
  let U := threefoldTransformOpen o
  have : IsOpenImmersion (U.ι ≫ (g)) := by
    unfold U
    rw [threefoldTransformOpen_eq_preimage, ← morphismRestrict_ι]
    have : IsIso ((g) ∣_ threefoldPointComplement o) :=
      (threefoldPointIdeal o).isIso_blowupToBase_restrict_compl_support
    infer_instance
  have : SmoothOfRelativeDimension 2 ((Y) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ))
  refine CoherentLocalization.of_surface_open U.ι (g) P ?_ hp M
  intro N hN hz
  obtain ⟨e,_,hd⟩ := threefoldExceptional_projectiveLine_conormal o
  let i := e.hom ≫ threefoldExceptionalι o
  have hk : i.ker = threefoldExceptionalIdeal o := by
    unfold i
    rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hK : i.ker.sheaf = (K).obj := by
    rw [hk, threefoldExceptionalIdealLine, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj, threefoldExceptionalConormal,
    InvertibleSheaf.pullback_obj_obj] at hd
  obtain ⟨d⟩ := hd
  have ho : P ((S).obj (𝟙_ (B).Modules)) :=
    P.prop_of_iso ((S).mapIso (pullbackObjUnitIso (g))) (hp (𝟙_ _))
  refine CoherentLocalization.of_exceptional_curve P i (K) hK
    (((pullbackComp e.hom (threefoldExceptionalι o)).app (K).obj).symm ≪≫ d) ho hn he N ?_
  intro x hx
  rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← i.support_ker, hk]
  by_contra h
  let u : U.toScheme := ⟨x,h⟩
  exact not_nontrivial_iff_subsingleton.mpr (CoherentLocalization.off_support U.ι N hz u) hx

end DKInequality
