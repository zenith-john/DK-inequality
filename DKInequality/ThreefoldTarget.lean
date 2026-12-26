module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType

/-! The point blowup and elementary-transform kernel defining the threefold target. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}

/-- A specified rational point on the base, regarded as a section of its structure map. -/
abbrev ThreefoldRationalPoint (s : S ⟶ Spec (.of k)) := Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk s

variable (o : ThreefoldRationalPoint s)

instance : IsClosedImmersion o.left :=
  isClosedImmersion_of_comp_eq_id s o.left (Over.w o)

/-- The ideal sheaf of the image of the supplied point. -/
def threefoldPointIdeal : S.IdealSheafData := o.left.ker

/-- The point ideal cuts out a copy of the ground field spectrum. -/
def threefoldPointSubschemeIso : Spec (.of k) ≅ (threefoldPointIdeal o).subscheme := by
  let p : Spec (.of k) ⟶ S := o.left
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p (Over.w o)
  let e := asIso p.toImage
  exact e

theorem threefoldPointSubschemeIso_hom (o : ThreefoldRationalPoint s) :
    (threefoldPointSubschemeIso o).hom ≫ (threefoldPointIdeal o).subschemeι = o.left :=
  o.left.toImage_imageι

/-- The blowup of the base at the point, denoted `S̃` in the construction. -/
abbrev threefoldBlownUpBase : Scheme := (threefoldPointIdeal o).blowup

/-- The blowup morphism `g : S̃ → S`. -/
abbrev threefoldBaseBlowupMap : threefoldBlownUpBase o ⟶ S :=
  (threefoldPointIdeal o).blowupToBase

/-- The extended point ideal on the blowup. -/
def threefoldExceptionalIdeal : (threefoldBlownUpBase o).IdealSheafData :=
  (threefoldPointIdeal o).comap (threefoldBaseBlowupMap o)

theorem threefoldExceptionalIdeal_isEffectiveCartier :
    (threefoldExceptionalIdeal o).IsEffectiveCartier :=
  (threefoldPointIdeal o).isEffectiveCartier_comap_blowupToBase

/-- The exceptional divisor as a closed subscheme of the point blowup. -/
abbrev threefoldExceptional : Scheme := (threefoldExceptionalIdeal o).subscheme

/-- The inclusion of the exceptional divisor. -/
abbrev threefoldExceptionalι : threefoldExceptional o ⟶ threefoldBlownUpBase o :=
  (threefoldExceptionalIdeal o).subschemeι

/-- The exceptional subscheme is the scheme-theoretic fiber of the blowup over the
rational point. -/
def threefoldExceptionalFiberIso :
    threefoldExceptional o ≅ pullback (threefoldBaseBlowupMap o) o.left := by
  let e := threefoldPointSubschemeIso o
  have he : e.inv ≫ o.left = (threefoldPointIdeal o).subschemeι := by
    rw [← threefoldPointSubschemeIso_hom o]
    exact e.inv_hom_id_assoc _
  let f := pullback.map (threefoldBaseBlowupMap o) (threefoldPointIdeal o).subschemeι
    (threefoldBaseBlowupMap o) o.left (𝟙 _) e.inv (𝟙 _) (by simp) (by simp [he])
  have : IsIso f := by dsimp [f]; infer_instance
  exact (threefoldPointIdeal o).comapIso (threefoldBaseBlowupMap o) ≪≫ asIso f

theorem threefoldExceptionalFiberIso_hom_fst :
    (threefoldExceptionalFiberIso o).hom ≫ pullback.fst _ _ = threefoldExceptionalι o := by
  unfold threefoldExceptionalFiberIso
  unfold threefoldExceptional threefoldExceptionalι threefoldExceptionalIdeal
  dsimp only [Iso.trans_hom, asIso_hom, pullback.map]
  rw [Category.assoc, pullback.lift_fst, Category.comp_id,
    Scheme.IdealSheafData.comapIso_hom_fst]

/-- The invertible ideal `𝒪(-E)` of the exceptional divisor. -/
def threefoldExceptionalIdealLine : InvertibleSheaf (threefoldBlownUpBase o) :=
  (threefoldExceptionalIdeal_isEffectiveCartier o).toInvertibleSheaf

/-- The conormal line bundle of `E` in the point blowup. -/
def threefoldExceptionalConormal : InvertibleSheaf (threefoldExceptional o) :=
  (InvertibleSheaf.pullback (threefoldExceptionalι o)).obj (threefoldExceptionalIdealLine o)

theorem threefoldExceptionalConormal_obj :
    (threefoldExceptionalConormal o).obj = (Scheme.Modules.pullback
      (threefoldExceptionalι o)).obj
      ((threefoldPointIdeal o).comap (threefoldBaseBlowupMap o)).sheaf := by
  rw [threefoldExceptionalConormal, InvertibleSheaf.pullback_obj_obj,
    threefoldExceptionalIdealLine, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  rfl

/-- The line used in the elementary transformation for parameter `m` is the
restriction of `𝒪(-mE)` to `E`. -/
def threefoldExceptionalTwist (m : ℕ) : InvertibleSheaf (threefoldExceptional o) :=
  (threefoldExceptionalConormal o).tensorPow m

theorem threefoldExceptionalTwist_def (m : ℕ) :
    threefoldExceptionalTwist o m = (threefoldExceptionalConormal o).tensorPow m := by
  unfold threefoldExceptionalTwist
  rfl

variable (L : InvertibleSheaf (threefoldExceptional o))

/-- The pushforward to the blowup of the chosen line bundle on its exceptional divisor. -/
abbrev threefoldExceptionalQuotient : (threefoldBlownUpBase o).Modules :=
  (Scheme.Modules.pushforward (threefoldExceptionalι o)).obj L.obj

/-- A section of a line bundle on the exceptional divisor gives a morphism from the
structure sheaf of the blowup to its pushforward. -/
def threefoldExceptionalSectionMap (σ : Γ(L.obj, ⊤)) :
    SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf ⟶
      threefoldExceptionalQuotient o L :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (threefoldExceptionalι o)).homEquiv _ _)
    ((Scheme.Modules.pullbackObjUnitIso (threefoldExceptionalι o)).hom ≫
      L.obj.unitHomEquivTop.symm σ)

/-- In the pushforward row, the coefficient of the unit section is the
restriction of the original exceptional section. -/
theorem threefoldExceptionalSectionMap_app_one (σ : Γ(L.obj, ⊤))
    (U : (threefoldBlownUpBase o).Opens) :
    Scheme.Modules.Hom.app (threefoldExceptionalSectionMap o L σ) U
      (1 : Γ(threefoldBlownUpBase o, U)) =
      L.obj.presheaf.map (threefoldExceptionalι o ⁻¹ᵁ U).leTop.op σ := by
  rw [threefoldExceptionalSectionMap]
  erw [Adjunction.homEquiv_naturality_right,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change Scheme.Modules.Hom.app (L.obj.unitHomEquivTop.symm σ) (threefoldExceptionalι o ⁻¹ᵁ U)
    ((threefoldExceptionalι o).app U 1) = _
  rw [map_one]
  exact (L.obj.unitHomEquivTop_symm_val_app σ _ 1).trans (one_smul _ _)

/-- The two sections define the row in the elementary transformation. -/
@[expose] def threefoldExceptionalSectionRow (σ₁ σ₂ : Γ(L.obj, ⊤)) :
    SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf ⊞
      SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf ⟶
      threefoldExceptionalQuotient o L :=
  biprod.desc (threefoldExceptionalSectionMap o L σ₁) (threefoldExceptionalSectionMap o L σ₂)

/-- The actual kernel sheaf of the two sections, on the point blowup of the base. -/
@[expose]
def threefoldElementaryKernel (σ₁ σ₂ : Γ(L.obj, ⊤)) : (threefoldBlownUpBase o).Modules :=
  kernel (threefoldExceptionalSectionRow o L σ₁ σ₂)

theorem threefoldElementaryKernel_eq_kernel (σ₁ σ₂ : Γ(L.obj, ⊤)) :
    threefoldElementaryKernel o L σ₁ σ₂ = kernel (threefoldExceptionalSectionRow o L σ₁ σ₂) :=
  rfl

/-- The graded algebra of the projective bundle of lines in the elementary-transform
kernel. Using the dual makes Grothendieck's relative Proj parametrize lines in the
kernel via line quotients of its dual. -/
@[expose]
def threefoldTargetAlgebra (m : ℕ) (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂)) :
    GradedQuasicoherentAlgebra (threefoldBlownUpBase o) :=
  (gradedSymmetricAlgebra _).obj ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj
    (FiniteLocallyFreeSheaf.dual ⟨_, hV⟩))

/-- The target scheme constructed from the supplied exceptional sections, with finite
local freeness of the actual kernel as an input. -/
@[expose]
def threefoldTarget (m : ℕ) (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂)) : Scheme :=
  (threefoldTargetAlgebra o m σ₁ σ₂ hV).obj.relativeProj

/-- The projection of the target scheme to the point blowup of the base. -/
@[expose]
def threefoldTargetProjection (m : ℕ) (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂)) :
    threefoldTarget o m σ₁ σ₂ hV ⟶ threefoldBlownUpBase o :=
  (threefoldTargetAlgebra o m σ₁ σ₂ hV).obj.relativeProjToBase

/-- The target projection is proper over the point blowup once its kernel is finite
locally free. Over an affine open the graded algebra of sections is the symmetric
algebra of a finite module and its degree-zero part is the ring of functions. -/
theorem threefoldTargetProjection_isProper (m : ℕ)
    (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂)) :
    IsProper (threefoldTargetProjection o m σ₁ σ₂ hV) := by
  let B := threefoldBlownUpBase o
  let E : FiniteLocallyFreeSheaf B := FiniteLocallyFreeSheaf.dual ⟨_, hV⟩
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj E
  let A := ((gradedSymmetricAlgebra B).obj F).obj
  change IsProper A.relativeProjToBase
  refine A.isProper_relativeProjToBase ?_ ?_
  · intro U hU
    have : F.obj.IsQuasicoherent := F.property
    have : F.obj.IsFinitePresentation := E.property.2
    have : F.obj.IsFiniteType := inferInstance
    have : Module.Finite Γ(B, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) :=
      Scheme.Modules.finite_sections_of_isAffineOpen F.obj U hU
    let e := gradedSymmetricAlgebraSectionsEquiv F hU
    exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  · intro U _
    let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
    let e : A.X 0 ≅ O :=
      eqToIso (gradedSymmetricAlgebra_obj_obj_X F 0) ≪≫
        (SheafOfModules.symmetricPowerZeroIso B.sheaf).app F.obj
    have : Module.Finite Γ(B, U) Γ(O, U) :=
      inferInstanceAs (Module.Finite Γ(B, U) Γ(B, U))
    exact Module.Finite.equiv (Scheme.Modules.sectionsLinearEquiv e U).symm

/-- Over a proper locally Noetherian base surface, the constructed target is proper
over the ground field. -/
theorem threefoldTarget_isProper [IsLocallyNoetherian S] [IsProper s] (m : ℕ)
    (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂)) :
    IsProper (threefoldTargetProjection o m σ₁ σ₂ hV ≫ threefoldBaseBlowupMap o ≫ s) := by
  have : IsProper (threefoldTargetProjection o m σ₁ σ₂ hV) :=
    threefoldTargetProjection_isProper o m σ₁ σ₂ hV
  have : IsProper (threefoldBaseBlowupMap o) := by
    apply (threefoldPointIdeal o).isProper_blowupToBase
    intro U
    have : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  infer_instance

end DKInequality
