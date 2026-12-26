module

public import DKInequality.FourfoldImageProductChart
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! Compatible dual frames for the image-line product chart. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

universe u
variable {T : Scheme.{u}}

def sectionPairingOnDual (K : InvertibleSheaf T) (U : T.affineOpens) (w : Γ(K.obj, U)) :
    Γ((InvertibleSheaf.dual K).obj, U) →ₗ[Γ(T, U)] Γ(T, U) :=
  let D := (ihom K.obj).obj (𝟙_ T.Modules)
  let e : (InvertibleSheaf.dual K).obj ≅ D := eqToIso (InvertibleSheaf.dual_obj K)
  let β := (β_ D K.obj).hom
  let ev := (ihom.ev K.obj).app (𝟙_ T.Modules)
  (ev.val.app (.op U.val)).hom.comp ((β.val.app (.op U.val)).hom.comp
    ((Scheme.Modules.tmulRight D w).comp (e.hom.val.app (.op U.val)).hom))

set_option backward.isDefEq.respectTransparency false in
theorem sectionPairingOnDual_apply (K : InvertibleSheaf T) (U : T.affineOpens)
    (w : Γ(K.obj, U)) (z : Γ((InvertibleSheaf.dual K).obj, U)) :
    let e : (InvertibleSheaf.dual K).obj ≅ (ihom K.obj).obj (𝟙_ T.Modules) :=
      eqToIso (InvertibleSheaf.dual_obj K)
    sectionPairingOnDual K U w z =
      ((ihom.ev K.obj).app (𝟙_ T.Modules)).app U
        (Scheme.Modules.tmulRight K.obj (e.hom.app U z) w) := by
  intro e
  let D := (ihom K.obj).obj (𝟙_ T.Modules)
  let β := (β_ D K.obj).hom
  let ev := (ihom.ev K.obj).app (𝟙_ T.Modules)
  let q := e.hom.app U z
  change ev.app U (β.app U (Scheme.Modules.tmulRight D w q)) =
    ev.app U (Scheme.Modules.tmulRight K.obj q w)
  apply congrArg (ev.app U)
  have h := congrArg (fun φ ↦ φ.hom (q ⊗ₜ[Γ(T, U)] w))
    (Functor.LaxBraided.braided (F := Scheme.Modules.sectionsFunctor U.val) D K.obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    Scheme.Modules.sectionsFunctor_map] at h
  erw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  exact h

theorem sectionPairingOnDual_bijective (K : InvertibleSheaf T) (U : T.affineOpens)
    (w : Γ(K.obj, U))
    (hw : ∀ (W : T.Opens) (i : W ⟶ U.val),
      Function.Bijective fun r : Γ(T, W) ↦ r • K.obj.presheaf.map i.op w) :
    Function.Bijective (sectionPairingOnDual K U w) := by
  let D := (ihom K.obj).obj (𝟙_ T.Modules)
  let e : (InvertibleSheaf.dual K).obj ≅ D := eqToIso (InvertibleSheaf.dual_obj K)
  let β := (β_ D K.obj).hom
  let ev := (ihom.ev K.obj).app (𝟙_ T.Modules)
  have he : Function.Bijective (e.hom.val.app (.op U.val)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor U.val).map e.hom)
  have hβ : Function.Bijective (β.val.app (.op U.val)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor U.val).map (β_ D K.obj).hom)
  have hev : Function.Bijective (ev.val.app (.op U.val)) := by
    let i : K.obj ⊗ D ≅ (𝟙_ T.Modules) := K.evaluationDualIsoSheaf
    change Function.Bijective ((Scheme.Modules.sectionsFunctor U.val).map ev)
    dsimp only [ev]
    erw [← InvertibleSheaf.evaluationDualIsoSheaf_hom]
    exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor U.val).map i.hom)
  exact hev.comp (hβ.comp ((Scheme.Modules.bijective_tmulRight D w hw).comp he))

/-- A generating section determines its normalized dual frame. -/
def normalizedDualFrameOfGenerator (K : InvertibleSheaf T) (U : T.affineOpens)
    (w : Γ(K.obj, U))
    (hw : ∀ (W : T.Opens) (i : W ⟶ U.val),
      Function.Bijective fun r : Γ(T, W) ↦ r • K.obj.presheaf.map i.op w) :
    Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U) :=
  (LinearEquiv.ofBijective (sectionPairingOnDual K U w) (sectionPairingOnDual_bijective K U w hw)).symm

theorem normalizedDualFrameOfGenerator_pairing (K : InvertibleSheaf T) (U : T.affineOpens)
    (w : Γ(K.obj, U))
    (hw : ∀ (W : T.Opens) (i : W ⟶ U.val),
      Function.Bijective fun r : Γ(T, W) ↦ r • K.obj.presheaf.map i.op w) :
    sectionCoefficientLinear K U (normalizedDualFrameOfGenerator K U w hw) w = 1 := by
  let E := LinearEquiv.ofBijective (sectionPairingOnDual K U w) (sectionPairingOnDual_bijective K U w hw)
  change sectionCoefficientLinear K U E.symm w = 1
  have hp := sectionPairingOnDual_apply K U w (E.symm 1)
  change E (E.symm 1) = sectionCoefficientLinear K U E.symm w at hp
  exact hp.symm.trans (E.apply_symm_apply _)

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (CommRingCat.of k))
  {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
theorem firstImageTensorGenerator_nonvanishing (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val) :
    (incidenceLineBundle a L 1).obj.nonvanishingLocus (firstImageTensorGenerator k a V v) =
      (firstImageAmbientChart k a V).val := by
  let U := firstImageAmbientChart k a V
  let C := firstProjectiveChart k 1
  let b := incidenceBaseProjection a 1
  let p := incidenceProjectiveProjection a 1
  let g := projectiveHomogeneousCoordinate k 1 0
  let Q := projectiveOOne k 1
  let t : Γ(Q.obj, C) := Proj.twistingSheaf.chartGenerator 1 g.val g.property C.val le_rfl
  have ht : Q.obj.nonvanishingLocus t = C.val := by
    change (Proj.twistingSheaf _ 1).nonvanishingLocus _ = _
    exact Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 g.property C.val le_rfl
  have hx := nonvanishingLocus_pullback_affine_frame b L V U
    (firstImageAmbientChart_le_base k a V) v hv
  have hy := nonvanishingLocus_pullback_affine_frame p Q C U
    (firstImageAmbientChart_le_projective k a V) t ht
  have h := nonvanishingLocus_tensorSectionOn
    (L := (InvertibleSheaf.pullback b).obj L) (M := (InvertibleSheaf.pullback p).obj Q)
    (b.pullbackSectionsLE L.obj V.val U.val (firstImageAmbientChart_le_base k a V) v)
    (p.pullbackSectionsLE Q.obj C.val U.val (firstImageAmbientChart_le_projective k a V) t)
  change _ = _ ⊓ _ at h
  rw [hx, hy, inf_idem] at h
  exact h

/-- On the first projective chart the base generator determines the dual frame
of the image-incidence equations. -/
def firstImageIncidencePivotIso_of_base_frame (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val) (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f i j).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) := by
  let K := incidenceLineBundle a L 1
  let U := firstImageAmbientChart k a V
  let w := firstImageTensorGenerator k a V v
  have hw (W : _) (i : W ⟶ U.val) :
      Function.Bijective fun r : Γ(projectiveSpaceProduct a 1, W) ↦
        r • K.obj.presheaf.map i.op w := by
    have h := (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp
      (firstImageTensorGenerator_nonvanishing k a V v hv).ge W i
    simpa only [Category.comp_id] using h
  exact firstImageIncidencePivotIso k a V v (normalizedDualFrameOfGenerator K U w hw)
    (normalizedDualFrameOfGenerator_pairing K U w hw) f M hentries

end DKInequality.ProjectiveFourfold
