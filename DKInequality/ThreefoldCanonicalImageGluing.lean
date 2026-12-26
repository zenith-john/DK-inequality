module

public import DKInequality.AffineIdealAction
public import DKInequality.ModuleImageLocality
public import DKInequality.ThreefoldFirstCanonicalImage
public import DKInequality.ThreefoldCanonicalComplement

/-! Intrinsic canonical image comparisons on the actual first blowup. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Polynomial
open scoped Pointwise

namespace DKInequality

universe u

noncomputable section

theorem pullback_image_eq_idealAction {X : Scheme.{u}} {R : CommRingCat.{u}}
    (i : Spec R ⟶ X) [IsOpenImmersion i] (K : X.IdealSheafData)
    {A N : X.Modules} (f : A ⟶ N) (I : Ideal R) {M : ModuleCat R}
    (e : (Scheme.Modules.pullback i).obj N ≅ tilde M)
    (hK : K.comap i = affineIdealSheaf I)
    (h : let P := I • (⊤ : Submodule R M)
      let m : ModuleCat.of R P ⟶ M := ModuleCat.ofHom P.subtype
      letI : Mono m := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      imageSubobject ((Scheme.Modules.pullback i).map f ≫ e.hom) = Subobject.mk (tilde.map m)) :
    imageSubobject ((Scheme.Modules.pullback i).map f) =
      imageSubobject ((Scheme.Modules.pullback i).map (idealAction K N)) := by
  let F := Scheme.Modules.pullback i
  apply moduleImageSubobject_eq_of_comp_iso _ _ e
  calc
    _ = _ := h
    _ = imageSubobject (idealAction (K.comap i) (tilde M)) := by
      rw [hK]
      exact (affineIdealAction_imageSubobject I M).symm
    _ = imageSubobject (idealAction (K.comap i) (F.obj N) ≫ e.hom) :=
      (idealAction_imageSubobject_comp_iso _ e).symm
    _ = (Subobject.map e.hom).obj (imageSubobject (idealAction (K.comap i) (F.obj N))) :=
      (moduleImageSubobject_comp_iso _ e).symm
    _ = (Subobject.map e.hom).obj (imageSubobject (F.map (idealAction K N))) :=
      congrArg (Subobject.map e.hom).obj (idealAction_pullback_imageSubobject i K N).symm
    _ = _ := moduleImageSubobject_comp_iso _ e
section Chart

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val)
  (k : Type u) [Field k] [U.Over (Spec (.of k))]

set_option maxHeartbeats 600000 in
/-- The canonical image and the intrinsic exceptional ideal action have
the same restriction to either of the principal affine blowup charts. -/
theorem localizedCanonicalBlowupChart_image_eq_idealAction
    (a b x t : Γ(U, V)) (hx : x ∈ J.ideal V) (hgen : x = a ∨ x = b)
    (h : let R := Γ(U, V)
      let T := Localization.Away t
      letI := (affineStructureMap (U ↘ Spec (.of k)) V.val).hom.toAlgebra
      letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
      (J.ideal V).map (algebraMap R T) =
          (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T) ∧
        SmoothPlaneBlowupDifferentialFrames k T) :
    let q := J.blowupToBase
    letI : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (U ↘ Spec (.of k))⟩
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let N := (SheafOfModules.exteriorPower J.blowup.sheaf 3).obj
      (J.blowup.relativeDifferentials k)
    let F := Scheme.Modules.pullback (localizedCanonicalBlowupChart J hV hx t)
    imageSubobject (F.map (canonicalPullbackMap k q 3)) =
      imageSubobject (F.map (idealAction (J.comap q) N)) := by
  dsimp only
  let T := Localization.Away t
  let D : CommRingCat := .of (localizedCanonicalBlowupChartRing J x t)
  let I := ((J.ideal V).map (algebraMap Γ(U, V) T)).map (algebraMap T D)
  obtain ⟨e, he⟩ := localizedCanonicalBlowupChart_image_of_planeFrames J hV k a b x t hx hgen h
  exact pullback_image_eq_idealAction (localizedCanonicalBlowupChart J hV hx t)
    (J.comap J.blowupToBase) _ I e (localizedCanonicalBlowupChart_exceptionalIdeal J hV x t hx) he
end Chart
section Threefold

variable {k : Type u} [Field k]
  {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
  {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
  (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

set_option maxHeartbeats 600000 in
theorem SmoothCurveCenter.image_eq_exceptional
    {U₀ E₀ : Scheme.{u}} {s₀ : U₀ ⟶ Spec (.of k)} {ι₀ : E₀ ⟶ U₀}
    [IsClosedImmersion ι₀] (H : SmoothCurveCenter s₀ ι₀) :
    let U := U₀
    let J := ι₀.ker
    let W := ι₀.ker.blowup
    let q := ι₀.ker.blowupToBase
    letI : U.Over (Spec (.of k)) := ⟨s₀⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ s₀⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : _ ⟶ N := canonicalPullbackMap k q 3
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g) := by
  dsimp only
  let U := U₀
  let J := ι₀.ker
  let W := J.blowup
  let q := J.blowupToBase
  let _ : U.Over (Spec (.of k)) := ⟨s₀⟩
  let _ : W.Over (Spec (.of k)) := ⟨q ≫ s₀⟩
  have hq : q.IsOver (Spec (.of k)) := ⟨rfl⟩
  let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
  let f : _ ⟶ N := canonicalPullbackMap k q 3
  let g : _ ⟶ N := idealAction (J.comap q) N
  change @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
    @imageSubobject W.Modules _ _ N g (HasImages.has_image g)
  have hlocal (x : W) : ∃ (T : Scheme.{u}) (j : T ⟶ W),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
        imageSubobject ((Scheme.Modules.pullback j).map f) =
          imageSubobject ((Scheme.Modules.pullback j).map g) := by
    by_cases hx : q x ∈ J.support
    · have hJ : (J.support : Set U) = Set.range (ι₀) :=
        (Scheme.Hom.support_ker _).trans
          (ι₀).isClosedEmbedding.isClosed_range.closure_eq
      have hx' : q x ∈ Set.range (ι₀) := hJ ▸ hx
      obtain ⟨V, a, b, t, d, hd, hgen, hframes, hrange⟩ :=
        H.exists_canonicalFrameChart x hx'
      refine ⟨_, localizedCanonicalBlowupChart J V.property hd t,
        instIsOpenImmersionLocalizedCanonicalBlowupChart J V.property hd t, hrange, ?_⟩
      exact localizedCanonicalBlowupChart_image_eq_idealAction J V.property k a b d t hd hgen hframes
    · let V := q ⁻¹ᵁ J.support.compl
      refine ⟨V.toScheme, V.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      exact canonicalPullbackMap_blowup_complement_image J k
  choose T j hj hcover himage using hlocal
  let _ (x : W) : IsOpenImmersion (j x) := hj x
  have hU : TopologicalSpace.IsOpenCover fun x ↦ (j x).opensRange := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (j x).mem_opensRange.mpr (hcover x)⟩
  exact moduleImageSubobject_eq_of_openCover j hU f g himage

set_option maxHeartbeats 600000 in
/-- The canonical image on the actual first resolution is the image of
the exceptional ideal acting on the canonical sheaf. -/
theorem threefoldFirstResolutionCanonicalMap_image_eq_exceptional
    [SmoothOfRelativeDimension 2 p] :
    let U := threefoldIntermediate o
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let W := threefoldFirstResolution o σ₁ σ₂ hσ
    let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
    letI : U.Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldIntermediateToField o⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    let f : _ ⟶ N := threefoldFirstResolutionCanonicalMap o σ₁ σ₂ hσ
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g) := by
  exact (threefoldCenter_smoothCurveCenter o σ₁ σ₂ hσ).image_eq_exceptional

end Threefold

end

end DKInequality
