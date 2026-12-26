module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-! Locality of image subobjects of morphisms of scheme module sheaves. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DKInequality

universe u

noncomputable section

variable {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
  (j : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (hU : TopologicalSpace.IsOpenCover fun i ↦ (j i).opensRange)

/-- Postcomposition with a target isomorphism maps the image subobject
along the same isomorphism. -/
theorem moduleImageSubobject_comp_iso {A B C : X.Modules}
    (f : A ⟶ B) (e : B ≅ C) :
    (Subobject.map e.hom).obj (imageSubobject f) = imageSubobject (f ≫ e.hom) := by
  conv_lhs => rw [← Subobject.mk_arrow (imageSubobject f), Subobject.map_mk]
  rw [← Subobject.mk_arrow (imageSubobject (f ≫ e.hom))]
  exact Subobject.mk_eq_mk_of_comm _ _ (imageSubobjectCompIso f e.hom).symm
    (imageSubobjectCompIso_inv_arrow f e.hom)

/-- Equality of image subobjects is unchanged by postcomposition of both
maps with the same target isomorphism. -/
theorem moduleImageSubobject_eq_of_comp_iso {A B C D : X.Modules}
    (f : A ⟶ C) (g : B ⟶ C) (e : C ≅ D)
    (h : imageSubobject (f ≫ e.hom) = imageSubobject (g ≫ e.hom)) :
    imageSubobject f = imageSubobject g := by
  apply Subobject.map_obj_injective e.hom
  exact (moduleImageSubobject_comp_iso f e).trans
    (h.trans (moduleImageSubobject_comp_iso g e).symm)
/-- Open pullback sends an image subobject to the image of the pulled-back
morphism, expressed by the pulled-back inclusion of the global image. -/
theorem moduleImageSubobject_pullback {Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i]
    {A B : X.Modules} (f : A ⟶ B) :
    let F := Scheme.Modules.pullback i
    letI : PreservesLimits F := i.preservesLimits_pullback_of_isOpenImmersion
    imageSubobject (F.map f) = Subobject.mk (F.map (imageSubobject f).arrow) := by
  let F := Scheme.Modules.pullback i
  let _ : PreservesLimits F := i.preservesLimits_pullback_of_isOpenImmersion
  have hn : Mono (F.map (imageSubobject f).arrow) := inferInstance
  have he : StrongEpi (F.map (factorThruImageSubobject f)) := strongEpi_of_epi _
  change imageSubobject (F.map f) = Subobject.mk (F.map (imageSubobject f).arrow)
  have hc := congrArg F.map (imageSubobject_arrow_comp f)
  rw [Functor.map_comp] at hc
  rw [← hc, imageSubobject_comp_of_strongEpi, imageSubobject_mono]
include hU

/-- A family of open immersions that covers a scheme jointly detects
equality of module sheaf morphisms. -/
theorem modulePullbacks_jointlyFaithful :
    JointlyFaithful (fun i ↦ Scheme.Modules.pullback (j i)) := by
  let F (i : ι) := Scheme.Modules.pullback (j i)
  let (i : ι) : PreservesLimits (F i) :=
    (j i).preservesLimits_pullback_of_isOpenImmersion
  have hF : JointlyReflectIsomorphisms F :=
    ⟨fun f hf ↦ (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange j hU f).mpr hf⟩
  exact hF.jointlyFaithful

/-- A module sheaf morphism factors through a given subobject if its
restrictions factor through that subobject on an open cover. -/
theorem moduleImageSubobject_le_of_openCover {A B C : X.Modules}
    (f : A ⟶ C) (m : B ⟶ C) [Mono m]
    (h : ∀ i,
      let F := Scheme.Modules.pullback (j i)
      letI : PreservesLimits F := (j i).preservesLimits_pullback_of_isOpenImmersion
      imageSubobject (F.map f) ≤ Subobject.mk (F.map m)) :
    imageSubobject f ≤ Subobject.mk m := by
  have hz : f ≫ cokernel.π m = 0 := by
    apply (modulePullbacks_jointlyFaithful j hU).map_injective
    intro i
    let F := Scheme.Modules.pullback (j i)
    let _ : PreservesLimits F := (j i).preservesLimits_pullback_of_isOpenImmersion
    let α := factorThruImageSubobject (F.map f) ≫ Subobject.ofLE _ _ (h i) ≫
      (Subobject.underlyingIso (F.map m)).hom
    have hα : α ≫ F.map m = F.map f := by
      have hh : imageSubobject (F.map f) ≤ Subobject.mk (F.map m) := h i
      change (factorThruImageSubobject (F.map f) ≫ Subobject.ofLE _ _ hh ≫
        (Subobject.underlyingIso (F.map m)).hom) ≫ F.map m = _
      rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
        Subobject.ofLE_arrow, imageSubobject_arrow_comp]
    change F.map (f ≫ cokernel.π m) = F.map 0
    rw [Functor.map_comp, ← hα, Category.assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, comp_zero, Functor.map_zero]
  let hc := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel m)
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hc f hz
  exact imageSubobject_le_mk m f l hl

/-- The order on image subobjects of morphisms with a common target is
detected after pullback to an open cover. -/
theorem moduleImageSubobject_image_le_of_openCover {A B C : X.Modules}
    (f : A ⟶ C) (g : B ⟶ C)
    (h : ∀ i, imageSubobject ((Scheme.Modules.pullback (j i)).map f) ≤
      imageSubobject ((Scheme.Modules.pullback (j i)).map g)) :
    imageSubobject f ≤ imageSubobject g := by
  rw [← Subobject.mk_arrow (imageSubobject g)]
  apply moduleImageSubobject_le_of_openCover j hU f
  intro i
  exact (h i).trans_eq (moduleImageSubobject_pullback (j i) g)

/-- Equality of image subobjects of module sheaf morphisms with a common
target can be checked on any open cover. -/
theorem moduleImageSubobject_eq_of_openCover {A B C : X.Modules}
    (f : A ⟶ C) (g : B ⟶ C)
    (h : ∀ i, imageSubobject ((Scheme.Modules.pullback (j i)).map f) =
      imageSubobject ((Scheme.Modules.pullback (j i)).map g)) :
    imageSubobject f = imageSubobject g :=
  le_antisymm (moduleImageSubobject_image_le_of_openCover j hU f g (fun i ↦ (h i).le))
    (moduleImageSubobject_image_le_of_openCover j hU g f (fun i ↦ (h i).ge))

end

end DKInequality