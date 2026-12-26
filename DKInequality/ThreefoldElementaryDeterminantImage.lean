module

public import DKInequality.ThreefoldDualCoordinates
public import DKInequality.ThreefoldCanonicalPicard
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import all Mathlib.Algebra.Category.ModuleCat.ExteriorPower

/-! Computing the determinant of the elementary-transform inclusion on Cartier charts. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pointwise

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Affine

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
  {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

private theorem sectionsTildeSquare (f : M ⟶ N) :
    let F := Scheme.Modules.pullback hU.fromSpec
    let S := Scheme.Modules.sectionsFunctor U
    ∃ (e : F.obj M ≅ tilde (S.obj M)) (d : F.obj N ≅ tilde (S.obj N)),
      F.map f ≫ d.hom = e.hom ≫ tilde.map (S.map f) := by
  let R := Scheme.Modules.restrictFunctor hU.fromSpec
  let S := Scheme.Modules.sectionsFunctor U
  let F := Scheme.Modules.pullback hU.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U))
  let a : S ≅ R ⋙ G := hU.restrictFromSpecCompModuleSpecΓFunctorIso.symm
  let b : R ≅ F := Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec
  let A := tilde.functor Γ(X, U)
  let w (P : X.Modules) [P.IsQuasicoherent] : tilde (G.obj (R.obj P)) ≅ R.obj P :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R.obj P))
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R.obj P))
  let v (P : X.Modules) [P.IsQuasicoherent] : tilde (S.obj P) ≅ F.obj P :=
    A.mapIso (a.app P) ≪≫ w P ≪≫ b.app P
  refine ⟨(v M).symm, (v N).symm, ?_⟩
  change F.map f ≫ (v N).inv = (v M).inv ≫ _
  apply (cancel_epi (v M).hom).mp
  apply (cancel_mono (v N).hom).mp
  rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (v M).hom ≫ F.map f = A.map (S.map f) ≫ (v N).hom
  have hw : A.map (G.map (R.map f)) ≫ (w N).hom = (w M).hom ≫ R.map f :=
    (Scheme.Modules.fromTildeΓNatTrans (R := Γ(X, U))).naturality (R.map f)
  have ha : S.map f ≫ (a.app N).hom = (a.app M).hom ≫ G.map (R.map f) :=
    a.hom.naturality f
  have hb : R.map f ≫ (b.app N).hom = (b.app M).hom ≫ F.map f :=
    b.hom.naturality f
  simp only [v, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hb, ← reassoc_of% hw, ← A.map_comp_assoc, ← ha, A.map_comp_assoc]

/-- The exterior power of a morphism on an affine open is the sheafification
of the exterior power of the linear map on its sections. -/
theorem exteriorPower_affineSquare (f : M ⟶ N) (n : ℕ) :
    let F := Scheme.Modules.pullback hU.fromSpec
    let S := Scheme.Modules.sectionsFunctor U
    let W := SheafOfModules.exteriorPower X.sheaf n
    ∃ (e : F.obj (W.obj M) ≅ tilde ((S.obj M).exteriorPower n))
      (d : F.obj (W.obj N) ≅ tilde ((S.obj N).exteriorPower n)),
      F.map (W.map f) ≫ d.hom = e.hom ≫ tilde.map (ModuleCat.exteriorPower.map (S.map f) n) := by
  intro F S W
  let T := SheafOfModules.exteriorPower (Spec Γ(X, U)).sheaf n
  let c := Scheme.Modules.pullbackExteriorPowerComparison hU.fromSpec n
  obtain ⟨e, d, hd⟩ := sectionsTildeSquare hU f
  let v : F.obj (W.obj M) ≅ tilde ((S.obj M).exteriorPower n) :=
    asIso (c.app M) ≪≫ T.mapIso e ≪≫ (tildeExteriorPowerIso n (S.obj M)).symm
  let w : F.obj (W.obj N) ≅ tilde ((S.obj N).exteriorPower n) :=
    asIso (c.app N) ≪≫ T.mapIso d ≪≫ (tildeExteriorPowerIso n (S.obj N)).symm
  have hc : F.map (W.map f) ≫ c.app N = c.app M ≫ T.map (F.map f) := c.naturality f
  have he : T.map (F.map f) ≫ T.map d.hom = T.map e.hom ≫ T.map (tilde.map (S.map f)) := by
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg (fun t ↦ T.map t) hd
  refine ⟨v, w, ?_⟩
  simp only [v, w, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% hc, reassoc_of% he, tildeExteriorPowerIso_inv_naturality]

end Affine

section Diagonal

variable {R : Type u} [CommRing R] {A C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C]

/-- For a map diagonal in two frames with entries `1,t`, its top wedge
has image exactly `(t)` times the target determinant. -/
private theorem rankTwo_wedge_range (f : A →ₗ[R] C) (t : R)
    (u : A ≃ₗ[R] R × R) (v : C ≃ₗ[R] R × R)
    (h : ∀ x y, v (f (u.symm (x, y))) = (x, t * y)) :
    LinearMap.range (_root_.exteriorPower.map 2 f) =
      (Ideal.span {t} : Ideal R) • (⊤ : Submodule R (⋀[R]^2 C)) := by
  let e : (Fin 2 → R) ≃ₗ[R] R × R := LinearEquiv.finTwoArrow R R
  let b := (Pi.basisFun R (Fin 2)).map (e.trans u.symm)
  let d := (Pi.basisFun R (Fin 2)).map (e.trans v.symm)
  have h₀ : e (Pi.basisFun R (Fin 2) 0) = (1, 0) := by ext <;> simp [e]
  have h₁ : e (Pi.basisFun R (Fin 2) 1) = (0, 1) := by ext <;> simp [e]
  have hw : f ∘ b = Function.update d 1 (t • d 1) := by
    funext j
    fin_cases j
    · simp only [Function.comp_apply]
      change f (u.symm (e (Pi.basisFun R (Fin 2) 0))) = v.symm (e (Pi.basisFun R (Fin 2) 0))
      apply v.injective
      rw [h₀, h, v.apply_symm_apply, mul_zero]
    · simp only [Function.comp_apply]
      change f (u.symm (e (Pi.basisFun R (Fin 2) 1))) = t • v.symm (e (Pi.basisFun R (Fin 2) 1))
      apply v.injective
      rw [h₁, h, map_smul, v.apply_symm_apply]
      simp
  rw [LinearMap.range_eq_map, ← span_topWedge_eq_top b, Submodule.map_span,
    Set.image_singleton, _root_.exteriorPower.map_apply_ιMulti, hw,
    AlternatingMap.map_update_smul, Function.update_eq_self, ← span_topWedge_eq_top d,
    Submodule.span_smul_span, Set.singleton_smul_singleton]

private def adjustSecond (a : R) : (R × R) ≃ₗ[R] (R × R) where
  toFun z := (z.1, a * z.1 + z.2)
  invFun z := (z.1, z.2 - a * z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

end Diagonal

/-- On a normalized chart, the determinant of the actual kernel inclusion
has image the exceptional ideal times the ambient determinant. -/
theorem ElementaryKernelChart.determinant_image {X : Scheme.{u}} {M N : X.Modules}
    {f : M ⟶ N} [M.IsQuasicoherent] [(kernel f).IsQuasicoherent]
    (I : X.IdealSheafData) (U : X.affineOpens) (c : ElementaryKernelChart f U.val)
    (hI : I.ideal U = Ideal.span {c.t}) :
    let W := SheafOfModules.exteriorPower X.sheaf 2
    let F := Scheme.Modules.pullback U.property.fromSpec
    imageSubobject (F.map (W.map (kernel.ι f))) =
      imageSubobject (F.map (idealAction I (W.obj M))) := by
  intro W F
  let S := Scheme.Modules.sectionsFunctor U.val
  let l := S.map (kernel.ι f)
  let u := elementaryKernelSectionsEquiv f U.val c.t c.a c.regular c.domainEquiv
    c.quotientEquiv c.row
  let v := c.domainEquiv.trans (adjustSecond c.a)
  let J := I.ideal U
  let j := U.property.fromSpec
  have : IsOpenImmersion j := U.property.isOpenImmersion_fromSpec
  have hj : I.comap j = affineIdealSheaf J :=
    Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop _ U.property
  have hr : LinearMap.range (ModuleCat.exteriorPower.map l 2).hom =
      J • (⊤ : Submodule Γ(X, U.val) ((S.obj M).exteriorPower 2)) := by
    change LinearMap.range (_root_.exteriorPower.map 2 l.hom) = I.ideal U • _
    rw [hI]
    exact rankTwo_wedge_range l.hom c.t u v c.normalized_inclusion
  obtain ⟨e, he⟩ := affineTilde_exists_imageSubobject_of_iso _ _ _ hr
    (exteriorPower_affineSquare U.property (kernel.ι f) 2)
  exact pullback_image_eq_idealAction j I _ J e hj he

/-- The determinant map of the kernel inclusion cuts out the whole exceptional divisor,
with multiplicity one. This comparison takes place inside the ambient determinant. -/
theorem threefoldElementaryKernel_determinant_image
    {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (L : InvertibleSheaf (threefoldExceptional o))
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    let W := SheafOfModules.exteriorPower (threefoldBlownUpBase o).sheaf 2
    let f := threefoldExceptionalSectionRow o L a b
    let O := SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf
    imageSubobject (W.map (kernel.ι f)) =
      imageSubobject (idealAction (threefoldExceptionalIdeal o) (W.obj (O ⊞ O))) := by
  intro W f O
  let B := threefoldBlownUpBase o
  have : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent B.ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have : (O ⊞ O).IsQuasicoherent := Scheme.Modules.isQuasicoherent_biprod _ _
  have : (kernel f).IsQuasicoherent := threefoldElementaryKernel_isQuasicoherent o L a b
  choose U hx c hI using threefoldElementaryKernel_exists_CartierChart o L a b hab
  let j (x : B) := (U x).property.fromSpec
  let _ (x : B) : IsOpenImmersion (j x) := (U x).property.isOpenImmersion_fromSpec
  have hcover : TopologicalSpace.IsOpenCover fun x ↦ (j x).opensRange := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨x, ?_⟩
    rw [show (j x).opensRange = (U x).val from (U x).property.opensRange_fromSpec]
    exact hx x
  exact moduleImageSubobject_eq_of_openCover j hcover _ _ fun x ↦
    (c x).determinant_image (threefoldExceptionalIdeal o) (U x) (hI x)

end DKInequality