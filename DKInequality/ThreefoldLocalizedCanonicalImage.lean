module

public import DKInequality.ThreefoldLocalizedCanonicalChart

/-! The canonical map on the principal refinements of actual blowup charts. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Polynomial
open scoped Pointwise

namespace DKInequality

universe u

noncomputable section

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val) {b : Γ(U, V)}
  (k : Type u) [Field k] [U.Over (Spec (.of k))]

abbrev localizedCanonicalBaseAlgebra (t : Γ(U, V)) : Algebra k (Localization.Away t) :=
  letI : Algebra k Γ(U, V) := (affineStructureMap (U ↘ Spec (.of k)) V.val).hom.toAlgebra
  inferInstance

abbrev localizedCanonicalBlowupAlgebra (t : Γ(U, V)) :
    Algebra k (localizedCanonicalBlowupChartRing J b t) :=
  letI := localizedCanonicalBaseAlgebra k t
  ((algebraMap (Localization.Away t) (localizedCanonicalBlowupChartRing J b t)).comp
    (algebraMap k (Localization.Away t))).toAlgebra

theorem localizedCanonicalBlowupTower (t : Γ(U, V)) :
    let T := Localization.Away t
    let D := localizedCanonicalBlowupChartRing J b t
    @IsScalarTower k T D (localizedCanonicalBaseAlgebra k t).toSMul
      (inferInstance : Algebra T D).toSMul (localizedCanonicalBlowupAlgebra J k (b := b) t).toSMul :=
  @IsScalarTower.of_algebraMap_eq k (Localization.Away t) (localizedCanonicalBlowupChartRing J b t)
    _ _ _ (localizedCanonicalBaseAlgebra k t) inferInstance
    (localizedCanonicalBlowupAlgebra J k (b := b) t) (fun _ ↦ rfl)

theorem localizedCanonicalBaseIsOver (t : Γ(U, V)) :
    letI : Algebra k (Localization.Away t) := localizedCanonicalBaseAlgebra k t
    letI : (Spec (.of (Localization.Away t))).Over (Spec (.of k)) := ⟨Spec.algebraMap k _⟩
    (localizedCanonicalBaseChart hV t).IsOver (Spec (.of k)) := by
  let a := localizedCanonicalBaseAlgebra k t
  exact @HomIsOver.mk _ _ _ _ _ _ ⟨@Spec.algebraMap k _ (Localization.Away t) _ a⟩ _
    (localizedCanonicalBaseChart_toField hV k t)

theorem localizedCanonicalBlowupIsOver (hb : b ∈ J.ideal V) (t : Γ(U, V)) :
    letI : Algebra k (localizedCanonicalBlowupChartRing J b t) :=
      localizedCanonicalBlowupAlgebra J k (b := b) t
    letI : (Spec (.of (localizedCanonicalBlowupChartRing J b t))).Over (Spec (.of k)) :=
      ⟨Spec.algebraMap k _⟩
    letI : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ (U ↘ Spec (.of k))⟩
    (localizedCanonicalBlowupChart J hV hb t).IsOver (Spec (.of k)) := by
  let a := localizedCanonicalBlowupAlgebra J k (b := b) t
  exact @HomIsOver.mk _ _ _ _ _ _
    ⟨@Spec.algebraMap k _ (localizedCanonicalBlowupChartRing J b t) _ a⟩
    ⟨J.blowupToBase ≫ (U ↘ Spec (.of k))⟩ (localizedCanonicalBlowupChart_toField J hV k hb t)

set_option linter.defProp false in
/-- The canonical map restricted along the actual principal chart, compared
with the sheafification of its affine top-differential map. -/
def localizedCanonicalBlowupChart_pullback_eq_tilde
    (hb : b ∈ J.ideal V) (t : Γ(U, V)) (n : ℕ) :=
  let T : CommRingCat := .of (Localization.Away t)
  let D : CommRingCat := .of (localizedCanonicalBlowupChartRing J b t)
  let q := J.blowupToBase
  let i := localizedCanonicalBlowupChart J hV hb t
  let j := localizedCanonicalBaseChart hV t
  let oW : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (U ↘ Spec (.of k))⟩
  let hq : @Scheme.Hom.IsOver _ _ q (Spec (.of k)) oW inferInstance := ⟨rfl⟩
  @canonicalPullbackMap_openAffineSquare k _ J.blowup U oW inferInstance q hq T D
    (localizedCanonicalBaseAlgebra k t) (localizedCanonicalBlowupAlgebra J k (b := b) t)
    inferInstance (localizedCanonicalBlowupTower J k (b := b) t)
    i (localizedCanonicalBlowupIsOver J hV k hb t) inferInstance
    j (localizedCanonicalBaseIsOver hV k t) inferInstance
    (localizedCanonicalBlowupChart_toBase J hV hb t) n

section SheafImage

variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
  (f : M ⟶ N) (P : Submodule R N)

/-- Sheafification identifies the image of a module map with the associated
sheaf of its range, including the inclusion into the target sheaf. -/
theorem affineTilde_imageSubobject (h : LinearMap.range f.hom = P) :
    let m : ModuleCat.of R P ⟶ N := ModuleCat.ofHom P.subtype
    letI : Mono m := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    imageSubobject (tilde.map f) = Subobject.mk (tilde.map m) := by
  let m : ModuleCat.of R P ⟶ N := ModuleCat.ofHom P.subtype
  have hm : Mono m := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  let e : M ⟶ ModuleCat.of R P := ModuleCat.ofHom
    (f.hom.codRestrict P fun x ↦ h ▸ LinearMap.mem_range_self f.hom x)
  have he : Epi e := (ModuleCat.epi_iff_surjective _).mpr fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := h.symm ▸ hy
    exact ⟨x, Subtype.ext hx⟩
  have hw : e ≫ m = f := by ext x; rfl
  have hEpi : Epi ((tilde.functor R).map e) := inferInstance
  have hStrong : StrongEpi ((tilde.functor R).map e) := strongEpi_of_epi _
  have hMono : Mono ((tilde.functor R).map m) := inferInstance
  change imageSubobject ((tilde.functor R).map f) = Subobject.mk ((tilde.functor R).map m)
  rw [← hw, Functor.map_comp, imageSubobject_comp_of_strongEpi, imageSubobject_mono]


/-- Transport the image of a sheaf map compared to an affine module map
via isomorphisms on its source and target. -/
theorem affineTilde_imageSubobject_of_iso {A B : (Spec R).Modules}
    (g : A ⟶ B) (e₁ : A ≅ tilde M) (e₂ : B ≅ tilde N)
    (hg : g ≫ e₂.hom = e₁.hom ≫ tilde.map f) (h : LinearMap.range f.hom = P) :
    let m : ModuleCat.of R P ⟶ N := ModuleCat.ofHom P.subtype
    letI : Mono m := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    imageSubobject (g ≫ e₂.hom) = Subobject.mk (tilde.map m) := by
  dsimp only
  simp only [hg, imageSubobject_iso_comp]
  exact affineTilde_imageSubobject f P h

/-- Precomposition of a module map with an isomorphism leaves its
linear range unchanged. -/
theorem moduleHom_range_iso_comp {A : ModuleCat.{u} R} (e : A ≅ M) :
    LinearMap.range (e.hom ≫ f).hom = LinearMap.range f.hom := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.hom x, hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.inv x, by
      change f (e.hom (e.inv x)) = f x
      congr 1
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
        congrArg (fun m : M ⟶ M ↦ m x) e.inv_hom_id⟩


end SheafImage
/-- The subobject of the affine target representing a sheaf image under
a commuting pair of source and target isomorphisms. -/
theorem affineTilde_exists_imageSubobject_of_iso {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    {A B : (Spec R).Modules} (g : A ⟶ B) (f : M ⟶ N) (P : Submodule R N)
    (h : LinearMap.range f.hom = P)
    (hcmp : ∃ (e₁ : A ≅ tilde M) (e₂ : B ≅ tilde N), g ≫ e₂.hom = e₁.hom ≫ tilde.map f) :
    let m : ModuleCat.of R P ⟶ N := ModuleCat.ofHom P.subtype
    letI : Mono m := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    ∃ e₂ : B ≅ tilde N, imageSubobject (g ≫ e₂.hom) = Subobject.mk (tilde.map m) := by
  obtain ⟨e₁, e₂, he⟩ := hcmp
  exact ⟨e₂, affineTilde_imageSubobject_of_iso f P g e₁ e₂ he h⟩


/-- The linearized top differential map on the principal affine chart. -/
def localizedCanonicalBlowupTopDifferential (t : Γ(U, V)) (n : ℕ) :=
  @affineTopDifferentialMap k (Localization.Away t) (localizedCanonicalBlowupChartRing J b t)
    _ _ _ (localizedCanonicalBaseAlgebra k t) (localizedCanonicalBlowupAlgebra J k (b := b) t)
    inferInstance (localizedCanonicalBlowupTower J k (b := b) t) n

set_option linter.defProp false in
/-- The image of the actual canonical map on its principal affine chart is
the associated sheaf of the range of its linearized top differential. -/
def localizedCanonicalBlowupChart_imageSubobject
    (hb : b ∈ J.ideal V) (t : Γ(U, V)) (n : ℕ) :=
  affineTilde_exists_imageSubobject_of_iso _ _ _ rfl
    (localizedCanonicalBlowupChart_pullback_eq_tilde J hV k hb t n)

set_option linter.defProp false in
/-- Identify the actual chart image with the submodule computed by its
affine top differential, with the extension of scalars removed. -/
def localizedCanonicalBlowupChart_imageSubobject_of_range
    (hb : b ∈ J.ideal V) (t : Γ(U, V)) (n : ℕ)
    (P : let D := localizedCanonicalBlowupChartRing J b t
      letI := localizedCanonicalBlowupAlgebra J k (b := b) t
      Submodule D (⋀[D]^n (KaehlerDifferential k D)))
    (h : LinearMap.range (localizedCanonicalBlowupTopDifferential J k (b := b) t n) = P) :=
  affineTilde_exists_imageSubobject_of_iso _ _ P
    ((moduleHom_range_iso_comp _ _).trans h)
    (localizedCanonicalBlowupChart_pullback_eq_tilde J hV k hb t n)

section PlaneRange

variable (k : Type u) [Field k] (T : Type u) [CommRing T] [Algebra k T]
  [Algebra k[X][X] T]

/-- The two standard charts of the plane model compute the canonical
image for any affine blowup with the same center and distinguished generator. -/
theorem affineBlowupTopDifferential_range_of_planeFrames
    (I : Ideal T) (b : T)
    (hI : I = (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T))
    (hb : b = algebraMap k[X][X] T X ∨ b = algebraMap k[X][X] T (C (X : k[X])))
    (h : SmoothPlaneBlowupDifferentialFrames k T) :
    let D := I.affineBlowup b (Localization.Away b)
    letI : Algebra k D := ((algebraMap T D).comp (algebraMap k T)).toAlgebra
    letI : IsScalarTower k T D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    LinearMap.range (affineTopDifferentialMap (k := k) (R := T) (A := D) 3) =
      I.map (algebraMap T D) • (⊤ : Submodule D (⋀[D]^3 (KaehlerDifferential k D))) := by
  subst I
  rcases hb with rfl | rfl
  · exact (smoothPlaneBlowup_affineTopDifferentialMap_range h).1
  · exact (smoothPlaneBlowup_affineTopDifferentialMap_range h).2

end PlaneRange
section ActualRange

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val)
  (k : Type u) [Field k] [U.Over (Spec (.of k))]

set_option linter.defProp false in
/-- On either principal chart from the plane coordinates, the actual
canonical image is the sheaf of the extended center ideal times the top forms. -/
def localizedCanonicalBlowupChart_image_of_planeFrames
    (a b x t : Γ(U, V)) (hx : x ∈ J.ideal V) (hgen : x = a ∨ x = b)
    (h : let R := Γ(U, V)
      let T := Localization.Away t
      letI := (affineStructureMap (U ↘ Spec (.of k)) V.val).hom.toAlgebra
      letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
      (J.ideal V).map (algebraMap R T) =
          (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T) ∧
        SmoothPlaneBlowupDifferentialFrames k T) :=
  let R := Γ(U, V)
  let T := Localization.Away t
  let D := localizedCanonicalBlowupChartRing J x t
  letI : Algebra k R := (affineStructureMap (U ↘ Spec (.of k)) V.val).hom.toAlgebra
  letI : Algebra k[X][X] R := (planePairMap (k := k) a b).toRingHom.toAlgebra
  let I := (J.ideal V).map (algebraMap R T)
  let x' := algebraMap R T x
  let e : x' = algebraMap k[X][X] T X ∨ x' = algebraMap k[X][X] T (C (X : k[X])) := by
    rcases hgen with rfl | rfl
    · left
      rw [IsScalarTower.algebraMap_apply k[X][X] R T]
      exact congrArg (algebraMap R T) (planePairMap_X _ _).symm
    · right
      rw [IsScalarTower.algebraMap_apply k[X][X] R T]
      exact congrArg (algebraMap R T) (planePairMap_C_X _ _).symm
  letI : Algebra k D := localizedCanonicalBlowupAlgebra J k (b := x) t
  let P : Submodule D (⋀[D]^3 (KaehlerDifferential k D)) := I.map (algebraMap T D) • ⊤
  localizedCanonicalBlowupChart_imageSubobject_of_range J hV k hx t 3 P
    (affineBlowupTopDifferential_range_of_planeFrames k T I x' h.1 e h.2)


/-- The extension of the center ideal in the principal affine chart is
the pullback of the actual exceptional ideal sheaf. -/
theorem localizedCanonicalBlowupChart_exceptionalIdeal
    (b t : Γ(U, V)) (hb : b ∈ J.ideal V) :
    let T := Localization.Away t
    let D := localizedCanonicalBlowupChartRing J b t
    let i := localizedCanonicalBlowupChart J hV hb t
    (J.comap J.blowupToBase).comap i =
      Scheme.IdealSheafData.ofIdealTop
        ((((J.ideal V).map (algebraMap Γ(U, V) T)).map (algebraMap T D)).map
          (Scheme.ΓSpecIso (.of D)).inv.hom) := by
  dsimp only
  rw [← Scheme.IdealSheafData.comap_comp, localizedCanonicalBlowupChart_toBase J hV hb t]
  unfold localizedCanonicalBaseChart
  simp only [Spec.algebraMap, ← Spec.map_comp_assoc]
  rw [J.comap_SpecMap_fromSpec_eq_ofIdealTop hV, CommRingCat.hom_comp, ← Ideal.map_map]
  simp only [CommRingCat.hom_ofHom]

end ActualRange

end

end DKInequality