module

public import DKInequality.ProjectiveSchemeBundles
public import DKInequality.ThreefoldResolution
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The symmetric relative Proj of a line bundle is its base. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open TauCeti.AlgebraicGeometry Opposite

public section

noncomputable section

namespace DKInequality

universe u

variable (R : Type u) [CommRing R]

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "A" => SymmetricAlgebra R R
local notation "G" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R R
local notation "ξ" => SymmetricAlgebra.ι R R (1 : R)

private theorem homogeneous_symSelf_eq_scalar_mul_pow {d : ℕ} {a : A} (ha : a ∈ G d) :
    ∃ r : R, a = algebraMap R A r * ξ ^ d := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨r, by simp⟩
  | add a b d _ _ ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, by rw [hr, hs, map_add, add_mul]⟩
  | mem_mul m hm d a _ ih =>
    obtain ⟨s, rfl⟩ := hm
    obtain ⟨r, hr⟩ := ih
    have hs : SymmetricAlgebra.ι R R s = algebraMap R A s * ξ := by
      rw [← Algebra.smul_def, ← LinearMap.map_smul]
      simp
    exact ⟨s * r, by rw [hs, hr, map_mul, pow_succ]; ring⟩

private def symSelfEval : A →ₐ[R] R :=
  SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)

private theorem symSelfEval_generator : symSelfEval R ξ = 1 := by
  simp [symSelfEval]

/-- The projective spectrum of the symmetric algebra on a rank-one free module
has isomorphic structure morphism. -/
theorem isIso_projToSpec_symSelf :
    IsIso (TauCeti.SymmetricAlgebra.projToSpec R R) := by
  have hx := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R R (1 : R)
  have hc : Proj.basicOpen G ξ = ⊤ := by
    have h := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R R
      (fun _ : PUnit.{1} ↦ (1 : R)) (by simp)
    simpa using h
  let c := Proj.awayι G ξ hx Nat.one_pos
  have hc' : c.opensRange = ⊤ := (Proj.opensRange_awayι G ξ hx Nat.one_pos).trans hc
  have hcIso : IsIso c := isIso_of_isOpenImmersion_of_opensRange_eq_top c hc'
  let j := (fromZeroRingHom G (Submonoid.powers ξ)).comp (algebraMap R (G 0))
  have hj (r : R) : (j r).val = Localization.mk (algebraMap R A r) 1 := rfl
  have hbij : Function.Bijective j := by
    constructor
    · intro r s h
      have hh := congrArg (fun z : Away G ξ ↦ z.val) h
      rw [hj, hj] at hh
      obtain ⟨⟨z, hz⟩, h⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hh)
      obtain ⟨n, rfl⟩ := hz
      have he := congrArg (symSelfEval R) h
      simpa [symSelfEval_generator, AlgHom.commutes] using he
    · intro z
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective G hx z
      obtain ⟨r, hr⟩ := homogeneous_symSelf_eq_scalar_mul_pow R ha
      refine ⟨r, ?_⟩
      ext
      rw [hj, Away.val_mk]
      apply Localization.mk_eq_mk_iff.mpr
      rw [Localization.r_iff_exists]
      exact ⟨1, by simp [hr, smul_eq_mul, mul_comm]⟩
  have : IsIso (CommRingCat.ofHom j) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have h : IsIso (c ≫ TauCeti.SymmetricAlgebra.projToSpec R R) := by
    rw [TauCeti.SymmetricAlgebra.awayι_projToSpec]
    infer_instance
  exact IsIso.of_isIso_comp_left c _

variable {X : Scheme.{u}}

/-- A line bundle viewed as a quasicoherent sheaf. -/
abbrev invertibleQuasicoherent (L : InvertibleSheaf X) : QuasicoherentSheaf X :=
  ⟨L.obj, inferInstance⟩

private theorem invertible_exists_affine_sections_equiv (L : InvertibleSheaf X) (x : X) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U), x ∈ U ∧
      Nonempty (Γ(X, U) ≃ₗ[Γ(X, U)] ((Scheme.Modules.sectionsFunctor U).obj L.obj)) := by
  obtain ⟨V, t, hx⟩ := L.obj.exists_mem_trivialization x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let i : U ⟶ V := homOfLE hUV
  let e := L.obj.presheaf.map i.op (L.obj.trivializationGenerator t)
  have he : U ≤ L.obj.nonvanishingLocus e := by
    change U ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op (L.obj.trivializationGenerator t))
    rw [Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl hUV
  let f : Γ(X, U) →ₗ[Γ(X, U)] ((Scheme.Modules.sectionsFunctor U).obj L.obj) :=
    LinearMap.toSpanSingleton Γ(X, U) _ e
  exact ⟨U, hU, hxU, ⟨LinearEquiv.ofBijective f
    ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus he,
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he⟩⟩⟩

/-- Relative Proj of the symmetric algebra of an invertible sheaf is the base,
by the structural morphism itself. -/
theorem isIso_relativeProjToBase_invertible (L : InvertibleSheaf X) :
    IsIso ((gradedSymmetricAlgebra X).obj (invertibleQuasicoherent L)).obj.relativeProjToBase := by
  let F := invertibleQuasicoherent L
  let B := ((gradedSymmetricAlgebra X).obj F).obj
  let P : MorphismProperty Scheme.{u} := MorphismProperty.isomorphisms _
  choose U hU hx he using invertible_exists_affine_sections_equiv L
  change P B.relativeProjToBase
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := P) U
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  intro x
  have h := B.isPullback_relativeProjCover ⟨U x, hU x⟩
  have h' := isPullback_morphismRestrict B.relativeProjToBase (U x)
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso]
  change IsIso (Proj.toSpecCoeff (B.gradedSectionsGrading (U x)))
  let e := symmetricSectionsProjIso F (hU x) ≪≫
    Proj.symmetricAlgebraMapIso Γ(X, U x) (he x).some
  have hh : e.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, U x) Γ(X, U x) =
      Proj.toSpecCoeff (B.gradedSectionsGrading (U x)) := by
    rw [Iso.trans_hom, Category.assoc, Proj.symmetricAlgebraMapIso_hom_projToSpec,
      symmetricSectionsProjIso_over]
  rw [← hh]
  have := isIso_projToSpec_symSelf Γ(X, U x)
  infer_instance

variable (k : Type u) [Field k]

local notation "K" => Spec (.of k)
local notation "I" => ULift (Fin 2)
local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)

/-- The free rank-two symmetric relative Proj over the ground field is the
projective line, with its given coefficient morphism. -/
@[expose] def freeRankTwoRelativeProjIsoProjectiveLine :
    { e : (freeSymmetricAlgebra K I).obj.relativeProj ≅ projectiveLine k //
      e.hom ≫ pLine = (freeSymmetricAlgebra K I).obj.relativeProjToBase } := by
  let F := QuasicoherentSheaf.free K I
  let B := ((gradedSymmetricAlgebra K).obj F).obj
  let R := Γ(K, ⊤)
  let M := (Scheme.Modules.sectionsFunctor (⊤ : (K).Opens)).obj F.obj
  let c := Scheme.ΓSpecIso (CommRingCat.of k)
  let f : CommRingCat.of k ⟶ R := c.inv
  let _ : Algebra k R := f.hom.toAlgebra
  have hf : f.hom = algebraMap k R := rfl
  have hsurj : Function.Surjective (algebraMap k R) :=
    hf ▸ ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).2
  let _ : Module k M := Module.compHom M f.hom
  have : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e₁ : M ≃ₗ[k] (I →₀ k) :=
    ((moduleSpecΓFunctor.mapIso (eqToIso (QuasicoherentSheaf.free_obj K I))) ≪≫
      moduleSpecΓFunctorFreeIso I).toLinearEquiv
  let e₂ : (I →₀ k) ≃ₗ[k] (Fin 2 → k) :=
    (Finsupp.linearEquivFunOnFinite (R := k) (α := I) (M := k)).trans (LinearEquiv.piCongrLeft' k (fun _ ↦ k) Equiv.ulift)
  let e₃ : (Fin 2 → k) ≃ₗ[k] (Fin 2 → R) :=
    LinearEquiv.piCongrRight (fun _ ↦
      LinearEquiv.ofBijective ((Algebra.linearMap k R))
        ⟨by change Function.Injective (algebraMap k R); rw [← hf]; exact
            ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).1, hsurj⟩)
  let e₄ := e₁.trans (e₂.trans e₃)
  let d : M ≃ₗ[R] (Fin 2 → R) :=
    { toEquiv := e₄.toEquiv
      map_add' := e₄.map_add
      map_smul' := fun r m ↦ by
        obtain ⟨a, rfl⟩ := hsurj r
        exact (algebraMap_smul R a m ▸ (e₄.map_smul a m)).trans
          (algebraMap_smul R a (e₄ m)).symm }
  let e := B.relativeProjIsoProj ≪≫ symmetricSectionsProjIso F (isAffineOpen_top K) ≪≫
    Proj.symmetricAlgebraMapIso R d.symm
  let a := projectiveLine.baseChangeProjection k R
  have h := projectiveLine.isPullback_baseChangeProjection k R
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    ← hf, show CommRingCat.ofHom f.hom = f from rfl] at h
  have ha : IsIso a := h.isIso_fst_of_isIso
  refine ⟨e ≪≫ asIso a, ?_⟩
  have hf' : Spec.map f = (K).isoSpec.inv := (Scheme.isoSpec_Spec_inv _).symm
  simp only [e, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [h.w, hf', ← Category.assoc (Proj.symmetricAlgebraMapIso R d.symm).hom,
    Proj.symmetricAlgebraMapIso_hom_projToSpec, ← Category.assoc (symmetricSectionsProjIso F _).hom,
    symmetricSectionsProjIso_over, B.relativeProjIsoProj_hom_toBase]

theorem exists_freeRankTwoRelativeProjIsoProjectiveLine :
    ∃ e : (freeSymmetricAlgebra K I).obj.relativeProj ≅ projectiveLine k,
      e.hom ≫ pLine = (freeSymmetricAlgebra K I).obj.relativeProjToBase :=
  ⟨(freeRankTwoRelativeProjIsoProjectiveLine k).val, (freeRankTwoRelativeProjIsoProjectiveLine k).property⟩

variable {k}
variable {X : Scheme.{u}}

/-- The projectivization of the free rank-two sheaf with its fixed coordinates is the
product with the projective line, over its base scheme. -/
@[expose] def freeRankTwoRelativeProjIsoThreefoldProduct (x : X ⟶ K) :
    { e : (freeSymmetricAlgebra X I).obj.relativeProj ≅ threefoldProduct x //
      e.hom ≫ pullback.fst x pLine = (freeSymmetricAlgebra X I).obj.relativeProjToBase } := by
  let p := (freeRelativeProjPullbackIso x I).val
  have hp := (freeRelativeProjPullbackIso x I).property
  let e := (freeRankTwoRelativeProjIsoProjectiveLine k).val
  have he := (freeRankTwoRelativeProjIsoProjectiveLine k).property
  let d : pullback x (freeSymmetricAlgebra K I).obj.relativeProjToBase ⟶ threefoldProduct x :=
    pullback.map _ _ _ _ (𝟙 X) e.hom (𝟙 K) (by simp) (by simpa using he.symm)
  have hd : IsIso d := by dsimp [d]; infer_instance
  have hd' : d ≫ pullback.fst x pLine = pullback.fst _ _ := by
    dsimp [d, pullback.map]
    rw [pullback.lift_fst, Category.comp_id]
  exact ⟨p ≪≫ asIso d, by rw [Iso.trans_hom, asIso_hom, Category.assoc, hd', hp]⟩

/-- The map from the fixed free basis to the two given sections. -/
@[expose] def projectiveLineSectionRow (L : InvertibleSheaf X) (s : Fin 2 → Γ(L.obj, ⊤)) :
    QuasicoherentSheaf.free X I ⟶ invertibleQuasicoherent L :=
  ObjectProperty.homMk (eqToHom (QuasicoherentSheaf.free_obj X I) ≫
    (SheafOfModules.freeHomEquiv L.obj).symm fun i ↦
      L.obj.sectionsEquivTop.symm (s i.down))

private theorem sectionRow_app_freeSection (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (i : ULift.{u} (Fin 2)) :
    ∃ a : Γ((QuasicoherentSheaf.free X I).obj, ⊤),
      Scheme.Modules.Hom.app (projectiveLineSectionRow L s).hom ⊤ a = s i.down := by
  let Q : X.Modules := SheafOfModules.free I
  let f : Q ⟶ L.obj := L.obj.freeHomEquiv.symm fun i ↦ L.obj.sectionsEquivTop.symm (s i.down)
  let d : (QuasicoherentSheaf.free X I).obj ≅ Q :=
    eqToIso (QuasicoherentSheaf.free_obj X I)
  let a := Q.sectionsEquivTop (SheafOfModules.freeSection i)
  have he : f.app ⊤ a = s i.down := by
    rw [← Scheme.Modules.sectionsEquivTop_sectionsMap]
    have h := (SheafOfModules.freeHomEquiv_apply (M := L.obj) f i).symm
    rw [h, show L.obj.freeHomEquiv f i = L.obj.sectionsEquivTop.symm (s i.down) from
      congrFun (Equiv.apply_symm_apply L.obj.freeHomEquiv _) i, Equiv.apply_symm_apply]
  refine ⟨Scheme.Modules.Hom.app d.inv ⊤ a, ?_⟩
  change Scheme.Modules.Hom.app (d.hom ≫ f) ⊤ (Scheme.Modules.Hom.app d.inv ⊤ a) = _
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_assoc]
  exact he

/-- A pair of sections with no common zero gives a surjection onto the line bundle. -/
theorem projectiveLineSectionRow_epi (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    Epi (projectiveLineSectionRow L s).hom := by
  let Q := (QuasicoherentSheaf.free X I).obj
  let q : Q ⟶ L.obj := (projectiveLineSectionRow L s).hom
  have : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map q) := by
    constructor
    intro U t x hx
    have hx' : x ∈ ⨆ i, L.obj.nonvanishingLocus (s i) := hs.symm ▸ (show x ∈ ⊤ from trivial)
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    let W := (L.obj.nonvanishingLocus (s i)) ⊓ U
    let j : W ⟶ U := homOfLE inf_le_right
    let e := L.obj.presheaf.map W.leTop.op (s i)
    have hW : W ≤ L.obj.nonvanishingLocus e := by
      change W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map W.leTop.op (s i))
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl inf_le_left
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW
      (L.obj.presheaf.map j.op t)
    obtain ⟨a, ha⟩ := sectionRow_app_freeSection L s (ULift.up i)
    let b := (Scheme.Modules.presheaf Q).map W.leTop.op a
    refine ⟨W, j, ⟨r • b, ?_⟩, ⟨hxi, hx⟩⟩
    change Scheme.Modules.Hom.app q W (r • b) = _
    rw [Scheme.Modules.Hom.app_smul]
    have h := PresheafOfModulesOfCommRing.naturality_apply q.val W.leTop.op a
    have hb : Scheme.Modules.Hom.app q W b = e := by
      change Scheme.Modules.Hom.app q W b = L.obj.presheaf.map W.leTop.op (s i)
      change Scheme.Modules.Hom.app q ⊤ a = _ at ha
      rw [← ha]
      exact h
    exact (congrArg (r • ·) hb).trans hr
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Two sections spanning an invertible sheaf define a section of the trivial
projective-line bundle. The map is induced by their quotient of the free rank-two sheaf. -/
@[expose] def projectiveLineSectionOfGenerators (x : X ⟶ K) (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    { j : X ⟶ threefoldProduct x // IsClosedImmersion j ∧ j ≫ pullback.fst x pLine = 𝟙 X } := by
  let P := ((gradedSymmetricAlgebra X).obj (invertibleQuasicoherent L)).obj
  let q := projectiveLineSectionRow L s
  have : Epi q.hom := projectiveLineSectionRow_epi L s hs
  have : IsIso P.relativeProjToBase := isIso_relativeProjToBase_invertible L
  let i := (symmetricRelativeProjClosedImmersion q).val
  have hiClosed : IsClosedImmersion i := (symmetricRelativeProjClosedImmersion q).property.1
  have hi := (symmetricRelativeProjClosedImmersion q).property.2
  let p := (freeRankTwoRelativeProjIsoThreefoldProduct x).val
  have hp := (freeRankTwoRelativeProjIsoThreefoldProduct x).property
  refine ⟨inv P.relativeProjToBase ≫ i ≫ p.hom, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, hp, hi, IsIso.inv_hom_id]

theorem exists_projectiveLineSection_of_generators (x : X ⟶ K) (L : InvertibleSheaf X)
    (s : Fin 2 → Γ(L.obj, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃ j : X ⟶ threefoldProduct x, IsClosedImmersion j ∧ j ≫ pullback.fst x pLine = 𝟙 X :=
  ⟨(projectiveLineSectionOfGenerators x L s hs).val, (projectiveLineSectionOfGenerators x L s hs).property⟩

variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)

/-- The intermediate threefold U, the product of the blown-up surface with
the projective line. -/
abbrev threefoldIntermediate : Scheme.{u} :=
  threefoldProduct (threefoldBaseBlowupMap o ≫ p)

/-- The structure map of the exceptional divisor of the surface blowup. -/
abbrev threefoldExceptionalToField : threefoldExceptional o ⟶ K :=
  threefoldExceptionalι o ≫ threefoldBaseBlowupMap o ≫ p

/-- The two homogeneous coordinates of the center section, in their fixed order. -/
@[expose] def threefoldCenterCoordinates {L : InvertibleSheaf (threefoldExceptional o)}
    (σ₁ σ₂ : Γ(L.obj, ⊤)) (i : Fin 2) : Γ(L.obj, ⊤) :=
  if i = 0 then σ₂ else -σ₁

/-- The signed coordinates still generate the exceptional line bundle. -/
theorem threefoldCenterCoordinates_cover {L : InvertibleSheaf (threefoldExceptional o)}
    (σ₁ σ₂ : Γ(L.obj, ⊤))
    (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤) :
    ⨆ i, L.obj.nonvanishingLocus (threefoldCenterCoordinates o σ₁ σ₂ i) = ⊤ := by
  have hn : L.obj.nonvanishingLocus (-σ₁) = L.obj.nonvanishingLocus σ₁ := by
    rw [← neg_one_smul Γ(threefoldExceptional o, (⊤ : (threefoldExceptional o).Opens)) σ₁,
      Scheme.Modules.nonvanishingLocus_smul, Scheme.basicOpen_of_isUnit _ isUnit_neg_one,
      top_inf_eq]
  apply top_unique
  refine hσ.ge.trans (sup_le ?_ ?_)
  · have h := le_iSup (fun i ↦ L.obj.nonvanishingLocus (threefoldCenterCoordinates o σ₁ σ₂ i)) (1 : Fin 2)
    simpa [threefoldCenterCoordinates, hn] using h
  · have h := le_iSup (fun i ↦ L.obj.nonvanishingLocus (threefoldCenterCoordinates o σ₁ σ₂ i)) (0 : Fin 2)
    simpa [threefoldCenterCoordinates] using h

variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The section of the exceptional product induced by the two coordinates
σ₂ and −σ₁. -/
@[expose] def threefoldCenterSection :
    threefoldExceptional o ⟶ threefoldProduct (threefoldExceptionalToField o) :=
  (projectiveLineSectionOfGenerators (threefoldExceptionalToField o) L
    (threefoldCenterCoordinates o σ₁ σ₂) (threefoldCenterCoordinates_cover o σ₁ σ₂ hσ)).val

theorem threefoldCenterSection_fst :
    threefoldCenterSection o σ₁ σ₂ hσ ≫ pullback.fst (threefoldExceptionalToField o) pLine =
      𝟙 (threefoldExceptional o) :=
  (projectiveLineSectionOfGenerators (threefoldExceptionalToField o) L
    (threefoldCenterCoordinates o σ₁ σ₂) (threefoldCenterCoordinates_cover o σ₁ σ₂ hσ)).property.2

instance : IsClosedImmersion (threefoldCenterSection o σ₁ σ₂ hσ) :=
  (projectiveLineSectionOfGenerators (threefoldExceptionalToField o) L
    (threefoldCenterCoordinates o σ₁ σ₂) (threefoldCenterCoordinates_cover o σ₁ σ₂ hσ)).property.1

/-- The signed center is a relative effective Cartier divisor in the projective
line bundle over the exceptional curve. -/
theorem threefoldCenterSection_isRelativeEffectiveCartier :
    (threefoldCenterSection o σ₁ σ₂ hσ).ker.IsRelativeEffectiveCartier
      (pullback.fst (threefoldExceptionalToField o) pLine) := by
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : SmoothOfRelativeDimension 1 (pullback.fst (threefoldExceptionalToField o) pLine) := inferInstance
  exact Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (threefoldCenterSection o σ₁ σ₂ hσ) (threefoldCenterSection_fst o σ₁ σ₂ hσ)

/-- Inclusion of the exceptional product in the intermediate threefold. -/
@[expose] def threefoldExceptionalProductι :
    threefoldProduct (threefoldExceptionalToField o) ⟶ threefoldIntermediate o :=
  pullback.lift (pullback.fst (threefoldExceptionalToField o) pLine ≫ threefoldExceptionalι o)
    (pullback.snd (threefoldExceptionalToField o) pLine)
    (by rw [Category.assoc, pullback.condition])

theorem threefoldExceptionalProductι_isPullback :
    IsPullback (threefoldExceptionalProductι o)
      (pullback.fst (threefoldExceptionalToField o) pLine)
      (pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine) (threefoldExceptionalι o) := by
  let f := threefoldExceptionalToField o
  let g := threefoldBaseBlowupMap o ≫ p
  have h : IsPullback
      (threefoldExceptionalProductι o ≫ pullback.snd g pLine)
      (pullback.fst f pLine) pLine (threefoldExceptionalι o ≫ g) := by
    have hh : threefoldExceptionalProductι o ≫ pullback.snd g pLine = pullback.snd f pLine := by
      unfold threefoldExceptionalProductι
      exact pullback.lift_snd _ _ _
    rw [hh]
    exact (IsPullback.of_hasPullback f pLine).flip
  exact h.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback g pLine).flip

instance : IsClosedImmersion (threefoldExceptionalProductι o) :=
  MorphismProperty.of_isPullback (threefoldExceptionalProductι_isPullback o).flip
    (show IsClosedImmersion (threefoldExceptionalι o) from inferInstance)

/-- The exceptional product is cut out by the extension of the exceptional
ideal on the blown-up surface. -/
theorem threefoldExceptionalProduct_ker :
    (threefoldExceptionalProductι o).ker = (threefoldExceptionalIdeal o).comap
      (pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine) := by
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback (threefoldExceptionalι o)
    (threefoldExceptionalProductι_isPullback o), Scheme.IdealSheafData.ker_subschemeι]

/-- The exceptional product is an effective Cartier divisor on the intermediate scheme. -/
theorem threefoldExceptionalProduct_isEffectiveCartier :
    (threefoldExceptionalProductι o).ker.IsEffectiveCartier := by
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : Smooth pLine := SmoothOfRelativeDimension.smooth 1 pLine
  rw [threefoldExceptionalProduct_ker]
  exact (threefoldExceptionalIdeal_isEffectiveCartier o).comap _

/-- The closed immersion defining the center Γ in U. -/
@[expose] def threefoldCenterι : threefoldExceptional o ⟶ threefoldIntermediate o :=
  threefoldCenterSection o σ₁ σ₂ hσ ≫ threefoldExceptionalProductι o

instance : IsClosedImmersion (threefoldCenterι o σ₁ σ₂ hσ) := by
  unfold threefoldCenterι
  infer_instance

/-- The scheme-theoretic ideal of Γ in U. -/
@[expose] def threefoldCenterIdeal : (threefoldIntermediate o).IdealSheafData :=
  (threefoldCenterι o σ₁ σ₂ hσ).ker

/-- The ideal of the exceptional product is contained in the center ideal. -/
theorem threefoldExceptionalProduct_ker_le_centerIdeal :
    (threefoldExceptionalProductι o).ker ≤ threefoldCenterIdeal o σ₁ σ₂ hσ :=
  Scheme.Hom.le_ker_comp (threefoldCenterSection o σ₁ σ₂ hσ) (threefoldExceptionalProductι o)

/-- The actual blowup ideal restricts to the ideal of the signed section on the
exceptional product. -/
theorem threefoldCenterIdeal_comap_exceptionalProduct :
    (threefoldCenterIdeal o σ₁ σ₂ hσ).comap (threefoldExceptionalProductι o) =
      (threefoldCenterSection o σ₁ σ₂ hσ).ker :=
  Scheme.Hom.comap_ker_comp_of_isClosedImmersion (threefoldCenterSection o σ₁ σ₂ hσ)
    (threefoldExceptionalProductι o)

/-- The center cut out by the ideal is isomorphic to the exceptional curve. -/
def threefoldCenterIso :
    threefoldExceptional o ≅ (threefoldCenterIdeal o σ₁ σ₂ hσ).subscheme :=
  asIso (threefoldCenterι o σ₁ σ₂ hσ).toImage

theorem threefoldCenterIso_hom_comp :
    (threefoldCenterIso o σ₁ σ₂ hσ).hom ≫ (threefoldCenterIdeal o σ₁ σ₂ hσ).subschemeι =
      threefoldCenterι o σ₁ σ₂ hσ :=
  (threefoldCenterι o σ₁ σ₂ hσ).toImage_imageι

theorem threefoldCenterι_fst :
    threefoldCenterι o σ₁ σ₂ hσ ≫ pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine =
      threefoldExceptionalι o := by
  unfold threefoldCenterι
  have hh : threefoldExceptionalProductι o ≫ pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine =
      pullback.fst (threefoldExceptionalToField o) pLine ≫ threefoldExceptionalι o :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, hh, ← Category.assoc, threefoldCenterSection_fst, Category.id_comp]

/-- The first presentation W = Bl_Γ U of the common resolution. -/
abbrev threefoldFirstResolution : Scheme.{u} :=
  (threefoldCenterIdeal o σ₁ σ₂ hσ).blowup

/-- The blowup morphism u : W → U. -/
abbrev threefoldFirstResolutionToIntermediate :
    threefoldFirstResolution o σ₁ σ₂ hσ ⟶ threefoldIntermediate o :=
  (threefoldCenterIdeal o σ₁ σ₂ hσ).blowupToBase

/-- The map β : U → X induced by the point blowup of the surface. -/
def threefoldIntermediateToSource : threefoldIntermediate o ⟶ threefoldProduct p :=
  pullback.lift (pullback.fst _ _ ≫ threefoldBaseBlowupMap o) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

/-- The first projection p : W → X in the resolution diagram. -/
abbrev threefoldFirstResolutionToSource :
    threefoldFirstResolution o σ₁ σ₂ hσ ⟶ threefoldProduct p :=
  threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ ≫ threefoldIntermediateToSource o

/-- The intermediate projection β is the base change of the surface point blowup. -/
theorem threefoldIntermediateToSource_isPullback :
    IsPullback (threefoldIntermediateToSource o)
      (pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine)
      (pullback.fst p pLine) (threefoldBaseBlowupMap o) := by
  let g := threefoldBaseBlowupMap o
  have h : IsPullback
      (threefoldIntermediateToSource o ≫ pullback.snd p pLine)
      (pullback.fst (g ≫ p) pLine) pLine (g ≫ p) := by
    have hh : threefoldIntermediateToSource o ≫ pullback.snd p pLine =
        pullback.snd (g ≫ p) pLine := by
      unfold threefoldIntermediateToSource
      exact pullback.lift_snd _ _ _
    rw [hh]
    exact (IsPullback.of_hasPullback (g ≫ p) pLine).flip
  exact h.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p pLine).flip

end DKInequality
