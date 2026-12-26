module

public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.ProjectiveScaling
public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections

/-! Local projective-bundle comparisons for tensoring with a line bundle. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry DirectSum TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

universe u

variable {X : Scheme.{u}}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- The quasicoherent sheaf obtained by tensoring with an invertible sheaf. -/
@[expose]
def twistQuasicoherentSheaf (F : QuasicoherentSheaf X) (L : InvertibleSheaf X) :
    QuasicoherentSheaf X := by
  have : F.obj.IsQuasicoherent := F.property
  exact ⟨F.obj ⊗ L.obj, inferInstance⟩

variable (F : QuasicoherentSheaf X) (L : InvertibleSheaf X)

local notation "R[" U "]" => Γ(X, U)
local notation "M[" U "]" => ((Scheme.Modules.sectionsFunctor U).obj F.obj)
local notation "N[" U "]" => ((Scheme.Modules.sectionsFunctor U).obj
  (twistQuasicoherentSheaf F L).obj)

local notation "A[" U "]" => ((gradedSymmetricAlgebra X).obj F).obj.gradedSectionsGrading U
local notation "B[" U "]" => ((gradedSymmetricAlgebra X).obj
  (twistQuasicoherentSheaf F L)).obj.gradedSectionsGrading U

/-- Tensoring with a basis of a line bundle identifies the two modules of sections. -/
@[expose] def twistSectionsEquiv {U : X.Opens} (s : Γ(L.obj, U))
    (hs : U ≤ L.obj.nonvanishingLocus s) : M[U] ≃ₗ[R[U]] N[U] :=
  LinearEquiv.ofBijective (tmulRight F.obj s)
    (bijective_tmulRight F.obj s fun V i ↦ by
      simpa only [Category.comp_id] using (le_nonvanishingLocus_iff s (𝟙 U)).mp hs V i)

theorem twistSectionsEquiv_apply {U : X.Opens} (s : Γ(L.obj, U))
    (hs : U ≤ L.obj.nonvanishingLocus s) (t : M[U]) :
    twistSectionsEquiv F L s hs t = tmulRight F.obj s t := rfl

private def symmetricSectionsHomOfLinear {F G : QuasicoherentSheaf X}
    {U : X.Opens} (hU : IsAffineOpen U)
    (q : ((sectionsFunctor U).obj F.obj) →ₗ[R[U]] ((sectionsFunctor U).obj G.obj)) :
    ((gradedSymmetricAlgebra X).obj F).obj.gradedSectionsGrading U →+*ᵍ
      ((gradedSymmetricAlgebra X).obj G).obj.gradedSectionsGrading U where
  toRingHom := ((gradedSymmetricAlgebraSectionsEquiv G hU).toRingHom.comp
    (SymmetricAlgebra.map R[U] q).toRingHom).comp
      (gradedSymmetricAlgebraSectionsEquiv F hU).symm.toRingHom
  map_mem {i x} hx := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff G hU i _).mpr
    (TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule q
      ((gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU i _).mp
        (by
          change gradedSymmetricAlgebraSectionsEquiv F hU
            ((gradedSymmetricAlgebraSectionsEquiv F hU).symm x) ∈ _
          rwa [AlgEquiv.apply_symm_apply])))

private theorem symmetricSectionsHomOfLinear_apply {F G : QuasicoherentSheaf X}
    {U : X.Opens} (hU : IsAffineOpen U)
    (q : ((sectionsFunctor U).obj F.obj) →ₗ[R[U]] ((sectionsFunctor U).obj G.obj))
    (x : ⨁ n, Γ(((gradedSymmetricAlgebra X).obj F).obj.X n, U)) :
    symmetricSectionsHomOfLinear hU q x =
      gradedSymmetricAlgebraSectionsEquiv G hU
        (SymmetricAlgebra.map R[U] q ((gradedSymmetricAlgebraSectionsEquiv F hU).symm x)) :=
  rfl

private def symmetricSectionsProjIsoOfLinear {F G : QuasicoherentSheaf X}
    {U : X.Opens} (hU : IsAffineOpen U)
    (q : ((sectionsFunctor U).obj F.obj) ≃ₗ[R[U]] ((sectionsFunctor U).obj G.obj)) :
    Proj (((gradedSymmetricAlgebra X).obj G).obj.gradedSectionsGrading U) ≅
      Proj (((gradedSymmetricAlgebra X).obj F).obj.gradedSectionsGrading U) :=
  Proj.mapIso (symmetricSectionsHomOfLinear hU q.toLinearMap)
    (symmetricSectionsHomOfLinear hU q.symm.toLinearMap)
    (by intro a
        simp only [symmetricSectionsHomOfLinear_apply, AlgEquiv.symm_apply_apply]
        rw [SymmetricAlgebra.map_rightInverse R[U] q.apply_symm_apply,
          AlgEquiv.apply_symm_apply])
    (by intro a
        simp only [symmetricSectionsHomOfLinear_apply, AlgEquiv.symm_apply_apply]
        rw [SymmetricAlgebra.map_leftInverse R[U] q.symm_apply_apply,
          AlgEquiv.apply_symm_apply])

private theorem symmetricSectionsProjIsoOfLinear_hom {F G : QuasicoherentSheaf X}
    {U : X.Opens} (hU : IsAffineOpen U)
    (q : ((sectionsFunctor U).obj F.obj) ≃ₗ[R[U]] ((sectionsFunctor U).obj G.obj)) :
    ∃ hf, (symmetricSectionsProjIsoOfLinear hU q).hom =
      Proj.map (symmetricSectionsHomOfLinear hU q.toLinearMap) hf := by
  unfold symmetricSectionsProjIsoOfLinear
  exact ⟨_, Proj.mapIso_hom ..⟩

/-- Projective spectra of the two symmetric algebras of sections agree over
an affine open on which the invertible factor has a chosen basis. -/
def symmetricTwistChartIso {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(L.obj, U))
    (hs : U ≤ L.obj.nonvanishingLocus s) : Proj B[U] ≅ Proj A[U] :=
  symmetricSectionsProjIsoOfLinear hU (twistSectionsEquiv F L s hs)

theorem symmetricTwistChartIso_over {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(L.obj, U))
    (hs : U ≤ L.obj.nonvanishingLocus s) :
    (symmetricTwistChartIso F L hU s hs).hom ≫ Proj.toSpecCoeff A[U] = Proj.toSpecCoeff B[U] := by
  obtain ⟨hf, hh⟩ := symmetricSectionsProjIsoOfLinear_hom hU (twistSectionsEquiv F L s hs)
  rw [symmetricTwistChartIso, hh]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  change symmetricSectionsHomOfLinear hU (twistSectionsEquiv F L s hs).toLinearMap
    (algebraMap R[U] _ r) = algebraMap R[U] _ r
  simp only [symmetricSectionsHomOfLinear_apply, AlgEquiv.commutes, AlgHom.commutes]
/-- Restricting the basis section before tensoring gives the same section as
restricting the tensor product of sections. -/
theorem twistSectionsEquiv_restrict {U V : X.Opens} (i : V ⟶ U) (s : Γ(L.obj, U))
    (hs : U ≤ L.obj.nonvanishingLocus s) (t : M[U]) :
    (Scheme.Modules.presheaf (twistQuasicoherentSheaf F L).obj).map i.op (twistSectionsEquiv F L s hs t) =
      twistSectionsEquiv F L (L.obj.presheaf.map i.op s)
        (by rw [nonvanishingLocus_map]; exact le_inf le_rfl (i.le.trans hs))
        ((Scheme.Modules.presheaf F.obj).map i.op t) := by
  rw [twistSectionsEquiv_apply, twistSectionsEquiv_apply]
  exact map_tmulRight F.obj i s t

/-- Two local bases give section comparisons differing by multiplication by a unit. -/
theorem exists_unit_smul_twistSectionsEquiv {U : X.Opens}
    (s t : Γ(L.obj, U)) (hs : U ≤ L.obj.nonvanishingLocus s)
    (ht : U ≤ L.obj.nonvanishingLocus t) :
    ∃ r : (R[U])ˣ, ∀ m : M[U],
      twistSectionsEquiv F L t ht m = (r : R[U]) • twistSectionsEquiv F L s hs m := by
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hs t
  obtain ⟨q, hq⟩ := surjective_smul_of_le_nonvanishingLocus ht s
  have hqr : q * r = 1 := (injective_smul_of_le_nonvanishingLocus hs) (by
    simp only [mul_smul, hr, hq, one_smul])
  let a : (R[U])ˣ := ⟨r, q, (mul_comm r q).trans hqr, hqr⟩
  refine ⟨a, fun m ↦ ?_⟩
  rw [twistSectionsEquiv_apply, twistSectionsEquiv_apply, ← hr, tmulRight_smul]

private abbrev restrictSectionsLinear (P : QuasicoherentSheaf X)
    {U V : X.Opens} (i : V ⟶ U) :
    ((sectionsFunctor U).obj P.obj) →ₛₗ[(X.presheaf.map i.op).hom]
      ((sectionsFunctor V).obj P.obj) :=
  (ModuleCat.semilinearMapAddEquiv (X.presheaf.map i.op).hom _ _).symm
    (PresheafOfModulesOfCommRing.map (R := X.presheaf) P.obj.val i.op)

private theorem symmetricSectionsHomOfLinear_restrict {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ⟶ U)
    (s : Γ(L.obj, U)) (hs : U ≤ L.obj.nonvanishingLocus s)
    (hs' : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op s)) :
    (((gradedSymmetricAlgebra X).obj (twistQuasicoherentSheaf F L)).obj.restrictGradedSectionsGradedHom i).comp
      (symmetricSectionsHomOfLinear hU (twistSectionsEquiv F L s hs).toLinearMap) =
    (symmetricSectionsHomOfLinear hV
      (twistSectionsEquiv F L (L.obj.presheaf.map i.op s) hs').toLinearMap).comp
      (((gradedSymmetricAlgebra X).obj F).obj.restrictGradedSectionsGradedHom i) := by
  apply GradedRingHom.ext
  intro a
  obtain ⟨a, rfl⟩ := (gradedSymmetricAlgebraSectionsEquiv F hU).surjective a
  simp only [GradedRingHom.comp_apply, symmetricSectionsHomOfLinear_apply,
    AlgEquiv.symm_apply_apply, CommMon.restrictGradedSectionsGradedHom_apply]
  rw [gradedSymmetricAlgebraSectionsEquiv_restrict _ hU hV i,
    gradedSymmetricAlgebraSectionsEquiv_restrict _ hU hV i, AlgEquiv.symm_apply_apply]
  apply congrArg (gradedSymmetricAlgebraSectionsEquiv (twistQuasicoherentSheaf F L) hV)
  change SymmetricAlgebra.mapₛₗ (restrictSectionsLinear (twistQuasicoherentSheaf F L) i)
      (SymmetricAlgebra.map R[U] (twistSectionsEquiv F L s hs).toLinearMap a) =
    SymmetricAlgebra.map R[V] (twistSectionsEquiv F L _ hs').toLinearMap
      (SymmetricAlgebra.mapₛₗ (restrictSectionsLinear F i) a)
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, SymmetricAlgebra.mapₛₗ_algebraMap]
  | ι t =>
    simp only [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.mapₛₗ_ι]
    apply congrArg (SymmetricAlgebra.ι R[V] N[V])
    exact twistSectionsEquiv_restrict F L i s hs t
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]
/-- The projective comparison is natural under restriction when its local basis
is restricted along with the sheaf. -/
theorem symmetricTwistChartIso_restrict
    {U V : X.AffineZariskiSite} (i : V ⟶ U)
    (s : Γ(L.obj, U.toOpens)) (hs : U.toOpens ≤ L.obj.nonvanishingLocus s)
    (hs' : V.toOpens ≤ L.obj.nonvanishingLocus
      (L.obj.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op s)) :
    (((gradedSymmetricAlgebra X).obj (twistQuasicoherentSheaf F L)).obj.relativeProjFunctor.map i) ≫ (symmetricTwistChartIso F L U.property s hs).hom =
      (symmetricTwistChartIso F L V.property
        (L.obj.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op s) hs').hom ≫
          ((gradedSymmetricAlgebra X).obj F).obj.relativeProjFunctor.map i := by
  obtain ⟨hf, hh⟩ := symmetricSectionsProjIsoOfLinear_hom U.property
    (twistSectionsEquiv F L s hs)
  obtain ⟨hf', hh'⟩ := symmetricSectionsProjIsoOfLinear_hom V.property
    (twistSectionsEquiv F L _ hs')
  change Proj.map _ _ ≫ (symmetricSectionsProjIsoOfLinear U.property
    (twistSectionsEquiv F L s hs)).hom = (symmetricSectionsProjIsoOfLinear V.property
      (twistSectionsEquiv F L _ hs')).hom ≫ Proj.map _ _
  rw [hh, hh', ← Proj.map_comp, ← Proj.map_comp]
  apply Proj.map_congr
  exact symmetricSectionsHomOfLinear_restrict F L U.property V.property _ s hs hs'

private theorem symMap_eq_degree_smul
    {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N) (r : R) (h : ∀ x, f x = r • g x)
    {k : ℕ} {a : SymmetricAlgebra R M}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k) :
    SymmetricAlgebra.map R f a =
      SymmetricAlgebra.map R g a * (algebraMap R (SymmetricAlgebra R N) r) ^ k := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap a => simp
  | add a b i _ _ ha hb => simp only [map_add, ha, hb, add_mul]
  | mem_mul m hm i a _ ih =>
    obtain ⟨x, rfl⟩ := hm
    simp only [map_mul, SymmetricAlgebra.map_apply_ι, h, LinearMap.map_smul, ih,
      Algebra.smul_def, pow_succ]
    ring

/-- The projective comparison on an affine chart is independent of its basis
section. -/
theorem symmetricTwistChartIso_hom_eq {U : X.Opens} (hU : IsAffineOpen U)
    (s t : Γ(L.obj, U)) (hs : U ≤ L.obj.nonvanishingLocus s)
    (ht : U ≤ L.obj.nonvanishingLocus t) :
    (symmetricTwistChartIso F L hU t ht).hom = (symmetricTwistChartIso F L hU s hs).hom := by
  obtain ⟨r, hr⟩ := exists_unit_smul_twistSectionsEquiv F L s t hs ht
  let e := twistSectionsEquiv F L s hs
  let d := twistSectionsEquiv F L t ht
  obtain ⟨hf, hh⟩ := symmetricSectionsProjIsoOfLinear_hom hU d
  obtain ⟨hg, hh'⟩ := symmetricSectionsProjIsoOfLinear_hom hU e
  rw [symmetricTwistChartIso, symmetricTwistChartIso, show twistSectionsEquiv F L t ht = d from rfl,
    show twistSectionsEquiv F L s hs = e from rfl, hh, hh']
  let u := algebraMap R[U] (⨁ n, Γ(((gradedSymmetricAlgebra X).obj (twistQuasicoherentSheaf F L)).obj.X n, U)) (r : R[U])
  refine proj_map_eq_of_degree_scaling A[U] B[U] _ _ hf hg
    (symmetricSectionsHomOfLinear hU e.symm.toLinearMap) ?_ ?_ u ?_ ?_
  · intro a
    simp only [symmetricSectionsHomOfLinear_apply, AlgEquiv.symm_apply_apply]
    rw [SymmetricAlgebra.map_rightInverse R[U] e.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · intro a
    simp only [symmetricSectionsHomOfLinear_apply, AlgEquiv.symm_apply_apply]
    rw [SymmetricAlgebra.map_leftInverse R[U] e.symm_apply_apply, AlgEquiv.apply_symm_apply]
  · exact SetLike.algebraMap_mem_graded B[U] (r : R[U])
  · intro k a ha
    have hg' := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU k
      ((gradedSymmetricAlgebraSectionsEquiv F hU).symm a)).mp
      (by rwa [AlgEquiv.apply_symm_apply])
    simp only [symmetricSectionsHomOfLinear_apply]
    rw [symMap_eq_degree_smul d.toLinearMap e.toLinearMap (r : R[U]) hr hg',
      map_mul, map_pow, AlgEquiv.commutes]

open Scheme.AffineZariskiSite

private theorem relativeProjCover_transition {P : GradedQuasicoherentAlgebra X}
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    P.obj.relativeProjFunctor.map i ≫ P.obj.relativeProjCover.f V =
      P.obj.relativeProjCover.f U :=
  colimit.w P.obj.relativeProjGluingData.functor i

private abbrev TrivializingAffine (L : InvertibleSheaf X) :=
  { U : X.AffineZariskiSite // ∃ s : Γ(L.obj, U.toOpens), U.toOpens ≤ L.obj.nonvanishingLocus s }

private theorem trivializingAffine_of_le {L : InvertibleSheaf X} {U V : X.AffineZariskiSite}
    (i : U ⟶ V) (hV : ∃ s : Γ(L.obj, V.toOpens), V.toOpens ≤ L.obj.nonvanishingLocus s) :
    ∃ s : Γ(L.obj, U.toOpens), U.toOpens ≤ L.obj.nonvanishingLocus s := by
  obtain ⟨s, hs⟩ := hV
  let j : U.toOpens ⟶ V.toOpens := (toOpensFunctor X).map i
  exact ⟨L.obj.presheaf.map j.op s, by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (j.le.trans hs)⟩

private theorem exists_trivializingAffine (L : InvertibleSheaf X) (x : X) :
    ∃ U : TrivializingAffine L, x ∈ U.val.toOpens := by
  obtain ⟨V, t, hx⟩ := L.obj.exists_mem_trivialization x
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hx
  let b := trivializationGenerator L.obj t
  let j : W ⟶ V := homOfLE hWV
  refine ⟨⟨⟨W, hW⟩, L.obj.presheaf.map j.op b, ?_⟩, hxW⟩
  change W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map j.op b)
  rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
  exact le_inf le_rfl hWV

private def trivializingRelativeProjCover (L : InvertibleSheaf X)
    (P : GradedQuasicoherentAlgebra X) : P.obj.relativeProj.OpenCover where
  I₀ := TrivializingAffine L
  X U := P.obj.relativeProjCover.X U.val
  f U := P.obj.relativeProjCover.f U.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y ↦ ?_, fun U ↦ P.obj.relativeProjCover.map_prop U.val⟩
    obtain ⟨U, hU⟩ := exists_trivializingAffine L (P.obj.relativeProjToBase y)
    have h : y ∈ (P.obj.relativeProjCover.f U.val).opensRange := by
      rw [← P.obj.relativeProjToBase_preimage]
      exact hU
    obtain ⟨z, hz⟩ := Scheme.Hom.mem_opensRange.mp h
    exact ⟨U, z, hz⟩

private theorem hom_ext_relativeProj_overlap (P : GradedQuasicoherentAlgebra X)
    (U V : X.AffineZariskiSite) {Y : Scheme.{u}}
    (f g : pullback (P.obj.relativeProjCover.f U) (P.obj.relativeProjCover.f V) ⟶ Y)
    (h : ∀ (W : X.AffineZariskiSite) (i : W ⟶ U) (j : W ⟶ V),
      pullback.lift (P.obj.relativeProjFunctor.map i) (P.obj.relativeProjFunctor.map j)
        ((relativeProjCover_transition i).trans (relativeProjCover_transition j).symm) ≫ f =
      pullback.lift (P.obj.relativeProjFunctor.map i) (P.obj.relativeProjFunctor.map j)
        ((relativeProjCover_transition i).trans (relativeProjCover_transition j).symm) ≫ g) :
    f = g := by
  let C := P.obj.relativeProjGluingData.cover
  apply (C.intersectionOfLocallyDirected U V).hom_ext
  rintro ⟨W, i, j⟩
  exact h W i j
local notation "AA" => (gradedSymmetricAlgebra X).obj F
local notation "BB" => (gradedSymmetricAlgebra X).obj (twistQuasicoherentSheaf F L)

/-- Twisting a quasicoherent sheaf by an invertible sheaf does not change
the relative projective spectrum of its symmetric algebra over the base. -/
theorem exists_symmetricRelativeProj_twistIso :
    ∃ e : (BB).obj.relativeProj ≅ (AA).obj.relativeProj,
      e.hom ≫ (AA).obj.relativeProjToBase = (BB).obj.relativeProjToBase := by
  classical
  let C := trivializingRelativeProjCover L (AA)
  let D := trivializingRelativeProjCover L (BB)
  let e (U : TrivializingAffine L) : D.X U ≅ C.X U :=
    symmetricTwistChartIso F L U.val.property U.property.choose U.property.choose_spec
  have he {U V : TrivializingAffine L} (j : U.val ⟶ V.val) :
      (BB).obj.relativeProjFunctor.map j ≫ (e V).hom =
        (e U).hom ≫ (AA).obj.relativeProjFunctor.map j := by
    let θ : U.val.toOpens ⟶ V.val.toOpens := (toOpensFunctor X).map j
    let s := V.property.choose
    have hs' : U.val.toOpens ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map θ.op s) := by
      exact (nonvanishingLocus_map θ s).symm ▸ le_inf le_rfl (θ.le.trans V.property.choose_spec)
    have h := symmetricTwistChartIso_restrict F L j s V.property.choose_spec hs'
    change _ = (symmetricTwistChartIso F L U.val.property (L.obj.presheaf.map θ.op s) hs').hom ≫ _ at h
    rw [symmetricTwistChartIso_hom_eq F L U.val.property U.property.choose
      (L.obj.presheaf.map θ.op s) U.property.choose_spec hs'] at h
    exact h
  have he' {U V : TrivializingAffine L} (j : U.val ⟶ V.val) :
      (AA).obj.relativeProjFunctor.map j ≫ (e V).inv =
        (e U).inv ≫ (BB).obj.relativeProjFunctor.map j := by
    rw [← cancel_mono (e V).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, he j, Iso.inv_hom_id_assoc]
  have hD (U V : TrivializingAffine L) :
      pullback.fst (D.f U) (D.f V) ≫ ((e U).hom ≫ C.f U) =
        pullback.snd (D.f U) (D.f V) ≫ ((e V).hom ≫ C.f V) := by
    apply hom_ext_relativeProj_overlap (BB) U.val V.val
    intro W i j
    let W' : TrivializingAffine L := ⟨W, trivializingAffine_of_le i U.property⟩
    erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [← Category.assoc, ← Category.assoc,
      he (U := W') i, he (U := W') j, Category.assoc, Category.assoc]
    exact congrArg ((e W').hom ≫ ·)
      ((relativeProjCover_transition i).trans (relativeProjCover_transition j).symm)
  have hC (U V : TrivializingAffine L) :
      pullback.fst (C.f U) (C.f V) ≫ ((e U).inv ≫ D.f U) =
        pullback.snd (C.f U) (C.f V) ≫ ((e V).inv ≫ D.f V) := by
    apply hom_ext_relativeProj_overlap (AA) U.val V.val
    intro W i j
    let W' : TrivializingAffine L := ⟨W, trivializingAffine_of_le i U.property⟩
    erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [← Category.assoc, ← Category.assoc,
      he' (U := W') i, he' (U := W') j, Category.assoc, Category.assoc]
    exact congrArg ((e W').inv ≫ ·)
      ((relativeProjCover_transition i).trans (relativeProjCover_transition j).symm)
  let f := D.glueMorphisms (fun U ↦ (e U).hom ≫ C.f U) hD
  let g := C.glueMorphisms (fun U ↦ (e U).inv ≫ D.f U) hC
  have hf (U : TrivializingAffine L) : D.f U ≫ f = (e U).hom ≫ C.f U :=
    D.ι_glueMorphisms _ _ U
  have hg (U : TrivializingAffine L) : C.f U ≫ g = (e U).inv ≫ D.f U :=
    C.ι_glueMorphisms _ _ U
  let E : (BB).obj.relativeProj ≅ (AA).obj.relativeProj :=
    { hom := f
      inv := g
      hom_inv_id := D.hom_ext _ _ fun U ↦ by
        rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := C.hom_ext _ _ fun U ↦ by
        rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id] }
  refine ⟨E, D.hom_ext _ _ fun U ↦ ?_⟩
  change D.f U ≫ f ≫ (AA).obj.relativeProjToBase = _
  rw [← Category.assoc, hf, Category.assoc]
  change ((e U).hom ≫ (AA).obj.relativeProjCover.f U.val ≫ (AA).obj.relativeProjToBase) =
    (BB).obj.relativeProjCover.f U.val ≫ (BB).obj.relativeProjToBase
  rw [CommMon.relativeProjCover_f_relativeProjToBase,
    CommMon.relativeProjCover_f_relativeProjToBase, ← Category.assoc]
  exact congrArg (· ≫ U.val.property.fromSpec)
    (symmetricTwistChartIso_over F L U.val.property U.property.choose U.property.choose_spec)

end DKInequality