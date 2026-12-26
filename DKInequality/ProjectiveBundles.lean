module

public import DKInequality.GradedSymmetricPullback
public import DKInequality.RelativeProjAffineBaseChange
public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.ProjectiveProducts
public import DKInequality.LineBundleProducts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Map
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! Projectivity of relative Proj for a finite free sheaf. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open scoped TensorProduct

public section
noncomputable section
namespace DKInequality

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{u}}

private theorem irrelevant_le_map_gradedSections_of_iso {A B : GradedQuasicoherentAlgebra X}
    (e : A ≅ B) (U : X.Opens) :
    HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom e.hom.hom U) := by
  apply HomogeneousIdeal.irrelevant_le_map_of_surjective
  intro y
  refine ⟨CommMon.gradedSectionsGradedHom e.inv.hom U y, ?_⟩
  have h : e.inv.hom ≫ e.hom.hom = 𝟙 B.obj :=
    congrArg (fun g : B ⟶ B => g.hom) e.inv_hom_id
  change ((CommMon.gradedSectionsGradedHom e.hom.hom U).comp
    (CommMon.gradedSectionsGradedHom e.inv.hom U)) y = y
  rw [← CommMon.gradedSectionsGradedHom_comp, h, CommMon.gradedSectionsGradedHom_id]
  rfl

private theorem relativeProjMap_eq_id {A : GradedQuasicoherentAlgebra X}
    (g : A.obj ⟶ A.obj) (h : g = 𝟙 A.obj)
    (hg : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom g U)) :
    CommMon.relativeProjMap g hg = 𝟙 A.obj.relativeProj := by
  subst g
  exact CommMon.relativeProjMap_id hg

/-- An isomorphism of graded quasi-coherent algebras induces an isomorphism of their
relative projective spectra. -/
def relativeProjIsoOfGradedIso {A B : GradedQuasicoherentAlgebra X} (e : A ≅ B) :
    A.obj.relativeProj ≅ B.obj.relativeProj where
  hom := CommMon.relativeProjMap e.inv.hom fun U _ => irrelevant_le_map_gradedSections_of_iso e.symm U
  inv := CommMon.relativeProjMap e.hom.hom fun U _ => irrelevant_le_map_gradedSections_of_iso e U
  hom_inv_id := by
    have h : e.hom.hom ≫ e.inv.hom = 𝟙 A.obj :=
      congrArg (fun g : A ⟶ A => g.hom) e.hom_inv_id
    have hmap := CommMon.relativeProjMap_comp e.hom.hom e.inv.hom
      (fun U _ => irrelevant_le_map_gradedSections_of_iso e U)
      (fun U _ => irrelevant_le_map_gradedSections_of_iso e.symm U)
      (by intro U _; rw [h, CommMon.gradedSectionsGradedHom_id, HomogeneousIdeal.map_id])
    exact hmap.symm.trans (relativeProjMap_eq_id _ h _)
  inv_hom_id := by
    have h : e.inv.hom ≫ e.hom.hom = 𝟙 B.obj :=
      congrArg (fun g : B ⟶ B => g.hom) e.inv_hom_id
    have hmap := CommMon.relativeProjMap_comp e.inv.hom e.hom.hom
      (fun U _ => irrelevant_le_map_gradedSections_of_iso e.symm U)
      (fun U _ => irrelevant_le_map_gradedSections_of_iso e U)
      (by intro U _; rw [h, CommMon.gradedSectionsGradedHom_id, HomogeneousIdeal.map_id])
    exact hmap.symm.trans (relativeProjMap_eq_id _ h _)

@[reassoc]
theorem relativeProjIsoOfGradedIso_over {A B : GradedQuasicoherentAlgebra X} (e : A ≅ B) :
    (relativeProjIsoOfGradedIso e).hom ≫ B.obj.relativeProjToBase = A.obj.relativeProjToBase :=
  CommMon.relativeProjMap_relativeProjToBase _ _

/-- Composing graded algebra isomorphisms composes their projective isomorphisms. -/
theorem relativeProjIsoOfGradedIso_trans {A B C : GradedQuasicoherentAlgebra X}
    (e : A ≅ B) (d : B ≅ C) :
    relativeProjIsoOfGradedIso (e ≪≫ d) =
      relativeProjIsoOfGradedIso e ≪≫ relativeProjIsoOfGradedIso d := by
  apply Iso.ext
  change CommMon.relativeProjMap (d.inv.hom ≫ e.inv.hom) _ =
    CommMon.relativeProjMap e.inv.hom _ ≫ CommMon.relativeProjMap d.inv.hom _
  exact CommMon.relativeProjMap_comp d.inv.hom e.inv.hom _ _ _

theorem relativeProjIsoOfGradedIso_symm {A B : GradedQuasicoherentAlgebra X} (e : A ≅ B) :
    relativeProjIsoOfGradedIso e.symm = (relativeProjIsoOfGradedIso e).symm := by
  apply Iso.ext
  unfold relativeProjIsoOfGradedIso
  rfl

/-- In affine charts the projective isomorphism is induced by the inverse
isomorphism of graded algebras. -/
theorem relativeProjIsoOfGradedIso_chart {A B : GradedQuasicoherentAlgebra X} (e : A ≅ B)
    (U : X.AffineZariskiSite) :
    ∃ hU, A.obj.relativeProjCover.f U ≫ (relativeProjIsoOfGradedIso e).hom =
      Proj.map (CommMon.gradedSectionsGradedHom e.inv.hom U.toOpens) hU ≫
        B.obj.relativeProjCover.f U :=
  ⟨_, CommMon.ι_relativeProjMap e.inv.hom _ U⟩

variable {Y : Scheme.{u}} (f : X ⟶ Y)

/-- The projective bundle of a pullback is the pullback of the projective bundle
when the old base is affine. -/
@[expose] def symmetricRelativeProjPullbackIso [IsAffine Y] (F : QuasicoherentSheaf Y) :
    { e : ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProj ≅
        pullback f ((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToBase //
      e.hom ≫ pullback.fst _ _ =
        ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProjToBase } := by
  let d := relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso f F)
  let e := relativeProjPullbackIso ((gradedSymmetricAlgebra Y).obj F) f
  exact ⟨d ≪≫ e.val, by rw [Iso.trans_hom, Category.assoc, e.property.1, relativeProjIsoOfGradedIso_over]⟩

theorem exists_symmetricRelativeProjPullbackIso [IsAffine Y] (F : QuasicoherentSheaf Y) :
    ∃ e : ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProj ≅
        pullback f ((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToBase,
      e.hom ≫ pullback.fst _ _ =
        ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.relativeProjToBase :=
  ⟨(symmetricRelativeProjPullbackIso f F).val, (symmetricRelativeProjPullbackIso f F).property⟩

/-- The graded symmetric algebra of the free sheaf with basis indexed by `ι`. -/
abbrev freeSymmetricAlgebra (Z : Scheme.{u}) (ι : Type u) [Finite ι] :=
  (gradedSymmetricAlgebra Z).obj (QuasicoherentSheaf.free Z ι)

/-- The projective spectrum of the symmetric algebra of a finite free sheaf is the
product with the corresponding projective spectrum over the affine base. -/
@[expose] def freeRelativeProjPullbackIso [IsAffine Y] (ι : Type u) [Finite ι] :
    { e : (freeSymmetricAlgebra X ι).obj.relativeProj ≅
        pullback f (freeSymmetricAlgebra Y ι).obj.relativeProjToBase //
      e.hom ≫ pullback.fst _ _ = (freeSymmetricAlgebra X ι).obj.relativeProjToBase } := by
  let F := QuasicoherentSheaf.free Y ι
  let eF : (QuasicoherentSheaf.pullback f).obj F ≅ QuasicoherentSheaf.free X ι :=
    ObjectProperty.isoMk _
      (eqToIso (QuasicoherentSheaf.pullback_obj_obj f F) ≪≫
        (Scheme.Modules.pullback f).mapIso (eqToIso (QuasicoherentSheaf.free_obj Y ι)) ≪≫
        SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι ≪≫
        eqToIso (QuasicoherentSheaf.free_obj X ι).symm)
  let d := relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra X).mapIso eF.symm)
  let e := symmetricRelativeProjPullbackIso f F
  exact ⟨d ≪≫ e.val, by rw [Iso.trans_hom, Category.assoc, e.property, relativeProjIsoOfGradedIso_over]⟩

theorem exists_freeRelativeProjPullbackIso [IsAffine Y] (ι : Type u) [Finite ι] :
    ∃ e : (freeSymmetricAlgebra X ι).obj.relativeProj ≅
        pullback f (freeSymmetricAlgebra Y ι).obj.relativeProjToBase,
      e.hom ≫ pullback.fst _ _ = (freeSymmetricAlgebra X ι).obj.relativeProjToBase :=
  ⟨(freeRelativeProjPullbackIso f ι).val, (freeRelativeProjPullbackIso f ι).property⟩

section Coefficients

variable (k : Type u) [CommRing k]

local notation "S" => Spec (CommRingCat.of k)

/-- Over an affine coefficient scheme, a finite-type sheaf has projective symmetric
relative Proj. -/
theorem symmetricRelativeProjSpec_projective (F : QuasicoherentSheaf S) [F.obj.IsFiniteType] :
    @Scheme.IsProjectiveOver k _ ((gradedSymmetricAlgebra S).obj F).obj.relativeProj
      ⟨((gradedSymmetricAlgebra S).obj F).obj.relativeProjToBase⟩ := by
  let R := Γ(S, ⊤)
  let M := (Scheme.Modules.sectionsFunctor (⊤ : (S).Opens)).obj F.obj
  let B := ((gradedSymmetricAlgebra S).obj F).obj
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let r := Scheme.ΓSpecIso (CommRingCat.of k)
  let _ : Algebra R k := r.hom.hom.toAlgebra
  let a := Spec.map (CommRingCat.ofHom (algebraMap R k))
  have ha : a = (S).isoSpec.hom := (Scheme.isoSpec_Spec_hom _).symm
  have aIso : IsIso a := by rw [ha]; infer_instance
  have : Module.Finite R M :=
    Scheme.Modules.finite_sections_of_isAffineOpen F.obj ⊤ (isAffineOpen_top S)
  let N := k ⊗[R] M
  let e := B.relativeProjIsoProj ≪≫ symmetricSectionsProjIso F (isAffineOpen_top S)
  let p := asIso (pullback.fst (Proj.toSpecCoeff G) a)
  let d := Proj.symmetricAlgebraBaseChangeIso R k M
  have hp : p.inv ≫ pullback.snd (Proj.toSpecCoeff G) a =
      Proj.toSpecCoeff G ≫ (S).isoSpec.inv := by
    rw [← cancel_mono a, Category.assoc, ← pullback.condition, ← Category.assoc]
    change (p.inv ≫ p.hom) ≫ Proj.toSpecCoeff G = _
    rw [Iso.inv_hom_id, Category.id_comp, Category.assoc, ha, Iso.inv_hom_id, Category.comp_id]
  have he : e.hom ≫ Proj.toSpecCoeff G ≫ (S).isoSpec.inv = B.relativeProjToBase := by
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc (symmetricSectionsProjIso F _).hom,
      Proj.toSpecCoeff_homogeneousSubmodule, symmetricSectionsProjIso_over,
      B.relativeProjIsoProj_hom_toBase]
  let j := e ≪≫ p.symm ≪≫ d.symm
  let _ : B.relativeProj.Over S := ⟨B.relativeProjToBase⟩
  refine ⟨⟨N, inferInstance, inferInstance, inferInstance, j.hom, inferInstance, ⟨?_⟩⟩⟩
  change j.hom ≫ TauCeti.SymmetricAlgebra.projToSpec k N = B.relativeProjToBase
  rw [← Proj.toSpecCoeff_homogeneousSubmodule]
  change (e.hom ≫ p.inv ≫ d.inv) ≫ Proj.toSpecCoeff
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule k N) = _
  simp only [Category.assoc]
  rw [Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff R k M, hp]
  exact he

theorem freeRelativeProjSpec_projective (ι : Type u) [Finite ι] :
    @Scheme.IsProjectiveOver k _ (freeSymmetricAlgebra S ι).obj.relativeProj
      ⟨(freeSymmetricAlgebra S ι).obj.relativeProjToBase⟩ := by
  have : (QuasicoherentSheaf.free S ι).obj.IsFiniteType :=
    inferInstanceAs (FiniteLocallyFreeSheaf.free S ι).obj.IsFiniteType
  exact symmetricRelativeProjSpec_projective k (QuasicoherentSheaf.free S ι)

end Coefficients

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

/-- The projective bundle of a finite free sheaf over a projective scheme is projective
over the field. -/
theorem freeRelativeProj_projective (x : X ⟶ S)
    (hx : @Scheme.IsProjectiveOver k _ X ⟨x⟩) (ι : Type u) [Finite ι] :
    @Scheme.IsProjectiveOver k _ (freeSymmetricAlgebra X ι).obj.relativeProj
      ⟨(freeSymmetricAlgebra X ι).obj.relativeProjToBase ≫ x⟩ := by
  let A := (freeSymmetricAlgebra X ι).obj
  let B := (freeSymmetricAlgebra S ι).obj
  obtain ⟨e, he⟩ := exists_freeRelativeProjPullbackIso x ι
  let _ : (pullback x B.relativeProjToBase).Over S := ⟨pullback.fst _ _ ≫ x⟩
  have : (pullback x B.relativeProjToBase).IsProjectiveOver k :=
    @isProjectiveOver_pullback_of_over k _ X B.relativeProj ⟨x⟩ ⟨B.relativeProjToBase⟩
      hx (freeRelativeProjSpec_projective k ι) ⟨pullback.fst _ _ ≫ x⟩ rfl
  let _ : A.relativeProj.Over S := ⟨A.relativeProjToBase ≫ x⟩
  have : e.hom.IsOver S := ⟨by
    change e.hom ≫ (pullback.fst _ _ ≫ x) = _
    rw [← Category.assoc, he]
    rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k e.hom

/-- A scheme projective over a field carries an ample line bundle, obtained by
pulling back the first twist from a polynomial projective embedding. -/
theorem exists_ample_lineBundle_of_projective [X.Over S] [X.IsProjectiveOver k] :
    ∃ L : InvertibleSheaf X, (LineBundleClass.mk L).IsAmple := by
  obtain ⟨ι, _, j, hj, _⟩ :=
    (projectiveOver_polynomial_iff_exists k).mp (inferInstance : X.IsProjectiveOver k)
  let G := MvPolynomial.homogeneousSubmodule ι k
  let coord : ι → MvPolynomial ι k := MvPolynomial.X
  have hg (i : ι) : coord i ∈ G 1 := projectiveCoordinate_mem_one k i
  have hc : (⨆ i : ι, Proj.basicOpen G (coord i)) = ⊤ := polynomialProjectiveChart_cover k
  let L : InvertibleSheaf (Proj G) :=
    ⟨Proj.twistingSheaf G 1, Proj.isInvertible_twistingSheaf_of_iSup_eq_top coord hg hc 1⟩
  have : SheafOfModules.isInvertible (Proj G) L.obj := L.property
  have hL : HasAffineNonvanishingCover L := by
    intro p
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hc.ge (Set.mem_univ p))
    let c : G 1 := ⟨coord i, hg i⟩
    let s := Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) ⊤ c
    have hs : L.obj.nonvanishingLocus s = Proj.basicOpen G (coord i) :=
      Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf coord hg hc 1 c
    exact ⟨s, hs ▸ hi, hs ▸ Proj.isAffineOpen_basicOpen G _ (hg i) one_pos⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ S)
  exact ⟨(InvertibleSheaf.pullback j).obj L, (hL.pullback j).isAmple⟩

end DKInequality
end
