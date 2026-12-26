module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange

/-! Pullback of a symmetric algebra with its grading. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section
namespace DKInequality

universe u
variable {X Y : Scheme.{u}}

private def degreeProjection (A : GradedQuasicoherentAlgebra X) (n : ℕ) :
    (toQuasicoherentAlgebra.obj A).obj.X ⟶ A.obj.X n :=
  (isColimitιTotal A).desc (Cofan.mk _ (fun j =>
    if h : j = n then eqToHom (congrArg A.obj.X h) else 0))

@[reassoc]
private theorem ιTotal_degreeProjection (A : GradedQuasicoherentAlgebra X) (i n : ℕ) :
    ιTotal A i ≫ degreeProjection A n =
      if h : i = n then eqToHom (congrArg A.obj.X h) else 0 :=
  (isColimitιTotal A).fac _ ⟨i⟩

set_option backward.isDefEq.respectTransparency false in
private theorem toQuasicoherentAlgebra_map_degreeProjection
    {A B : GradedQuasicoherentAlgebra X} (f : A ⟶ B) (n : ℕ) :
    (toQuasicoherentAlgebra.map f).hom.hom.hom ≫ degreeProjection B n =
      degreeProjection A n ≫ f.hom.hom.hom n := by
  apply toQuasicoherentAlgebra_hom_ext
  intro i
  refine (ιTotal_toQuasicoherentAlgebra_map_assoc f i _).trans ?_
  rw [Category.assoc, ιTotal_degreeProjection B i n, ιTotal_degreeProjection_assoc A i n]
  by_cases h : i = n
  · subst i
    simp only [dite_true, eqToHom_refl, Category.id_comp]
    exact Category.comp_id (f.hom.hom.hom n)
  · simp [h]

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of the map on the total algebra implies invertibility on each graded piece. -/
theorem isIso_graded_of_isIso_total {A B : GradedQuasicoherentAlgebra X} (f : A ⟶ B)
    [IsIso (toQuasicoherentAlgebra.map f)] : IsIso f := by
  let t := (toQuasicoherentAlgebra.map f).hom.hom.hom
  let ht : IsIso t :=
    ((ObjectProperty.ι _ ⋙ CommMon.forget _).map_isIso (toQuasicoherentAlgebra.map f))
  let _ (n : ℕ) : IsIso (f.hom.hom.hom n) := by
    let e := @asIso _ _ _ _ t ht
    refine ⟨⟨ιTotal B n ≫ e.inv ≫ degreeProjection A n, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← ιTotal_toQuasicoherentAlgebra_map_assoc f n, show
          (toQuasicoherentAlgebra.map f).hom.hom.hom = e.hom from rfl, Category.assoc,
        Iso.hom_inv_id_assoc,
        ιTotal_degreeProjection]
      simp
      rfl
    · rw [Category.assoc, Category.assoc, ← toQuasicoherentAlgebra_map_degreeProjection f,
        show (toQuasicoherentAlgebra.map f).hom.hom.hom = e.hom from rfl, Iso.inv_hom_id_assoc,
        ιTotal_degreeProjection]
      simp
      rfl
  let _ : IsIso ((Mon.forget _).map f.hom.hom) :=
    GradedObject.isIso_of_isIso_apply f.hom.hom.hom
  let _ : IsIso ((CommMon.forget₂Mon _).map f.hom) :=
    isIso_of_reflects_iso f.hom.hom (Mon.forget _)
  let _ : IsIso ((ObjectProperty.ι _).map f) :=
    isIso_of_reflects_iso f.hom (CommMon.forget₂Mon _)
  exact isIso_of_reflects_iso f (ObjectProperty.ι _)

variable (f : X ⟶ Y) (F : QuasicoherentSheaf Y)

private abbrev pullbackOfSymmetric := (GradedQuasicoherentAlgebra.pullback f).obj
  ((gradedSymmetricAlgebra Y).obj F)

private def pullbackSymmetricGenerator :
    (QuasicoherentSheaf.pullback f).obj F ⟶ degreeOne.obj (pullbackOfSymmetric f F) :=
  (QuasicoherentSheaf.pullback f).map ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F) ≫
    ((pullbackDegreeIso f 1).inv.app ((gradedSymmetricAlgebra Y).obj F))

private def gradedSymmetricPullbackComparison :
    (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F) ⟶
      pullbackOfSymmetric f F :=
  gradedSymmetricAlgebraLift (pullbackSymmetricGenerator f F)

set_option backward.isDefEq.respectTransparency false in
private theorem symmetricAlgebraι_total_lift {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) :
    symmetricAlgebraι F ≫ (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift φ)).hom.hom.hom =
      φ.hom ≫ eqToHom (degree_obj_obj A 1) ≫ ιTotal A 1 := by
  have h := congrArg (fun g : F ⟶ degreeOne.obj A => g.hom)
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift φ)
  rw [ObjectProperty.FullSubcategory.comp_hom, degree_map_hom] at h
  rw [symmetricAlgebraι_def]
  simp only [Category.assoc]
  rw [ιTotal_toQuasicoherentAlgebra_map (gradedSymmetricAlgebraLift φ) 1, ← h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSymmetricGenerator_hom :
    (pullbackSymmetricGenerator f F).hom ≫
        eqToHom (degree_obj_obj (pullbackOfSymmetric f F) 1) =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map
          (((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F).hom ≫
            eqToHom (degree_obj_obj ((gradedSymmetricAlgebra Y).obj F) 1)) ≫
        eqToHom (pullback_obj_obj_X f ((gradedSymmetricAlgebra Y).obj F) 1).symm := by
  rw [pullbackSymmetricGenerator, ObjectProperty.FullSubcategory.comp_hom,
    pullbackDegreeIso_inv_app_hom, QuasicoherentSheaf.pullback_map_hom, Functor.map_comp,
    eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem total_gradedSymmetricPullbackComparison :
    toQuasicoherentAlgebra.map (gradedSymmetricPullbackComparison f F) =
      (pullbackSymmetricAlgebraIso f F).inv ≫
        (pullbackToQuasicoherentAlgebraIso f).hom.app ((gradedSymmetricAlgebra Y).obj F) := by
  apply ObjectProperty.hom_ext
  apply symmetricAlgebra_hom_ext
  rw [gradedSymmetricPullbackComparison, symmetricAlgebraι_total_lift,
    ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom]
  rw [← Category.assoc (symmetricAlgebraι ((QuasicoherentSheaf.pullback f).obj F)),
    symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv f F,
    symmetricAlgebraι_def]
  simp only [Category.assoc, Functor.map_comp]
  rw [pullback_map_ιTotal_pullbackToQuasicoherentAlgebraIso_hom_app]
  rw [← Category.assoc (pullbackSymmetricGenerator f F).hom, pullbackSymmetricGenerator_hom]
  simp only [Category.assoc, Functor.map_comp]

/-- Pullback commutes with the symmetric algebra as a graded quasicoherent algebra. -/
def gradedSymmetricAlgebraPullbackIso :
    (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F) ≅
      (GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra Y).obj F) := by
  let g := gradedSymmetricPullbackComparison f F
  have h : IsIso (toQuasicoherentAlgebra.map g) := by
    change IsIso (toQuasicoherentAlgebra.map (gradedSymmetricPullbackComparison f F))
    rw [total_gradedSymmetricPullbackComparison]
    infer_instance
  exact @asIso _ _ _ _ g (isIso_graded_of_isIso_total g)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one map of the graded pullback comparison is the pullback of
the original symmetric-algebra generator. -/
theorem gradedSymmetricAlgebraPullbackIso_hom_degreeOne :
    ((gradedSymmetricAlgebraDegreeOneIso X).inv.app ((QuasicoherentSheaf.pullback f).obj F)).hom ≫
        eqToHom (degree_obj_obj ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback f).obj F)) 1) ≫
        (gradedSymmetricAlgebraPullbackIso f F).hom.hom.hom.hom 1 =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map
          (((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F).hom ≫
            eqToHom (degree_obj_obj ((gradedSymmetricAlgebra Y).obj F) 1)) ≫
        eqToHom (pullback_obj_obj_X f ((gradedSymmetricAlgebra Y).obj F) 1).symm := by
  have h := gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
    (pullbackSymmetricGenerator f F)
  have h' := congrArg (fun g ↦ g.hom ≫ eqToHom (degree_obj_obj (pullbackOfSymmetric f F) 1)) h
  rw [pullbackSymmetricGenerator_hom] at h'
  simpa only [gradedSymmetricAlgebraPullbackIso, asIso_hom, gradedSymmetricPullbackComparison,
    ObjectProperty.FullSubcategory.comp_hom, degree_map_hom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.comp_id] using h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- In the graded sections that define the affine `Proj` comparison, the image
of a degree-one coordinate is the coordinate of the pulled-back section. -/
theorem gradedSymmetricAlgebraPullbackIso_pullbackSections_degreeOne {U : Y.Opens} (s : Γ(F.obj, U)) :
    let F' := (QuasicoherentSheaf.pullback f).obj F
    let A := (gradedSymmetricAlgebra Y).obj F
    let A' := (gradedSymmetricAlgebra X).obj F'
    let U' := f ⁻¹ᵁ U
    let ι := ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F).hom ≫ eqToHom (degree_obj_obj A 1)
    let ι' := ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F').hom ≫ eqToHom (degree_obj_obj A' 1)
    let s' := Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm) U'
      (f.pullbackSections F.obj U s)
    A.pullbackGradedSectionsGradedHom f (V := U') le_rfl
        (DirectSum.of _ 1 (Scheme.Modules.Hom.app ι U s)) =
      CommMon.gradedSectionsGradedHom (gradedSymmetricAlgebraPullbackIso f F).hom.hom U'
        (DirectSum.of _ 1 (Scheme.Modules.Hom.app ι' U' s')) := by
  intro F' A A' U' ι ι' s'
  rw [pullbackGradedSectionsGradedHom_apply, pullbackGradedSections_of,
    CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
  apply congrArg (DirectSum.of _ 1)
  erw [Scheme.Hom.pullbackSectionsLE_self, ← f.pullbackSections_naturality F.obj U ι s]
  let e := eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm
  let d := eqToHom (pullback_obj_obj_X f A 1).symm
  let h := (gradedSymmetricAlgebraPullbackIso f F).hom.hom.hom.hom 1
  have hc : e ≫ ι' ≫ h = (Scheme.Modules.pullback f).map ι ≫ d := by
    have h₀ : ι' ≫ h = eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map ι ≫ d :=
      (Category.assoc _ _ _).trans (gradedSymmetricAlgebraPullbackIso_hom_degreeOne f F)
    rw [h₀, ← Category.assoc e, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hh := ConcreteCategory.congr_hom (congrArg (fun g ↦ Scheme.Modules.Hom.app g U') hc)
    (f.pullbackSections F.obj U s)
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hh
  exact hh.symm

end DKInequality
end
