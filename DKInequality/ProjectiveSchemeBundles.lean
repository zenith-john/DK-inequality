module

public import DKInequality.ProjectiveBundleTwist
public import DKInequality.ThreefoldAmpleGeneration
public import DKInequality.ThreefoldBundleProjective

/-! Projectivity of symmetric relative Proj over a projective ground-field scheme. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section
namespace DKInequality

universe u
variable {X : Scheme.{u}} {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)

/-- The projective spectrum of the symmetric algebra of a finite-type
quasi-coherent sheaf over a projective ground-field scheme is projective. -/
theorem symmetricRelativeProj_projective
    (x : X ⟶ S) (hx : @Scheme.IsProjectiveOver k _ X ⟨x⟩)
    (F : QuasicoherentSheaf X) [F.obj.IsFiniteType] :
    @Scheme.IsProjectiveOver k _ ((gradedSymmetricAlgebra X).obj F).obj.relativeProj
      ⟨((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase ≫ x⟩ := by
  let _ : X.Over S := ⟨x⟩
  have : X.IsProjectiveOver k := hx
  have : IsProper x := Scheme.IsProjectiveOver.isProper k
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace x).mp inferInstance
  obtain ⟨L, hL⟩ := exists_ample_lineBundle_of_projective (k := k) (X := X)
  obtain ⟨n, ι, hι, q, hq⟩ := exists_epi_free_twist_of_ample F.obj L hL
  let G := twistQuasicoherentSheaf F (rightPow L n)
  let A := ((gradedSymmetricAlgebra X).obj F).obj
  let B := ((gradedSymmetricAlgebra X).obj G).obj
  let q' : QuasicoherentSheaf.free X ι ⟶ G :=
    ObjectProperty.homMk (eqToHom (QuasicoherentSheaf.free_obj X ι) ≫ q)
  have : Epi q'.hom := by
    change Epi (eqToHom (QuasicoherentSheaf.free_obj X ι) ≫ q)
    infer_instance
  obtain ⟨e, he⟩ := exists_symmetricRelativeProj_twistIso F (rightPow L n)
  let _ : B.relativeProj.Over S := ⟨B.relativeProjToBase ≫ x⟩
  have : B.relativeProj.IsProjectiveOver k := symmetricRelativeProj_projective_of_epi_free x hx q'
  let _ : A.relativeProj.Over S := ⟨A.relativeProjToBase ≫ x⟩
  have : e.inv.IsOver S := ⟨by
    change e.inv ≫ (B.relativeProjToBase ≫ x) = A.relativeProjToBase ≫ x
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k e.inv

/-- Every blowup of a projective ground-field scheme in an ideal sheaf is projective. -/
theorem blowup_projective (x : X ⟶ S) (hx : @Scheme.IsProjectiveOver k _ X ⟨x⟩)
    (I : X.IdealSheafData) :
    @Scheme.IsProjectiveOver k _ I.blowup ⟨I.blowupToBase ≫ x⟩ := by
  let _ : X.Over S := ⟨x⟩
  have : X.IsProjectiveOver k := hx
  have : IsProper x := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : (degreeOne.obj I.reesAlgebra).obj.IsFiniteType := reesDegreeOne_isFiniteType I
  exact blowup_projective_of_symmetricReesDegreeOne x I
    (symmetricRelativeProj_projective x hx (degreeOne.obj I.reesAlgebra))

end DKInequality
end
