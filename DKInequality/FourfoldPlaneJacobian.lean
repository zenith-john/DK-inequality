module

public import DKInequality.FourfoldPlaneDifferentialFrame
public import DKInequality.FourfoldJacobian

/-! The Jacobian ideal on both charts of a plane blowup with two transverse coordinates. -/

@[expose] public section

open KaehlerDifferential TauCeti TauCeti.Localization Polynomial
open scoped Pointwise

namespace DKInequality.ProjectiveFourfold.PlaneCoordinates

universe u

noncomputable section

private theorem orderedFrame {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (b : Module.Basis (Fin 2 ⊕ Fin 2) R Ω[R⁄F]) (a v : R) (z : Fin 2 → R)
    (ha : b (.inr 0) = D F R a) (hv : b (.inr 1) = D F R v)
    (hz : ∀ i, b (.inl i) = D F R (z i)) :
    ∃ b' : Module.Basis (Fin 4) R Ω[R⁄F], ⇑b' = D F R ∘ ![a, v, z 0, z 1] := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := (Equiv.sumComm (Fin 2) (Fin 2)).trans finSumFinEquiv
  refine ⟨b.reindex e, ?_⟩
  funext i
  rw [Module.Basis.reindex_apply]
  fin_cases i
  · exact ha
  · exact hv
  · exact hz 0
  · exact hz 1

section Plane

variable {F T : Type u} [Field F] [CommRing T] [Algebra F T] [Algebra F[X][X] T]

set_option maxHeartbeats 1000000 in
/-- The images of the canonical map on both affine blowup chart algebras
are their scheme-theoretic exceptional ideals times the target line. -/
theorem smoothPlaneBlowup_affineTopDifferentialMap_range
    (h : SmoothPlaneBlowupDifferentialFrames F 2 T) :
    let R₀ := F[X][X]
    let t : F[X] := X
    let J := (elementaryCenter t).map (algebraMap R₀ T)
    let a := algebraMap R₀ T X
    let b := algebraMap R₀ T (C t)
    let Xa := J.affineBlowup a (Localization.Away a)
    let Xb := J.affineBlowup b (Localization.Away b)
    letI : Algebra F Xa := ((algebraMap T Xa).comp (algebraMap F T)).toAlgebra
    letI : Algebra F Xb := ((algebraMap T Xb).comp (algebraMap F T)).toAlgebra
    letI : IsScalarTower F T Xa := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    letI : IsScalarTower F T Xb := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    LinearMap.range (affineTopDifferentialMap (k := F) (R := T) (A := Xa) 4) =
        J.map (algebraMap T Xa) • (⊤ : Submodule Xa (⋀[Xa]^4 Ω[Xa⁄F])) ∧
      LinearMap.range (affineTopDifferentialMap (k := F) (R := T) (A := Xb) 4) =
        J.map (algebraMap T Xb) • (⊤ : Submodule Xb (⋀[Xb]^4 Ω[Xb⁄F])) := by
  dsimp only [SmoothPlaneBlowupDifferentialFrames] at h
  obtain ⟨z, ⟨fs, fsz, fsa, fsb⟩, ⟨fa, faz, faa, fav⟩, ⟨fb, fbz, fbb, fbv⟩⟩ := h
  let R₀ := F[X][X]
  let t : F[X] := X
  let J := (elementaryCenter t).map (algebraMap R₀ T)
  let a := algebraMap R₀ T X
  let b := algebraMap R₀ T (C t)
  let Xa := J.affineBlowup a (Localization.Away a)
  let Xb := J.affineBlowup b (Localization.Away b)
  let _ : Algebra F Xa := ((algebraMap T Xa).comp (algebraMap F T)).toAlgebra
  let _ : Algebra F Xb := ((algebraMap T Xb).comp (algebraMap F T)).toAlgebra
  have : IsScalarTower F T Xa := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F T Xb := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ha : a ∈ J := Ideal.mem_map_of_mem _ (mem_elementaryCenter_X t)
  have hb : b ∈ J := Ideal.mem_map_of_mem _ (mem_elementaryCenter_C t)
  let va : Xa := ⟨divBy b a, J.divBy_mem_affineBlowup hb⟩
  let vb : Xb := ⟨divBy a b, J.divBy_mem_affineBlowup ha⟩
  have ea : algebraMap T Xa b = algebraMap T Xa a * va :=
    (J.algebraMap_mul_algHom_divBy (AlgHom.id T Xa) hb).symm
  have eb : algebraMap T Xb a = algebraMap T Xb b * vb :=
    (J.algebraMap_mul_algHom_divBy (AlgHom.id T Xb) ha).symm
  obtain ⟨fs', hfs⟩ := orderedFrame fs a b z fsa fsb fsz
  let fs'' := fs'.reindex (Equiv.swap 0 1)
  have hfs' : ⇑fs'' = D F T ∘ ![b, a, z 0, z 1] := by
    funext i
    rw [show fs'' i = _ from Module.Basis.reindex_apply _ _ _, Equiv.symm_swap, hfs]
    fin_cases i <;> rfl
  obtain ⟨fa', hfa⟩ := orderedFrame fa _ va (fun i ↦ algebraMap T Xa (z i)) faa fav faz
  obtain ⟨fb', hfb⟩ := orderedFrame fb _ vb (fun i ↦ algebraMap T Xb (z i)) fbb fbv fbz
  change _ ∧ _
  constructor
  · rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) ha]
    refine row_chart_range ![a, b, z 0, z 1] _ va _ _ ?_ fs' hfs fa' hfa
    funext i
    fin_cases i
    · rfl
    · exact ea
    · rfl
    · rfl
  · rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away b) hb]
    refine row_chart_range ![b, a, z 0, z 1] _ vb _ _ ?_ fs'' hfs' fb' hfb
    funext i
    fin_cases i
    · rfl
    · exact eb
    · rfl
    · rfl

end Plane
end

end DKInequality.ProjectiveFourfold.PlaneCoordinates
