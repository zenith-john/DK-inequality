module

public import DKInequality.SurfaceOpenGeneration
public import DKInequality.ThreefoldProjChart
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-! A closed projective line with the two generators given by its structure
sheaf and the restriction of a line bundle of degree minus one. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.CoherentLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {X : Scheme.{0}} [HasDerivedCategory X.Modules]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "S" => singleFunctor X.Modules 0
local notation "k" => Spec (.of ℂ)
local notation "D" => projectiveLine ℂ
local notation "π" => (D) ↘ (k)
local notation "s" => projectiveLine.infinitySection ℂ
local notation "L" => Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

theorem of_coherent_point (F : (k).Modules ⥤ X.Modules) [F.Additive]
    (h : P ((S).obj (F.obj (𝟙_ (k).Modules))))
    (A : (k).Modules) [A.IsFinitePresentation] : P ((S).obj (F.obj A)) := by
  let O : Type → (k).Modules := fun I ↦ SheafOfModules.free I
  let m (I J : Type) (e : I ≃ J) : O I ≅ O J :=
    (SheafOfModules.freeFunctor (R := (k).ringCatSheaf)).mapIso e.toIso
  have h₁ : P ((S).obj (F.obj (O (Fin 1)))) := by
    let d : O (Fin 1) ≅ 𝟙_ (k).Modules :=
      m _ _ (Equiv.ofUnique _ PUnit) ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit _
    exact P.prop_of_iso ((F ⋙ S).mapIso d.symm) h
  have hn (n : ℕ) : P ((S).obj (F.obj (O (Fin n)))) := by
    induction n with
    | zero =>
      have hz : IsZero (O (Fin 0)) := TauCeti.SheafOfModules.isZero_free _
      exact P.prop_of_isZero ((F ⋙ S).map_isZero hz)
    | succ n ih =>
      let d : O (Fin n) ⊞ O (Fin 1) ≅ O (Fin (n+1)) :=
        biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso (Fin n) (Fin 1) ≪≫ m _ _ finSumFinEquiv
      have hs := (ShortComplex.Splitting.ofHasBinaryBiproduct
        (F.obj (O (Fin n))) (F.obj (O (Fin 1)))).shortExact
      exact P.prop_of_iso ((S).mapIso ((F.mapBiprod (O (Fin n)) (O (Fin 1))).symm ≪≫ F.mapIso d))
        (P.ext_of_isTriangulatedClosed₂ _ hs.singleTriangle_distinguished ih h₁)
  have : Module.Finite ℂ (moduleSpecΓFunctor.obj A) := A.finite_moduleSpecΓ
  let b := Module.finBasis ℂ (moduleSpecΓFunctor.obj A)
  let I := Fin (Module.finrank ℂ (moduleSpecΓFunctor.obj A))
  let e : A ≅ O I :=
    (@asIso _ _ _ _ A.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent A)).symm ≪≫
      (tilde.functor (.of ℂ)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp I
  exact P.prop_of_iso ((F ⋙ S).mapIso e.symm) (hn _)

variable (i : (D) ⟶ X) [IsClosedImmersion i]
local notation "Φ" => pushforward i ⋙ singleFunctor X.Modules 0

theorem of_line_and_point [IsLocallyNoetherian X] [CompactSpace X]
    (h : P ((Φ).obj (𝟙_ (D).Modules)))
    (ht : P ((S).obj ((pushforward ((s) ≫ i)).obj (𝟙_ (k).Modules))))
    (M : (D).Modules) [M.IsFinitePresentation] : P ((Φ).obj M) := by
  have : IsLocallyNoetherian (D) := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace (D) := QuasiCompact.compactSpace_of_compactSpace i
  let a := projectiveLine.polynomialChartι ℂ 0
  refine of_affine_line i P (.of ℂ) (π) (𝟙 _) a
    (by rw [Category.comp_id]; exact projectiveLine.polynomialChartι_over ℂ 0) ?_ ?_ M
  · intro N hN hn
    apply of_supported_sheaf ((s) ≫ i) P (fun A _ ↦ of_coherent_point P _ ht A)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := SurfaceEuler.support_pushforward i N hx
    rcases ThreefoldProjChart.cover ℂ y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact (not_nontrivial_iff_subsingleton.mpr (off_support a _ hn z) hy).elim
    · exact ⟨z,rfl⟩
  · intro A hA
    exact of_coherent_point P (Scheme.Modules.pullback (π) ⋙ pushforward i)
      (P.prop_of_iso ((Φ).mapIso (pullbackObjUnitIso (π)).symm) h) A

/-- The exact sequence of infinity, tensored by the negative twist. -/
theorem of_projective_line [IsLocallyNoetherian X] [CompactSpace X]
    (K : InvertibleSheaf X) (d : (Scheme.Modules.pullback i).obj K.obj ≅ (L))
    (h : P ((Φ).obj (𝟙_ (D).Modules)))
    (hn : P ((Φ).obj ((Scheme.Modules.pullback i).obj K.dual.obj)))
    (M : (D).Modules) [M.IsFinitePresentation] : P ((Φ).obj M) := by
  refine of_line_and_point P i h ?_ M
  let N := (InvertibleSheaf.pullback i).obj K.dual
  let E := (InvertibleSheaf.toFiniteLocallyFree (D)).obj N
  let u : E.obj ≅ (Scheme.Modules.pullback i).obj K.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj i K.dual)
  let v : K.obj ⊗ K.dual.obj ≅ 𝟙_ X.Modules :=
    (K.tensorProductObjIso K.dual).symm ≪≫ K.tensorDualIsoSheaf ≪≫ InvertibleSheaf.trivialObjIsoUnit X
  let c : E.obj ⊗ (L) ≅ 𝟙_ (D).Modules := β_ _ _ ≪≫ (d.symm ⊗ᵢ u) ≪≫
    ((pullbackTensorLeftIso i K.obj).app _).symm ≪≫ (Scheme.Modules.pullback i).mapIso v ≪≫
    pullbackObjUnitIso i
  have hp : LineBundleClass.pullback (s) (LineBundleClass.mk N) = 1 := Subsingleton.elim _ _
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at hp
  obtain ⟨b⟩ := hp
  let A := 𝟙_ (k).Modules
  let H := (Scheme.Modules.pullback (π)).obj A
  let t : H ≅ 𝟙_ (D).Modules := pullbackObjUnitIso (π)
  have : A.IsQuasicoherent := (SheafOfModules.isQuasicoherent (k).ringCatSheaf).prop_of_iso
    (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  obtain ⟨f,g,w,hs⟩ := ThreefoldProjChart.extension ℂ A
  let W := (ShortComplex.mk f g w).map (tensorLeft E.obj)
  have hw : W.ShortExact := shortExact_map_tensorLeft E.obj hs
  let e₁ : W.X₁ ≅ (Scheme.Modules.pullback i).obj K.dual.obj :=
    (tensorLeft _).mapIso t ≪≫ ρ_ _ ≪≫ u
  let e₂ : W.X₂ ≅ 𝟙_ (D).Modules :=
    (tensorLeft _).mapIso ((tensorRight _).mapIso t ≪≫ λ_ _) ≪≫ c
  let e₃ : W.X₃ ≅ (pushforward (s)).obj A :=
    CoherentDerived.tensorClosedIso (s) E ≪≫ (pushforward (s)).mapIso b
  have : W.X₂.IsQuasicoherent := (SheafOfModules.isQuasicoherent (D).ringCatSheaf).prop_of_iso
    (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ e₂.symm) inferInstance
  have : W.X₃.IsQuasicoherent := (SheafOfModules.isQuasicoherent (D).ringCatSheaf).prop_of_iso
    e₃.symm inferInstance
  have hw' := i.shortExact_pushforward_of_isAffineHom hw
  exact P.prop_of_iso ((S).mapIso ((pushforward i).mapIso e₃ ≪≫ (pushforwardComp (s) i).app A))
    (P.ext_of_isTriangulatedClosed₃ _ hw'.singleTriangle_distinguished
      (P.prop_of_iso ((Φ).mapIso e₁.symm) hn) (P.prop_of_iso ((Φ).mapIso e₂.symm) h))

end DKInequality.CoherentLocalization
