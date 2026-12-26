module

public import DKInequality.TwistTraceBundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.RingHom.Flat

/-! The dual of a coherent sheaf with nonzero generic stalk is nonzero.
Pullback to the generic point is flat and commutes with internal Hom. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem field_bundle (k : Type) [Field k] (M : (Spec (.of k)).Modules)
    [M.IsFinitePresentation] : isFiniteLocallyFree (Spec (.of k)) M := by
  have : Module.Finite k (moduleSpecΓFunctor.obj M) := M.finite_moduleSpecΓ
  let e : tilde (moduleSpecΓFunctor.obj M) ≅ M :=
    @asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)
  exact (isFiniteLocallyFree _).prop_of_iso e
    ((isFiniteLocallyFree_tilde_iff _).mpr ⟨inferInstance, inferInstance⟩)

private theorem isZero_of_dual {X : Scheme.{0}} (N : FiniteLocallyFreeSheaf X)
    (h : IsZero N.dual.obj) : IsZero N.obj := by
  let e := (isFiniteLocallyFree X).ι.mapIso N.evalIso
  apply IsZero.of_iso _ e
  change IsZero ((ihom N.dual.obj).obj (𝟙_ X.Modules))
  rw [IsZero.iff_id_eq_zero]
  apply uncurry_injective
  have hz : IsZero (N.dual.obj ⊗ N.dual.dual.obj) :=
    (tensorRight N.dual.dual.obj).map_isZero h
  exact hz.eq_of_src _ _

variable {X : Scheme.{0}} [IsIntegral X]

private theorem generic_flat : Flat (X.fromSpecResidueField (genericPoint X)) := by
  rw [Flat.iff_flat_stalkMap]
  intro y
  apply RingHom.Flat.of_isField
  rw [Scheme.fromSpecResidueField_apply]
  exact Field.toIsField X.functionField

private theorem generic_nonzero (M : X.Modules) [M.IsQuasicoherent]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint X))) :
    ¬ IsZero ((Scheme.Modules.pullback (X.fromSpecResidueField (genericPoint X))).obj M) := by
  let x := genericPoint X
  let K := X.residueField x
  let : Field (X.presheaf.stalk x) := inferInstanceAs (Field X.functionField)
  have h := TensorProduct.nontrivial_of_linearMap_injective_of_flat_right
    (X.presheaf.stalk x) K (M.presheaf.stalk x)
    (Algebra.linearMap (X.presheaf.stalk x) K) (algebraMap (X.presheaf.stalk x) K).injective
  let N := (Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M
  have hN : Nontrivial Γ(N, ⊤) := (residueFieldPullbackSectionsEquiv x M).toEquiv.nontrivial_congr.mp h
  intro hzero
  exact (not_subsingleton_iff_nontrivial.mpr hN)
    (ModuleCat.subsingleton_of_isZero ((sectionsFunctor ⊤).map_isZero hzero))

/-- A nonzero generic stalk of a finitely presented sheaf forces its dual
to have nonzero fiber at the generic point. -/
theorem dual_not_isZero (M : X.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint X))) :
    ¬ IsZero ((ihom M).obj (𝟙_ X.Modules)) := by
  let x := genericPoint X
  let f := X.fromSpecResidueField x
  have : Flat f := generic_flat
  let F := Scheme.Modules.pullback f
  let N : FiniteLocallyFreeSheaf (Spec (X.residueField x)) :=
    ⟨F.obj M, field_bundle (X.residueField x) (F.obj M)⟩
  have : IsIso ((pullbackIhomComparison M f).app (𝟙_ X.Modules)) :=
    f.isIso_pullbackIhomComparison_app M (𝟙_ X.Modules)
  let e : F.obj ((ihom M).obj (𝟙_ X.Modules)) ≅ N.dual.obj :=
    asIso ((pullbackIhomComparison M f).app (𝟙_ X.Modules)) ≪≫
      (ihom (F.obj M)).mapIso (pullbackObjUnitIso f)
  intro h
  exact generic_nonzero M hm (isZero_of_dual N ((F.map_isZero h).of_iso e.symm))

end DKInequality.TwistTrace
