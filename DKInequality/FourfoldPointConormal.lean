module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import DKInequality.ThreefoldDerivedKoszul
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-! Conormals of closed points on smooth schemes over a field and their flat inverse images. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData
open scoped TensorProduct

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X Y T S : Scheme} {k K : Type} [Field k] [Field K]

/-- Flat base change for conormal sheaves, using the kernel ideal and the flat
pullback comparison for its underlying module. -/
def conormalFlatIso {i : S ⟶ X} {j : T ⟶ Y} {g : T ⟶ S} {f : Y ⟶ X}
    [IsClosedImmersion i] [IsClosedImmersion j] [Flat f] (h : IsPullback j g f i) :
    j.conormal.obj ≅ (Scheme.Modules.pullback g).obj i.conormal.obj :=
  j.conormalObjIsoPullbackKer ≪≫
    (Scheme.Modules.pullback j).mapIso
      (eqToIso (congrArg Scheme.IdealSheafData.sheaf (ker_eq_comap_of_isPullback i h)) ≪≫
        (asIso (i.ker.pullbackSheafHom f)).symm) ≪≫
    (Scheme.Modules.pullbackComp j f).app i.ker.sheaf ≪≫
    (Scheme.Modules.pullbackCongr h.w).app i.ker.sheaf ≪≫
    ((Scheme.Modules.pullbackComp g i).app i.ker.sheaf).symm ≪≫
    (Scheme.Modules.pullback g).mapIso i.conormalObjIsoPullbackKer.symm

def conormalFlatFreeIso {i : S ⟶ X} {j : T ⟶ Y} {g : T ⟶ S} {f : Y ⟶ X}
    [IsClosedImmersion i] [IsClosedImmersion j] [Flat f] (h : IsPullback j g f i)
    (n : ℕ) (e : i.conormal.obj ≅ (FiniteLocallyFreeSheaf.free S (Fin n)).obj) :
    j.conormal.obj ≅ (FiniteLocallyFreeSheaf.free T (Fin n)).obj :=
  conormalFlatIso h ≪≫
    (Scheme.Modules.pullback g).mapIso (e ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj S _)) ≪≫
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom (Fin n) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.free_obj T _).symm

/-- On an affine chart the conormal at a closed point is the sheaf associated
to the cotangent space of the maximal ideal. -/
private def quotientPointFreeIso (R : CommRingCat.{0}) [IsNoetherianRing R]
    (p : Ideal R) [p.IsMaximal] (n : ℕ) (hn : Module.finrank (R ⧸ p) p.Cotangent = n)
    (I : (Spec R).IdealSheafData)
    (hI : I = ofIdealTop (p.map (Scheme.ΓSpecIso R).inv.hom)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p)))).obj I.sheaf ≅
      (FiniteLocallyFreeSheaf.free (Spec (.of (R ⧸ p))) (Fin n)).obj := by
  letI := Ideal.Quotient.field p
  let e : ((R ⧸ p) ⊗[R] p) ≃ₗ[R ⧸ p] p.Cotangent :=
    (show ((R ⧸ p) ⊗[R] p) ≃ₗ[R] p.Cotangent from
      TensorProduct.quotTensorEquivQuotSMul p p).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
  let b := Module.finBasisOfFinrankEq (R ⧸ p) ((R ⧸ p) ⊗[R] p) (e.finrank_eq.trans hn)
  let q : R ⟶ CommRingCat.of (R ⧸ p) := CommRingCat.ofHom (Ideal.Quotient.mk p)
  exact (Scheme.Modules.pullback (Spec.map q)).mapIso (ThreefoldKoszul.idealIso p I hI).symm ≪≫
    (tildeFunctorCompPullbackIso q).app (ModuleCat.of R p) ≪≫
    (tilde.functor (.of (R ⧸ p))).mapIso b.repr.toModuleIso ≪≫
    tildeFinsupp (Fin n) ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm

private theorem point_ideal_affine (i : Spec (.of K) ⟶ X) [IsClosedImmersion i]
    (U : X.affineOpens) (hx : i (IsLocalRing.closedPoint K) ∈ U.val) :
    i.ker.ideal U = (U.property.primeIdealOf ⟨i (IsLocalRing.closedPoint K), hx⟩).asIdeal := by
  let x := i (IsLocalRing.closedPoint K)
  have hr : Set.range i = {x} := Set.range_eq_singleton fun z ↦
    congrArg (fun t ↦ i t) (Subsingleton.elim z (IsLocalRing.closedPoint K))
  have hs : i.ker.support = ⟨closure {x}, isClosed_closure⟩ := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, hr]
    rfl
  have he : i.ker = vanishingIdeal i.ker.support := by
    apply le_antisymm
    · rw [vanishingIdeal_support]
      exact le_radical _
    · apply vanishingIdeal_le_ker_of_range_subset i
      rw [Scheme.Hom.support_ker]
      exact subset_closure
  exact (congrArg (fun J : X.IdealSheafData ↦ J.ideal U)
    (he.trans (congrArg vanishingIdeal hs))).trans (vanishingIdeal_closure_singleton_ideal x U hx)

/-- A field-valued closed immersion into a smooth scheme has trivial conormal of
rank the dimension of the scheme. No irreducibility of the ambient scheme is needed. -/
def pointConormalIso (s : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n s]
    (i : Spec (.of K) ⟶ X) [IsClosedImmersion i] :
    i.conormal.obj ≅ (FiniteLocallyFreeSheaf.free (Spec (.of K)) (Fin n)).obj := by
  have := SmoothOfRelativeDimension.smooth n s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let x := i (IsLocalRing.closedPoint K)
  have hr : Set.range i = {x} := Set.range_eq_singleton fun z ↦
    congrArg (fun t ↦ i t) (Subsingleton.elim z (IsLocalRing.closedPoint K))
  have hx : IsClosed {x} := hr ▸ i.isClosedEmbedding.isClosed_range
  let U : X.affineOpens := ⟨_, isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))⟩
  have hxU : x ∈ U.val := X.affineCover.covers x
  let y : U.val := ⟨x, hxU⟩
  let p := (U.property.primeIdealOf y).asIdeal
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have : p.IsMaximal := U.property.primeIdealOf_isMaximal_of_isClosed y hx
  have hn : Module.finrank (Γ(X, U) ⧸ p) p.Cotangent = n := by
    let := X.presheaf.algebra_section_stalk y
    have := U.property.isLocalization_stalk y
    have hr := isRegularLocalRing_stalk_of_smooth s x
    have hd := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq s n).mp
      inferInstance).2 x hx
    exact_mod_cast ((Ideal.isRegularLocalRing_iff_finrank_cotangent p
      (X.presheaf.stalk x)).mp hr).trans hd
  let f := U.property.fromSpec
  have hu : Set.range i ⊆ Set.range f := by
    rw [hr, Set.singleton_subset_iff, U.property.range_fromSpec]
    exact hxU
  let j := IsOpenImmersion.lift f i hu
  have hj : j ≫ f = i := IsOpenImmersion.lift_fac ..
  have hp : IsPullback j (𝟙 _) f i := IsOpenImmersion.isPullback_lift_id i f hu
  have hI : i.ker.comap f = ofIdealTop (p.map (Scheme.ΓSpecIso Γ(X, U)).inv.hom) := by
    rw [comap_fromSpec_eq_ofIdealTop i.ker U.property, point_ideal_affine i U hxU]
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hq : q.ker = j.ker := by
    rw [ker_eq_comap_of_isPullback _ hp, hI]
    dsimp only [q]
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
    rfl
  let l := IsClosedImmersion.lift q j hq.le
  have hl : l ≫ q = j := IsClosedImmersion.lift_fac ..
  exact i.conormalObjIsoPullbackKer ≪≫
    (Scheme.Modules.pullbackCongr hj.symm).app i.ker.sheaf ≪≫
    ((Scheme.Modules.pullbackComp j f).app i.ker.sheaf).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (asIso (i.ker.pullbackSheafHom f)) ≪≫
    (Scheme.Modules.pullbackCongr hl.symm).app (i.ker.comap f).sheaf ≪≫
    ((Scheme.Modules.pullbackComp l q).app (i.ker.comap f).sheaf).symm ≪≫
    (Scheme.Modules.pullback l).mapIso
      (quotientPointFreeIso Γ(X, U) p n hn _ hI ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)) ≪≫
    SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom (Fin n) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm

open FiniteLocallyFreeSheaf

/-- The dual of a conormal bundle with the given trivialization. -/
abbrev normalOfFreeConormal {n : ℕ} {M : X.Modules} (e : M ≅ (free X (Fin n)).obj) :
    FiniteLocallyFreeSheaf X :=
  dual ⟨M, (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso e.symm (free X (Fin n)).property⟩

private def freeDualByIso {n : ℕ} (F : FiniteLocallyFreeSheaf X)
    (h : F ≅ free X (Fin n)) : dual F ≅ free X (Fin n) :=
  dualFunctor.mapIso h.symm.op ≪≫ (freeIsoDual X (Fin n)).symm

def normalOfFreeConormalIso {n : ℕ} {M : X.Modules} (e : M ≅ (free X (Fin n)).obj) :
    normalOfFreeConormal e ≅ free X (Fin n) :=
  freeDualByIso
    ⟨M, (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso e.symm (free X (Fin n)).property⟩
    (ObjectProperty.isoMk _ e)

end DKInequality.ProjectiveFourfold
