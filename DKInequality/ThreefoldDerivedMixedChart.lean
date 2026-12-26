module

public import DKInequality.ThreefoldDerivedMixedExt
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-! The dual Koszul calculation on a flat chart over the plane. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldKoszul

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The identification of the free rank-one sheaf by its global sections.
It uses the same counit as the identification of an ideal sheaf. -/
def freeIso (R : CommRingCat.{0}) :
    (tilde.functor R).obj (ModuleCat.of R R) ≅
      (show (Spec R).Modules from SheafOfModules.unit (Spec R).ringCatSheaf) := by
  let O : (Spec R).Modules := SheafOfModules.unit (Spec R).ringCatSheaf
  let e := Scheme.ΓSpecIso R
  let g : R →ₗ[R] Γ(O, ⊤) :=
    { toFun := fun t ↦ show Γ(O, ⊤) from e.inv t
      map_add' := fun t u ↦ map_add e.inv.hom t u
      map_smul' := fun r t ↦ by
        rw [RingHom.id_apply, Scheme.Modules.smul_Spec_def (M := O) (R := R) (U := ⊤)]
        have htop : (⊤ : (Spec R).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
        rw [htop, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
        exact map_mul e.inv.hom r t }
  have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso e.inv
  exact (tilde.functor R).mapIso (LinearEquiv.ofBijective g hg).toModuleIso ≪≫ asIso O.fromTildeΓ

/-- The identification of the ideal respects the map into the structure sheaf. -/
theorem idealIso_comp {R : CommRingCat.{0}} (J : Ideal R) (I : (Spec R).IdealSheafData)
    (h : I = Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) :
    (idealIso J I h).hom ≫ I.sheafι =
      (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype J)) ≫ (freeIso R).hom := by
  let O : (Spec R).Modules := SheafOfModules.unit (Spec R).ringCatSheaf
  let G := moduleSpecΓFunctor (R := R)
  let F := tilde.functor R
  have he : I.sheaf.fromTildeΓ ≫ I.sheafι = F.map (G.map I.sheafι) ≫ O.fromTildeΓ :=
    ((tilde.adjunction (R := R)).counit.naturality I.sheafι).symm
  unfold idealIso freeIso
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [Category.assoc, he, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]
  congr 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact I.sheafι_app_sectionMk _ _

variable (k : Type) [Field k]
local notation "Acat" => CommRingCat.of k[X][X]
local notation "Rone" => ModuleCat.of k[X][X] k[X][X]
variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k[X][X]))

def freePull : (pulledSequence k g).X₁ ≅
    (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) :=
  (Scheme.Modules.pullback g).mapIso (freeIso Acat) ≪≫ pullbackObjUnitIso g

def inclusionPull : (pulledSequence k g).X₃ ⟶ (pulledSequence k g).X₁ :=
  (Scheme.Modules.pullback g).map ((tilde.functor Acat).map (inclusion k))

theorem inclusionPull_eq [Flat g] :
    (pulled_last k g).hom ≫ ((planeOrigin k).ker.comap g).sheafι =
      inclusionPull k g ≫ (freePull k g).hom := by
  change ((Scheme.Modules.pullback g).map (sequence_tilde_last k).hom ≫
    (planeOrigin k).ker.pullbackSheafHom g) ≫ _ =
    (Scheme.Modules.pullback g).map ((tilde.functor Acat).map (inclusion k)) ≫
      (Scheme.Modules.pullback g).map (freeIso Acat).hom ≫ _
  rw [Category.assoc, Scheme.IdealSheafData.pullbackSheafHom_sheafι,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rw [sequence_tilde_last, idealIso_comp]
  rfl

variable [Flat g] {Z : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i]
  (hI : (planeOrigin k).ker.comap g = i.ker)

def lastIso (h : (planeOrigin k).ker.comap g = i.ker) :
    (pulledSequence k g).X₃ ≅ i.ker.sheaf :=
  pulled_last k g ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf h)

omit [IsClosedImmersion i] in
include hI in
theorem inclusionPull_last :
    (lastIso k g i hI).hom ≫ i.ker.sheafι =
      inclusionPull k g ≫ (freePull k g).hom := by
  have he (I J : Y.IdealSheafData) (h : I = J) :
      eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ J.sheafι = I.sheafι := by
    subst J
    simp
  rw [lastIso, Iso.trans_hom, eqToIso.hom, Category.assoc, he _ _ hI, inclusionPull_eq]

include hI in
theorem pull_closed_exact :
    ∃ h : inclusionPull k g ≫ (freePull k g).hom ≫ CoherentDerived.restrictClosed i = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have hz : inclusionPull k g ≫ (freePull k g).hom ≫ CoherentDerived.restrictClosed i = 0 := by
    rw [← Category.assoc, ← inclusionPull_last k g i hI, Category.assoc,
      CoherentDerived.sheafι_restrictClosed, Limits.comp_zero]
  let S := ShortComplex.mk _ _ hz
  let T := CoherentDerived.closedSequence i
  let e : S ≅ T := ShortComplex.isoMk (lastIso k g i hI) (freePull k g) (Iso.refl _)
    (inclusionPull_last k g i hI) (by change _ = _ ≫ 𝟙 _; rw [Category.comp_id]; rfl)
  exact ⟨hz, ShortComplex.shortExact_of_iso e.symm (CoherentDerived.closedSequence_shortExact i)⟩

theorem tilde_pullback_additive (R : CommRingCat.{0}) (f : Y ⟶ Spec R) :
    (tilde.functor R ⋙ Scheme.Modules.pullback f).Additive := inferInstance

def pulledPair :
    CoherentDerived.KoszulBasisPair (pulledSequence k g).f
      ((pulledSequence k g).g ≫ inclusionPull k g) :=
  by
    let K : ModuleCat.{0} k[X][X] ⥤ Y.Modules := tilde.functor Acat ⋙ Scheme.Modules.pullback g
    have : K.Additive := tilde_pullback_additive Acat g
    exact mappedPair k K (freePull k g)

abbrev unitSheaf (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
abbrev pushUnit (i : Z ⟶ Y) := (Scheme.Modules.pushforward i).obj (unitSheaf Z)
local notation "O" => unitSheaf Y
local notation "F" => pushUnit i

variable [HasExt.{1} Y.Modules] [Linear k Y.Modules]

include hI in
/-- Only the rank of the sections on the fiber, the cohomology of the
coefficient, and the first cohomology of the unit remain to be supplied. -/
theorem mixedRanks (M : Y.Modules) (c : O ⟶ M)
    (hc : Function.Bijective (fun r : O ⟶ O ↦ r ≫ c))
    (h : Subsingleton (Ext.{1} O O 1))
    (ha : ∀ n : ℕ, Subsingleton (Ext.{1} O M (n + 1)))
    (h₀ : Module.finrank k (O ⟶ F) = 1) :
    CoherentDerived.PositiveExtRanks k F M 0 1 0 := by
  let S := pulledSequence k g
  let a := freePull k g
  obtain ⟨hz,hT⟩ := pull_closed_exact k g i hI
  refine CoherentDerived.koszul_mixed_ranks (pulledSequence_shortExact k g) hT
    (pulledPair k g) (a.hom ≫ c) ?_ (pulled_middle k g) k ?_ ?_ ?_
  · constructor
    · intro u v huv
      have he : a.inv ≫ u ≫ a.hom = a.inv ≫ v ≫ a.hom := by
        apply hc.injective
        change (a.inv ≫ u ≫ a.hom) ≫ c = (a.inv ≫ v ≫ a.hom) ≫ c
        simp only [Category.assoc]
        exact congrArg (a.inv ≫ ·) huv
      rwa [cancel_epi, cancel_mono] at he
    · intro v
      obtain ⟨u, hu⟩ := hc.surjective (a.inv ≫ v)
      refine ⟨a.hom ≫ u ≫ a.inv, ?_⟩
      change (a.hom ≫ u ≫ a.inv) ≫ a.hom ≫ c = v
      change u ≫ c = a.inv ≫ v at hu
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hu, Iso.hom_inv_id_assoc]
  · let e : Ext.{1} O S.X₁ 1 ≃ₗ[k] Ext.{1} O O 1 :=
      ((linearExtFunctorObj k O 1).mapIso a).toLinearEquiv
    exact ((CoherentDerived.extFirstIso k a.symm S.X₁ 1).trans
      e).injective.subsingleton
  · intro n
    have := ha n
    exact (CoherentDerived.extFirstIso k a.symm M (n + 1)).injective.subsingleton
  · exact (Linear.homCongr k a (Iso.refl _)).finrank_eq.trans h₀

end DKInequality.ThreefoldKoszul

namespace DKInequality.ThreefoldDerived

open ThreefoldKoszul TauCeti.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules
variable {X Y Z W : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- Restrict the structure sheaf of a closed subscheme to an open part of the ambient scheme. -/
def restrict_pushUnit {l : W ⟶ Z} {u : W ⟶ Y} {r : Z ⟶ X} [IsClosedImmersion r]
    (H : IsPullback l u r j) :
    (pushUnit r).restrict j ≅ pushUnit u := by
  have := Scheme.Modules.isIso_pushforwardBaseChange_app H (unitSheaf Z)
  exact (restrictFunctorIsoPullback j).app (pushUnit r) ≪≫
    asIso ((pushforwardBaseChange H.toCommSq).app (unitSheaf Z)) ≪≫
    (pushforward u).mapIso (pullbackObjUnitIso l)

/-- On a section the quotient map induces a bijection on maps out of the unit
whenever the restriction of functions is bijective. -/
theorem restrict_bijective (u : W ⟶ Y) (h : Function.Bijective u.appTop) :
    Function.Bijective (fun r : unitSheaf Y ⟶ unitSheaf Y ↦ r ≫ CoherentDerived.restrictClosed u) := by
  let a := (unitSheaf Y).unitHomEquivTop
  let b := (pushUnit u).unitHomEquivTop
  have he (v : unitSheaf Y ⟶ unitSheaf Y) : b (v ≫ CoherentDerived.restrictClosed u) =
      u.appTop (a v) := Scheme.Modules.unitHomEquivTop_comp _ _ _
  constructor
  · intro v w h'
    apply a.injective
    apply h.injective
    rw [← he, ← he, show v ≫ CoherentDerived.restrictClosed u = _ from h']
  · intro v
    obtain ⟨w, hw⟩ := h.surjective (b v)
    refine ⟨a.symm w, b.injective ?_⟩
    rw [he, a.apply_symm_apply]
    exact hw

local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
local notation "L" => projectiveLine ℂ

/-- Transfer the local dual Koszul calculation by excision. -/
theorem mixed_of_chart (x : X ⟶ Spec (.of ℂ)) (r : L ⟶ X) [IsClosedImmersion r]
    (hr : r ≫ x = π) (i : L ⟶ Y) [IsClosedImmersion i] (hi : i ≫ j = r)
    (g : Y ⟶ Spec (.of ℂ[X][X])) [Flat g] (hI : (planeOrigin ℂ).ker.comap g = i.ker)
    (M : X.Modules) (N : Y.Modules) (e : M.restrict j ≅ N)
    (c : unitSheaf Y ⟶ N)
    (hc : Function.Bijective (fun v : unitSheaf Y ⟶ unitSheaf Y ↦ v ≫ c))
    (h : Subsingleton (Cohomology (unitSheaf Y) 1))
    (ha : ∀ n : ℕ, Subsingleton (Cohomology N (n + 1))) :
    letI := schemeGroundFieldLinear x
    CoherentDerived.PositiveExtRanks ℂ (pushUnit r) M 0 1 0 := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  have hi' : i ≫ j ≫ x = π := by rw [← Category.assoc, hi, hr]
  have : GeometricallyIntegral π := projectiveLine_geometricallyIntegral ℂ
  have : IsIso (π).appTop :=
    Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral π ⊤
  have hm := mixedRanks ℂ g i hI N c hc
    (CoherentDerived.subsingleton_ext_unit_of_cohomology _ 0 h)
    (fun n ↦ CoherentDerived.subsingleton_ext_unit_of_cohomology _ n (ha n))
    (CoherentDerived.finrank_unit_pushforward (j ≫ x) i π hi')
  let E (n : ℕ) : Ext.{1} (pushUnit r) M n ≃ₗ[ℂ] Ext.{1} (pushUnit i) N n :=
    (CoherentDerived.ext_closed_excision j x r i hi M n).some.trans
      ((linearExtFunctorObj ℂ (pushUnit i) n).mapIso e).toLinearEquiv
  refine ⟨?_, (E 1).finrank_eq.trans hm.one, (E 2).finrank_eq.trans hm.two,
    (E 3).finrank_eq.trans hm.three, ?_⟩
  · intro n hn
    have := hm.finite n hn
    exact Module.Finite.equiv (E n).symm
  · intro n hn
    have := hm.above n hn
    exact (E n).injective.subsingleton

/-- The section over an affine base has no higher cohomology. -/
theorem affine_section_acyclic [CompactSpace Y] [Y.IsSeparated] [IsAffine W]
    (u : W ⟶ Y) [IsClosedImmersion u] (n : ℕ) :
    Subsingleton (Cohomology (pushUnit u) (n + 1)) := by
  have : Subsingleton (Cohomology (unitSheaf W) (n + 1)) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (unitSheaf W) n
  let e := u.cohomologyPushforwardIsoOfCompactSpace (unitSheaf W) (n + 1)
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

end DKInequality.ThreefoldDerived