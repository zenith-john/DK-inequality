module

public import DKInequality.ExceptionalTwist
public import DKInequality.SelfExtensionBundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-! Transport of the retraction of an infinitesimal twist along a curve
in the support, and down to the elliptic factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Functor.OplaxMonoidal

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C X E : Scheme.{0}}

theorem splitTensor_pullback (f : C ⟶ X) {A B : X.Modules} (a : A ⟶ B)
    (M : X.Modules) [M.IsQuasicoherent] (h : IsSplitMono (a ▷ M)) :
    IsSplitMono ((Scheme.Modules.pullback f).map a ▷ (Scheme.Modules.pullback f).obj M) := by
  let F := Scheme.Modules.pullback f
  let e := pullbackTensorRightIso f M
  have he : F.map a ▷ F.obj M = e.inv.app A ≫ F.map (a ▷ M) ≫ e.hom.app B := by
    rw [← cancel_epi (e.hom.app A), e.hom_inv_id_app_assoc]
    exact (e.hom.naturality a).symm
  change IsSplitMono (F.map a ▷ F.obj M)
  rw [he]
  infer_instance

theorem splitTensor_pushforward (f : C ⟶ E) {V : E.Modules} (a : 𝟙_ E.Modules ⟶ V)
    (M : C.Modules) (h : IsSplitMono ((Scheme.Modules.pullback f).map a ▷ M)) :
    IsSplitMono (a ▷ (pushforward f).obj M) := by
  let F := Scheme.Modules.pullback f
  let G := pushforward f
  let adj := pullbackPushforwardAdjunction f
  let N := G.obj M
  let u : F.obj N ⟶ M := adj.counit.app M
  let r := retraction (F.map a ▷ M)
  let s := δ F V N ≫ F.obj V ◁ u ≫ r ≫ η F ▷ M ≫ (λ_ M).hom
  have hw : F.map (a ▷ N) ≫ s = F.map (λ_ N).hom ≫ u := by
    unfold s
    rw [← δ_natural_left_assoc, ← whisker_exchange_assoc, show r = retraction _ from rfl, IsSplitMono.id_assoc,
      whisker_exchange_assoc, leftUnitor_naturality, left_unitality_hom_assoc]
  let t := adj.homEquiv (V ⊗ N) M s
  have ht : (a ▷ N) ≫ t = (λ_ N).hom := by
    apply (adj.homEquiv _ M).symm.injective
    rw [adj.homEquiv_naturality_left_symm, show t = adj.homEquiv _ _ s from rfl,
      Equiv.symm_apply_apply, hw, adj.homEquiv_counit]
  exact IsSplitMono.mk' ⟨t ≫ (λ_ N).inv, by rw [← Category.assoc, ht, Iso.hom_inv_id]⟩

theorem exceptionalTwist_retraction [HasDerivedCategory X.Modules] [Linear ℂ X.Modules]
    (Q : CoherentDerived X) (hQ : IsExceptional ℂ Q)
    (g : X ⟶ E) {V : E.Modules} {a : 𝟙_ E.Modules ⟶ V}
    {b : V ⟶ 𝟙_ E.Modules} {w : a ≫ b = 0}
    (hs : (ShortComplex.mk a b w).ShortExact) (n : ℤ) :
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
    IsSplitMono ((Scheme.Modules.pullback g).map a ▷ M) := by
  let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
  let F := Scheme.Modules.pullback g
  let e := pullbackObjUnitIso g
  obtain ⟨w',hs'⟩ := selfExtension_pullback hs g
  let W : FiniteLocallyFreeSheaf X := ⟨F.obj V, selfExtension_isFiniteLocallyFree hs'⟩
  obtain ⟨s⟩ := exceptionalTwist_splitting Q hQ W _ _ w' hs' n
  have hl : IsSplitMono ((e.inv ≫ F.map a) ▷ M) :=
    IsSplitMono.mk' ⟨s.r, s.f_r⟩
  have he : F.map a = e.hom ≫ e.inv ≫ F.map a := by simp
  change IsSplitMono (F.map a ▷ M)
  rw [he, comp_whiskerRight]
  infer_instance

/-- A retraction of the pulled-back extension after tensoring with one
homology sheaf produces a retraction on the direct image from any curve. -/
theorem exceptionalTwist_directImage [HasDerivedCategory X.Modules] [Linear ℂ X.Modules]
    (Q : CoherentDerived X) (hQ : IsExceptional ℂ Q) (g : X ⟶ E) (i : C ⟶ X)
    {V : E.Modules} {a : 𝟙_ E.Modules ⟶ V} {b : V ⟶ 𝟙_ E.Modules} {w : a ≫ b = 0}
    (hs : (ShortComplex.mk a b w).ShortExact) (n : ℤ) :
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
    IsSplitMono (a ▷ (pushforward (i ≫ g)).obj ((Scheme.Modules.pullback i).obj M)) := by
  let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
  have : M.IsFinitePresentation := Q.property.2 n
  let N := (Scheme.Modules.pullback i).obj M
  apply splitTensor_pushforward
  let F := Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback i
  let G := Scheme.Modules.pullback (i ≫ g)
  let e := pullbackComp i g
  have h : IsSplitMono (F.map a ▷ N) :=
    splitTensor_pullback i _ M (exceptionalTwist_retraction Q hQ g hs n)
  have he : G.map a = e.inv.app _ ≫ F.map a ≫ e.hom.app _ := by
    rw [← cancel_epi (e.hom.app _), e.hom_inv_id_app_assoc]
    exact (e.hom.naturality a).symm
  change IsSplitMono (G.map a ▷ N)
  rw [he, comp_whiskerRight, comp_whiskerRight]
  infer_instance

end DKInequality
