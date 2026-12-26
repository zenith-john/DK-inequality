module

public import DKInequality.ThreefoldSurfaceEulerRank
public import DKInequality.FiniteFiberDevissage
public import DKInequality.ThreefoldDerivedResolution
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! On a smooth projective surface a triangulated property of coherent sheaves
is detected on line bundles and rational points. We use generic rank on each
integral subscheme and Noetherian induction to account for its boundary. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData DerivedCategory TopologicalSpace

public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Scheme.{0}}

/-- The support of the direct image is contained in the image of the support. -/
theorem support_pushforward [IsLocallyNoetherian Y] (i : X ⟶ Y)
    [IsClosedImmersion i] (M : X.Modules) [M.IsFinitePresentation] :
    {y | Nontrivial (((pushforward i).obj M).presheaf.stalk y)} ⊆
      i '' {x | Nontrivial (M.presheaf.stalk x)} := by
  have hM (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) :=
    M.finite_sections_of_isAffineOpen U U.property
  let N := (pushforward i).obj M
  have hN (U : Y.affineOpens) : Module.Finite Γ(Y, U) Γ(N, U) :=
    N.finite_sections_of_isAffineOpen U U.property
  let I := M.annihilator hM
  obtain ⟨G, ⟨e⟩⟩ := M.exists_iso_pushforward_subschemeι_annihilator hM
  let j := I.subschemeι ≫ i
  let d : N ≅ (pushforward j).obj G :=
    (pushforward i).mapIso e ≪≫ (pushforwardComp I.subschemeι i).app G
  have hle := support_antitone (ker_le_annihilator_of_iso_pushforward hN j d)
  intro y hy
  have hy' : y ∈ (j.ker.support : Set Y) := hle
    ((N.mem_support_annihilator_iff_nontrivial_stalk hN).mpr hy)
  rw [j.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hy'
  obtain ⟨z, rfl⟩ := hy'
  exact ⟨I.subschemeι z, (M.mem_support_annihilator_iff_nontrivial_stalk hM).mp
    (I.range_subschemeι.le ⟨z,rfl⟩), rfl⟩

/-- The reduced closure of a point of the ambient scheme. -/
abbrev pointIdeal (x : Y) := vanishingIdeal (X := Y) ⟨closure {x}, isClosed_closure⟩

section Generation

variable [HasDerivedCategory Y.Modules] (P : ObjectProperty (DerivedCategory Y.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
local notation "S" => singleFunctor Y.Modules 0

variable [Y.Over (Spec (.of ℂ))] [Y.IsProjectiveOver ℂ]

/-- Generation on a prescribed subset, with every reduced integral
subscheme used as a generator lying inside this subset. -/
theorem of_supported_integral_subschemes (D : Set Y)
    (hL : ∀ (x : Y), x ∈ D → ∀ (L : InvertibleSheaf Y), let i := (pointIdeal x).subschemeι
      P ((S).obj ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))))
    (M : Y.Modules) [M.IsFinitePresentation]
    (hs : ∀ y, Nontrivial (M.presheaf.stalk y) → y ∈ D) : P ((S).obj M) := by
  classical
  have : IsProper (Y ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of ℂ))
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  suffices aux : ∀ Z : Closeds Y, (Z : Set Y) ⊆ D → ∀ (N : Y.Modules) [N.IsFinitePresentation],
      (∀ y, Nontrivial (N.presheaf.stalk y) → y ∈ Z) → P ((S).obj N) from
    aux ⟨{y | Nontrivial (M.presheaf.stalk y)}, M.isClosed_setOf_nontrivial_stalk
      (fun U ↦ M.finite_sections_of_isAffineOpen U U.property)⟩ (fun _ ↦ hs _) M (fun _ ↦ id)
  intro Z
  apply wellFounded_lt.induction Z
  · intro Z ih hZ N hN hn
    obtain ⟨A, hA, hc, hirr, he⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
    let z (j : A) := (hirr j j.property).genericPoint
    let I (j : A) := pointIdeal (z j)
    let i (j : A) := (I j).subschemeι
    have hr (j : A) : Set.range (i j) = j.val := by
      have hg : IsGenericPoint (z j) j.val :=
        (hirr j j.property).isGenericPoint_genericPoint_closure.trans (hc j j.property).closure_eq
      exact (I j).range_subschemeι.trans hg.def
    have : Finite A := hA.to_subtype
    apply of_finite_supported_sheaf i P _ N
    · intro y hy
      obtain ⟨T, hT, h⟩ := Set.mem_sUnion.mp (he.le (hn y hy))
      exact ⟨⟨T, hT⟩, (hr ⟨T,hT⟩).ge h⟩
    intro j G hG
    have hzj : IsGenericPoint (z j) j.val :=
      (hirr j j.property).isGenericPoint_genericPoint_closure.trans (hc j j.property).closure_eq
    have hz : z j ∈ D := hZ (he.ge (Set.mem_sUnion_of_mem hzj.mem j.property))
    refine of_generic_and_line (i j) P (hL (z j) hz) ?_ G
    intro F hF hη
    let W : Set (I j).subscheme := {x | Nontrivial (F.presheaf.stalk x)}
    have hcW : IsClosed W := F.isClosed_setOf_nontrivial_stalk
      (fun U ↦ F.finite_sections_of_isAffineOpen U U.property)
    let Z' : Closeds Y := ⟨(i j) '' W, (i j).isClosedMap _ hcW⟩
    have hle : Set.range (i j) ⊆ Z := by
      rw [hr, he]
      exact Set.subset_sUnion_of_mem j.property
    have hlt : Z' < Z := by
      refine lt_of_le_not_ge (fun _ h ↦ hle (Set.image_subset_range _ _ h)) ?_
      intro h
      obtain ⟨t, ht, heq⟩ := h (hle ⟨genericPoint (I j).subscheme,rfl⟩)
      have hte : t = genericPoint (I j).subscheme := (i j).isClosedEmbedding.injective heq
      subst t
      exact (not_nontrivial_iff_subsingleton.mpr hη) ht
    exact ih Z' hlt (Set.Subset.trans (show (Z' : Set Y) ⊆ Z from hlt.le) hZ) _ (fun _ ↦ @support_pushforward _ _ _ (i j) _ F hF _)

/-- The generators on a projective scheme are restrictions of ambient lines
to integral closed subschemes, including possibly singular subschemes. -/
theorem of_integral_subschemes
    (hL : ∀ (x : Y) (L : InvertibleSheaf Y), let i := (pointIdeal x).subschemeι
      P ((S).obj ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))))
    (M : Y.Modules) [M.IsFinitePresentation] : P ((S).obj M) :=
  of_supported_integral_subschemes P Set.univ (fun x _ ↦ hL x) M (fun _ _ ↦ trivial)

end Generation


open TauCeti.AlgebraicGeometry.Scheme.Modules

private theorem iso_restrict (j : X ⟶ Y) [IsIso j] (M : Y.Modules)
    [M.IsQuasicoherent] :
    Nonempty (M ≅ (pushforward j).obj ((Scheme.Modules.pullback j).obj M)) := by
  have : IsIso ((pullbackPushforwardAdjunction j).unit.app M) :=
    isIso_unit_app_of_ker_ideal_le_annihilator j M (fun U ↦ by
      rw [j.ker_eq_bot_of_isIso]
      exact bot_le)
  exact ⟨asIso ((pullbackPushforwardAdjunction j).unit.app M)⟩

private theorem iso_at_point (p : Y ⟶ Spec (.of ℂ)) [IsProper p]
    (i : X ⟶ Y) [IsClosedImmersion i] [IsIntegral X] [Subsingleton X]
    (L : InvertibleSheaf Y) :
    ∃ j : Spec (.of ℂ) ⟶ Y, j ≫ p = 𝟙 _ ∧
      Nonempty ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj) ≅
        (pushforward j).obj (𝟙_ (Spec (.of ℂ)).Modules)) := by
  let t := genericPoint X
  have hc : IsClosed ({t} : Set X) := by
    rw [Set.eq_univ_of_forall fun x ↦ show x ∈ ({t} : Set X) from Subsingleton.elim x t]
    exact isClosed_univ
  let j := pointOfClosedPoint (i ≫ p) t hc
  have hj : j ≫ i ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have : Surjective j := (surjective_iff j).mpr fun x ↦
    ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨j ≫ i, (Category.assoc _ _ _).trans hj, ?_⟩
  obtain ⟨e⟩ := iso_restrict j ((Scheme.Modules.pullback i).obj L.obj)
  have h : LineBundleClass.pullback (j ≫ i) (LineBundleClass.mk L) = 1 :=
    Subsingleton.elim _ _
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at h
  obtain ⟨d⟩ := h
  exact ⟨(pushforward i).mapIso e ≪≫ (pushforwardComp j i).app _ ≪≫
    (pushforward (j ≫ i)).mapIso ((Scheme.Modules.pullbackComp j i).app L.obj ≪≫ d)⟩

section Surface

variable (Y : SmoothProjectiveComplex 2) [HasDerivedCategory Y.scheme.Modules]
    (P : ObjectProperty (DerivedCategory Y.scheme.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
local notation "S" => singleFunctor Y.scheme.Modules 0

private theorem of_divisor (hL : ∀ L : InvertibleSheaf Y.scheme, P ((S).obj L.obj))
    (i : X ⟶ Y.scheme) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (L : InvertibleSheaf Y.scheme) :
    P ((S).obj ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  let A := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
  have hA : A.ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft E.obj (CoherentDerived.closedSequence_shortExact i)
  have h₁ : P ((S).obj A.X₁) := by
    change P ((S).obj (L.obj ⊗ i.ker.sheaf))
    rw [← hi.toInvertibleSheaf_obj]
    exact P.prop_of_iso ((S).mapIso (L.tensorProductObjIso hi.toInvertibleSheaf))
      (hL (L.tensorProduct hi.toInvertibleSheaf))
  have h₂ : P ((S).obj A.X₂) := P.prop_of_iso ((S).mapIso (ρ_ L.obj).symm) (hL L)
  exact P.prop_of_iso ((S).mapIso (CoherentDerived.tensorClosedIso i E))
    (P.ext_of_isTriangulatedClosed₃ _ hA.singleTriangle_distinguished h₁ h₂)

/-- A triangulated property on a smooth projective complex surface holds on
all coherent sheaves if it holds on line bundles and rational skyscrapers. -/
theorem of_lines_and_points (hL : ∀ L : InvertibleSheaf Y.scheme, P ((S).obj L.obj))
    (hpt : ∀ j : Spec (.of ℂ) ⟶ Y.scheme, j ≫ Y.toBase = 𝟙 _ →
      P ((S).obj ((pushforward j).obj (𝟙_ (Spec (.of ℂ)).Modules))))
    (M : Y.scheme.Modules) [M.IsFinitePresentation] : P ((S).obj M) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 2 Y.toBase := Y.smoothDimension
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have := SmoothOfRelativeDimension.smooth 2 Y.toBase
  have : TauCeti.AlgebraicGeometry.IsRegular Y.scheme :=
    ⟨isRegularLocalRing_stalk_of_smooth Y.toBase⟩
  have hdim := coheight_le_of_relativeDimensionLE_of_field (d := 2) Y.toBase
  refine of_integral_subschemes P ?_ M
  intro x L
  let i := (pointIdeal x).subschemeι
  have hr : Set.range i = closure {x} := (pointIdeal x).range_subschemeι
  rcases lt_trichotomy (Order.coheight x) 1 with hx | hx | hx
  · have hx' : x = genericPoint Y.scheme :=
      TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
        (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hx))
    have : Surjective i := by
      rw [surjective_iff, ← Set.range_eq_univ, hr, hx']
      exact (genericPoint_spec _).def
    have : IsIso i := isIso_of_isClosedImmersion_of_surjective _
    obtain ⟨e⟩ := iso_restrict i L.obj
    exact P.prop_of_iso ((S).mapIso e) (hL L)
  · have hi : i.ker.IsEffectiveCartier := by
      dsimp only [i]
      rw [ker_subschemeι]
      exact isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular hdim hx
    exact of_divisor Y P hL i hi L
  · have h₂ : 2 ≤ Order.coheight x := by
      rw [← one_add_one_eq_two]
      exact (ENat.add_one_le_iff (by simp)).mpr hx
    have hc : closure {x} = {x} := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
      change y = x
      by_contra hne
      have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
      have hyx' : y < x := ⟨hyx, fun hxy ↦ hne (Specializes.antisymm hxy hyx).eq⟩
      have hfin : Order.coheight x < ⊤ := (hdim x).trans_lt (ENat.natCast_lt_top 2)
      have hlt := Order.coheight_strictAnti hyx' hfin
      exact hlt.not_ge ((hdim y).trans (by simpa using h₂))
    have hs : Subsingleton (pointIdeal x).subscheme := by
      have he (t : (pointIdeal x).subscheme) : i t = x :=
        (hr.trans hc).le ⟨t,rfl⟩
      exact ⟨fun t u ↦ i.isClosedEmbedding.injective ((he t).trans (he u).symm)⟩
    obtain ⟨j,hj,⟨e⟩⟩ := iso_at_point Y.toBase i L
    exact P.prop_of_iso ((S).mapIso e.symm) (hpt j hj)

end Surface
end DKInequality.SurfaceEuler
