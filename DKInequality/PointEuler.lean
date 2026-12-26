module

public import DKInequality.SheafEuler
public import DKInequality.BundlePushforwardEuler
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.Topology.KrullDimension.Irreducible

/-! Vanishing at a point by moving the second copy. This bypasses the
codimension-four self-intersection formula on a zero-dimensional fiber. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n : ℕ} (Y : SmoothProjectiveComplex n) {T : Scheme.{0}} (i : T ⟶ Y.scheme)
  [IsClosedImmersion i] [IsIntegral T]

/-- Over the complex numbers an integral smooth zero-dimensional closed
subscheme is a rational point. In positive dimension it can be moved to
a disjoint closed point. -/
theorem move_point (hn : 0 < n) (hd : SmoothOfRelativeDimension 0 (i ≫ Y.toBase)) :
    IsIso (i ≫ Y.toBase) ∧
      ∃ j : T ⟶ Y.scheme, IsClosedImmersion j ∧ i ≫ Y.toBase = j ≫ Y.toBase ∧
        Disjoint (Set.range i) (Set.range j) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension n Y.toBase := Y.smoothDimension
  have : JacobsonSpace Y.scheme := LocallyOfFiniteType.jacobsonSpace Y.toBase
  have ht : Subsingleton T := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp
    (by simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension (i ≫ Y.toBase) (n := 0))
  let t := genericPoint T
  have htc : IsClosed ({t} : Set T) := by
    rw [Set.eq_univ_of_forall fun x ↦ show x ∈ ({t} : Set T) from Subsingleton.elim x t]
    exact isClosed_univ
  let p := pointOfClosedPoint (i ≫ Y.toBase) t htc
  have hp : p ≫ i ≫ Y.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id _ _ hp
  have : Surjective p := (surjective_iff p).mpr fun x ↦ ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩
  have : IsIso p := isIso_of_isClosedImmersion_of_surjective _
  have hfi : IsIso (i ≫ Y.toBase) := by
    rw [show i ≫ Y.toBase = inv p by rw [← cancel_epi p, hp, IsIso.hom_inv_id]]
    infer_instance
  have hne : (Set.range i)ᶜ.Nonempty := by
    by_contra hem
    have hh : Subsingleton Y.scheme := by
      have he (y : Y.scheme) : y ∈ Set.range i :=
        Classical.byContradiction fun h ↦ hem ⟨y,h⟩
      constructor
      intro y z
      obtain ⟨a,rfl⟩ := he y
      obtain ⟨b,rfl⟩ := he z
      exact congrArg i (Subsingleton.elim a b)
    have hzero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hh
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.toBase (n := n)] at hzero
    exact hn.ne' (by exact_mod_cast hzero)
  obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints hne
    i.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
  let q := pointOfClosedPoint Y.toBase x hc
  have hq : q ≫ Y.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id _ _ hq
  refine ⟨hfi, (i ≫ Y.toBase) ≫ q, inferInstance, by rw [Category.assoc, hq, Category.comp_id], ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ hy ⟨u,rfl⟩
  exact hx (show x ∈ Set.range i by
    rw [Scheme.Hom.comp_apply, show q _ = x from pointOfClosedPoint_apply _ _ _ _] at hy
    exact hy)

theorem point_ambientEuler_zero (hn : 0 < n)
    (hd : SmoothOfRelativeDimension 0 (i ≫ Y.toBase))
    (E F : T.Modules) [E.IsFinitePresentation] [F.IsFinitePresentation] :
    ambientEuler Y i E F = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  obtain ⟨hiso,j,hj,hij,hdis⟩ := move_point Y i hn hd
  have : IsAffine T := isAffine_of_isAffineHom (i ≫ Y.toBase)
  have := (i ≫ Y.toBase).finite_maximalSpectrum_appTop
  exact (sheafEuler_move_finite Y hn i j hij F ((pushforward i).obj E)).trans
    (sheafEuler_disjoint Y i j hdis E F)

/-- No exceptional complex on a positive-dimensional smooth projective
complex variety can be supported at a single reduced point. -/
theorem no_exceptional_at_point (hn : 0 < n)
    (hd : SmoothOfRelativeDimension 0 (i ≫ Y.toBase)) :
    ∀ Q : CoherentDerived Y.scheme,
      (∀ l x, Nontrivial (((DerivedCategory.homologyFunctor _ l).obj Q.obj).presheaf.stalk x) →
        x ∈ Set.range i) → ¬ IsExceptional ℂ Q := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.toBase
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  intro Q hQ
  refine not_exceptional_of_supported i ℂ ?_ Q hQ
  intro E F hE hF
  refine ⟨single_homFinite ℂ n hn ((pushforward i).obj E) ((pushforward i).obj F), ?_⟩
  change (2 : ℤ) ∣ ambientEuler Y i E F
  rw [point_ambientEuler_zero Y i hn hd]
  exact dvd_zero _

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel)
local notation "Y₀" => projectiveProductVariety B.Y 0 (projectiveProductGeometry B.Y 0)

theorem point_product_zero (y : Spec (.of ℂ) ⟶ B.Y.scheme) [IsClosedImmersion y]
    (hy : y ≫ B.Y.toBase = 𝟙 _) :
    PushforwardEulerIn (Y₀) (B.pointProductι 0 y) {0} := by
  have hd : SmoothOfRelativeDimension 0 (y ≫ B.Y.toBase) := by rw [hy]; infer_instance
  obtain ⟨hu,ht⟩ := B.targetProduct_geometry 0 y (y ≫ B.Y.toBase) (n := 0)
  have hi : SmoothOfRelativeDimension 0 (B.pointProductι 0 y ≫ (Y₀).toBase) := by
    change SmoothOfRelativeDimension _ (projectiveSpaceProductMap B.Y.toBase y 0 ≫
      pullback.fst B.Y.toBase (projectiveSpaceMap ℂ 0) ≫ B.Y.toBase)
    rw [← Category.assoc, (projectiveSpaceProductMap_cartesian B.Y.toBase y 0).w, Category.assoc]
    exact hu
  apply pushforwardEulerIn_of_bundles (Y₀) _ (by decide) 0 hi
  · simp
  · intro E F
    have := E.property.2
    have := F.property.2
    exact point_ambientEuler_zero (Y₀) _ (by decide) hi E.obj F.obj

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
