module

public import DKInequality.Fourfold
public import DKInequality.ProjectiveDivisors
public import DKInequality.ProjectiveProducts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lean.Elab.Tactic.Omega

/-! Products with projective space in (thm:local), (thm:global), and (thm:main). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section

namespace DKInequality

section Products

universe u
variable {k : Type u} [Field k]

/-- The projective space of lines of dimension `m` over the ground field. -/
noncomputable abbrev projectiveSpaceMap (k : Type u) [Field k] (m : ℕ) :=
  TauCeti.SymmetricAlgebra.projToSpec k (Fin (m + 1) → k)

/-- The scheme `X × ℙᵐ` over the ground field. -/
noncomputable abbrev projectiveSpaceProduct {X : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) (m : ℕ) : Scheme.{u} :=
  pullback x (projectiveSpaceMap k m)

/-- The product with projective space is projective over the ground field. -/
theorem projectiveSpaceProduct_projective {X : Scheme.{u}} (x : X ⟶ Spec (.of k)) (m : ℕ)
    (hx : @Scheme.IsProjectiveOver k _ X ⟨x⟩) :
    @Scheme.IsProjectiveOver k _ (projectiveSpaceProduct x m)
      ⟨pullback.fst x (projectiveSpaceMap k m) ≫ x⟩ :=
  @isProjectiveOver_pullback_of_over k _ X
    (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (m + 1) → k)))
    ⟨x⟩ ⟨projectiveSpaceMap k m⟩ hx
    (Scheme.isProjectiveOver_proj k (Fin (m + 1) → k))
    ⟨pullback.fst x (projectiveSpaceMap k m) ≫ x⟩ rfl

/-- The map `f × id` on products with projective space. -/
noncomputable def projectiveSpaceProductMap {X Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) (m : ℕ) :
    projectiveSpaceProduct (f ≫ y) m ⟶ projectiveSpaceProduct y m :=
  pullback.lift (pullback.fst (f ≫ y) (projectiveSpaceMap k m) ≫ f)
    (pullback.snd (f ≫ y) (projectiveSpaceMap k m))
    (by rw [Category.assoc, pullback.condition])

/-- The product map is the base change along the projection to `Y`. -/
theorem projectiveSpaceProductMap_cartesian {X Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) (m : ℕ) :
    IsPullback (projectiveSpaceProductMap y f m)
      (pullback.fst (f ≫ y) (projectiveSpaceMap k m))
      (pullback.fst y (projectiveSpaceMap k m)) f := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback y (projectiveSpaceMap k m)).flip
  · simpa only [projectiveSpaceProductMap, pullback.lift_snd] using
      (IsPullback.of_hasPullback (f ≫ y) (projectiveSpaceMap k m)).flip
  · exact pullback.lift_fst _ _ _

theorem projectiveSpaceProductMap_proper {X Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsProper f] (m : ℕ) : IsProper (projectiveSpaceProductMap y f m) :=
  MorphismProperty.of_isPullback (projectiveSpaceProductMap_cartesian y f m).flip inferInstance

/-- Properness of `X × ℙᵐ` follows from properness of `X`. -/
theorem projectiveSpaceProduct_proper {X : Scheme.{u}} (x : X ⟶ Spec (.of k))
    [IsProper x] (m : ℕ) : IsProper (pullback.fst x (projectiveSpaceMap k m) ≫ x) :=
  inferInstance

/-- The smooth dimension of the product is the sum of those of its factors. -/
theorem projectiveSpaceProduct_smoothDimension {X : Scheme.{u}} (x : X ⟶ Spec (.of k))
    {n : ℕ} [SmoothOfRelativeDimension n x] (m : ℕ)
    [SmoothOfRelativeDimension m (projectiveSpaceMap k m)] :
    SmoothOfRelativeDimension (n + m) (pullback.fst x (projectiveSpaceMap k m) ≫ x) := by
  rw [Nat.add_comm]
  infer_instance

/-- Projective space stays integral after any field-valued base change. -/
theorem projectiveSpaceMap_geometricallyIntegral (k : Type u) [Field k] (m : ℕ) :
    GeometricallyIntegral (projectiveSpaceMap k m) := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing]
  intro K _ _ Y f g h
  have h' : IsPullback f g
      (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (m + 1) → k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [Proj.toSpecCoeff_homogeneousSubmodule]
    exact h
  let e := Proj.symmetricAlgebraMapIso K (TensorProduct.piScalarRight k K K (Fin (m + 1)))
  let b := Proj.symmetricAlgebraBaseChangeIso k K (Fin (m + 1) → k)
  let d := e ≪≫ b
  have : IsIntegral (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (m + 1) → K))) :=
    inferInstance
  exact IsIntegral.of_isIso (d.hom ≫ h'.isoPullback.inv)

/-- The product with projective space preserves integrality over the field. -/
theorem projectiveSpaceProduct_integral {X : Scheme.{u}} (x : X ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] (m : ℕ) : IsIntegral (projectiveSpaceProduct x m) := by
  have := projectiveSpaceMap_geometricallyIntegral k m
  change IsIntegral (pullback x (projectiveSpaceMap k m))
  infer_instance

/-- The fiber of `Y × ℙᵐ → A` over a point of `A` is the product of the
scheme-theoretic fiber on `Y` with `ℙᵐ`. The cartesian diagram works for every base change. -/
theorem projectiveSpaceProduct_fiber {Y A T : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (g : Y ⟶ A) (b : T ⟶ A) (m : ℕ) :
    IsPullback (projectiveSpaceProductMap y (pullback.fst g b) m)
      (pullback.fst (pullback.fst g b ≫ y) (projectiveSpaceMap k m) ≫ pullback.snd g b)
      (pullback.fst y (projectiveSpaceMap k m) ≫ g) b :=
  (projectiveSpaceProductMap_cartesian y (pullback.fst g b) m).paste_vert
    (IsPullback.of_hasPullback g b)

/-- The higher cohomology of the degree-zero twisting sheaf on each projective factor vanishes. -/
theorem projectiveSpace_structure_higher (m : ℕ) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (m + 1) → k)) 0) q) :=
  (Pi.basisFun k (Fin (m + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (by simp; omega) hq

/-- In positive dimension the global sections of the degree-zero twisting sheaf
on the projective factor form a one-dimensional space. -/
theorem projectiveSpace_structure_h0 (m : ℕ) (hm : 0 < m) :
    Module.finrank k (Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (m + 1) → k)) 0) 0) = 1 := by
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  simpa using TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf
    0 (Pi.basisFun k (Fin (m + 1)))

end Products

section Euler

variable {K : Type*} [CommRing K]

/-- The two normal Euler computations used on the reduced fibers of the flip example.
A point or line has a trivial normal summand. At a vertex the two classes `h` and `t`
represent the negative base and tautological line bundles. -/
inductive FlipFiberEuler (e : K) : Prop
  | trivialSummand (rest : K) (he : e = (1 - 1) * rest)
  | vertex (h t fiber point : K) (hfiber : 1 - h = fiber) (hsquare : fiber ^ 2 = 0)
      (hpoint : fiber * (1 - t) = point) (he : e = (1 - h ^ 2) * (1 - t))

theorem FlipFiberEuler.divisibleByTwo {e : K} (h : FlipFiberEuler e) :
    ∃ v : K, e = 2 • v := by
  cases h with
  | trivialSummand rest he => exact ⟨0, by rw [he, trivial_normal_euler]; simp⟩
  | vertex h t fiber point hfiber hsquare hpoint he =>
    exact ⟨point, he.trans (vertex_normal_euler hfiber hsquare hpoint)⟩

variable (k : Type*) [Field k]
variable {C D : ℕ → Type*}
  [∀ m, Category* (C m)] [∀ m, Category* (D m)]
  [∀ m, Preadditive (C m)] [∀ m, Preadditive (D m)]
  [∀ m, Linear k (C m)] [∀ m, Linear k (D m)]
  [∀ m, HasShift (C m) ℤ] [∀ m, HasShift (D m) ℤ]
variable {Fiber : Type*}
variable {K₀ : Fiber → Type*} [∀ b, CommRing (K₀ b)]
variable {L : ℕ → Fiber → Type*} [∀ m b, CommRing (L m b)]

/-- The categorical conclusions of (thm:local) and (thm:global), for every product.
The reduced fiber calculation is shared across all products. The source functor models
exterior product with the structure sheaf, with its full faithfulness supplied by Künneth.
`locate` and `fiberFormula` are the support and self-intersection inputs on each product. -/
theorem fourfold_products_category
    (normal : ∀ b, K₀ b) (fiberEuler : ∀ b, FlipFiberEuler (normal b))
    (pull : ∀ m b, K₀ b →+* L m b) (χ : ∀ m b, L m b →+ ℤ)
    (Supported : ∀ m, D m → Fiber → Prop)
    (locate : ∀ m (Q : D m), IsExceptional k Q → ∃ b, Supported m Q b)
    (fiberFormula : ∀ m (Q : D m) b, Supported m Q b →
      ∃ w : L m b, homEuler k Q Q = χ m b (w * pull m b (normal b)))
    (externalProduct : ∀ m, C 0 ⥤ C m)
    [∀ m, (externalProduct m).Additive] [∀ m, (externalProduct m).Linear k]
    [∀ m, (externalProduct m).CommShift ℤ]
    (fullyFaithful : ∀ m, (externalProduct m).FullyFaithful)
    {Q₀ : C 0} (hQ₀ : IsExceptional k Q₀) (m : ℕ) :
    (∃ Q : C m, IsExceptional k Q) ∧ (∀ Q : D m, ¬ IsExceptional k Q) ∧
      ¬ HasEmbedding k (C m) (D m) := by
  have hX := exceptional_obj k (externalProduct m) (fullyFaithful m) hQ₀
  have hY := no_exceptional_of_fibers k (d := 2) (by decide)
    normal (pull m) (χ m) (Supported m) (locate m) (fiberFormula m)
    (fun b ↦ (fiberEuler b).divisibleByTwo)
  exact ⟨⟨_, hX⟩, hY, no_embedding_of_exceptional k hX hY⟩

end Euler

section Canonical

variable {k : Type u} [Field k]
variable {W Wm : Scheme.{u}}
variable [IsIntegral Wm] [IsNoetherian Wm] [IsNormalScheme Wm]

/-- The canonical difference on a product roof. `prPull` is the pullback on the divisor
classes used in the difference calculation, and `km` is the common factor contribution. -/
theorem fourfold_product_strict_K
    (s : Wm ⟶ Spec (.of k)) [IsProper s]
    (prPull : SchemeWeilDivisor W →+ SchemeWeilDivisor Wm)
    {kx ky f : SchemeWeilDivisor W} (hdiff : ky - kx = f)
    (km : SchemeWeilDivisor Wm) (hf : 0 < prPull f) :
    (prPull ky + km) - (prPull kx + km) = prPull f ∧
      CanonicalLT (WeilDivisor.OrderSystem.ofScheme Wm) (prPull kx + km) (prPull ky + km) := by
  have h : (prPull ky + km) - (prPull kx + km) = prPull f := by
    rw [product_canonical_difference, ← map_sub, hdiff]
  exact ⟨h, canonicalLT_of_positive_difference_on_roof s h hf⟩

end Canonical

end DKInequality
