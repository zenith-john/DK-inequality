module

public import DKInequality.SheafEuler
public import DKInequality.SupportedDevissage
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! Moving a point off the support of a bounded coherent complex.
The complement of the finitely many relevant homology supports also
works for any closed subscheme contained in it. -/

open CategoryTheory CategoryTheory.Limits DerivedCategory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance pointAvoidanceDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance pointAvoidanceLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

/-- A generically zero complex pairs to zero with coherent sheaves on
closed subschemes contained in a common open neighborhood of the generic point. -/
theorem exists_open_homEuler_zero {d : ℕ} (Y : SmoothProjectiveComplex d) (hd : 0 < d)
    (Q : CoherentDerived Y.scheme)
    (hQ : ∀ n : ℤ, Subsingleton (((homologyFunctor _ n).obj Q.obj).presheaf.stalk
      (genericPoint Y.scheme))) :
    ∃ U : Y.scheme.Opens, genericPoint Y.scheme ∈ U ∧
      ∀ {T : Scheme.{0}} (i : T ⟶ Y.scheme) [IsClosedImmersion i],
        Set.range i ⊆ U → ∀ (F : T.Modules) [F.IsFinitePresentation],
          homEuler ℂ Q.obj ((singleFunctor _ 0).obj ((pushforward i).obj F)) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.toBase
  have : SmoothOfRelativeDimension d (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  obtain ⟨l, u, hb⟩ := Q.property.1
  let M (n : ℤ) := (homologyFunctor _ n).obj Q.obj
  have hM (n : ℤ) : (M n).IsFinitePresentation := Q.property.2 n
  have hf (n : ℤ) (V : Y.scheme.affineOpens) :
      Module.Finite Γ(Y.scheme, V) Γ(M n, V) := by
    have := (M n).finitePresentation_sections_of_isAffineOpen V V.property
    infer_instance
  let I (n : ℤ) := (M n).annihilator (hf n)
  let Z : Set Y.scheme := ⋃ n ∈ Set.Icc l u, ((I n).support : Set Y.scheme)
  have hc : IsClosed Z := (Set.finite_Icc l u).isClosed_biUnion fun n _ ↦ (I n).support.isClosed
  let U : Y.scheme.Opens := ⟨Zᶜ, hc.isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · intro h
    obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h
    exact (not_nontrivial_iff_subsingleton.mpr (hQ n))
      (((M n).mem_support_annihilator_iff_nontrivial_stalk (hf n)).mp hn)
  intro T i hi hu F hF
  let R := (singleFunctor _ 0).obj ((pushforward i).obj F)
  let P := leftPair ℂ 0 R
  suffices h : P Q.obj from zero_dvd_iff.mp h.2
  apply of_single_homology P Q.obj l u
    ((isGE_iff ..).mpr fun n hn ↦ hb n (Or.inl hn))
    ((isLE_iff ..).mpr fun n hn ↦ hb n (Or.inr hn))
  intro n
  by_cases hn : n ∈ Set.Icc l u
  · have hr : ∀ x, Nontrivial ((M n).presheaf.stalk x) → x ∈ Set.range (I n).subschemeι := by
      rw [(I n).range_subschemeι]
      exact fun _ ↦ ((M n).mem_support_annihilator_iff_nontrivial_stalk (hf n)).mpr
    have hdis : Disjoint (Set.range (I n).subschemeι) (Set.range i) := by
      rw [(I n).range_subschemeι]
      exact Set.disjoint_left.mpr fun _ hx hy ↦ (hu hy : _ ∉ Z) (Set.mem_iUnion₂.mpr ⟨n, hn, hx⟩)
    apply of_supported_sheaf (I n).subschemeι P _ (M n) hr
    intro E hE
    refine ⟨single_homFinite ℂ d hd ((pushforward (I n).subschemeι).obj E)
      ((pushforward i).obj F), ?_⟩
    exact zero_dvd_iff.mpr (sheafEuler_disjoint Y _ _ hdis E F)
  · rw [Set.mem_Icc] at hn
    exact P.prop_of_isZero ((singleFunctor _ 0).map_isZero (hb n (by omega)))

/-- A bounded coherent complex on a smooth projective threefold whose
homology vanishes at the generic point has Euler pairing zero with some
complex point. -/
theorem exists_point_homEuler_zero (Y : SmoothProjectiveComplex 3)
    (Q : CoherentDerived Y.scheme)
    (hQ : ∀ n : ℤ, Subsingleton (((homologyFunctor _ n).obj Q.obj).presheaf.stalk
      (genericPoint Y.scheme))) :
    ∃ i : Spec (.of ℂ) ⟶ Y.scheme, i ≫ Y.toBase = 𝟙 _ ∧
      homEuler ℂ Q.obj ((singleFunctor _ 0).obj
        ((Scheme.Modules.pushforward i).obj (𝟙_ (Spec (.of ℂ)).Modules))) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨U, hU, h⟩ := exists_open_homEuler_zero Y (by decide) Q hQ
  obtain ⟨i, hi, hx⟩ := U.isOpen.isLocallyClosed.exists_rationalPoint_mem Y.toBase
    ⟨genericPoint Y.scheme, hU⟩
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  refine ⟨i, hi, h i ?_ (𝟙_ (Spec (.of ℂ)).Modules)⟩
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a (IsLocalRing.closedPoint ℂ)]
  exact hx

end DKInequality