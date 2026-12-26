module

public import DKInequality.SupportedDevissage
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-! Dévissage for finite unions of closed subschemes. No disjointness or
reducedness of the members is needed. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [HasDerivedCategory X.Modules]
  [CompactSpace X] {ι : Type} [Finite ι] {T : ι → Scheme.{0}}
  (i : ∀ j, T j ⟶ X) [∀ j, IsClosedImmersion (i j)]

/-- It suffices to check a triangulated property on coherent pushforwards
from each member of a finite family covering the support. -/
theorem of_finite_supported_sheaf
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ j (N : (T j).Modules), N.IsFinitePresentation →
      P ((singleFunctor X.Modules 0).obj ((pushforward (i j)).obj N)))
    (M : X.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → ∃ j, x ∈ Set.range (i j)) :
    P ((singleFunctor X.Modules 0).obj M) := by
  classical
  let := Fintype.ofFinite ι
  let I : ι → X.IdealSheafData := fun j ↦ (i j).ker
  have hp : (∏ j, I j) ∈ Submonoid.closure (Set.range I) :=
    Submonoid.prod_mem _ fun j _ ↦ Submonoid.subset_closure (Set.mem_range_self j)
  apply of_supported_factors i P hP _ hp M
  intro x hx
  obtain ⟨j, hj⟩ := hs x hx
  change x ∈ ((∏ j, I j).support : Set X)
  rw [coe_support_prod]
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change x ∈ ((i j).ker.support : Set X)
  rw [(i j).support_ker]
  exact subset_closure hj

/-- The same reduction for a bounded coherent complex whose homology
sheaves are all supported on the union. -/
theorem of_finite_supported_object
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ j (N : (T j).Modules), N.IsFinitePresentation →
      P ((singleFunctor X.Modules 0).obj ((pushforward (i j)).obj N)))
    (Q : CoherentDerived X)
    (hQ : ∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
      ∃ j, x ∈ Set.range (i j)) : P Q.obj := by
  obtain ⟨l, u, hb⟩ := Q.property.1
  apply of_single_homology P Q.obj l u
    ((isGE_iff ..).mpr fun n hn ↦ hb n (Or.inl hn))
    ((isLE_iff ..).mpr fun n hn ↦ hb n (Or.inr hn))
  intro n
  have := Q.property.2 n
  exact of_finite_supported_sheaf i P hP _ (hQ n)

variable (k : Type*) [Field k] [Linear k X.Modules]

/-- Reduce the pairing to all pairs of members of the finite family.
The two homology sheaves can meet different members of the family. -/
theorem divisiblePair_of_finite_support (d : ℤ)
    (h : ∀ j l (E : (T j).Modules) (F : (T l).Modules),
      E.IsFinitePresentation → F.IsFinitePresentation →
      DivisiblePair k d
        ((singleFunctor X.Modules 0).obj ((pushforward (i j)).obj E))
        ((singleFunctor X.Modules 0).obj ((pushforward (i l)).obj F)))
    (Q R : CoherentDerived X)
    (hQ : ∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
      ∃ j, x ∈ Set.range (i j))
    (hR : ∀ n x, Nontrivial (((homologyFunctor _ n).obj R.obj).presheaf.stalk x) →
      ∃ j, x ∈ Set.range (i j)) :
    DivisiblePair k d Q R := by
  apply divisiblePair_of_homology k d
  intro n m
  have := Q.property.2 n
  have := R.property.2 m
  apply of_finite_supported_sheaf i (leftPair k d _) _ _ (hQ n)
  intro j E hE
  exact of_finite_supported_sheaf i (rightPair k d _)
    (fun l F hF ↦ h j l E F hE hF) _ (hR m)

/-- Evenness of all pairings of the members obstructs exceptionality on
their union, including objects supported on arbitrary thickenings. -/
theorem not_exceptional_of_finite_support
    (h : ∀ j l (E : (T j).Modules) (F : (T l).Modules),
      E.IsFinitePresentation → F.IsFinitePresentation →
      DivisiblePair k 2
        ((singleFunctor X.Modules 0).obj ((pushforward (i j)).obj E))
        ((singleFunctor X.Modules 0).obj ((pushforward (i l)).obj F)))
    (Q : CoherentDerived X)
    (hQ : ∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
      ∃ j, x ∈ Set.range (i j)) : ¬ IsExceptional k Q := by
  intro he
  have hd := (divisiblePair_of_finite_support i k 2 h Q Q hQ hQ).2
  rw [he.homEuler_self k] at hd
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hd

end DKInequality
