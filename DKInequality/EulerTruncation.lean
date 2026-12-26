module

public import DKInequality.EulerDevissage
public import DKInequality.CoherentDerived
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-! Reduction from bounded derived objects to their homology sheaves, retaining
finite support and divisibility of the Hom Euler pairing. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open DerivedCategory.HomologySequence

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
local notation "t₀" => (DerivedCategory.TStructure.t (C := A))

theorem of_single_homology (P : ObjectProperty (DerivedCategory A))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (X : DerivedCategory A) (l u : ℤ) (hl : X.IsGE l) (hu : X.IsLE u)
    (h : ∀ i : ℤ, P ((singleFunctor A 0).obj ((homologyFunctor A i).obj X))) : P X := by
  suffices ∀ (m : ℕ) (Y : DerivedCategory A), Y.IsGE l → Y.IsLE (l + m - 1) →
      (∀ i : ℤ, P ((singleFunctor A 0).obj ((homologyFunctor A i).obj Y))) → P Y by
    exact this (u + 1 - l).toNat X hl ((t₀).isLE_of_le X u _ (by omega)) h
  intro m
  induction m with
  | zero =>
    intro Y h₀ h₁ _
    apply P.prop_of_isZero
    rw [IsZero.iff_id_eq_zero]
    exact (t₀).zero _ (l + (0 : ℕ) - 1) l (by omega)
  | succ m ih =>
    intro Y h₀ h₁ hy
    let n : ℤ := l + m
    have : Y.IsLE n := by convert h₁ using 1; dsimp [n]; omega
    let T := ((t₀).triangleLTGE n).obj Y
    have hT : T ∈ distTriang _ := (t₀).triangleLTGE_distinguished n Y
    have hle : T.obj₁.IsLE (n-1) := (t₀).isLE_truncLT_obj Y n _ (by omega)
    have hge : T.obj₃.IsGE n := by change (((t₀).truncGE n).obj Y).IsGE n; infer_instance
    change P T.obj₂
    apply P.ext_of_isTriangulatedClosed₂ T hT
    · apply ih T.obj₁ (by change (((t₀).truncLT n).obj Y).IsGE l; infer_instance) hle
      intro i
      by_cases hi : i < n
      · have : Epi ((homologyFunctor A i).map T.mor₁) :=
          (epi_homologyMap_mor₁_iff T hT i).mpr ((isZero_of_isGE T.obj₃ n i hi).eq_of_tgt _ _)
        have : Mono ((homologyFunctor A i).map T.mor₁) :=
          (mono_homologyMap_mor₁_iff T hT (i-1) i).mpr
            ((isZero_of_isGE T.obj₃ n (i-1) (by omega)).eq_of_src _ _)
        have := isIso_of_mono_of_epi ((homologyFunctor A i).map T.mor₁)
        exact P.prop_of_iso ((singleFunctor A 0).mapIso (asIso ((homologyFunctor A i).map T.mor₁)).symm) (hy i)
      · exact P.prop_of_isZero ((singleFunctor A 0).map_isZero
          (isZero_of_isLE T.obj₁ (n-1) i (by omega)))
    · have : T.obj₃.IsLE n := by change (((t₀).truncGE n).obj Y).IsLE n; infer_instance
      have : Epi ((homologyFunctor A n).map T.mor₂) :=
        (epi_homologyMap_mor₂_iff T hT n (n+1)).mpr
          ((isZero_of_isLE T.obj₁ (n-1) (n+1) (by omega)).eq_of_tgt _ _)
      have : Mono ((homologyFunctor A n).map T.mor₂) :=
        (mono_homologyMap_mor₂_iff T hT n).mpr
          ((isZero_of_isLE T.obj₁ (n-1) n (by omega)).eq_of_src _ _)
      have := isIso_of_mono_of_epi ((homologyFunctor A n).map T.mor₂)
      obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ n
      let a : (homologyFunctor A n).obj Y ≅ M :=
        asIso ((homologyFunctor A n).map T.mor₂) ≪≫ (homologyFunctor A n).mapIso e ≪≫
          (singleFunctorCompHomologyFunctorIso A n).app M
      have hm := P.prop_of_iso ((singleFunctor A 0).mapIso a) (hy n)
      exact P.prop_of_iso ((((singleFunctors A).shiftIso (-n) n 0 (by simp)).app M) ≪≫
        e.symm) (P.le_shift (-n) _ hm)

open AlgebraicGeometry
variable (k : Type*) [Field k] (d : ℤ) {X : Scheme} [HasDerivedCategory X.Modules]
  [Linear k X.Modules]

/-- Divisibility for pairs of homology sheaves implies it for the full complexes.
Each step also proves finite dimensionality and boundedness of the shifted Hom groups. -/
theorem divisiblePair_of_homology (Q R : CoherentDerived X)
    (h : ∀ i j : ℤ, DivisiblePair k d
      ((singleFunctor X.Modules 0).obj ((homologyFunctor _ i).obj Q.obj))
      ((singleFunctor X.Modules 0).obj ((homologyFunctor _ j).obj R.obj))) :
    DivisiblePair k d Q R := by
  obtain ⟨l,u,hQ⟩ := Q.property.1
  obtain ⟨l',u',hR⟩ := R.property.1
  have hp : DivisiblePair k d Q.obj R.obj := by
    apply of_single_homology (leftPair k d R.obj) Q.obj l u
      ((isGE_iff ..).mpr fun i hi ↦ hQ i (Or.inl hi))
      ((isLE_iff ..).mpr fun i hi ↦ hQ i (Or.inr hi))
    intro i
    exact of_single_homology (rightPair k d _) R.obj l' u'
      ((isGE_iff ..).mpr fun j hj ↦ hR j (Or.inl hj))
      ((isLE_iff ..).mpr fun j hj ↦ hR j (Or.inr hj)) (h i)
  let e := shiftedHomEquiv k (coherentDerivedInclusion X)
    (boundedCoherentProperty X).fullyFaithfulι Q R
  refine ⟨⟨fun i ↦ ?_, hp.1.2.subset ?_⟩, ?_⟩
  · have : Module.Finite k ((coherentDerivedInclusion X).obj Q ⟶
        ((coherentDerivedInclusion X).obj R)⟦i⟧) := hp.1.1 i
    exact Module.Finite.equiv (e i).symm
  · intro i hi hs
    have : Subsingleton ((coherentDerivedInclusion X).obj Q ⟶
        ((coherentDerivedInclusion X).obj R)⟦i⟧) := hs
    exact hi (e i).injective.subsingleton
  · rw [← homEuler_obj k (coherentDerivedInclusion X)
      (boundedCoherentProperty X).fullyFaithfulι Q R]
    exact hp.2

theorem not_exceptional_of_even_homology (Q : CoherentDerived X)
    (h : ∀ i j : ℤ, DivisiblePair k 2
      ((singleFunctor X.Modules 0).obj ((homologyFunctor _ i).obj Q.obj))
      ((singleFunctor X.Modules 0).obj ((homologyFunctor _ j).obj Q.obj))) :
    ¬ IsExceptional k Q := by
  intro he
  have hd := (divisiblePair_of_homology k 2 Q Q h).2
  rw [he.homEuler_self k] at hd
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hd

end DKInequality
