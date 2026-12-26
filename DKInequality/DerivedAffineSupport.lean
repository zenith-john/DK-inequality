module

public import DKInequality.AffineSupport
public import DKInequality.CoherentDerived
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Center.Linear
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! The affine function action on the derived category and its action on homology. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

@[expose] public section

namespace DKInequality

universe u v w

private theorem derivedHomologyFunctor_linear {R : Type*} [Ring R]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasDerivedCategory.{w} C]
    (n : ℤ) : (DerivedCategory.homologyFunctor C n).Linear R := by
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let L : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  let G := DerivedCategory.homologyFunctor C n
  have : Localization.Lifting L W F G := ⟨DerivedCategory.homologyFunctorFactors C n⟩
  have : (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).Linear R := by
    constructor
    intro A B g r
    ext <;> rfl
  have : F.Linear R := Functor.linear_of_iso R (HomologicalComplex.homologyFunctorIso C _ n).symm
  exact (Localization.functor_linear_iff L W R F G).mp inferInstance

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- The linear structure given by multiplication by pullbacks of global functions on the base. -/
@[instance_reducible]
noncomputable def schemeFunctionLinear : Linear Γ(Y, ⊤) X.Modules :=
  Linear.ofRingMorphism (schemeFunctionCenter f)

variable [HasDerivedCategory X.Modules]

/-- Localization carries multiplication by base functions to the derived category. -/
noncomputable def derivedFunctionCenter :
    Γ(Y, ⊤) →+* CatCenter (DerivedCategory X.Modules) :=
  let _ := schemeFunctionLinear f
  Linear.toCatCenter Γ(Y, ⊤) (DerivedCategory X.Modules)

/-- The descended action induces multiplication by the original function on each homology sheaf. -/
theorem derivedFunctionCenter_homology (Q : DerivedCategory X.Modules) (n : ℤ) (r : Γ(Y, ⊤)) :
    (DerivedCategory.homologyFunctor X.Modules n).map ((derivedFunctionCenter f r).app Q) =
      (schemeFunctionCenter f r).app ((DerivedCategory.homologyFunctor X.Modules n).obj Q) := by
  let _ := schemeFunctionLinear f
  have := derivedHomologyFunctor_linear (R := Γ(Y, ⊤)) (C := X.Modules) n
  change (DerivedCategory.homologyFunctor X.Modules n).map (r • 𝟙 Q) = _
  rw [Functor.map_smul, (DerivedCategory.homologyFunctor X.Modules n).map_id]
  change (schemeFunctionCenter f r).app _ ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The ring homomorphism on endomorphisms induced by the descended central action. -/
noncomputable def derivedFunctionsEnd (Q : DerivedCategory X.Modules) :
    Γ(Y, ⊤) →+* End Q where
  toFun r := End.of ((derivedFunctionCenter f r).app Q)
  map_zero' := by apply End.ext; simp
  map_one' := by apply End.ext; simp
  map_add' r s := by apply End.ext; simp
  map_mul' r s := by apply End.ext; simp [CatCenter.mul_app']

section ScalarCompatibility

variable {k : Type*} [Field k] [Algebra k Γ(Y, ⊤)] [Linear k X.Modules]

/-- On ground-field scalars, the action is scalar multiplication of the identity. -/
theorem derivedFunctionsEnd_algebraMap
    (hbase : ∀ a : k, ∀ M : X.Modules,
      (schemeFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app M = a • 𝟙 M)
    (Q : DerivedCategory X.Modules) (a : k) :
    derivedFunctionsEnd f Q (algebraMap k Γ(Y, ⊤) a) = algebraMap k (End Q) a := by
  let _ := schemeFunctionLinear f
  have h : derivedFunctionCenter f (algebraMap k Γ(Y, ⊤) a) =
      Linear.toCatCenter k (DerivedCategory X.Modules) a := by
    apply CatCenter.ext_of_localization (DerivedCategory.Q (C := X.Modules))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    intro K
    let L : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules := DerivedCategory.Q
    change (algebraMap k Γ(Y, ⊤) a) • 𝟙 (L.obj K) = a • 𝟙 (L.obj K)
    rw [← L.map_id, ← L.map_smul, ← L.map_smul]
    congr 1
    ext j : 1
    change (schemeFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app (K.X j) ≫ 𝟙 _ =
      a • 𝟙 (K.X j)
    rw [Category.comp_id, hbase]
  apply End.ext
  change (derivedFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app Q = a • 𝟙 Q
  rw [h]
  rfl

/-- Scalar compatibility on sheaves makes the derived endomorphism action a
homomorphism of algebras over the ground field. -/
noncomputable def derivedFunctionsAlgHom
    (hbase : ∀ a : k, ∀ M : X.Modules,
      (schemeFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app M = a • 𝟙 M)
    (Q : DerivedCategory X.Modules) : Γ(Y, ⊤) →ₐ[k] End Q :=
  { derivedFunctionsEnd f Q with commutes' := derivedFunctionsEnd_algebraMap f hbase Q }

/-- The affine support conclusion using the actual action on the derived category.
The finite-presentation hypothesis supplies quasi-coherence and finiteness of sections. -/
theorem exceptional_affine_support_of_finitePresentation [IsAffine Y]
    (hbase : ∀ a : k, ∀ M : X.Modules,
      (schemeFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app M = a • 𝟙 M)
    {Q : DerivedCategory X.Modules} (hQ : IsExceptional k Q)
    (hfp : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj Q).IsFinitePresentation) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧
      ∀ (n : ℤ) (x : X), Nontrivial
        (((DerivedCategory.homologyFunctor X.Modules n).obj Q).presheaf.stalk x) → f x = y := by
  apply exceptional_scheme_affine_support (k := k) (Q := Q)
    f (isAffineOpen_top Y) hQ (derivedFunctionsAlgHom f hbase Q)
  · intro n
    have := hfp n
    infer_instance
  · intro U n
    have := hfp n
    exact Scheme.Modules.finite_sections_of_isAffineOpen _ _ U.property
  · intro U n r m
    change ((DerivedCategory.homologyFunctor X.Modules n).map
      ((derivedFunctionCenter f r).app Q)).app U m = _
    rw [derivedFunctionCenter_homology]
    rfl

end ScalarCompatibility

omit [HasDerivedCategory X.Modules] in
/-- Pulling back global functions in two stages agrees with pulling them back in one stage. -/
theorem schemeFunctionCenter_comp {Z : Scheme.{0}} (g : Y ⟶ Z) :
    schemeFunctionCenter (f ≫ g) = (schemeFunctionCenter f).comp g.appTop.hom := by
  apply RingHom.ext
  intro r
  apply CatCenter.ext
  intro M
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  change (f ≫ g).appLE ⊤ U (by simp) r • m =
    f.appLE ⊤ U (by simp) (g.appTop r) • m
  exact congrArg (fun h : Γ(Z, ⊤) ⟶ Γ(X, U) ↦ h r • m)
    (Scheme.Hom.comp_appLE f g ⊤ U (by simp))

/-- The ground-field linearity on sheaves, given by the structure morphism. -/
@[instance_reducible]
noncomputable def schemeGroundFieldLinear {k : Type} [Field k] {T : Scheme.{0}}
    (s : T ⟶ Spec (.of k)) : Linear k T.Modules :=
  Linear.ofRingMorphism ((schemeFunctionCenter s).comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- Affine support over a field. In the bounded coherent subcategory, multiplication
by the base functions and finiteness of the homology sections follow from the
structural morphisms and finite presentation of the homology sheaves. -/
theorem exceptional_coherentDerived_has_affine_fiber {k : Type} [Field k] [IsAffine Y]
    (s : Y ⟶ Spec (.of k)) {Q : CoherentDerived X}
    (hQ : let _ := schemeGroundFieldLinear (f ≫ s); IsExceptional k Q) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧
      ∀ (n : ℤ) (x : X), Nontrivial
        (((DerivedCategory.homologyFunctor X.Modules n).obj Q.obj).presheaf.stalk x) → f x = y := by
  let _ := schemeGroundFieldLinear (f ≫ s)
  let _ : Algebra k Γ(Y, ⊤) :=
    (s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  have hbase (a : k) (M : X.Modules) :
      (schemeFunctionCenter f (algebraMap k Γ(Y, ⊤) a)).app M = a • 𝟙 M := by
    change (schemeFunctionCenter f (s.appTop ((Scheme.ΓSpecIso (.of k)).inv a))).app M =
      (schemeFunctionCenter (f ≫ s) ((Scheme.ΓSpecIso (.of k)).inv a)).app M ≫ 𝟙 M
    rw [schemeFunctionCenter_comp, Category.comp_id]
    rfl
  exact exceptional_affine_support_of_finitePresentation f hbase
    (exceptional_obj k (coherentDerivedInclusion X) (boundedCoherentProperty X).fullyFaithfulι hQ)
    Q.property.2

end DKInequality
