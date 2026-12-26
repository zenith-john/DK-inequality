module

public import DKInequality.DerivedAffineSupport
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-!
# Infinitesimal twists of an exceptional object

Tensoring a representative complex by a vector bundle extension of the
structure sheaf gives a short exact sequence of complexes. Its connecting
morphism vanishes for a rigid object. The induced sections on cohomology
therefore split the twists of the individual cohomology sheaves.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MonoidalCategory TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance (Y : Scheme.{0}) : MonoidalPreadditive Y.Modules :=
  TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf

namespace ExceptionalTwist

section Sheaves

variable {X : Scheme.{0}}

/-- On an affine scheme, a surjection of quasi-coherent sheaves onto the
structure sheaf admits a section, obtained by lifting the unit section. -/
private theorem split_affine [IsAffine X] {P R : X.Modules} [P.IsQuasicoherent]
    [R.IsQuasicoherent] (b : P ⟶ R) [Epi b] (e : R ≅ 𝟙_ X.Modules) :
    IsSplitEpi b := by
  obtain ⟨s, hs⟩ := b.app_surjective_of_epi_of_isAffineOpen ⊤ (isAffineOpen_top X)
    (R.unitHomEquivTop e.inv)
  refine IsSplitEpi.mk' ⟨e.hom ≫ P.unitHomEquivTop.symm s, ?_⟩
  have h : P.unitHomEquivTop.symm s ≫ b = e.inv := by
    apply R.unitHomEquivTop.injective
    rw [unitHomEquivTop_comp, Equiv.apply_symm_apply, hs]
  rw [Category.assoc, h, e.hom_inv_id]

/-- An extension of the structure sheaf by itself remains exact on tensoring
by any module, including the terms of an arbitrary representative complex. -/
theorem shortExact_tensor (V : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ V.obj) (b : V.obj ⟶ 𝟙_ X.Modules) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact) (M : X.Modules) :
    ((ShortComplex.mk a b w).map (tensorRight M)).ShortExact := by
  let S := ShortComplex.mk a b w
  let G (U : X.affineOpens) := Scheme.Modules.pullback U.val.ι
  have hG : JointlyReflectIsomorphisms G :=
    ⟨fun f _ ↦ (isIso_iff_of_isOpenCover (iSup_affineOpens_eq_top X) f).mpr
      fun U ↦ inferInstance⟩
  apply (hG.shortExact_iff _).mpr
  intro U
  have : IsAffine U.val := U.property
  let F := G U
  have hu : (S.map F).ShortExact := hs.map_of_exact F
  have : Epi (F.map b) := hu.epi_g
  have : IsSplitEpi (F.map b) := split_affine (F.map b) (pullbackObjUnitIso U.val.ι)
  let s : (S.map F).Splitting := ShortComplex.Splitting.ofExactOfSection (S.map F)
    hu.exact (section_ (F.map b)) (IsSplitEpi.id _) hu.mono_f
  let e : (S.map (tensorRight M)).map F ≅ (S.map F).map (tensorRight (F.obj M)) :=
    ShortComplex.isoMk (asIso (Functor.OplaxMonoidal.δ F _ M))
      (asIso (Functor.OplaxMonoidal.δ F _ M)) (asIso (Functor.OplaxMonoidal.δ F _ M))
      (Functor.OplaxMonoidal.δ_natural_left F a M)
      (Functor.OplaxMonoidal.δ_natural_left F b M)
  exact ShortComplex.shortExact_of_iso e.symm (s.map _).shortExact

private theorem tensor_preservesHomology (V : FiniteLocallyFreeSheaf X) :
    (tensorLeft V.obj).PreservesHomology := by
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj V
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual V
  have : PreservesLimits (tensorLeft V.obj) :=
    (tensorLeftAdjunction V.obj V.dual.obj).rightAdjoint_preservesLimits
  infer_instance

end Sheaves

section Derived

open DerivedCategory

variable {C : Type*} [Category* C]

private theorem split_congr {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B')
    (e : A ≅ A') (e' : B ≅ B') (w : f ≫ e'.hom = e.hom ≫ g) [IsSplitEpi f] :
    IsSplitEpi g := by
  have h : g = e.inv ≫ f ≫ e'.hom := by rw [w, e.inv_hom_id_assoc]
  rw [h]
  infer_instance

variable [Abelian C] [HasDerivedCategory C]

/-- Transport a splitting in the derived category through the comparison
between the homology of a complex and the homology of its localization. -/
private theorem split_homologyMap {K L : CochainComplex C ℤ} (g : K ⟶ L)
    [IsSplitEpi (Q.map g)] (n : ℤ) : IsSplitEpi (HomologicalComplex.homologyMap g n) :=
  split_congr ((homologyFunctor C n).map (Q.map g)) _
    ((homologyFunctorFactors C n).app K) ((homologyFunctorFactors C n).app L)
    (homologyFunctorFactors_hom_naturality g n)

variable {F G : C ⥤ C} [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]

/-- For exact functors the induced map on homology identifies with the
component of the natural transformation at the homology object. -/
private theorem split_homology_app (β : G ⟶ F) (K : CochainComplex C ℤ)
    [IsSplitEpi (Q.map ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K))]
    (n : ℤ) : IsSplitEpi (β.app (K.homology n)) := by
  let g := (NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K
  have : IsSplitEpi (ShortComplex.homologyMap ((K.sc n).mapNatTrans β)) :=
    split_homologyMap g n
  change IsSplitEpi (β.app (K.sc n).homology)
  rw [NatTrans.app_homology β (K.sc n)]
  infer_instance

/-- A pointwise short exact sequence of exact functors with outer terms
isomorphic to the identity splits on the homology of any rigid object. -/
theorem split_on_homology (α : F ⟶ G) (β : G ⟶ F) (e : F ≅ 𝟭 C)
    (w : ∀ A, α.app A ≫ β.app A = 0)
    (hs : ∀ A, (ShortComplex.mk _ _ (w A)).ShortExact)
    (P : DerivedCategory C) (hP : Subsingleton (P ⟶ P⟦(1 : ℤ)⟧)) (n : ℤ) :
    IsSplitEpi (β.app ((homologyFunctor C n).obj P)) := by
  let K := Q.objPreimage P
  let a := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K
  let b := (NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K
  have hab : a ≫ b = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    exact w (K.X i)
  let S := ShortComplex.mk a b hab
  have hS : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact S fun i ↦ hs (K.X i)
  let eK : S.X₁ ≅ K := (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).app K
  let eP : Q.obj S.X₁ ≅ P := Q.mapIso eK ≪≫ Q.objObjPreimageIso P
  have hz : Subsingleton (Q.obj S.X₁ ⟶ (Q.obj S.X₁)⟦(1 : ℤ)⟧) :=
    (Iso.homCongr eP ((shiftFunctor _ (1 : ℤ)).mapIso eP)).injective.subsingleton
  let T := triangleOfSES hS
  have hδ : T.mor₃ = 0 := hz.elim _ _
  obtain ⟨s, h⟩ := T.coyoneda_exact₃ (triangleOfSES_distinguished hS) (𝟙 T.obj₃)
    (by rw [hδ, comp_zero])
  have : IsSplitEpi (Q.map b) := IsSplitEpi.mk' ⟨s, h.symm⟩
  have := split_homology_app β K n
  let d : K.homology n ≅ (homologyFunctor C n).obj P :=
    (homologyFunctorFactors C n).symm.app K ≪≫ (homologyFunctor C n).mapIso (Q.objObjPreimageIso P)
  exact split_congr (β.app (K.homology n)) _ (G.mapIso d) (F.mapIso d)
    (β.naturality d.hom).symm

end Derived

end ExceptionalTwist

variable {X : Scheme.{0}} [HasDerivedCategory X.Modules]

/-- Infinitesimal rigidity splits the twist of each homology sheaf, even
when the original object has several nonzero cohomology sheaves. -/
theorem rigidTwist_split (P : DerivedCategory X.Modules)
    (hP : Subsingleton (P ⟶ P⟦(1 : ℤ)⟧)) (V : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ V.obj) (b : V.obj ⟶ 𝟙_ X.Modules) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact) (n : ℤ) :
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj P
    IsSplitEpi ((tensorRight M).map b ≫ (λ_ M).hom) := by
  let M := (DerivedCategory.homologyFunctor X.Modules n).obj P
  have : (tensorLeft V.obj).PreservesHomology := ExceptionalTwist.tensor_preservesHomology V
  have : (tensorLeft (𝟙_ X.Modules)).PreservesHomology :=
    ExceptionalTwist.tensor_preservesHomology (𝟙_ (FiniteLocallyFreeSheaf X))
  have ht : IsSplitEpi ((tensorRight M).map b) :=
    ExceptionalTwist.split_on_homology
      (F := tensorLeft (𝟙_ X.Modules)) (G := tensorLeft V.obj)
      ((tensoringLeft X.Modules).map a) ((tensoringLeft X.Modules).map b)
      (leftUnitorNatIso X.Modules)
      (fun N ↦ ((ShortComplex.mk a b w).map (tensorRight N)).zero)
      (ExceptionalTwist.shortExact_tensor V a b w hs) P hP n
  exact inferInstanceAs (IsSplitEpi ((tensorRight M).map b ≫ (λ_ M).hom))

/-- The self-extension of the structure sheaf acts trivially on each
cohomology sheaf of an exceptional bounded coherent object. -/
theorem exceptionalTwist_split [Linear ℂ X.Modules] (Q : CoherentDerived X)
    (hQ : IsExceptional ℂ Q) (V : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ V.obj) (b : V.obj ⟶ 𝟙_ X.Modules) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact) (n : ℤ) :
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
    IsSplitEpi ((tensorRight M).map b ≫ (λ_ M).hom) := by
  have h := exceptional_obj ℂ (coherentDerivedInclusion X)
    (boundedCoherentProperty X).fullyFaithfulι hQ
  exact rigidTwist_split Q.obj (h.2 1 (by decide)) V a b w hs n

/-- A splitting of the whole sequence with the unit factors retained. -/
theorem exceptionalTwist_splitting [Linear ℂ X.Modules] (Q : CoherentDerived X)
    (hQ : IsExceptional ℂ Q) (V : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ V.obj) (b : V.obj ⟶ 𝟙_ X.Modules) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact) (n : ℤ) :
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
    Nonempty ((ShortComplex.mk a b w).map (tensorRight M)).Splitting := by
  let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q.obj
  let S := (ShortComplex.mk a b w).map (tensorRight M)
  have hS : S.ShortExact := ExceptionalTwist.shortExact_tensor V a b w hs M
  have : IsSplitEpi (S.g ≫ (λ_ M).hom) := exceptionalTwist_split Q hQ V a b w hs n
  refine ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact
    ((λ_ M).hom ≫ section_ (S.g ≫ (λ_ M).hom)) ?_ hS.mono_f⟩
  rw [← cancel_mono (λ_ M).hom, Category.assoc, Category.assoc,
    IsSplitEpi.id, Category.comp_id, Category.id_comp]

end DKInequality