module

public import DKInequality.AbelianBases
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.Topology.KrullDimension.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Translation of disjoint divisors in an abelian threefold. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry MonObj

public section
noncomputable section
namespace DKInequality.AbelianDivisor

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
local notation "C" => Over K

variable {X Y G : C} [GrpObj G]

/-- Difference of the two families of group points. -/
@[expose] def difference (i : X ⟶ G) (j : Y ⟶ G) : X ⊗ Y ⟶ G :=
  (fst X Y ≫ i) / (snd X Y ≫ j)

theorem difference_apply (i : X ⟶ G) (j : Y ⟶ G) (x : 𝟙_ C ⟶ X) (y : 𝟙_ C ⟶ Y) :
    lift x y ≫ difference i j = (x ≫ i) / (y ≫ j) := by
  simp [difference, GrpObj.comp_div]

omit [GrpObj G] in theorem proper_left [IsProper X.hom] [IsSeparated G.hom] (i : X ⟶ G) : IsProper i.left := by
  have : IsProper (i.left ≫ G.hom) := i.w.symm ▸ inferInstance
  exact IsProper.of_comp i.left G.hom

omit [GrpObj G] in theorem lift_point (i : X ⟶ G) [LocallyOfFiniteType i.left] (p : 𝟙_ C ⟶ G)
    (hp : p.left pt ∈ Set.range i.left) : ∃ x : 𝟙_ C ⟶ X, x ≫ i = p := by
  obtain ⟨x, hx⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range i.left p.left).mpr hp
  have hw : x ≫ X.hom = 𝟙 _ := by
    rw [← i.w, ← Category.assoc, hx]
    exact p.w
  exact ⟨Over.homMk x hw, Over.OverMorphism.ext hx⟩

theorem mem_difference_iff (i : X ⟶ G) (j : Y ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsSeparated G.hom] (p : 𝟙_ C ⟶ G) :
    p.left pt ∈ Set.range (difference i j).left ↔
      ∃ (x : 𝟙_ C ⟶ X) (y : 𝟙_ C ⟶ Y), (x ≫ i) / (y ≫ j) = p := by
  have : IsProper (X ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := proper_left (difference i j)
  constructor
  · intro hp
    obtain ⟨z, rfl⟩ := lift_point _ _ hp
    exact ⟨z ≫ fst _ _, z ≫ snd _ _, by simp [difference, GrpObj.comp_div]⟩
  · rintro ⟨x,y,rfl⟩
    rw [← difference_apply]
    exact ⟨(lift x y).left pt, rfl⟩

theorem difference_closed (i : X ⟶ G) (j : Y ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsSeparated G.hom] :
    IsClosed (Set.range (difference i j).left) := by
  have : IsProper (X ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := proper_left (difference i j)
  exact (difference i j).left.isClosedMap.isClosed_range

theorem one_notMem_difference (i : X ⟶ G) (j : Y ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsSeparated G.hom]
    (hd : Disjoint (Set.range i.left) (Set.range j.left)) :
    (1 : 𝟙_ C ⟶ G).left pt ∉ Set.range (difference i j).left := by
  intro h
  obtain ⟨x,y,hxy⟩ := (mem_difference_iff i j 1).mp h
  have he := congrArg (fun f : 𝟙_ C ⟶ G ↦ f.left pt) (div_eq_one.mp hxy)
  exact Set.disjoint_left.mp hd (Set.mem_range_self (x.left pt)) ⟨y.left pt, he.symm⟩

/-- A proper irreducible closed subset of a threefold containing a closed
surface is that surface. -/
theorem range_eq_of_dimension {T W : Scheme} [IrreducibleSpace W]
    (i : T ⟶ W) [IsClosedImmersion i] (hT : topologicalKrullDim T = 2)
    (hW : topologicalKrullDim W = 3) {Z : Set W} (hir : IsIrreducible Z)
    (hc : IsClosed Z) (hne : Z ≠ Set.univ) (h : Set.range i ⊆ Z) :
    Set.range i = Z := by
  by_contra he
  have h₁ := hir.topologicalKrullDim_add_one_le i.isClosedEmbedding.isClosed_range
    (Set.ssubset_iff_subset_ne.mpr ⟨h, he⟩)
  rw [topologicalKrullDim_range_of_isPreimmersion, hT] at h₁
  have h₂ := hc.topologicalKrullDim_add_one_le hne
  rw [hW] at h₂
  have hbad := (add_le_add_left h₁ 1).trans h₂
  norm_num at hbad

set_option backward.isDefEq.respectTransparency false in
/-- Every translate of X by the negative of a point of Y exhausts the
difference image when X and Y are disjoint and X has codimension one. -/
theorem difference_eq_translate (i : X ⟶ G) (j : Y ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsSeparated G.hom] [IsClosedImmersion i.left]
    [IrreducibleSpace G.left] [IrreducibleSpace (X ⊗ Y).left]
    (hX : topologicalKrullDim X.left = 2) (hG : topologicalKrullDim G.left = 3)
    (hd : Disjoint (Set.range i.left) (Set.range j.left)) (y : 𝟙_ C ⟶ Y) :
    Set.range (i ≫ (TauCeti.rightTranslation (y ≫ j)⁻¹).hom).left =
      Set.range (difference i j).left := by
  have hir : IsIrreducible (Set.range (difference i j).left) :=
    by
      simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (X ⊗ Y).left).image
        (difference i j).left (difference i j).left.continuous.continuousOn
  have hne : Set.range (difference i j).left ≠ Set.univ :=
    fun he ↦ one_notMem_difference i j hd (he.symm ▸ Set.mem_univ _)
  have : IsClosedImmersion (i ≫ (TauCeti.rightTranslation (y ≫ j)⁻¹).hom).left := by
    rw [Over.comp_left]
    infer_instance
  apply range_eq_of_dimension _ hX hG hir (difference_closed i j) hne
  have hm : i ≫ (TauCeti.rightTranslation (y ≫ j)⁻¹).hom =
      lift (𝟙 X) (toUnit X ≫ y) ≫ difference i j := by
    simp [difference, TauCeti.comp_rightTranslation_hom, MonObj.comp_mul,
      GrpObj.comp_inv, div_eq_mul_inv]
  rw [hm]
  rintro _ ⟨x,rfl⟩
  exact ⟨(lift (𝟙 X) (toUnit X ≫ y)).left x, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- If X and Y are disjoint, every difference of two points of Y lies
in a single translate of X. -/
theorem self_difference_mem_translate [IsCommMonObj G] (i : X ⟶ G) (j : Y ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsSeparated G.hom] [IsClosedImmersion i.left]
    [IrreducibleSpace G.left] [IrreducibleSpace (X ⊗ Y).left]
    (hX : topologicalKrullDim X.left = 2) (hG : topologicalKrullDim G.left = 3)
    (hd : Disjoint (Set.range i.left) (Set.range j.left)) (x : 𝟙_ C ⟶ X)
    (p : 𝟙_ C ⟶ G) (hp : p.left pt ∈ Set.range (difference j j).left) :
    p.left pt ∈ Set.range (i ≫ (TauCeti.rightTranslation (x ≫ i)⁻¹).hom).left := by
  obtain ⟨y₁,y₀,rfl⟩ := (mem_difference_iff j j p).mp hp
  let t := (x ≫ i) / (y₀ ≫ j)
  have ht : t.left pt ∈ Set.range (difference i j).left :=
    (mem_difference_iff i j t).mpr ⟨x,y₀,rfl⟩
  rw [← difference_eq_translate i j hX hG hd y₁] at ht
  let l := i ≫ (TauCeti.rightTranslation (y₁ ≫ j)⁻¹).hom
  have := proper_left l
  obtain ⟨w, hw⟩ := lift_point l t ht
  have hw' : (w ≫ i) / (y₁ ≫ j) = (x ≫ i) / (y₀ ≫ j) := by
    unfold l t at hw
    rw [← Category.assoc, TauCeti.comp_rightTranslation_hom,
      toUnit_unit, Category.id_comp, ← div_eq_mul_inv] at hw
    exact hw
  have he : w ≫ (i ≫ (TauCeti.rightTranslation (x ≫ i)⁻¹).hom) = (y₁ ≫ j) / (y₀ ≫ j) := by
    rw [← Category.assoc, TauCeti.comp_rightTranslation_hom, toUnit_unit, Category.id_comp,
      ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    rw [div_eq_div_iff_mul_eq_mul] at hw'
    exact hw'.trans (mul_comm _ _)
  rw [← he]
  exact ⟨w.left pt, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A translate of Y avoids both Y and a disjoint proper family Z which
contains a surface X. This is the key use of the abelian group law. -/
theorem exists_avoiding_translation {Z : C} [IsCommMonObj G]
    (i : X ⟶ G) (j : Y ⟶ G) (k : Z ⟶ G)
    [IsProper X.hom] [IsProper Y.hom] [IsProper Z.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType G.hom] [IsClosedImmersion i.left]
    [IrreducibleSpace G.left] [IrreducibleSpace (X ⊗ Y).left]
    (hX : topologicalKrullDim X.left = 2) (hG : topologicalKrullDim G.left = 3)
    (hd : Disjoint (Set.range i.left) (Set.range j.left))
    (hd' : Disjoint (Set.range k.left) (Set.range j.left))
    (x : 𝟙_ C ⟶ X) :
    ∃ p : 𝟙_ C ⟶ G, ∀ y : 𝟙_ C ⟶ Y,
      ((y ≫ j) ≫ (TauCeti.leftTranslation p).hom).left pt ∉
        Set.range j.left ∪ Set.range k.left := by
  let l := i ≫ (TauCeti.rightTranslation (x ≫ i)⁻¹).hom
  have : IsClosedImmersion l.left := by unfold l; rw [Over.comp_left]; infer_instance
  let D := Set.range l.left ∪ Set.range (difference k j).left
  have hD : IsClosed D := l.left.isClosedEmbedding.isClosed_range.union (difference_closed k j)
  have hn : Dᶜ.Nonempty := by
    by_contra! h
    have hsub : Set.univ ⊆ D := Set.univ_subset_iff.mpr (compl_eq_bot.mp h)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ G.left).2 _ _
      l.left.isClosedEmbedding.isClosed_range (difference_closed k j) hsub with h₁ | h₂
    · have he := topologicalKrullDim_range_of_isPreimmersion l.left
      rw [Set.univ_subset_iff.mp h₁, (Homeomorph.Set.univ G.left).isHomeomorph.topologicalKrullDim_eq, hG, hX] at he
      norm_num at he
    · exact one_notMem_difference k j hd' (h₂ (Set.mem_univ _))
  obtain ⟨t, ht, hp⟩ := hD.isOpen_compl.isLocallyClosed.exists_rationalPoint_mem G.hom hn
  let p : 𝟙_ C ⟶ G := Over.homMk t ht
  refine ⟨p, fun y hy ↦ ?_⟩
  have hj : IsProper j.left := proper_left j
  have hk : IsProper k.left := proper_left k
  rw [TauCeti.comp_leftTranslation_hom, toUnit_unit, Category.id_comp] at hy
  apply hp
  rcases hy with h | h
  · obtain ⟨w, hw⟩ := lift_point j _ h
    exact Or.inl (self_difference_mem_translate i j hX hG hd x p
      ((mem_difference_iff j j p).mpr ⟨w,y,div_eq_iff_eq_mul.mpr hw⟩))
  · obtain ⟨w, hw⟩ := lift_point k _ h
    exact Or.inr ((mem_difference_iff k j p).mpr ⟨w,y,div_eq_iff_eq_mul.mpr hw⟩)

theorem geom_irred (X : C) [IrreducibleSpace X.left] : GeometricallyIrreducible X.hom := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨R, g, _, ⟨y, _⟩, -⟩ :=
    X.left.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  have : Nonempty (Spec R) := ⟨y⟩
  have : IrreducibleSpace (PrimeSpectrum R) := g.isOpenEmbedding.irreducibleSpace
  have : IsDominant g := ⟨g.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant g X.hom

theorem tensor_irreducible (X Y : C) [IrreducibleSpace X.left] [IrreducibleSpace Y.left]
    [Smooth X.hom] : IrreducibleSpace (X ⊗ Y).left := by
  have := geom_irred X
  rw [Over.tensorObj_left]
  exact GeometricallyIrreducible.irreducibleSpace (f := Limits.pullback.snd X.hom Y.hom)
    (Limits.pullback.snd X.hom Y.hom).isOpenMap

omit [GrpObj G] in
theorem range_avoids_of_points (i : Y ⟶ G) [LocallyOfFiniteType Y.hom]
    (Z : Set G.left) (hc : IsClosed Z)
    (h : ∀ y : 𝟙_ C ⟶ Y, (y ≫ i).left pt ∉ Z) :
    ∀ y : Y.left, i.left y ∉ Z := by
  intro y hy
  obtain ⟨p, hp, hz⟩ := (hc.preimage i.left.continuous).isLocallyClosed.exists_rationalPoint_mem
    Y.hom ⟨y,hy⟩
  exact h (Over.homMk p hp) hz

end DKInequality.AbelianDivisor