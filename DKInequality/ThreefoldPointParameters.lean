module

public import DKInequality.ThreefoldTarget
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-! The local ring and residue field of the chosen rational point on the source surface. -/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

/-- The point of the surface at which the blowup is taken. -/
abbrev threefoldCenterPoint : S := o.left (IsLocalRing.closedPoint k)

theorem threefoldCenterPoint_isClosed : IsClosed {threefoldCenterPoint o} :=
  isClosed_singleton_of_section (Over.w o)

/-- The local ring of a smooth surface at the chosen point is regular. -/
theorem threefoldCenterPoint_isRegularLocalRing [SmoothOfRelativeDimension 2 s] :
    IsRegularLocalRing (S.presheaf.stalk (threefoldCenterPoint o)) := by
  have : Smooth s := SmoothOfRelativeDimension.smooth 2 s
  exact isRegularLocalRing_stalk_of_smooth s (threefoldCenterPoint o)

/-- The local ring at a closed point of a smooth surface has Krull dimension two. -/
theorem threefoldCenterPoint_ringKrullDim [SmoothOfRelativeDimension 2 s] :
    ringKrullDim (S.presheaf.stalk (threefoldCenterPoint o)) = 2 := by
  exact ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq s 2).mp inferInstance).2
    (threefoldCenterPoint o) (threefoldCenterPoint_isClosed o)

/-- The maximal ideal of the local ring at the blowup center has two minimal
generators. -/
theorem threefoldCenterPoint_spanFinrank [SmoothOfRelativeDimension 2 s] :
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (threefoldCenterPoint o))).spanFinrank = 2 := by
  have h := threefoldCenterPoint_isRegularLocalRing o
  exact_mod_cast h.spanFinrank_maximalIdeal.trans (threefoldCenterPoint_ringKrullDim o)

/-- The point's local ring has a regular sequence of two parameters generating
its maximal ideal. -/
theorem threefoldCenterPoint_exists_regularPair [SmoothOfRelativeDimension 2 s] :
    ∃ a b : S.presheaf.stalk (threefoldCenterPoint o),
      Ideal.span {a, b} = IsLocalRing.maximalIdeal _ ∧
      RingTheory.Sequence.IsRegular (S.presheaf.stalk (threefoldCenterPoint o)) [a, b] := by
  classical
  let R := S.presheaf.stalk (threefoldCenterPoint o)
  have : IsRegularLocalRing R := threefoldCenterPoint_isRegularLocalRing o
  obtain ⟨xs, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
  have hdim := threefoldCenterPoint_spanFinrank o
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hcard.trans hdim)
  have hspan' : Ideal.span {a,b} = IsLocalRing.maximalIdeal R := by simpa using hspan
  refine ⟨a, b, hspan', TauCeti.IsRegularLocalRing.isRegular_of_ofList_eq_maximalIdeal ?_ ?_⟩
  · change Ideal.ofList [a, b] = IsLocalRing.maximalIdeal R
    rw [show Ideal.ofList [a, b] = Ideal.span ({a, b} : Set R) by
      unfold Ideal.ofList
      congr 1
      ext z
      simp]
    exact hspan'
  · simpa only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, hdim] using
      (show 2 ≤ 2 from le_rfl)

/-- The residue field at the center is canonically the ground field via evaluation
at the rational point. -/
def threefoldCenterPointResidueFieldEquiv :
    IsLocalRing.ResidueField (S.presheaf.stalk (threefoldCenterPoint o)) ≃+* k :=
  residueFieldRingEquivOfSection (Over.w o)

theorem threefoldCenterPointResidueFieldEquiv_mk
    (a : S.presheaf.stalk (threefoldCenterPoint o)) :
    threefoldCenterPointResidueFieldEquiv o
      (IsLocalRing.residue (S.presheaf.stalk (threefoldCenterPoint o)) a) =
        Scheme.stalkClosedPointTo o.left a := by
  rw [threefoldCenterPointResidueFieldEquiv, residueFieldRingEquivOfSection_apply]
  exact ConcreteCategory.congr_hom (Scheme.residue_descResidueField
    (Scheme.stalkClosedPointTo o.left)) a

/-- The ground field homomorphism to the local ring of the surface at the center. -/
def threefoldCenterPointBaseMap :
    CommRingCat.of k ⟶ S.presheaf.stalk (threefoldCenterPoint o) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫
    S.presheaf.germ ⊤ (threefoldCenterPoint o) (TopologicalSpace.Opens.mem_top _)

theorem threefoldCenterPointBaseMap_eval :
    threefoldCenterPointBaseMap o ≫ Scheme.stalkClosedPointTo o.left = 𝟙 (CommRingCat.of k) := by
  have hs : o.left ≫ s = 𝟙 (Spec (.of k)) := Over.w o
  have h : s.appTop ≫ o.left.appTop = 𝟙 Γ(Spec (.of k), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop]
  have hg : S.presheaf.germ ⊤ (threefoldCenterPoint o) (TopologicalSpace.Opens.mem_top _) ≫
      Scheme.stalkClosedPointTo o.left = o.left.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
    exact Scheme.germ_stalkClosedPointTo _ ⊤ (TopologicalSpace.Opens.mem_top _)
  rw [threefoldCenterPointBaseMap, Category.assoc, Category.assoc, hg,
    ← Category.assoc s.appTop o.left.appTop, h, Category.id_comp, Iso.inv_hom_id]

/-- The map from the surface stalk to the ground field has the maximal ideal
as its kernel. -/
theorem threefoldCenterPoint_ker_evaluation :
    RingHom.ker (Scheme.stalkClosedPointTo o.left).hom =
      IsLocalRing.maximalIdeal (S.presheaf.stalk (threefoldCenterPoint o)) :=
  IsLocalRing.ker_eq_maximalIdeal _
    (stalkClosedPointTo_surjective_of_section (Over.w o))

/-- The point ideal is the maximal ideal at the blowup center. -/
theorem threefoldCenterPoint_stalkIdeal :
    (threefoldPointIdeal o).stalkIdeal (threefoldCenterPoint o) =
      IsLocalRing.maximalIdeal (S.presheaf.stalk (threefoldCenterPoint o)) := by
  let p : Spec (.of k) ⟶ S := o.left
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p (Over.w o)
  have hI : threefoldPointIdeal o = p.ker := by
    have hp : (threefoldPointSubschemeIso o).hom ≫ (threefoldPointIdeal o).subschemeι = p :=
      threefoldPointSubschemeIso_hom o
    rw [← hp, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_subschemeι]
  have hker : RingHom.ker (Scheme.stalkClosedPointTo p).hom =
      RingHom.ker (p.stalkMap (IsLocalRing.closedPoint k)).hom := by
    rw [Scheme.stalkClosedPointTo, CommRingCat.hom_comp]
    exact RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of k)).hom).injective
  rw [hI, ← p.ker_stalkMap_of_isClosedImmersion (IsLocalRing.closedPoint k), ← hker]
  exact threefoldCenterPoint_ker_evaluation o

/-- On every affine neighborhood of the center, the point ideal maps to the maximal
ideal under the germ map to the surface stalk. -/
theorem threefoldCenterPoint_map_pointIdeal (U : S.affineOpens)
    (hU : threefoldCenterPoint o ∈ U.val) :
    ((threefoldPointIdeal o).ideal U).map (S.presheaf.germ U.val (threefoldCenterPoint o) hU).hom =
      IsLocalRing.maximalIdeal (S.presheaf.stalk (threefoldCenterPoint o)) :=
  ((threefoldPointIdeal o).stalkIdeal_eq_map U _ hU).symm.trans (threefoldCenterPoint_stalkIdeal o)

end DKInequality
