module

public import DKInequality.FourfoldCenterCohomology
public import DKInequality.FourfoldProductVertex
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Affine covers of punctured powers of the elliptic curve. The sections
are the coefficients of the product of the pencils Y + T Z on the factors. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => Spec (CommRingCat.of ℂ)

private theorem test_section {X : Scheme} {L : InvertibleSheaf X} (x : X) :
    ∃ I : X.IdealSheafData, ∀ s : LineSection L, x ∈ lineSectionOpen s ↔
      (Scheme.Modules.pullback I.subschemeι).map s ≠ 0 := by
  let Z : TopologicalSpace.Closeds X := ⟨closure {x}, isClosed_closure⟩
  let I := vanishingIdeal Z
  refine ⟨I, fun s ↦ ?_⟩
  rw [lineSectionOpen_eq_support_compl]
  change x ∉ (sectionZeroIdeal L s).support ↔ _
  apply not_congr
  rw [← sectionZeroIdeal_comap_eq_bot_iff, ← le_bot_iff, ← le_map_iff_comap_le,
    map_bot, ker_subschemeι, ← le_support_iff_le_vanishingIdeal]
  exact ⟨fun h ↦ closure_minimal (Set.singleton_subset_iff.mpr h)
    (sectionZeroIdeal L s).support.isClosed,
    fun h ↦ h (subset_closure (Set.mem_singleton x))⟩

private theorem sum_open {X : Scheme} {L : InvertibleSheaf X}
    (x : X) (k : ℕ) (s : ℕ → LineSection L) :
    (∀ i ≤ k, x ∉ lineSectionOpen (s i)) →
    x ∉ lineSectionOpen (∑ i ∈ Finset.range (k + 1), s i) := by
  obtain ⟨I, hI⟩ := test_section (L := L) x
  simp only [hI, not_ne_iff]
  intro h
  rw [Functor.map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem sum_open_unique {X : Scheme} {L : InvertibleSheaf X}
    (x : X) (k : ℕ) (s : ℕ → LineSection L) (i : ℕ) (hi : i ≤ k)
    (hs : x ∈ lineSectionOpen (s i))
    (ht : ∀ j ≤ k, j ≠ i → x ∉ lineSectionOpen (s j)) :
    x ∈ lineSectionOpen (∑ j ∈ Finset.range (k + 1), s j) := by
  obtain ⟨I, hI⟩ := test_section (L := L) x
  simp only [hI, not_ne_iff] at hs ht ⊢
  rw [Functor.map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    (fun j hj ↦ ht j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))]
  exact hs

/-- Sections indexed by degree, with a unique point where only the constant
coefficient survives. The degree of the highest surviving term is recorded by d. -/
def PunctureSections (A : AbelianVariety ℂ) (L : InvertibleSheaf A.toScheme) (n : ℕ) : Prop :=
  ∃ (z : K ⟶ A.toScheme) (s : ℕ → LineSection L) (d : A.toScheme → ℕ),
    z ≫ A.toOver.hom = 𝟙 K ∧ ∀ x, d x ≤ n ∧ (d x = 0 ↔ x ∈ Set.range z) ∧
      x ∈ lineSectionOpen (s (d x)) ∧ ∀ k, d x < k → x ∉ lineSectionOpen (s k)

private abbrev C := baseWeierstrassCurve.toProjective

private def pencilCoord (i : Fin 3) : LineSection cubicHyperplane :=
  cubicHyperplane.obj.unitHomEquivTop.symm
    (Proj.toTwistingSheaf C.grading (rfl : (1 : ℤ) = 1) ⊤ ⟨C.coord i, C.coord_mem_grading i⟩)

private theorem pencilCoord_open (i : Fin 3) :
    lineSectionOpen (pencilCoord i) = Proj.basicOpen C.grading (C.coord i) := by
  let c : C.grading 1 := ⟨C.coord i, C.coord_mem_grading i⟩
  have he : (pencilCoord i).app ⊤ (1 : Γ(baseWeierstrassCurve.projModel, ⊤)) =
      Proj.toTwistingSheaf C.grading (rfl : (1 : ℤ) = 1) ⊤ c :=
    (Scheme.Modules.unitHomEquivTop_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [lineSectionOpen, he]
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf C.coord C.coord_mem_grading
    (Proj.iSup_basicOpen_eq_top _ _ C.irrelevant_le_span_range_coord) 1 c

theorem elliptic_punctureSections : PunctureSections baseEllipticCurve baseEllipticHyperplane 1 := by
  classical
  let e : baseEllipticCurve.toScheme ≅ baseWeierstrassCurve.projModel :=
    eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme
  let z : K ⟶ baseEllipticCurve.toScheme := baseWeierstrassCurve.projModelZero ≫ e.inv
  let s : ℕ → LineSection baseEllipticHyperplane :=
    fun n ↦ if n = 0 then pullbackLineSection e.hom (pencilCoord 1)
      else if n = 1 then pullbackLineSection e.hom (pencilCoord 2) else 0
  refine ⟨z, s, fun x ↦ if x ∈ Set.range z then 0 else 1, ?_, ?_⟩
  · have he : e.hom ≫ baseWeierstrassCurve.projModelOver = baseEllipticCurve.toOver.hom := by
      have h := Over.w (eqToHom baseWeierstrassCurve.toAbelianVariety_toOver)
      rw [Over.eqToHom_left] at h
      exact h
    unfold z
    rw [← he, Category.assoc, e.inv_hom_id_assoc,
      baseWeierstrassCurve.projModelZero_projModelOver]
  intro x
  have hZ : x ∈ Set.range z ↔ e.hom x ∉ Proj.basicOpen C.grading (C.coord 2) := by
    rw [← baseWeierstrassCurve.mem_range_projModelZero_iff]
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q, by rw [← Scheme.Hom.comp_apply, show z ≫ e.hom = baseWeierstrassCurve.projModelZero by simp [z]]⟩
    · rintro ⟨q,hq⟩
      exact ⟨q, by change e.inv (baseWeierstrassCurve.projModelZero q) = _
                   rw [hq, ← Scheme.Hom.comp_apply, e.hom_inv_id]
                   rfl⟩
  have h₂ (k : ℕ) (hk : 1 < k) : x ∉ lineSectionOpen (s k) := by
    rw [show s k = 0 by simp [s, show k ≠ 0 by omega, show k ≠ 1 by omega],
      lineSectionOpen_eq_support_compl, sectionZeroIdeal_zero, support_bot]
    exact fun h ↦ h trivial
  dsimp only
  by_cases hx : x ∈ Set.range z
  · rw [ite_eq_left hx]
    refine ⟨by decide, iff_of_true rfl hx, ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := hx
      rw [show s 0 = pullbackLineSection e.hom (pencilCoord 1) by simp [s], lineSectionOpen_pullback, pencilCoord_open]
      change e.hom (z q) ∈ Proj.basicOpen C.grading (C.coord 1)
      rw [← Scheme.Hom.comp_apply, show z ≫ e.hom = baseWeierstrassCurve.projModelZero by simp [z]]
      exact (baseWeierstrassCurve.projModelZero_mem_basicOpen_iff q 1).mpr rfl
    · intro k hk
      by_cases h : k = 1
      · subst k
        rw [show s 1 = pullbackLineSection e.hom (pencilCoord 2) by simp [s],
          lineSectionOpen_pullback, pencilCoord_open]
        exact hZ.mp hx
      exact h₂ k (by omega)
  rw [ite_eq_right hx]
  refine ⟨le_rfl, iff_of_false (by decide) hx, ?_, h₂⟩
  rw [show s 1 = pullbackLineSection e.hom (pencilCoord 2) by simp [s],
    lineSectionOpen_pullback, pencilCoord_open]
  exact not_not.mp (mt hZ.mpr hx)

variable (A B : AbelianVariety ℂ)

private theorem pair_range {u : K ⟶ A.toScheme} {v : K ⟶ B.toScheme}
    (hu : u ≫ A.toOver.hom = 𝟙 K) (hv : v ≫ B.toOver.hom = 𝟙 K) :
    ∃ w : K ⟶ (A.prod B).toScheme, w ≫ (A.prod B).toOver.hom = 𝟙 K ∧
      ∀ x, x ∈ Set.range w ↔ prodSectionFst A B x ∈ Set.range u ∧
        prodSectionSnd A B x ∈ Set.range v := by
  let a := A.toOver.hom
  let b := B.toOver.hom
  let e := eqToIso (AbelianVariety.prod_toScheme A B)
  let m := pullback.map (𝟙 K) (𝟙 K) a b u v (𝟙 _) (by simpa using hu.symm)
    (by simpa using hv.symm)
  let t := pullback.fst (𝟙 K) (𝟙 K)
  let w := inv t ≫ m ≫ e.inv
  refine ⟨w, ?_, ?_⟩
  · have h : e.hom ≫ pullback.fst a b ≫ a = (A.prod B).toOver.hom := by
      have hh := Over.w (eqToHom (AbelianVariety.prod_toOver A B))
      rw [Over.eqToHom_left, Over.tensorObj_hom] at hh
      exact hh
    rw [← h]
    have hm : m ≫ pullback.fst a b ≫ a = t := by simp [m, t, a, hu]
    simp only [w, Category.assoc, e.inv_hom_id_assoc, hm, IsIso.inv_hom_id]
  intro x
  have hm := Scheme.Pullback.range_map (𝟙 K) (𝟙 K) a b u v (𝟙 _) (by simpa using hu.symm)
    (by simpa using hv.symm)
  change _ ↔ e.hom x ∈ (pullback.fst a b ⁻¹' Set.range u ∩ pullback.snd a b ⁻¹' Set.range v)
  rw [← hm]
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨inv t q, ?_⟩
    change m (inv t q) = e.hom (e.inv (m (inv t q)))
    rw [← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id]
    rfl
  · rintro ⟨q,hq⟩
    refine ⟨t q, ?_⟩
    change e.inv (m (inv t (t q))) = _
    change m q = e.hom x at hq
    rw [← Scheme.Hom.comp_apply t (inv t), IsIso.hom_inv_id]
    change e.inv (m q) = _
    rw [hq,
      ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl

theorem PunctureSections.prod {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    {n m : ℕ} (hL : PunctureSections A L n) (hM : PunctureSections B M m) :
    PunctureSections (A.prod B) (prodHyperplane A B L M) (n + m) := by
  obtain ⟨u, s, a, hu, hs⟩ := hL
  obtain ⟨v, t, b, hv, ht⟩ := hM
  obtain ⟨w, hw, h⟩ := pair_range A B hu hv
  let r (k i : ℕ) : LineSection (prodHyperplane A B L M) := prodSection A B (s i) (t (k - i))
  refine ⟨w, fun k ↦ ∑ i ∈ Finset.range (k + 1), r k i,
    fun x ↦ a (prodSectionFst A B x) + b (prodSectionSnd A B x), hw, fun x ↦ ?_⟩
  let y := prodSectionFst A B x
  let z := prodSectionSnd A B x
  obtain ⟨ha, hya, hy, hsy⟩ := hs y
  obtain ⟨hb, hzb, hz, htz⟩ := ht z
  have hr (k i : ℕ) : x ∈ lineSectionOpen (r k i) ↔
      y ∈ lineSectionOpen (s i) ∧ z ∈ lineSectionOpen (t (k-i)) := by
    dsimp only [r]
    rw [prodSection, lineSectionOpen_tensor, lineSectionOpen_pullback, lineSectionOpen_pullback]
    rfl
  have hp (k i : ℕ) (hx : x ∈ lineSectionOpen (r k i)) : i ≤ a y ∧ k - i ≤ b z :=
    ⟨le_of_not_gt fun hi ↦ hsy i hi ((hr k i).mp hx).1,
      le_of_not_gt fun hi ↦ htz _ hi ((hr k i).mp hx).2⟩
  refine ⟨Nat.add_le_add ha hb, (Nat.add_eq_zero_iff.trans (and_congr hya hzb)).trans (h x).symm,
    sum_open_unique x (a y + b z) _ (a y) (by omega) ?_ ?_, ?_⟩
  · rw [hr, Nat.add_sub_cancel_left]
    exact ⟨hy, hz⟩
  · intro j _ hj hx
    have := hp (a y + b z) j hx
    omega
  · intro k hk
    change a y + b z < k at hk
    apply sum_open
    intro j _ hx
    have := hp k j hx
    omega

theorem sixfold_punctureSections : PunctureSections fourfoldAbelianBase fourfoldHyperplane 6 := by
  have h := elliptic_punctureSections
  have h₂ := h.prod _ _ h
  have h₃ : PunctureSections threefoldAbelianBase threefoldHyperplane 3 := h₂.prod _ _ h
  exact h₃.prod _ _ h₃

open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

private theorem translate_to {z : K ⟶ A.toScheme} (hz : z ≫ A.toOver.hom = 𝟙 K)
    (x : A.toScheme) (hx : IsClosed ({x} : Set A.toScheme)) :
    ∃ t : A.toScheme ⟶ A.toScheme, IsIso t ∧ ∀ y, t y ∈ Set.range z ↔ y = x := by
  obtain ⟨p, hp, hpx⟩ := hx.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom (Set.singleton_nonempty x)
  let u : 𝟙_ (Over K) ⟶ A.toOver := Over.homMk p hp
  let v : 𝟙_ (Over K) ⟶ A.toOver := Over.homMk z hz
  let e := TauCeti.leftTranslation (v / u)
  let t := e.hom.left
  have h : u ≫ e.hom = v := by
    unfold e
    rw [TauCeti.comp_leftTranslation_hom, toUnit_unit, Category.id_comp,
      div_mul_cancel]
  have ht : p ≫ t = z := congrArg (fun f : 𝟙_ (Over K) ⟶ A.toOver ↦ f.left) h
  have htx : t x = z (IsLocalRing.closedPoint ℂ) := by
    rw [← show p (IsLocalRing.closedPoint ℂ) = x from hpx, ← Scheme.Hom.comp_apply, ht]
  refine ⟨t, inferInstance, fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q,hq⟩
    apply t.isClosedEmbedding.injective
    rw [← hq, htx, Subsingleton.elim q (IsLocalRing.closedPoint ℂ)]
  · rintro rfl
    exact ⟨_, htx.symm⟩

theorem PunctureSections.affine_cover {L : InvertibleSheaf A.toScheme} {n : ℕ}
    (h : PunctureSections A L n) (hL : HasAffineNonvanishingCover L)
    (x : A.toScheme) (hx : IsClosed ({x} : Set A.toScheme)) :
    ∃ U : Fin n → A.toScheme.Opens, (∀ i, IsAffineOpen (U i)) ∧
      Finset.univ.sup U = (⟨{x}, hx⟩ : TopologicalSpace.Closeds A.toScheme).compl := by
  obtain ⟨z, s, d, hz, hs⟩ := h
  obtain ⟨t, ht, htx⟩ := translate_to A hz x hx
  let U := fun i : Fin n ↦ t ⁻¹ᵁ lineSectionOpen (s (i.val + 1))
  refine ⟨U, fun i ↦ ?_, ?_⟩
  · have ha : IsAffineOpen (lineSectionOpen (s (i.val + 1))) :=
      affine_nonvanishing_of_proper A.toOver.hom hL _
    exact ha.preimage t
  rw [Finset.sup_univ_eq_iSup]
  ext y
  change y ∈ iSup U ↔ y ≠ x
  rw [TopologicalSpace.Opens.mem_iSup]
  change (∃ i : Fin n, t y ∈ lineSectionOpen (s (i.val + 1))) ↔ y ≠ x
  obtain ⟨hd, hd₀, hm, hgt⟩ := hs (t y)
  rw [ne_eq, ← htx y, ← hd₀]
  constructor
  · rintro ⟨i,hi⟩ he
    exact hgt _ (by omega : d (t y) < i.val + 1) hi
  · intro hn
    refine ⟨⟨d (t y) - 1, by omega⟩, ?_⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d (t y))]

/-- Deleting any closed point of the sixfold kills degree-six cohomology of
every quasi-coherent sheaf, by a cover by six affine opens. -/
theorem sixfold_puncture_vanishing (M : fourfoldAbelianBase.toScheme.Modules) [M.IsQuasicoherent] :
    PunctureVanishing M 6 := by
  have : fourfoldAbelianBase.toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from fourfoldAbelianBase.toOver.hom]; infer_instance⟩
  intro x hx
  obtain ⟨U, hU, h⟩ := sixfold_punctureSections.affine_cover _ fourfoldHyperplane_hasAffineNonvanishingCover x hx
  rw [← h]
  refine subsingleton_cohomologyOn_sup_of_card_le M Finset.univ_nonempty U ?_ 6 (by simp)
  intro t _ ht i
  have hW : IsAffineOpen (t.inf U) := by
    rw [Finset.inf_eq_iInf]
    exact IsAffineOpen.biInf _ t.finite_toSet ht fun j _ ↦ hU j
  exact subsingleton_cohomologyOn_succ_of_isAffineOpen M hW i

theorem abelian_center_connected_of_top_cohomology (f : SectionMatrix fourfoldHyperplane)
    (M : fourfoldAbelianBase.toScheme.Modules) [M.IsQuasicoherent]
    (hX : Nontrivial (Cohomology M 6)) :
    ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom f).subscheme :=
  abelian_center_connected_of_puncture f M (sixfold_puncture_vanishing M) hX

end DKInequality.ProjectiveFourfold
