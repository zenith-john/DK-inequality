module

public import DKInequality.PlanePointBlowup
public import DKInequality.ThreefoldPointParameters
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-! Étale locality for the blowup of a rational point on a smooth surface. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Polynomial

public section
namespace DKInequality

noncomputable section
universe u

private theorem etale_section_isOpenImmersion {X S : Scheme.{u}} (p : X ⟶ S)
    [Etale p] (e : S ⟶ X) (h : e ≫ p = 𝟙 S) : IsOpenImmersion e := by
  have : Etale (e ≫ p) := h ▸ (inferInstance : Etale (𝟙 S))
  have : Etale e := Etale.of_comp e p
  have : Mono e := mono_of_mono_fac h
  exact IsOpenImmersion.of_etale_of_universallyInjective e

/-- In an étale chart, a specified section of a closed fiber can be isolated
by an open neighborhood in the source. On this neighborhood the inverse
image of the closed immersion is the specified section as a scheme. -/
theorem exists_open_isolating_etale_section {X Y S : Scheme.{u}} (g : X ⟶ Y)
    [Etale g] (c : S ⟶ Y) [IsClosedImmersion c] (o : S ⟶ X)
    [IsClosedImmersion o] (h : o ≫ g = c) :
    ∃ U : X.Opens, Set.range o ⊆ (U : Set X) ∧
      c.ker.comap (U.ι ≫ g) = o.ker.comap U.ι := by
  let F := pullback g c
  let π := pullback.fst g c
  let p := pullback.snd g c
  let s : S ⟶ F := pullback.lift o (𝟙 _) (h.trans (Category.id_comp _).symm)
  have hs : s ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hsπ : s ≫ π = o := pullback.lift_fst _ _ _
  have : IsOpenImmersion s := etale_section_isOpenImmersion p s hs
  let U : X.Opens := ⟨(π '' (s.opensRange : Set F)ᶜ)ᶜ,
    (π.isClosedEmbedding.isClosedMap _ s.opensRange.isOpen.isClosed_compl).isOpen_compl⟩
  have hU : Set.range o ⊆ (U : Set X) := by
    rintro _ ⟨x, rfl⟩
    rintro ⟨y, hy, heq⟩
    have hxy : y = s x := π.isClosedEmbedding.injective
      (heq.trans (congrArg (fun t : S ⟶ X => t x) hsπ).symm)
    exact hy (hxy ▸ Set.mem_range_self x)
  have hRange : Set.range o ⊆ Set.range U.ι := by simpa only [Scheme.Opens.range_ι] using hU
  let t := IsOpenImmersion.lift U.ι o hRange
  have ht : t ≫ U.ι = o := IsOpenImmersion.lift_fac U.ι o hRange
  let g' := U.ι ≫ g
  have ht' : t ≫ g' = c := by rw [← Category.assoc, ht, h]
  let s' := pullback.lift (f := g') (g := c) t (𝟙 _) (ht'.trans (Category.id_comp _).symm)
  let π' := pullback.fst g' c
  have hs' : s' ≫ pullback.snd g' c = 𝟙 _ := pullback.lift_snd _ _ _
  have hs'π : s' ≫ π' = t := pullback.lift_fst _ _ _
  have : IsOpenImmersion s' := etale_section_isOpenImmersion _ _ hs'
  let v : pullback g' c ⟶ F := pullback.lift (π' ≫ U.ι) (pullback.snd g' c)
    ((Category.assoc _ _ _).trans pullback.condition)
  have hv : v ≫ π = π' ≫ U.ι := pullback.lift_fst _ _ _
  have hsv' : Surjective s' := by
    constructor
    intro y
    have hyv : v y ∈ s.opensRange := by
      by_contra hy
      have hpoint : π (v y) = U.ι (π' y) := congrArg (fun f => f y) hv
      exact (π' y).property ⟨v y, hy, hpoint⟩
    obtain ⟨x, hx⟩ := hyv
    refine ⟨x, π'.isClosedEmbedding.injective (U.ι.isOpenEmbedding.injective ?_)⟩
    have hleft : U.ι (π' (s' x)) = o x :=
      congrArg (fun f : S ⟶ X => f x) ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ U.ι) hs'π).trans ht))
    have hright : π (v y) = U.ι (π' y) := congrArg (fun f => f y) hv
    rw [hleft, ← hright, ← hx]
    exact (congrArg (fun f : S ⟶ X => f x) hsπ).symm
  have : IsIso s' := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsv'⟩
  refine ⟨U, hU, ?_⟩
  have h₁ : t.ker = c.ker.comap g' := by
    rw [← hs'π, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have h₂ : t.ker = o.ker.comap U.ι := by
    have hp := IsOpenImmersion.isPullback_lift_id o U.ι hRange
    change (IsOpenImmersion.lift U.ι o hRange).ker = _
    rw [← hp.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact h₁.symm.trans h₂

variable {k : Type u} [Field k]

private theorem affinePlane_coordinates (k : Type u) [Field k] :
    ∃ e : 𝔸(ULift.{u} (Fin 2); Spec (.of k)) ≅ Spec (.of k[X][X]),
      e.hom ≫ Spec.algebraMap k k[X][X] = 𝔸(ULift.{u} (Fin 2); Spec (.of k)) ↘ Spec (.of k) := by
  let R := MvPolynomial (ULift.{u} (Fin 2)) k
  let q : R ≃ₐ[k] k[X][X] :=
    (MvPolynomial.renameEquiv k Equiv.ulift).trans (planePolynomialEquiv k)
  let e := AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of k)
  let a := Scheme.Spec.mapIso q.symm.toRingEquiv.toCommRingCatIso.op
  have ha : a.hom ≫ Spec.algebraMap k k[X][X] = Spec.algebraMap k R := by
    change Spec.map (CommRingCat.ofHom q.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k[X][X])) =
        Spec.map (CommRingCat.ofHom (algebraMap k R))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : k →+* R => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext q.symm.commutes)
  refine ⟨e ≪≫ a, ?_⟩
  rw [Iso.trans_hom, Category.assoc, ha]
  have hb : e.inv ≫ 𝔸(ULift.{u} (Fin 2); Spec (.of k)) ↘ Spec (.of k) =
      Spec.algebraMap k R := AffineSpace.SpecIso_inv_over _
  rw [← hb, Iso.hom_inv_id_assoc]

variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)

theorem threefoldPointIdeal_eq_ker : threefoldPointIdeal o = o.left.ker := by
  rw [← threefoldPointSubschemeIso_hom o, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem range_threefoldRationalPoint : Set.range o.left = {threefoldCenterPoint o} := by
  change Set.range (fun z : Spec (.of k) => o.left z) = _
  exact Set.range_eq_singleton fun z =>
    congrArg (fun z : Spec (.of k) => o.left z) (Subsingleton.elim z (IsLocalRing.closedPoint k))

theorem threefoldPointIdeal_support :
    ((threefoldPointIdeal o).support : Set S) = {threefoldCenterPoint o} := by
  have : IsClosedImmersion o.left := isClosedImmersion_of_comp_eq_id p o.left (Over.w o)
  rw [threefoldPointIdeal_eq_ker, o.left.support_ker, o.left.isClosedEmbedding.isClosed_range.closure_eq]
  exact range_threefoldRationalPoint o

/-- In a neighborhood of the rational point, the surface has étale plane
coordinates in which the origin cuts out that point scheme-theoretically. -/
theorem threefoldPoint_exists_etale_origin [SmoothOfRelativeDimension 2 p] :
    ∃ (V : S.Opens) (W : V.toScheme.Opens) (g : W.toScheme ⟶ Spec (.of k[X][X])),
      Etale g ∧
      Set.range o.left ⊆ Set.range (W.ι ≫ V.ι) ∧
      g ≫ Spec.algebraMap k k[X][X] = W.ι ≫ V.ι ≫ p ∧
      (planeOrigin k).ker.comap g = (threefoldPointIdeal o).comap (W.ι ≫ V.ι) := by
  obtain ⟨V, _, hxV, f, hf, hfOver⟩ :=
    SmoothOfRelativeDimension.exists_etale_affineSpace (f := p) 2 (threefoldCenterPoint o)
  obtain ⟨e, he⟩ := affinePlane_coordinates k
  have hV : Set.range o.left ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (Subsingleton.elim (IsLocalRing.closedPoint k) z) ▸ hxV
  let oV := IsOpenImmersion.lift V.ι o.left hV
  have hoV : oV ≫ V.ι = o.left := IsOpenImmersion.lift_fac _ _ _
  let r := oV ≫ f ≫ e.hom
  have hr : r ≫ Spec.algebraMap k k[X][X] = 𝟙 _ := by
    change (oV ≫ f ≫ e.hom) ≫ Spec.algebraMap k k[X][X] = _
    rw [Category.assoc, Category.assoc, he, hfOver, ← Category.assoc, hoV]
    exact Over.w o
  obtain ⟨t, ht, htr⟩ := exists_planeOrigin_translation k r hr
  let f' := f ≫ e.hom ≫ t.hom
  have hf' : Etale f' := inferInstance
  have hf'p : f' ≫ Spec.algebraMap k k[X][X] = V.ι ≫ p := by
    change (f ≫ e.hom ≫ t.hom) ≫ Spec.algebraMap k k[X][X] = _
    rw [Category.assoc, Category.assoc, ht, he, hfOver]
  have hoVf : oV ≫ f' = planeOrigin k := by
    change oV ≫ f ≫ e.hom ≫ t.hom = _
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans htr)
  have : IsClosedImmersion o.left := isClosedImmersion_of_comp_eq_id p o.left (Over.w o)
  have : IsClosedImmersion (oV ≫ V.ι) := hoV ▸ ‹IsClosedImmersion o.left›
  have : IsClosedImmersion oV := IsClosedImmersion.of_comp oV V.ι
  obtain ⟨W, hW, hker⟩ := exists_open_isolating_etale_section f' (planeOrigin k) oV hoVf
  refine ⟨V, W, W.ι ≫ f', inferInstance, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ : oV z ∈ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact hW (Set.mem_range_self z)
    exact ⟨w, (congrArg (fun v => V.ι v) hw).trans (congrArg (fun f => f z) hoV)⟩
  · rw [Category.assoc, hf'p]
  · rw [hker, threefoldPointIdeal_eq_ker, ← hoV]
    have hpb := IsOpenImmersion.isPullback_lift_id o.left V.ι hV
    have hJ : oV.ker = o.left.ker.comap V.ι := by
      change (IsOpenImmersion.lift V.ι o.left hV).ker = _
      rw [← hpb.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    rw [hoV, hJ, Scheme.IdealSheafData.comap_comp]

/-- Blowing up the actual rational point of a smooth surface gives a smooth
surface. The chart at the center is an étale base change of the plane blowup. -/
theorem threefoldBaseBlowup_smooth [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 2 (threefoldBaseBlowupMap o ≫ p) := by
  obtain ⟨V, W, g, hg, hcenter, hgOver, hker⟩ := threefoldPoint_exists_etale_origin o
  let j := W.ι ≫ V.ι
  let J := threefoldPointIdeal o
  let q := J.blowupToBase
  let B := J.blowup
  let a := J.blowupMap j
  let P := (planeOrigin k).ker
  have : IsOpenImmersion j := inferInstance
  have hA : SmoothOfRelativeDimension 2 ((P.comap g).blowupToBase ≫ g ≫
      Spec.algebraMap k k[X][X]) := by
    exact planeOriginIdealBlowup_baseChange_smooth k g 0
  have ha : SmoothOfRelativeDimension 2 (a ≫ q ≫ p) := by
    rw [← Category.assoc, J.blowupMap_blowupToBase j, Category.assoc]
    exact (hker ▸ hgOver ▸ hA)
  let U : S.Opens := J.support.compl
  let b := (q ⁻¹ᵁ U).ι
  have hb : SmoothOfRelativeDimension 2 (b ≫ q ≫ p) := by
    have : IsIso (q ∣_ U) := inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))
    change SmoothOfRelativeDimension 2 ((q ⁻¹ᵁ U).ι ≫ q ≫ p)
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    have : SmoothOfRelativeDimension (0 + 2) (U.ι ≫ p) := inferInstance
    change SmoothOfRelativeDimension (0 + 2) _
    infer_instance
  have hsupp : (J.support : Set S) = Set.range o.left := by
    exact (threefoldPointIdeal_support o).trans
      (range_threefoldRationalPoint o).symm
  let 𝒰 : B.OpenCover :=
    .mkOfCovers Bool
      (fun z => if z then (J.comap j).blowup else (q ⁻¹ᵁ U).toScheme)
      (fun | true => a | false => b)
      (fun y => by
        by_cases hy : q y ∈ J.support
        · refine ⟨true, ?_⟩
          change y ∈ a.opensRange
          rw [J.opensRange_blowupMap j]
          exact hcenter (hsupp ▸ hy)
        · refine ⟨false, ?_⟩
          change y ∈ b.opensRange
          rw [Scheme.Opens.opensRange_ι]
          exact hy)
      (fun | true => inferInstanceAs (IsOpenImmersion a)
           | false => inferInstanceAs (IsOpenImmersion b))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 2)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2))
  change SmoothOfRelativeDimension 2 (q ≫ p)
  exact IsZariskiLocalAtSource.of_openCover 𝒰 (fun | true => ha | false => hb)

/-- The point blowup of an integral smooth surface is a proper birational
modification. Both dense opens are the complements of the respective centers. -/
theorem threefoldBaseBlowup_modification [IsIntegral S] [SmoothOfRelativeDimension 2 p] :
    IsModification (threefoldBaseBlowupMap o) := by
  let J := threefoldPointIdeal o
  let q := J.blowupToBase
  let U : S.Opens := J.support.compl
  have := SmoothOfRelativeDimension.smooth 2 p
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsProper q := inferInstanceAs (IsProper J.blowupToBase)
  refine ⟨⟨U, ?_, ?_, inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))⟩⟩
  · apply U.isOpen.dense
    refine ⟨genericPoint S, ?_⟩
    change genericPoint S ∉ (J.support : Set S)
    rw [threefoldPointIdeal_support o]
    intro h
    have heq : genericPoint S = threefoldCenterPoint o := h
    have hdim := coheight_eq_of_isClosed_of_smoothOfRelativeDimension p (n := 2)
      (threefoldCenterPoint_isClosed o)
    rw [← heq, Order.coheight_eq_zero.mpr (Scheme.isMax_iff_eq_genericPoint.mpr rfl)] at hdim
    norm_num at hdim
  · have himm := J.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    rw [Scheme.IdealSheafData.compl_support_comap] at himm
    have : IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U).ι := himm
    have : SmoothOfRelativeDimension 2 (q ≫ p) := threefoldBaseBlowup_smooth o
    have := SmoothOfRelativeDimension.smooth 2 (q ≫ p)
    have : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian (q ≫ p)
    simpa only [DenseRange, Scheme.Opens.range_ι] using (q ⁻¹ᵁ U).ι.denseRange

/-- The actual blowup of a rational point on an integral smooth surface is integral. -/
theorem threefoldBlownUpBase_integral [IsIntegral S] [SmoothOfRelativeDimension 2 p] :
    IsIntegral (threefoldBlownUpBase o) := by
  have := threefoldBaseBlowup_modification o
  have hI : IrreducibleSpace (threefoldBlownUpBase o) :=
    (IsModification.birational (threefoldBaseBlowupMap o)).irreducibleSpace
  let q := threefoldBaseBlowupMap o ≫ p
  have : SmoothOfRelativeDimension 2 q := threefoldBaseBlowup_smooth o
  have := SmoothOfRelativeDimension.smooth 2 q
  have := q.isReduced_of_smooth
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end
end DKInequality
