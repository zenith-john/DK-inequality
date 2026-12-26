module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Finite multisections inside a closed support

An infinite closed image in an integral curve contains its generic point.
Choose a closed point of the generic fibre lying on the support. Its finite
residue degree bounds the dimension of its reduced closure by one. This
closure is proper over the curve and has finite fibres.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SupportMultisection

variable {X E : Scheme.{0}}

theorem closed_of_ne_generic [IrreducibleSpace X] (hd : topologicalKrullDim X ≤ 1)
    {p : X} (hp : p ≠ genericPoint X) : IsClosed ({p} : Set X) := by
  refine TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one ?_
    ((TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hd).mpr hp)
  intro z
  exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans hd

/-- A proper closed subset of a Noetherian integral curve is finite. -/
theorem finite_of_closed_notMem [IrreducibleSpace X] [NoetherianSpace X]
    (hd : topologicalKrullDim X ≤ 1) {s : Set X} (hs : IsClosed s)
    (hη : genericPoint X ∉ s) : s.Finite := by
  obtain ⟨S, hfin, hclosed, hirr, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [he] at hη ⊢
  refine hfin.sUnion fun Z hZ ↦ ?_
  let p := (hirr Z hZ).genericPoint
  have hp : IsGenericPoint p Z :=
    (hirr Z hZ).isGenericPoint_genericPoint_closure.trans (hclosed Z hZ).closure_eq
  have hne : p ≠ genericPoint X := fun h ↦ hη (Set.mem_sUnion_of_mem (h ▸ hp.mem) hZ)
  rw [← hp.def, (closed_of_ne_generic hd hne).closure_eq]
  exact Set.finite_singleton p

/-- The generic fibre consists of the generic point, since a proper
morphism sends closed points to closed points. The other fibres are
proper closed subsets of the source curve. -/
theorem finite_of_curve {C : Scheme.{0}} [IsIntegral C] [NoetherianSpace C]
    [IsIntegral E] (g : C ⟶ E) [IsProper g]
    (hC : topologicalKrullDim C ≤ 1) (hE : topologicalKrullDim E ≤ 1)
    (hη : g (genericPoint C) = genericPoint E)
    (hne : ¬ IsClosed ({genericPoint E} : Set E)) : IsFinite g := by
  have : LocallyQuasiFinite g := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun y ↦ ?_
    by_cases hy : y = genericPoint E
    · subst y
      refine (Set.finite_singleton (genericPoint C)).subset fun p hp ↦ ?_
      change p = genericPoint C
      by_contra h
      have hcl := g.isClosedMap _ (closed_of_ne_generic hC h)
      rw [Set.image_singleton, show g p = genericPoint E from hp] at hcl
      exact hne hcl
    · exact finite_of_closed_notMem hC ((closed_of_ne_generic hE hy).preimage g.continuous)
        (fun h ↦ hy ((show g (genericPoint C) = y from h).symm.trans hη))
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

/-- At a closed point of a fibre the residue extension over the base
point is finite. Both fibre inclusion and residue-field inclusion have
residue degree one. -/
theorem residueDegree_ne_zero_fiber (f : X ⟶ E) [LocallyOfFiniteType f]
    (y : E) {z : f.fiber y} (hz : IsClosed ({z} : Set (f.fiber y))) :
    f.residueDegree (f.fiberι y z) ≠ 0 := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have h := (f.fiberToSpecResidueField y).residueDegree_ne_zero_of_isClosed hz
  have he := congrArg (fun t : f.fiber y ⟶ E ↦ t.residueDegree z) (f.fiber_fac y)
  simp only [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks,
    one_mul, mul_one] at he
  exact he.symm ▸ h

/-- A nonempty closed part of a fibre contains a point of finite residue
degree over the given base point. -/
theorem exists_point_finite_degree (f : X ⟶ E) [LocallyOfFiniteType f]
    {s : Set X} (hs : IsClosed s) {y : E} (hy : y ∈ f '' s) :
    ∃ p ∈ s, f p = y ∧ f.residueDegree p ≠ 0 := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hne : ((f.fiberι y) ⁻¹' s).Nonempty :=
    ⟨(f.fiberHomeo y).symm ⟨p,hpy⟩, by
      change f.fiberι y _ ∈ s
      rw [f.fiberι_fiberHomeo_symm]
      exact hp⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hne
    (hs.preimage (f.fiberι y).continuous).isLocallyClosed
  refine ⟨f.fiberι y z, hz, ?_, residueDegree_ne_zero_fiber f y hzc⟩
  exact (f.fiberHomeo y z).property

/-- The dimension estimate over the ground field follows from the equality
of heights for points of finite residue degree. -/
theorem closure_dimension_le {x : X ⟶ Spec (.of ℂ)} {e : E ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType x] [LocallyOfFiniteType e]
    (f : X ⟶ E) (hf : f ≫ e = x) {p : X} (hp : f.residueDegree p ≠ 0) :
    topologicalKrullDim (closure ({p} : Set X)) ≤ topologicalKrullDim E := by
  let _ : X.Over (Spec (.of ℂ)) := ⟨x⟩
  let _ : E.Over (Spec (.of ℂ)) := ⟨e⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of ℂ)) := ‹LocallyOfFiniteType x›
  have : LocallyOfFiniteType (E ↘ Spec (.of ℂ)) := ‹LocallyOfFiniteType e›
  have : f.IsOver (Spec (.of ℂ)) := ⟨hf⟩
  rw [← TauCeti.height_eq_topologicalKrullDim_closure_singleton,
    ← height_apply_eq_height_of_residueDegree_ne_zero ℂ f hp,
    TauCeti.height_eq_topologicalKrullDim_closure_singleton]
  exact topologicalKrullDim_subspace_le E _

end SupportMultisection

open SupportMultisection

/-- A closed support with infinite image in a smooth proper integral
complex curve contains an integral finite multisection. -/
theorem exists_support_multisection {X E : Scheme.{0}}
    {x : X ⟶ Spec (.of ℂ)} {e : E ⟶ Spec (.of ℂ)}
    [IsProper x] [IsProper e] [IsIntegral E] [SmoothOfRelativeDimension 1 e]
    (f : X ⟶ E) (hf : f ≫ e = x) (s : Set X) (hs : IsClosed s) (hinf : (f '' s).Infinite) :
    ∃ (C : Scheme.{0}) (i : C ⟶ X), IsClosedImmersion i ∧ IsIntegral C ∧
      Set.range i ⊆ s ∧ Surjective (i ≫ f) ∧ IsFinite (i ≫ f) := by
  have : IsProper (f ≫ e) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f e
  have : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian e
  have : CompactSpace E := QuasiCompact.compactSpace_of_compactSpace e
  have : AlgebraicGeometry.IsNoetherian E := ⟨⟩
  have hE : topologicalKrullDim E ≤ 1 := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension e (n := 1)]
    simp
  have hη : genericPoint E ∈ f '' s := by
    by_contra h
    exact hinf (finite_of_closed_notMem hE (f.isClosedMap _ hs) h)
  have hne : ¬ IsClosed ({genericPoint E} : Set E) := fun h ↦
    hinf ((Set.finite_singleton (genericPoint E)).subset fun y _ ↦
      (genericPoint_specializes y).mem_closed h rfl)
  obtain ⟨p, hp, hfp, hd⟩ := exists_point_finite_degree f hs hη
  let I := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  let g := I.subschemeι ≫ f
  have hg : g (genericPoint I.subscheme) = genericPoint E := by
    rw [show g = I.subschemeι ≫ f from rfl, Scheme.Hom.comp_apply,
      show I.subschemeι (genericPoint I.subscheme) = p from
        subschemeι_genericPoint_vanishingIdeal_closure_singleton p, hfp]
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian I.subscheme := ⟨⟩
  have hC : topologicalKrullDim I.subscheme ≤ 1 := (closure_dimension_le f hf hd).trans hE
  refine ⟨I.subscheme, I.subschemeι, inferInstance, inferInstance, ?_, ?_,
    finite_of_curve g hC hE hg hne⟩
  · rw [range_subschemeι]
    exact closure_minimal (Set.singleton_subset_iff.mpr hp) hs
  · exact ⟨fun y ↦ (genericPoint_specializes y).mem_closed g.isClosedMap.isClosed_range
      ⟨genericPoint I.subscheme, hg⟩⟩

end DKInequality