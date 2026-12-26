module

public import DKInequality.FourfoldJetEvaluation
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import Mathlib.RingTheory.Nakayama

/-! From first jets to transverse vertices of the matrix of sections. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- A collection with the same first jets as local parameters still generates
the maximal ideal after localization. -/
theorem map_span_eq_maximalIdeal_of_same_first_jets {R S ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S] [IsNoetherianRing S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P]
    (u r : ι → R) (hu : ∀ i, u i ∈ P)
    (hgen : (Ideal.span (Set.range u)).map (algebraMap R S) = IsLocalRing.maximalIdeal S)
    (hjet : ∀ i, Ideal.Quotient.mk (P ^ 2) (r i) = Ideal.Quotient.mk (P ^ 2) (u i)) :
    (Ideal.span (Set.range r)).map (algebraMap R S) = IsLocalRing.maximalIdeal S := by
  let J := Ideal.span (Set.range r)
  have hm : P.map (algebraMap R S) = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P S
  have hr (i : ι) : r i ∈ P := by
    have h : r i - u i ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0)
      (Ideal.Quotient.eq.mp (hjet i))
    simpa using P.add_mem h (hu i)
  have huJ : Ideal.span (Set.range u) ≤ J ⊔ P ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h : u i - r i ∈ J ⊔ P ^ 2 := (show P ^ 2 ≤ J ⊔ P ^ 2 from le_sup_right)
      (Ideal.Quotient.eq.mp (hjet i).symm)
    have h' : r i ∈ J ⊔ P ^ 2 := (show J ≤ J ⊔ P ^ 2 from le_sup_left)
      (Ideal.subset_span (Set.mem_range_self i))
    simpa using (J ⊔ P ^ 2).add_mem h h'
  apply le_antisymm
  · rw [← hm]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hr))
  · apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge
    have h := Ideal.map_mono (f := algebraMap R S) huJ
    rw [hgen, Ideal.map_sup, Ideal.map_pow, hm, pow_two] at h
    exact h

variable {A : Scheme} {k : Type} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- At a point of a locally Noetherian scheme, equality with the maximal
ideal in the stalk gives the point ideal on a small affine neighborhood. -/
theorem exists_affine_of_stalkIdeal_eq_maximalIdeal [IsLocallyNoetherian A]
    (I : A.IdealSheafData) (x : A)
    (he : I.stalkIdeal x = IsLocalRing.maximalIdeal (A.presheaf.stalk x)) :
    ∃ (W : A.affineOpens) (hw : x ∈ W.val),
      I.ideal W = (W.property.primeIdealOf ⟨x, hw⟩).asIdeal := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    A.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V : A.affineOpens := ⟨U, hU⟩
  let y : V.val := ⟨x, hxU⟩
  let P := (V.property.primeIdealOf y).asIdeal
  let S := A.presheaf.stalk x
  let : Algebra Γ(A, V) S := (A.presheaf.germ V.val x hxU).hom.toAlgebra
  have : IsNoetherianRing Γ(A, V) := IsLocallyNoetherian.component_noetherian V
  have : P.IsPrime := (V.property.primeIdealOf y).isPrime
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk y
  have he' : (I.ideal V).map (algebraMap Γ(A, V) S) = IsLocalRing.maximalIdeal S :=
    (I.stalkIdeal_eq_map V x hxU).symm.trans he
  have hle : I.ideal V ≤ P := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal S P]
    exact Ideal.map_le_iff_le_comap.mp he'.le
  have hmap := (IsLocalization.AtPrime.map_eq_maximalIdeal P S).trans he'.symm
  obtain ⟨g, hg, hg'⟩ := exists_away_ideal_map_eq_of_atPrime (P := P)
    P.fg_of_isNoetherianRing hle hmap
  have hgx := (V.property.mem_basicOpen_iff_notMem_primeIdealOf y g).mpr hg
  let W : A.affineOpens := ⟨A.basicOpen g, V.property.basicOpen g⟩
  let Q := (W.property.primeIdealOf ⟨x, hgx⟩).asIdeal
  let f := (A.presheaf.map (homOfLE (A.basicOpen_le g)).op).hom
  let : Algebra Γ(A, V) Γ(A, W) := f.toAlgebra
  have : IsLocalization.Away g Γ(A, W) :=
    V.property.isLocalization_of_eq_basicOpen g (homOfLE (A.basicOpen_le g)) rfl
  have hp : Q.comap f = P := by
    simpa [f, P, y, Q, Scheme.Hom.appLE] using
      congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 A)
        V.val V.property W.val W.property (A.basicOpen_le g) hgx)
  have hq : P.map f = Q := by
    rw [← hp]
    exact IsLocalization.map_under (Submonoid.powers g) Γ(A, W) Q
  have hJ : P.map f = (I.ideal V).map f := hg' Γ(A, W)
  exact ⟨W, hgx, (I.map_ideal_basicOpen V g).symm.trans (hJ.symm.trans hq)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A single power of the polarization works uniformly. Every closed point
can be made a reduced isolated vertex by a matrix in that power. -/
theorem exists_abelian_power_with_prescribed_transverse_vertex :
    let A := fourfoldAbelianBase.toScheme
    ∃ N : ℕ, 0 < N ∧ ∀ x : A, IsClosed ({x} : Set A) →
      ∃ (f : SectionMatrix (rightPow fourfoldHyperplane N))
        (W : A.affineOpens) (hx : x ∈ W.val),
        (vertexIdeal f).ideal W = (W.property.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let A := fourfoldAbelianBase.toScheme
  have : IsLocallyNoetherian A :=
    LocallyOfFiniteType.isLocallyNoetherian fourfoldAbelianBase.toOver.hom
  obtain ⟨N, hN, h⟩ := exists_abelian_power_with_matrix_jet_interpolation
  refine ⟨N, hN, fun x hx ↦ ?_⟩
  obtain ⟨V, hxV, v, hv, hV⟩ := h x hx
  let y : V.val := ⟨x, hxV⟩
  let P := (V.property.primeIdealOf y).asIdeal
  let S := A.presheaf.stalk x
  let : Algebra Γ(A, V) S := (A.presheaf.germ V.val x hxV).hom.toAlgebra
  have : P.IsPrime := (V.property.primeIdealOf y).isPrime
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk y
  obtain ⟨u, hu, hgen⟩ := exists_abelian_affine_parameters V y hx
  obtain ⟨f, r, hr⟩ := hV (fun i j ↦ Ideal.Quotient.mk (P ^ 2) (u (i, j)))
  refine ⟨f, exists_affine_of_stalkIdeal_eq_maximalIdeal _ x ?_⟩
  rw [(vertexIdeal f).stalkIdeal_eq_map V x hxV,
    vertexIdeal_eq_span_entryCoefficients f V v hv r (fun i j ↦ (hr i j).1)]
  exact map_span_eq_maximalIdeal_of_same_first_jets P u
    (fun p ↦ r p.1 p.2) hu hgen (fun p ↦ (hr p.1 p.2).2)

set_option backward.isDefEq.respectTransparency false in
/-- A closed point at which the defining equations generate the maximal
ideal has no other support points in some open neighborhood. -/
theorem isolated_support_of_stalkIdeal_eq_maximalIdeal [IsLocallyNoetherian A]
    (I : A.IdealSheafData) (x : A) (hx : IsClosed ({x} : Set A))
    (he : I.stalkIdeal x = IsLocalRing.maximalIdeal (A.presheaf.stalk x)) :
    ∃ W : A.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ I.support → y = x := by
  obtain ⟨W, hw, hW⟩ := exists_affine_of_stalkIdeal_eq_maximalIdeal I x he
  refine ⟨W.val, hw, fun y hy hyI ↦ ?_⟩
  let Q := W.property.primeIdealOf ⟨y, hy⟩
  have hQ : Q ∈ W.property.fromSpec ⁻¹' (I.support : Set A) := by
    change W.property.fromSpec (W.property.primeIdealOf ⟨y, hy⟩) ∈ I.support
    rw [W.property.fromSpec_primeIdealOf]
    exact hyI
  rw [I.fromSpec_preimage_support W.property] at hQ
  change I.ideal W ≤ Q.asIdeal at hQ
  rw [hW] at hQ
  have heq := (W.property.primeIdealOf_isMaximal_of_isClosed ⟨x, hw⟩ hx).eq_of_le
    Q.isPrime.ne_top hQ
  exact (W.property.fromSpec_primeIdealOf ⟨y, hy⟩).symm.trans
    ((congrArg W.property.fromSpec (PrimeSpectrum.ext heq.symm)).trans
      (W.property.fromSpec_primeIdealOf ⟨x, hw⟩))

set_option backward.isDefEq.respectTransparency false in
/-- On a finite type scheme over a field it suffices to test generation
modulo the square of the maximal ideal at closed points of the zero scheme. -/
theorem finite_reduced_of_transverse_closed_points
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (I : A.IdealSheafData)
    (h : ∀ x ∈ I.support, IsClosed ({x} : Set A) →
      let M := IsLocalRing.maximalIdeal (A.presheaf.stalk x)
      M ≤ I.stalkIdeal x ⊔ M ^ 2) :
    IsFinite (I.subschemeι ≫ a) ∧ IsReduced I.subscheme := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian a
  have : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace a
  have he (x : A) (hx : x ∈ I.support) (hc : IsClosed ({x} : Set A)) :
      I.stalkIdeal x = IsLocalRing.maximalIdeal (A.presheaf.stalk x) := by
    apply le_antisymm (IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top x).mp hx))
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (IsLocalRing.ringJacobson_eq_maximalIdeal (A.presheaf.stalk x)).ge
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact h x hx hc
  have hclosed (x : A) (hx : x ∈ I.support) : IsClosed ({x} : Set A) := by
    obtain ⟨y, hy, hcy⟩ := nonempty_inter_closedPoints
      (show (closure ({x} : Set A)).Nonempty from ⟨x, subset_closure rfl⟩)
      isClosed_closure.isLocallyClosed
    have hyI : y ∈ I.support := closure_minimal (Set.singleton_subset_iff.mpr hx)
      I.support.isClosed hy
    obtain ⟨U, hu, hU⟩ := isolated_support_of_stalkIdeal_eq_maximalIdeal I y hcy (he y hyI hcy)
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.mp hy U U.isOpen hu
    have hxU : x ∈ U := Set.mem_singleton_iff.mp hz ▸ hzU
    rw [hU x hxU hx]
    exact hcy
  constructor
  · have : DiscreteTopology I.subscheme := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro z
      have hz : I.subschemeι z ∈ (I.support : Set A) := by
        rw [← I.range_subschemeι]
        exact Set.mem_range_self z
      have hc := hclosed _ hz
      obtain ⟨U, hu, hU⟩ :=
        isolated_support_of_stalkIdeal_eq_maximalIdeal I _ hc (he _ hz hc)
      have hpre : I.subschemeι ⁻¹' (U : Set A) = {z} := by
        ext w
        refine ⟨fun hw ↦ I.subschemeι.isClosedEmbedding.injective (hU _ hw ?_),
          fun hw ↦ by rwa [Set.mem_singleton_iff.mp hw]⟩
        change I.subschemeι w ∈ (I.support : Set A)
        rw [← I.range_subschemeι]
        exact Set.mem_range_self w
      rw [← hpre]
      exact U.isOpen.preimage I.subschemeι.continuous
    have : CompactSpace I.subscheme :=
      QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ a)
    have : Finite I.subscheme := finite_of_compact_of_discrete
    have : LocallyQuasiFinite (I.subschemeι ≫ a) :=
      LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
    exact IsFinite.of_locallyQuasiFinite _
  · apply I.isReduced_subscheme_iff_isRadical_ideal.mpr
    intro V
    apply Ideal.radical_eq_iff.mp
    apply V.property.ideal_ext_iff.mpr
    intro x hxV
    rw [I.map_radical_ideal_germ V x hxV, ← I.stalkIdeal_eq_map V x hxV]
    by_cases hx : x ∈ I.support
    · rw [he x hx (hclosed x hx)]
      exact Ideal.IsPrime.radical inferInstance
    · rw [I.mem_support_iff_stalkIdeal_ne_top, not_ne_iff] at hx
      rw [hx, Ideal.radical_top]

/-- At each closed vertex the six entries in a frame generate the point
ideal modulo its square. The choice of frame and chart is local. -/
@[expose] def TransverseVertices {L : InvertibleSheaf A} (f : SectionMatrix L) : Prop :=
  ∀ x ∈ (vertexIdeal f).support, IsClosed ({x} : Set A) →
    ∃ (V : A.affineOpens) (hx : x ∈ V.val) (v : Γ(L.obj, V)) (r : Fin 2 → Fin 3 → Γ(A, V)),
      L.obj.nonvanishingLocus v = V.val ∧
      (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) ∧
      let P := (V.property.primeIdealOf ⟨x, hx⟩).asIdeal
      P ≤ Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) ⊔ P ^ 2

set_option backward.isDefEq.respectTransparency false in
/-- The affine first-order test exactly characterizes a finite reduced
vertex scheme, including the empty case. -/
theorem transverseVertices_iff_finite_reduced
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    {L : InvertibleSheaf A} (f : SectionMatrix L) :
    TransverseVertices f ↔
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme := by
  let I := vertexIdeal f
  constructor
  · intro h
    apply finite_reduced_of_transverse_closed_points a I
    intro x hx hc
    obtain ⟨V, hxV, v, r, hv, hr, hgen⟩ := h x hx hc
    let P := (V.property.primeIdealOf ⟨x, hxV⟩).asIdeal
    let S := A.presheaf.stalk x
    let : Algebra Γ(A, V) S := (A.presheaf.germ V.val x hxV).hom.toAlgebra
    have : P.IsPrime := (V.property.primeIdealOf ⟨x, hxV⟩).isPrime
    have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk ⟨x, hxV⟩
    have hP : P ≤ I.ideal V ⊔ P ^ 2 := by
      rw [show I.ideal V = _ from vertexIdeal_eq_span_entryCoefficients f V v hv r hr]
      exact hgen
    have hg := Ideal.map_mono (f := algebraMap Γ(A, V) S) hP
    rw [Ideal.map_sup, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal P S] at hg
    rw [I.stalkIdeal_eq_map V x hxV]
    exact hg
  · rintro ⟨hfin, hred⟩ x hx _
    change x ∈ (I.support : Set A) at hx
    rw [← I.range_subschemeι] at hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨D, t, hyD⟩ := Scheme.Modules.exists_mem_trivialization L.obj (I.subschemeι z)
    obtain ⟨V, q, hV, hq, hI, -⟩ := exists_affine_isolated_vertex I (I.subschemeι ≫ a) z D hyD
    have hxV : I.subschemeι z ∈ V.val := by
      change I.subschemeι z ∈ (V.val : Set A)
      rw [← V.property.range_fromSpec]
      exact ⟨q, hq⟩
    let v := L.obj.presheaf.map (homOfLE hV).op (Scheme.Modules.trivializationGenerator L.obj t)
    have hv : L.obj.nonvanishingLocus v = V.val := by
      unfold v
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hV]
    have hsurj := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hv.ge
    choose r hr using fun i j ↦ hsurj ((f i j).app V (1 : Γ(A, V)))
    have hr' := fun i j ↦ (hr i j).symm
    refine ⟨V, hxV, v, r, hv, hr', ?_⟩
    have he : V.property.primeIdealOf ⟨I.subschemeι z, hxV⟩ = q :=
      V.property.fromSpec.isOpenEmbedding.injective
        ((V.property.fromSpec_primeIdealOf _).trans hq.symm)
    dsimp only
    rw [he, ← hI, ← vertexIdeal_eq_span_entryCoefficients f V v hv r hr']
    exact le_sup_left

/-- Transversality supplies the étale polynomial chart on the first image
blowup at every vertex, directly from the first-order condition. -/
theorem TransverseVertices.exists_etale_firstImageBlowup [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {L : InvertibleSheaf A} {f : SectionMatrix L} (h : TransverseVertices f)
    (z : (vertexIdeal f).subscheme) :
    ∃ V : A.affineOpens, (vertexIdeal f).subschemeι z ∈ V.val ∧
      ∃ g : (firstImageBlowupOpen k a f V).toScheme ⟶ DKInequality.LocalFourfold.imageChartBlowupS k,
        Etale g := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp h
  exact exists_etale_firstImageBlowup_near_reduced_vertex a f z

end DKInequality.ProjectiveFourfold
