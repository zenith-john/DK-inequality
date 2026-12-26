module

public import DKInequality.FourfoldIsolatedVertex
public import DKInequality.ThreefoldAmpleGeneration
public import DKInequality.AbelianPolarizations
import DKInequality.SectionTensorCoefficients
import DKInequality.LineBundleProducts
import TauCeti.RingTheory.Support
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! Extending local matrix coefficients to global sections of one line bundle. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- A containment between localized ideals with finitely generated source
can be cleared by one denominator outside the localization prime. -/
theorem exists_mul_mem_of_ideal_map_le_atPrime {R : Type*} [CommRing R]
    {P I J : Ideal R} [P.IsPrime] (hI : I.FG)
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P]
    (h : I.map (algebraMap R S) ≤ J.map (algebraMap R S)) :
    ∃ r ∉ P, ∀ b ∈ I, r * b ∈ J := by
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  obtain ⟨r, hrP, hr⟩ := Module.exists_notMem_forall_smul_eq_zero
    (P := P) (I ⧸ Submodule.comap I.subtype J) (by
      intro m
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      have hb' := h (Ideal.mem_map_of_mem (algebraMap R S) hb)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hb'
      obtain ⟨u, hu, hub⟩ := hb'
      refine ⟨u, hu, ?_⟩
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, SetLike.val_smul, smul_eq_mul])
  refine ⟨r, hrP, fun b hb ↦ ?_⟩
  have hzero := hr (Submodule.Quotient.mk ⟨b, hb⟩)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, SetLike.val_smul, smul_eq_mul] at hzero

/-- Ideals that agree at a prime already agree on a principal neighborhood,
when the larger ideal is finitely generated. -/
theorem exists_away_ideal_map_eq_of_atPrime {R : Type*} [CommRing R]
    {P I J : Ideal R} [P.IsPrime] (hI : I.FG) (hJI : J ≤ I)
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P]
    (h : I.map (algebraMap R S) = J.map (algebraMap R S)) :
    ∃ r ∉ P, ∀ (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away r T],
      I.map (algebraMap R T) = J.map (algebraMap R T) := by
  obtain ⟨r, hrP, hr⟩ := exists_mul_mem_of_ideal_map_le_atPrime (P := P) hI h.le
  refine ⟨r, hrP, fun T _ _ _ ↦ le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    (Ideal.map_mono hJI)⟩
  intro b hb
  change algebraMap R T b ∈ J.map (algebraMap R T)
  exact (IsLocalization.Away.algebraMap_mem_map_algebraMap_iff r J b).mpr
    ⟨1, by simpa using hr b hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- A principal open in a nonvanishing locus is itself the nonvanishing locus
of a global section of a positive power. -/
theorem exists_basicOpen_eq_power_nonvanishingLocus {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) (s : Γ(L.obj, ⊤))
    (r : Γ(A, L.obj.nonvanishingLocus s)) :
    ∃ (n : ℕ) (u : Γ((rightPow L n).obj, ⊤)), 0 < n ∧
      (rightPow L n).obj.nonvanishingLocus u = A.basicOpen r := by
  let V := L.obj.nonvanishingLocus s
  let v : Γ(L.obj, V) := L.obj.presheaf.map V.leTop.op s
  have hv : L.obj.nonvanishingLocus v = V := by
    change L.obj.nonvanishingLocus (L.obj.presheaf.map V.leTop.op s) = V
    rw [nonvanishingLocus_map]
    exact inf_idem (a := V)
  obtain ⟨n, t, ht⟩ := exists_map_eq_tmulRight_tensorPowSection L.obj
    (show IsCompact ((⊤ : A.Opens) : Set A) from isCompact_univ)
    (show IsQuasiSeparated ((⊤ : A.Opens) : Set A) from isQuasiSeparated_univ) s (r • v)
  let M := rightPow L (n + 1)
  let e : M.obj ≅ L.obj ⊗ (rightPow L n).obj :=
    eqToIso (tensorPow_succ L.obj n)
  let t' : Γ(M.obj, ⊤) := e.inv.app ⊤ t
  let N := rightPow L (n + 2)
  let d : N.obj ≅ L.obj ⊗ M.obj := eqToIso (tensorPow_succ L.obj (n + 1))
  let c := InvertibleSheaf.tensorProductObjIso L M
  let : SheafOfModules.isInvertible A (L.obj ⊗ (rightPow L n).obj) :=
    (SheafOfModules.isInvertible A).prop_of_iso e M.property
  let : SheafOfModules.isInvertible A (L.obj ⊗ M.obj) :=
    (SheafOfModules.isInvertible A).prop_of_iso d N.property
  refine ⟨n + 2, d.inv.app ⊤ (tmulRight L.obj t' s), by omega, ?_⟩
  change N.obj.nonvanishingLocus (d.inv.app ⊤ (tmulRight L.obj t' s)) = _
  have hglobal : N.obj.nonvanishingLocus (d.inv.app ⊤ (tmulRight L.obj t' s)) =
      V ⊓ M.obj.nonvanishingLocus t' :=
    (nonvanishingLocus_hom_app d.symm _).trans
      ((nonvanishingLocus_hom_app c.symm _).symm.trans (nonvanishingLocus_tensorSectionOn s t'))
  rw [hglobal, ← nonvanishingLocus_map]
  have he := PresheafOfModulesOfCommRing.naturality_apply e.inv.val V.leTop.op t
  change e.inv.app V ((L.obj ⊗ (rightPow L n).obj).presheaf.map V.leTop.op t) =
    M.obj.presheaf.map V.leTop.op t' at he
  rw [← he]
  change (L.obj ⊗ (rightPow L n).obj).presheaf.map V.leTop.op t =
    tmulRight L.obj (tensorPowSection v n) (r • v) at ht
  rw [ht]
  have hlocal : M.obj.nonvanishingLocus (e.inv.app V
      (tmulRight L.obj (tensorPowSection v n) (r • v))) =
      L.obj.nonvanishingLocus (r • v) ⊓
        (rightPow L n).obj.nonvanishingLocus (tensorPowSection v n) :=
    (nonvanishingLocus_hom_app e.symm _).trans
      ((nonvanishingLocus_hom_app (InvertibleSheaf.tensorProductObjIso L (rightPow L n)).symm
        _).symm.trans (nonvanishingLocus_tensorSectionOn (L := L) (M := rightPow L n)
          (r • v) (tensorPowSection v n)))
  rw [hlocal, nonvanishingLocus_smul, hv]
  have hnon : (rightPow L n).obj.nonvanishingLocus (tensorPowSection v n) = V := by
    cases n with
    | zero =>
      rw [tensorPowSection_zero]
      exact (nonvanishingLocus_unit (1 : Γ(A, V))).trans (A.basicOpen_of_isUnit isUnit_one)
    | succ n => rw [nonvanishingLocus_positive_tensorPowSection L _ (Nat.zero_lt_succ n), hv]
  rw [hnon, inf_eq_left.mpr (A.basicOpen_le r), inf_eq_left.mpr (A.basicOpen_le r)]

/-- The affine nonvanishing charts of positive powers refine every
neighborhood of a scheme with an affine nonvanishing cover. -/
theorem exists_affine_power_nonvanishingLocus_le {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) (hL : HasAffineNonvanishingCover L)
    {x : A} {W : A.Opens} (hx : x ∈ W) :
    ∃ (n : ℕ) (u : Γ((rightPow L n).obj, ⊤)) (V : A.affineOpens),
      0 < n ∧ (rightPow L n).obj.nonvanishingLocus u = V.val ∧ x ∈ V.val ∧ V.val ≤ W := by
  obtain ⟨s, hs, ha⟩ := hL x
  obtain ⟨r, hrW, hxr⟩ := ha.exists_basicOpen_le ⟨x, hx⟩ hs
  obtain ⟨n, u, hn, hu⟩ := exists_basicOpen_eq_power_nonvanishingLocus L s r
  exact ⟨n, u, ⟨A.basicOpen r, ha.basicOpen r⟩, hn, hu, hxr, hrW⟩

set_option backward.isDefEq.respectTransparency false in
/-- Six functions generating the ideal of a closed point at its stalk
generate its entire maximal ideal after shrinking the affine chart. -/
theorem exists_basicOpen_vertex_generators {A : Scheme} (V : A.affineOpens)
    (x : V.val) (hx : IsClosed ({x.val} : Set A))
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, r i j ∈ (V.property.primeIdealOf x).asIdeal)
    (hfg : (V.property.primeIdealOf x).asIdeal.FG)
    (hgen : letI := (A.presheaf.germ V.val x.val x.property).hom.toAlgebra
      Ideal.map (algebraMap Γ(A, V) (A.presheaf.stalk x.val)) (V.property.primeIdealOf x).asIdeal =
        Ideal.map (algebraMap Γ(A, V) (A.presheaf.stalk x.val))
          (Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2))) :
    ∃ (g : Γ(A, V)) (hg : x.val ∈ A.basicOpen g),
      let W : A.affineOpens := ⟨A.basicOpen g, V.property.basicOpen g⟩
      let y := W.property.primeIdealOf ⟨x.val, hg⟩
      y.asIdeal.IsMaximal ∧ Ideal.span (Set.range fun p : MatrixEntry ↦
        A.presheaf.map (homOfLE (A.basicOpen_le g)).op (r p.1 p.2)) = y.asIdeal := by
  let P := (V.property.primeIdealOf x).asIdeal
  let J := Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2)
  let : Algebra Γ(A, V) (A.presheaf.stalk x.val) :=
    (A.presheaf.germ V.val x.val x.property).hom.toAlgebra
  have : P.IsPrime := (V.property.primeIdealOf x).isPrime
  have : IsLocalization.AtPrime (A.presheaf.stalk x.val) P :=
    V.property.isLocalization_stalk x
  have hJP : J ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun p ↦ hr p.1 p.2)
  obtain ⟨g, hg, he⟩ := exists_away_ideal_map_eq_of_atPrime (P := P) hfg hJP hgen
  have hgx := (V.property.mem_basicOpen_iff_notMem_primeIdealOf x g).mpr hg
  refine ⟨g, hgx, ?_⟩
  let W : A.affineOpens := ⟨A.basicOpen g, V.property.basicOpen g⟩
  let y := W.property.primeIdealOf ⟨x.val, hgx⟩
  let f := (A.presheaf.map (homOfLE (A.basicOpen_le g)).op).hom
  let : Algebra Γ(A, V) Γ(A, W) := f.toAlgebra
  have : IsLocalization.Away g Γ(A, W) :=
    V.property.isLocalization_of_eq_basicOpen g (homOfLE (A.basicOpen_le g)) rfl
  refine ⟨W.property.primeIdealOf_isMaximal_of_isClosed _ hx, ?_⟩
  have hp : y.asIdeal.comap f = P := by
    simpa [f, P, y, Scheme.Hom.appLE] using
      congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 A)
        V.val V.property W.val W.property (A.basicOpen_le g) hgx)
  have hmap : P.map f = y.asIdeal := by
    rw [← hp]
    exact IsLocalization.map_under (Submonoid.powers g) Γ(A, W) y.asIdeal
  have he' : P.map f = J.map f := he Γ(A, W)
  rw [← hmap, he']
  rw [show J = Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) from rfl,
    Ideal.map_span, ← Set.range_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extend a finite family on each of finitely many charts in a single twist.
All coefficients on a chart use the same frame, the power of its defining section. -/
theorem exists_sections_with_common_chart_coefficients {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) {J : Type*} [Fintype J]
    (s : J → Γ(L.obj, ⊤)) {ι : J → Type*} [∀ j, Fintype (ι j)]
    (r : ∀ j, ι j → Γ(A, L.obj.nonvanishingLocus (s j))) :
    ∃ N : ℕ, 0 < N ∧ ∀ j, ∃ (f : ι j → LineSection (rightPow L N))
      (v : Γ((rightPow L N).obj, L.obj.nonvanishingLocus (s j))),
      (rightPow L N).obj.nonvanishingLocus v = L.obj.nonvanishingLocus (s j) ∧
      ∀ i, (f i).app (L.obj.nonvanishingLocus (s j)) (1 : Γ(A, L.obj.nonvanishingLocus (s j))) =
        r j i • v := by
  obtain ⟨n, τ, hτ⟩ := exists_common_twistedExtensions (𝟙_ A.Modules)
    (fun p : Σ j, ι j ↦ s p.1) (fun p ↦ r p.1 p.2)
  choose σ hσ using fun p : Σ j, ι j ↦
    exists_twistedExtension_of_le (𝟙_ A.Modules) (s p.1) (r p.1 p.2)
      (Nat.le_succ n) ⟨τ p, hτ p⟩
  let D := tensorPow L.obj (n + 1)
  let : SheafOfModules.isInvertible A D := isInvertible_tensorPow L (n + 1)
  let e := (λ_ D).hom
  refine ⟨n + 1, Nat.zero_lt_succ n, fun j ↦ ?_⟩
  let V := L.obj.nonvanishingLocus (s j)
  let f : ι j → LineSection (rightPow L (n + 1)) := fun i ↦
    D.unitHomEquivTop.symm (e.app ⊤ (σ ⟨j, i⟩))
  let v : Γ(D, V) := tensorPowSection (L.obj.presheaf.map V.leTop.op (s j)) (n + 1)
  have hv : D.nonvanishingLocus v = V := by
    change (rightPow L (n + 1)).obj.nonvanishingLocus v = V
    rw [nonvanishingLocus_positive_tensorPowSection L _ (Nat.zero_lt_succ n),
      nonvanishingLocus_map]
    exact inf_idem V
  refine ⟨f, v, hv, fun i ↦ ?_⟩
  have hlocal : ((𝟙_ A.Modules) ⊗ D).presheaf.map V.leTop.op (σ ⟨j, i⟩) =
      tmulRight (𝟙_ A.Modules) v (r j i) := hσ ⟨j, i⟩
  have hnat := PresheafOfModulesOfCommRing.naturality_apply e.val V.leTop.op (σ ⟨j, i⟩)
  change e.app V (((𝟙_ A.Modules) ⊗ D).presheaf.map V.leTop.op (σ ⟨j, i⟩)) =
    D.presheaf.map V.leTop.op (e.app ⊤ (σ ⟨j, i⟩)) at hnat
  rw [← LineSection.restrict_app_one (f i) V]
  have htop : (f i).app ⊤ (1 : Γ(A, ⊤)) = e.app ⊤ (σ ⟨j, i⟩) := by
    exact (unitHomEquivTop_apply D _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [htop]
  change D.presheaf.map V.leTop.op (e.app ⊤ (σ ⟨j, i⟩)) = _
  rw [← hnat, hlocal]
  have hlin : e.app V (tmulRight (𝟙_ A.Modules) v (r j i)) =
      r j i • e.app V (tmulRight (𝟙_ A.Modules) v (1 : Γ(A, V))) := by
    rw [← Scheme.Modules.Hom.app_smul, ← LinearMap.map_smul]
    apply congrArg (fun c : Γ(A, V) ↦ e.app V (tmulRight (𝟙_ A.Modules) v c))
    simp
  rw [hlin, ← leftUnitor_inv_app_tmul]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Finitely many functions on an affine nonvanishing locus become
coefficients of global sections in one common positive twist. -/
theorem exists_sections_with_affine_coefficients {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) (s : Γ(L.obj, ⊤))
    (V : A.affineOpens) (hV : L.obj.nonvanishingLocus s = V.val)
    {ι : Type*} [Fintype ι] (r : ι → Γ(A, V)) :
    ∃ (N : ℕ) (f : ι → LineSection (rightPow L N)) (v : Γ((rightPow L N).obj, V)),
      0 < N ∧ (rightPow L N).obj.nonvanishingLocus v = V.val ∧
        ∀ i, (f i).app V (1 : Γ(A, V)) = r i • v := by
  suffices ∀ (W : A.Opens), L.obj.nonvanishingLocus s = W → ∀ r : ι → Γ(A, W),
      ∃ (N : ℕ) (f : ι → LineSection (rightPow L N)) (v : Γ((rightPow L N).obj, W)),
        0 < N ∧ (rightPow L N).obj.nonvanishingLocus v = W ∧
          ∀ i, (f i).app W (1 : Γ(A, W)) = r i • v from this _ hV r
  rintro _ rfl r
  obtain ⟨N, hN, h⟩ := exists_sections_with_common_chart_coefficients L
    (fun _ : Unit ↦ s) (ι := fun _ ↦ ι) (fun _ ↦ r)
  obtain ⟨f, v, hv, hf⟩ := h ()
  exact ⟨N, f, v, hN, hv, hf⟩

/-- On an affine nonvanishing locus, prescribe all six matrix entries so
that the vertex ideal on that chart is the ideal of their coefficients. -/
theorem exists_matrix_with_affine_vertex_ideal {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) (s : Γ(L.obj, ⊤))
    (V : A.affineOpens) (hV : L.obj.nonvanishingLocus s = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V)) :
    ∃ (N : ℕ) (f : SectionMatrix (rightPow L N)),
      0 < N ∧ (vertexIdeal f).ideal V =
        Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) := by
  obtain ⟨N, f, v, hN, hv, hf⟩ := exists_sections_with_affine_coefficients L s V hV
    (fun p : MatrixEntry ↦ r p.1 p.2)
  exact ⟨N, fun i j ↦ f (i, j), hN,
    vertexIdeal_eq_span_entryCoefficients _ V v hv r (fun i j ↦ hf (i, j))⟩

/-- Local functions generating a maximal ideal yield a global matrix with a
scheme-theoretically reduced vertex on the prescribed chart. -/
theorem exists_matrix_with_isolated_vertex {A : Scheme} [CompactSpace A]
    [QuasiSeparatedSpace A] (L : InvertibleSheaf A) (s : Γ(L.obj, ⊤))
    (V : A.affineOpens) (hV : L.obj.nonvanishingLocus s = V.val)
    (x : PrimeSpectrum Γ(A, V)) (hx : x.asIdeal.IsMaximal)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) = x.asIdeal) :
    ∃ (N : ℕ) (f : SectionMatrix (rightPow L N)), 0 < N ∧
      (vertexIdeal f).ideal V = x.asIdeal ∧
      PrimeSpectrum.zeroLocus ((vertexIdeal f).ideal V : Set Γ(A, V)) = {x} := by
  obtain ⟨N, f, hN, hf⟩ := exists_matrix_with_affine_vertex_ideal L s V hV r
  rw [hr] at hf
  refine ⟨N, f, hN, hf, ?_⟩
  rw [hf]
  ext y
  constructor
  · intro hy
    change x.asIdeal ≤ y.asIdeal at hy
    exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext (hx.eq_of_le y.isPrime.ne_top hy).symm)
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    change x.asIdeal ≤ x.asIdeal
    exact le_rfl

/-- Local defining functions on a hyperplane chart of the chosen abelian
sixfold give an actual matrix of global sections on that sixfold. -/
theorem exists_abelian_matrix_with_isolated_vertex
    (s : Γ(fourfoldHyperplane.obj, ⊤)) (V : fourfoldAbelianBase.toScheme.affineOpens)
    (hV : fourfoldHyperplane.obj.nonvanishingLocus s = V.val)
    (x : PrimeSpectrum Γ(fourfoldAbelianBase.toScheme, V)) (hx : x.asIdeal.IsMaximal)
    (r : Fin 2 → Fin 3 → Γ(fourfoldAbelianBase.toScheme, V))
    (hr : Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) = x.asIdeal) :
    ∃ (N : ℕ) (f : SectionMatrix (rightPow fourfoldHyperplane N)), 0 < N ∧
      (vertexIdeal f).ideal V = x.asIdeal ∧
      PrimeSpectrum.zeroLocus
        ((vertexIdeal f).ideal V : Set Γ(fourfoldAbelianBase.toScheme, V)) = {x} := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper fourfoldAbelianBase.toOver.hom := Scheme.IsProjectiveOver.isProper ℂ
  have : CompactSpace fourfoldAbelianBase.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace fourfoldAbelianBase.toOver.hom
  have : QuasiSeparatedSpace fourfoldAbelianBase.toScheme :=
    (quasiSeparated_iff_quasiSeparatedSpace fourfoldAbelianBase.toOver.hom).mp inferInstance
  exact exists_matrix_with_isolated_vertex fourfoldHyperplane s V hV x hx r hr

set_option backward.isDefEq.respectTransparency false in
/-- Stalkwise generators of a closed point on a hyperplane chart of the
abelian sixfold give a global matrix with that point as a reduced vertex
on a principal affine neighborhood. -/
theorem exists_abelian_matrix_with_isolated_vertex_of_stalk
    (s : Γ(fourfoldHyperplane.obj, ⊤)) (V : fourfoldAbelianBase.toScheme.affineOpens)
    (hV : fourfoldHyperplane.obj.nonvanishingLocus s = V.val)
    (x : V.val) (hx : IsClosed ({x.val} : Set fourfoldAbelianBase.toScheme))
    (r : Fin 2 → Fin 3 → Γ(fourfoldAbelianBase.toScheme, V))
    (hr : ∀ i j, r i j ∈ (V.property.primeIdealOf x).asIdeal)
    (hfg : (V.property.primeIdealOf x).asIdeal.FG)
    (hgen : letI := (fourfoldAbelianBase.toScheme.presheaf.germ V.val x.val x.property).hom.toAlgebra
      Ideal.map (algebraMap Γ(fourfoldAbelianBase.toScheme, V)
        (fourfoldAbelianBase.toScheme.presheaf.stalk x.val)) (V.property.primeIdealOf x).asIdeal =
      Ideal.map (algebraMap Γ(fourfoldAbelianBase.toScheme, V)
        (fourfoldAbelianBase.toScheme.presheaf.stalk x.val))
        (Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2))) :
    ∃ (m n : ℕ) (f : SectionMatrix (rightPow (rightPow fourfoldHyperplane m) n))
      (W : fourfoldAbelianBase.toScheme.affineOpens) (hy : x.val ∈ W.val),
      0 < m ∧ 0 < n ∧ (vertexIdeal f).ideal W = (W.property.primeIdealOf ⟨x.val, hy⟩).asIdeal := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper fourfoldAbelianBase.toOver.hom := Scheme.IsProjectiveOver.isProper ℂ
  have : CompactSpace fourfoldAbelianBase.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace fourfoldAbelianBase.toOver.hom
  have : QuasiSeparatedSpace fourfoldAbelianBase.toScheme :=
    (quasiSeparated_iff_quasiSeparatedSpace fourfoldAbelianBase.toOver.hom).mp inferInstance
  obtain ⟨g, hg, hgmax, hgr⟩ := exists_basicOpen_vertex_generators V x hx r hr hfg hgen
  let W : fourfoldAbelianBase.toScheme.affineOpens :=
    ⟨fourfoldAbelianBase.toScheme.basicOpen g, V.property.basicOpen g⟩
  have hgtransport (U : fourfoldAbelianBase.toScheme.Opens) (hU : U = V.val) :
      ∃ (g' : Γ(fourfoldAbelianBase.toScheme, U)),
        fourfoldAbelianBase.toScheme.basicOpen g' = W.val := by
    subst U
    exact ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ := hgtransport _ hV
  obtain ⟨m, t, hm, ht⟩ := exists_basicOpen_eq_power_nonvanishingLocus fourfoldHyperplane s g'
  obtain ⟨n, f, hn, hf, _⟩ := exists_matrix_with_isolated_vertex (rightPow fourfoldHyperplane m)
    t W (ht.trans hg') _ hgmax
    (fun i j ↦ fourfoldAbelianBase.toScheme.presheaf.map
      (homOfLE (fourfoldAbelianBase.toScheme.basicOpen_le g)).op (r i j)) hgr
  exact ⟨m, n, f, W, hg, hm, hn, hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every closed point of the sixfold has a system of six regular
parameters represented by functions on any given affine chart through it. -/
theorem exists_abelian_affine_parameters
    (V : fourfoldAbelianBase.toScheme.affineOpens) (y : V.val)
    (hx : IsClosed ({y.val} : Set fourfoldAbelianBase.toScheme)) :
    let A := fourfoldAbelianBase.toScheme
    let P := (V.property.primeIdealOf y).asIdeal
    let S := A.presheaf.stalk y.val
    letI := (A.presheaf.germ V.val y.val y.property).hom.toAlgebra
    ∃ r : MatrixEntry → Γ(A, V), (∀ p, r p ∈ P) ∧
      (Ideal.span (Set.range r)).map (algebraMap Γ(A, V) S) = IsLocalRing.maximalIdeal S := by
  let A := fourfoldAbelianBase.toScheme
  let a := fourfoldAbelianBase.toOver.hom
  let x := y.val
  let hs := y.property
  let P := (V.property.primeIdealOf y).asIdeal
  let R := Γ(A, V)
  let S := A.presheaf.stalk x
  let : Algebra R S := (A.presheaf.germ V.val x hs).hom.toAlgebra
  have : P.IsPrime := (V.property.primeIdealOf y).isPrime
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk y
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  have : IsRegularLocalRing S := isRegularLocalRing_stalk_of_smooth a x
  have hdim : ringKrullDim S = 6 :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq a 6).mp inferInstance).2 x hx
  let M := IsLocalRing.maximalIdeal S
  have hcard : M.spanFinrank = 6 := by
    exact_mod_cast IsRegularLocalRing.spanFinrank_maximalIdeal (R := S) |>.trans hdim
  obtain ⟨t, htcard, htspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := M) M.fg_of_isNoetherianRing
  let e : MatrixEntry ≃ t :=
    (Fintype.equivFinOfCardEq (α := MatrixEntry) (n := 6) (by decide)).trans
      (t.equivFinOfCardEq (htcard.trans hcard)).symm
  let b (p : MatrixEntry) : S := (e p).val
  have hb : Set.range b = (t : Set S) := by
    ext z
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (e p).property,
      fun hz ↦ ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩⟩
  have hbM (p : MatrixEntry) : b p ∈ M := by
    rw [← htspan]
    exact Ideal.subset_span (e p).property
  choose r u hu using fun p ↦ IsLocalization.exists_mk'_eq P.primeCompl (b p)
  have hr (p : MatrixEntry) : r p ∈ P := by
    rw [← show M.under R = P from IsLocalization.AtPrime.under_maximalIdeal S P]
    change r p ∈ M.comap (algebraMap R S)
    rw [Ideal.mem_comap, ← IsLocalization.mk'_spec S (r p) (u p), hu]
    exact M.mul_mem_right _ (hbM p)
  let J := Ideal.span (Set.range r)
  have hj : J.map (algebraMap R S) = M := by
    apply le_antisymm
    · rw [← IsLocalization.map_under P.primeCompl S M,
        show M.under R = P from IsLocalization.AtPrime.under_maximalIdeal S P]
      exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hr))
    · rw [← htspan, ← hb]
      apply Ideal.span_le.mpr
      rintro _ ⟨p, rfl⟩
      have hmem : algebraMap R S (r p) ∈ J.map (algebraMap R S) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self p))
      rw [← IsLocalization.mk'_spec S (r p) (u p), hu] at hmem
      obtain ⟨w, hw⟩ := IsLocalization.map_units S (u p)
      rw [← hw] at hmem
      have hh := (J.map (algebraMap R S)).mul_mem_right (↑w⁻¹ : S) hmem
      simpa [mul_assoc] using hh
  exact ⟨r, hr, hj⟩

set_option backward.isDefEq.respectTransparency false in
/-- The identity of the chosen abelian sixfold occurs as an isolated
reduced vertex of an actual global section matrix. -/
theorem exists_abelian_matrix_with_isolated_identity_vertex :
    ∃ (m n : ℕ) (f : SectionMatrix (rightPow (rightPow fourfoldHyperplane m) n))
      (W : fourfoldAbelianBase.toScheme.affineOpens)
      (hy : fourfoldAbelianBase.zeroPoint ∈ W.val),
      0 < m ∧ 0 < n ∧ (vertexIdeal f).ideal W =
        (W.property.primeIdealOf ⟨fourfoldAbelianBase.zeroPoint, hy⟩).asIdeal := by
  let A := fourfoldAbelianBase.toScheme
  let a := fourfoldAbelianBase.toOver.hom
  let x := fourfoldAbelianBase.zeroPoint
  have hx : IsClosed ({x} : Set A) := fourfoldAbelianBase.isClosed_singleton_zeroPoint
  obtain ⟨s, hs, ha⟩ := fourfoldHyperplane_hasAffineNonvanishingCover x
  let V : A.affineOpens := ⟨_, ha⟩
  let y : V.val := ⟨x, hs⟩
  let P := (V.property.primeIdealOf y).asIdeal
  let R := Γ(A, V)
  let S := A.presheaf.stalk x
  let : Algebra R S := (A.presheaf.germ V.val x hs).hom.toAlgebra
  have : P.IsPrime := (V.property.primeIdealOf y).isPrime
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk y
  obtain ⟨r, hr, hj⟩ := exists_abelian_affine_parameters V y hx
  have : IsLocallyNoetherian A :=
    LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
  refine exists_abelian_matrix_with_isolated_vertex_of_stalk s V rfl y hx
    (fun i j ↦ r (i, j)) (fun i j ↦ hr (i, j)) P.fg_of_isNoetherianRing ?_
  exact (IsLocalization.AtPrime.map_eq_maximalIdeal P S).trans hj.symm

end DKInequality.ProjectiveFourfold
