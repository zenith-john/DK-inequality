module

public import DKInequality.PicardAlgebraizationFactorial
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-! The ideal quotient of a Cartier divisor on a locally factorial scheme.
This divides a matrix entry by the common divisor of the entries in a column. -/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Rings
variable {R : Type} [CommRing R]

private theorem colon_sup (I J K : Ideal R) :
    I.colon (J ⊔ K : Ideal R) = I.colon J ⊓ I.colon K := by
  have h : J ⊔ K = Ideal.span ((J : Set R) ∪ (K : Set R)) := by simp
  rw [h, Ideal.colon_span, Submodule.colon_union]

theorem map_colon (M : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization M S] (I J : Ideal R) (hJ : J.FG) :
    (I.colon J).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon (J.map (algebraMap R S)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton y =>
    change (I.colon (Ideal.span {y})).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon ((Ideal.span {y}).map (algebraMap R S))
    rw [Ideal.map_span, Set.image_singleton]
    ext z
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    rw [Ideal.mem_colon_span_singleton, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
    simp only [Ideal.mem_colon_span_singleton, mul_assoc, mul_comm y]
  | sup J K _ _ hJ hK =>
    rw [colon_sup, IsLocalization.map_inf M S, hJ, hK, Ideal.map_sup, colon_sup]

private theorem principal_colon [IsDomain R] [UniqueFactorizationMonoid R]
    (a : R) (J : Ideal R) (hJ : J.FG) :
    ∃ b, (Ideal.span {a}).colon J = Ideal.span {b} := by
  let := UniqueFactorizationMonoid.toGCDMonoid R
  induction J, hJ using Submodule.fg_induction with
  | singleton y =>
    change ∃ b, (Ideal.span {a}).colon (Ideal.span {y}) = Ideal.span {b}
    by_cases hy : y = 0
    · exact ⟨1, by simp [hy]⟩
    obtain ⟨z,hz⟩ := dvd_lcm_right a y
    refine ⟨z, ?_⟩
    ext r
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, mul_comm r]
    constructor
    · intro h
      have hd := lcm_dvd h (dvd_mul_right y r)
      rw [hz] at hd
      exact (mul_dvd_mul_iff_left hy).mp hd
    · intro h
      exact (dvd_lcm_left a y).trans (by rw [hz]; exact mul_dvd_mul_left y h)
  | sup J K _ _ hJ hK =>
    obtain ⟨b,hb⟩ := hJ
    obtain ⟨c,hc⟩ := hK
    refine ⟨lcm b c, ?_⟩
    rw [colon_sup, hb, hc]
    ext r
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton, lcm_dvd_iff]

end Rings

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

/-- The ideal quotient (I : J) on affine charts. -/
def colon (I J : X.IdealSheafData) : X.IdealSheafData where
  ideal U := (I.ideal U).colon (J.ideal U)
  map_ideal_basicOpen U f := by
    have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
    have h : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom = algebraMap _ _ := rfl
    have := U.property.isLocalization_basicOpen f
    rw [← I.map_ideal_basicOpen U f, ← J.map_ideal_basicOpen U f, h]
    exact map_colon (.powers f) _ _ _ (IsNoetherian.noetherian _)

theorem stalkIdeal_colon (I J : X.IdealSheafData) (x : X) :
    (colon I J).stalkIdeal x = (I.stalkIdeal x).colon (J.stalkIdeal x) := by
  obtain ⟨W,hW,hx,-⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let U : X.affineOpens := ⟨W,hW⟩
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  rw [stalkIdeal_eq_map _ U _ hx, stalkIdeal_eq_map I U _ hx, stalkIdeal_eq_map J U _ hx]
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have := U.property.isLocalization_stalk ⟨x,hx⟩
  exact map_colon (U.property.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
    (I.ideal U) (J.ideal U) (IsNoetherian.noetherian _)

omit [IsLocallyNoetherian X] in
/-- A nonzero Cartier equation generates the ideal of the divisor at each stalk. -/
theorem principal_stalk {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (x : X) :
    ∃ a : X.presheaf.stalk x, a ≠ 0 ∧ I.stalkIdeal x = Ideal.span {a} := by
  obtain ⟨W,hW,hx,-⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let U : X.affineOpens := ⟨W,hW⟩
  obtain ⟨a,ha,he⟩ := hI.exists_map_germ_eq_span_singleton U hx
  refine ⟨a, ?_, (I.stalkIdeal_eq_map U x hx).trans he⟩
  intro h
  subst a
  exact one_ne_zero (ha (a₁ := 1) (a₂ := 0) (by simp))

/-- A quotient of an effective Cartier ideal by an arbitrary coherent ideal
is still an effective Cartier ideal on a locally factorial scheme. -/
theorem cartier_colon [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (J : X.IdealSheafData) :
    (colon I J).IsEffectiveCartier := by
  refine isEffectiveCartier_of_exists_map_germ_eq_span_singleton fun x ↦ ?_
  obtain ⟨W,hW,hx,-⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨a, ha, he⟩ := principal_stalk hI x
  obtain ⟨b, hb⟩ := principal_colon a (J.stalkIdeal x) (IsNoetherian.noetherian _)
  refine ⟨⟨W,hW⟩, hx, b, IsSMulRegular.of_ne_zero ?_, ?_⟩
  · intro h
    have hm : a ∈ Ideal.span {b} := hb ▸ Ideal.le_colon (Ideal.mem_span_singleton_self a)
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hm
    exact ha hm
  · rw [← stalkIdeal_eq_map, stalkIdeal_colon, he, hb]


/-- Universal property of the ideal quotient. -/
theorem le_colon_iff (I J K : X.IdealSheafData) : K ≤ colon I J ↔ K * J ≤ I := by
  constructor
  · intro h U
    apply Ideal.mul_le.mpr
    exact fun r hr s hs ↦ Submodule.mem_colon.mp (h U hr) s hs
  · intro h U r hr
    exact Submodule.mem_colon.mpr fun s hs ↦ h U (Ideal.mul_mem_mul hr hs)

/-- Test the quotient by the sum of the column ideals entry by entry. -/
theorem le_colon_iSup_iff {ι : Type*} (I K : X.IdealSheafData) (J : ι → X.IdealSheafData) :
    K ≤ colon I (⨆ i, J i) ↔ ∀ i, K * J i ≤ I := by
  rw [le_colon_iff]
  constructor
  · intro h i U
    have he := h U
    rw [ideal_mul, Pi.mul_apply, ideal_iSup, iSup_apply, Ideal.mul_iSup] at he
    exact (iSup_le_iff.mp he) i
  · intro h U
    rw [ideal_mul, Pi.mul_apply, ideal_iSup, iSup_apply, Ideal.mul_iSup]
    exact iSup_le fun i ↦ h i U

/-- On a normal integral scheme, containment in a Cartier ideal can be
tested at the codimension-one points. -/
theorem le_cartier_of_codim_one [IsIntegral X] [IsNormalScheme X]
    {I J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (h : ∀ x : X, Order.coheight x = 1 → I.stalkIdeal x ≤ J.stalkIdeal x) :
    I ≤ J := by
  choose U hx b hb he using (isEffectiveCartier_iff J).mp hJ
  refine le_of_iSup_eq_top U (top_unique fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩) fun x ↦ ?_
  let V := U x
  have : Nonempty V.val := ⟨⟨x,hx x⟩⟩
  have : IsNoetherianRing Γ(X,V) := IsLocallyNoetherian.component_noetherian V
  have : IsIntegrallyClosed Γ(X,V) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen V.property
  intro a ha
  have hb₀ : b x ≠ 0 := by
    intro hz
    exact one_ne_zero (hb x (a₁ := 1) (a₂ := 0) (by rw [hz]; simp))
  rw [he, Ideal.mem_span_singleton]
  refine dvd_of_height_one hb₀ fun q hq hd ↦ ?_
  obtain ⟨y,hy⟩ := V.property.isoSpec.hom.homeomorph.surjective
    (show Spec Γ(X,V) from ⟨q,hq⟩)
  have hq' : (V.property.primeIdealOf y).asIdeal = q :=
    congrArg PrimeSpectrum.asIdeal hy
  have hc : Order.coheight y.val = 1 := by
    rw [← V.property.fromSpec_primeIdealOf y, coheight_eq_of_isOpenImmersion,
      ← idealHeight_eq_coheight, hq', hd]
  have hle := h y.val hc
  rw [stalkIdeal_eq_map I V _ y.property, stalkIdeal_eq_map J V _ y.property] at hle
  let := X.presheaf.algebra_section_stalk y
  have := V.property.isLocalization_stalk y
  have hmem : algebraMap Γ(X,V) (X.presheaf.stalk y.val) a ∈
      (J.ideal V).map (algebraMap Γ(X,V) (X.presheaf.stalk y.val)) :=
    hle (Ideal.mem_map_of_mem _ ha)
  obtain ⟨s,hs,hsa⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (V.property.primeIdealOf y).asIdeal.primeCompl _ _ _).mp hmem
  refine ⟨s, hq' ▸ (show s ∉ (V.property.primeIdealOf y).asIdeal from hs), ?_⟩
  change s * a ∈ J.ideal (U x) at hsa
  rwa [he, Ideal.mem_span_singleton] at hsa

end DKInequality.PicardAlgebraization
