module

public import DKInequality.FourfoldCenterProjection
public import DKInequality.FourfoldAffineNonvanishing
public import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
import DKInequality.FourfoldVertexFiber
import DKInequality.FourfoldPivotCoverage

/-! Connectedness of the centre from a cohomological dimension bound.
The complement in the abelian base has a cover by four affine opens. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme}

/-- Vanishing after deleting a closed point. -/
def PunctureVanishing (M : X.Modules) (n : ℕ) : Prop :=
  ∀ (x : X) (hx : IsClosed ({x} : Set X)),
    Subsingleton (cohomologyOn M n (⟨{x}, hx⟩ : TopologicalSpace.Closeds X).compl)

private theorem zero_res_of_puncture {M : X.Modules} {n : ℕ} (hp : PunctureVanishing M n)
    [CompactSpace X] {U W : X.Opens} (h : U ≤ W) (ht : W = ⊤)
    (hn : ((U : Set X)ᶜ).Nonempty) (z : cohomologyOn M n W) :
    cohomologyOnRes M n h z = 0 := by
  obtain ⟨x, hx, hxc⟩ := U.isOpen.isClosed_compl.exists_closed_singleton hn
  let P := (⟨{x}, hxc⟩ : TopologicalSpace.Closeds X).compl
  have h₁ : U ≤ P := fun y hy e ↦ hx ((show y = x from e) ▸ hy)
  have h₂ : P ≤ W := le_top.trans ht.ge
  have : Subsingleton (cohomologyOn M n P) := hp x hxc
  rw [← cohomologyOnRes_comp_apply M n h₁ h₂, Subsingleton.elim (cohomologyOnRes M n h₂ z) 0,
    map_zero]

/-- A disconnected closed subset has complement with nonzero cohomology in
degree one below any nonzero degree which vanishes on punctured opens. -/
theorem preconnected_of_puncture [CompactSpace X] {M : X.Modules} {n : ℕ}
    (hp : PunctureVanishing M (n + 1)) (hX : Nontrivial (Cohomology M (n + 1)))
    (Z : TopologicalSpace.Closeds X) (hc : Subsingleton (cohomologyOn M n Z.compl)) :
    _root_.IsPreconnected (Z : Set X) := by
  rw [isPreconnected_closed_iff]
  intro u v hu hv huv hzu hzv
  by_contra hn
  let U := (⟨(Z : Set X) ∩ u, Z.isClosed.inter hu⟩ : TopologicalSpace.Closeds X).compl
  let V := (⟨(Z : Set X) ∩ v, Z.isClosed.inter hv⟩ : TopologicalSpace.Closeds X).compl
  have hsup : U ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    by_cases h : x ∈ (Z : Set X) ∩ u
    · exact Or.inr fun h' ↦ hn ⟨x, h.1, h.2, h'.2⟩
    · exact Or.inl h
  have hinf : U ⊓ V = Z.compl := by
    ext x
    constructor
    · exact fun h hx ↦ (huv hx).elim (fun hu ↦ h.1 ⟨hx, hu⟩) (fun hv ↦ h.2 ⟨hx, hv⟩)
    · exact fun h ↦ ⟨fun hx ↦ h hx.1, fun hx ↦ h hx.1⟩
  have hU : ((U : Set X)ᶜ).Nonempty := by simpa only [U, TopologicalSpace.Closeds.coe_compl,
    TopologicalSpace.Closeds.coe_mk, compl_compl] using hzu
  have hV : ((V : Set X)ᶜ).Nonempty := by simpa only [V, TopologicalSpace.Closeds.coe_compl,
    TopologicalSpace.Closeds.coe_mk, compl_compl] using hzv
  have : Subsingleton (cohomologyOn M n (U ⊓ V)) := hinf.symm ▸ hc
  have hz (z : cohomologyOn M (n + 1) (U ⊔ V)) : z = 0 := by
    have h : mayerVietorisToProdLinear M U V (n + 1) z = 0 := by
      rw [mayerVietorisToProdLinear_apply,
        zero_res_of_puncture hp le_sup_left hsup hU, zero_res_of_puncture hp le_sup_right hsup hV]
      rfl
    obtain ⟨w, hw⟩ := (exact_mayerVietorisδLinear_mayerVietorisToProdLinear M U V n z).mp h
    rw [← hw, Subsingleton.elim w 0, map_zero]
  rw [hsup] at hz
  have : Subsingleton (cohomologyOn M (n + 1) ⊤) := ⟨fun z w ↦ (hz z).trans (hz w).symm⟩
  exact (not_subsingleton_iff_nontrivial.mpr hX)
    (cohomologyOnTopIso M (n + 1)).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

variable {L : InvertibleSheaf X} {k : Type} [Field k]

/-- Nonvanishing opens for the three entries defining the base locus and the minor. -/
def centerProjectionOpens (f : SectionMatrix L) : Fin 4 → X.Opens :=
  ![lineSectionOpen (f 0 2), lineSectionOpen (f 1 2), lineSectionOpen (f 0 0 + f 1 1),
    lineSectionOpen (centerMinor f)]

theorem centerProjectionOpens_cover (f : SectionMatrix L) :
    Finset.univ.sup (centerProjectionOpens f) = (centerProjectionIdeal f).support.compl := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [centerProjectionOpens, lineSectionOpen_eq_support_compl, centerProjectionIdeal,
    centerBaseIdeal]
  ext x
  simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Closeds.coe_compl,
    TopologicalSpace.Closeds.coe_inf, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
  tauto

theorem centerProjectionOpens_affine [X.IsSeparated] (a : X ⟶ Spec (.of k))
    [IsProper a] (hL : HasAffineNonvanishingCover L) (f : SectionMatrix L) (i : Fin 4) :
    IsAffineOpen (centerProjectionOpens f i) := by
  have h (s : LineSection L) : IsAffineOpen (lineSectionOpen s) :=
    affine_nonvanishing_of_proper a hL _
  fin_cases i
  · exact h _
  · exact h _
  · exact h _
  · exact affine_nonvanishing_of_proper a (hL.tensorProduct hL) _

/-- The four affine opens suffice for every quasi-coherent coefficient sheaf. -/
theorem centerProjection_complement_vanishing [X.IsSeparated] (a : X ⟶ Spec (.of k))
    [IsProper a] (hL : HasAffineNonvanishingCover L) (f : SectionMatrix L)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (cohomologyOn M n (centerProjectionIdeal f).support.compl) := by
  rw [← centerProjectionOpens_cover]
  refine subsingleton_cohomologyOn_sup_of_card_le M Finset.univ_nonempty _ ?_ n (by simpa)
  intro t _ ht i
  have hW : IsAffineOpen (t.inf (centerProjectionOpens f)) := by
    rw [Finset.inf_eq_iInf]
    exact IsAffineOpen.biInf _ t.finite_toSet ht fun j _ ↦ centerProjectionOpens_affine a hL f j
  exact subsingleton_cohomologyOn_succ_of_isAffineOpen M hW i

theorem vertex_support_subset_centerProjection (f : SectionMatrix L) :
    (vertexIdeal f).support ≤ (centerProjectionIdeal f).support := by
  apply support_antitone
  rw [centerProjectionIdeal_eq]
  refine sup_le ?_ (determinantalIdeal_le_vertex f)
  rw [← ker_subschemeι (vertexIdeal f), ← map_bot, le_map_iff_comap_le]
  exact (centerBaseIdeal_comap_eq_bot_of_vertex (vertexIdeal f).subschemeι f (by simp)).le

/-- The only remaining cohomology inputs are on the fixed abelian sixfold,
independent of the matrix and its incidence schemes. -/
theorem abelian_center_connected_of_puncture (f : SectionMatrix fourfoldHyperplane)
    (M : fourfoldAbelianBase.toScheme.Modules) [M.IsQuasicoherent]
    (hp : PunctureVanishing M 6) (hX : Nontrivial (Cohomology M 6)) :
    ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom f).subscheme := by
  let A := fourfoldAbelianBase.toScheme
  let a := fourfoldAbelianBase.toOver.hom
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace a
  have : A.IsSeparated := ⟨by rw [← terminal.comp_from a]; infer_instance⟩
  rw [center_connected_iff_projection]
  refine ⟨?_, preconnected_of_puncture (n := 5) hp hX _
    (centerProjection_complement_vanishing a fourfoldHyperplane_hasAffineNonvanishingCover f M 5
      (by decide))⟩
  obtain ⟨z⟩ := abelian_matrix_vertex_nonempty f
  refine ⟨(vertexIdeal f).subschemeι z, vertex_support_subset_centerProjection f ?_⟩
  change _ ∈ ((vertexIdeal f).support : Set A)
  rw [← range_subschemeι]
  exact Set.mem_range_self _

end DKInequality.ProjectiveFourfold
