module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Nonzero stalks along a multisection

The support of a finite type quasi-coherent sheaf is the zero locus of its
zeroth Fitting ideal and commutes with pullback. Under affine direct image
a section witnessing support still witnesses support at the image point.
-/

open AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X Y : Scheme.{0}}

/-- A stalk of a quasi-coherent sheaf is nonzero precisely when the
corresponding prime on an affine chart supports the module of sections. -/
theorem nontrivial_stalk_iff_mem_support (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Nontrivial (M.presheaf.stalk x) ↔
      hU.primeIdealOf ⟨x, hx⟩ ∈ Module.support Γ(X, U) Γ(M, U) := by
  have := M.isLocalizedModule_germₗ ⟨x, hx⟩ hU
  let := M.moduleSectionStalk (U := U) ⟨x, hx⟩
  rw [Module.mem_support_iff]
  exact (IsLocalizedModule.iso (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (M.germₗ ⟨x, hx⟩)).toEquiv.nontrivial_congr.symm

/-- The zeroth Fitting ideal cuts out the support, set-theoretically. -/
theorem nontrivial_stalk_iff_mem_fittingIdeal (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    Nontrivial (M.presheaf.stalk x) ↔
      x ∈ (M.fittingIdeal (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property) 0).support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have := M.finite_sections_of_isAffineOpen U hU
  let p := hU.primeIdealOf ⟨x, hxU⟩
  have hz (I : Ideal Γ(X, U)) : x ∈ X.zeroLocus (U := U) I ↔ I ≤ p.asIdeal := by
    simp [Scheme.mem_zeroLocus_iff, hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩, p,
      IsConcreteLE.le_iff]
  rw [nontrivial_stalk_iff_mem_support M hU hxU,
    Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU,
    Scheme.Modules.fittingIdeal_ideal, hz, TauCeti.fittingIdeal_le_iff_lt_finrank,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact (Module.finrank_pos_iff_of_free ..).symm

/-- Pullback preserves nonvanishing of stalks for finite type
quasi-coherent sheaves along any morphism. -/
theorem nontrivial_stalk_pullback_of_finiteType (i : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (y : Y) :
    Nontrivial (((pullback i).obj M).presheaf.stalk y) ↔
      Nontrivial (M.presheaf.stalk (i y)) := by
  rw [nontrivial_stalk_iff_mem_fittingIdeal, nontrivial_stalk_iff_mem_fittingIdeal M,
    Scheme.Modules.fittingIdeal_pullback, Scheme.IdealSheafData.support_comap]
  rfl

/-- Restricting a finitely presented sheaf to a multisection detects the
original support at each of its points. -/
theorem nontrivial_stalk_pullback (i : Y ⟶ X) [IsAffineHom i]
    (M : X.Modules) [M.IsFinitePresentation] (y : Y) :
    Nontrivial (((pullback i).obj M).presheaf.stalk y) ↔ Nontrivial (M.presheaf.stalk (i y)) :=
  nontrivial_stalk_pullback_of_finiteType i M y

/-- The image of the support under an affine morphism is contained in the
support of the direct image. No finite generation is required here. -/
theorem nontrivial_stalk_pushforward_of_affine (i : Y ⟶ X) [IsAffineHom i]
    (M : Y.Modules) [M.IsQuasicoherent] (y : Y) (h : Nontrivial (M.presheaf.stalk y)) :
    Nontrivial (((pushforward i).obj M).presheaf.stalk (i y)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (i y)) isOpen_univ
  have hy : y ∈ i ⁻¹ᵁ U := hyU
  have hV := hU.preimage i
  rw [nontrivial_stalk_iff_mem_support M hV hy, Module.mem_support_iff'] at h
  rw [nontrivial_stalk_iff_mem_support _ hU hyU,
    ← IsAffineOpen.comap_primeIdealOf_appLE (f := i) U hU (i ⁻¹ᵁ U) hV le_rfl hy,
    i.appLE_eq_app, Module.mem_support_iff']
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun r hr ↦ ?_⟩
  rw [pushforward_obj_smul]
  exact hm (i.app U r) hr

/-- In particular a sheaf nonzero at a point of a finite multisection
has direct image nonzero at the corresponding base point. -/
theorem nontrivial_stalk_pushforward (i : Y ⟶ X) [IsFinite i] [IsLocallyNoetherian X]
    (M : Y.Modules) [M.IsFinitePresentation] (y : Y) (h : Nontrivial (M.presheaf.stalk y)) :
    Nontrivial (((pushforward i).obj M).presheaf.stalk (i y)) :=
  nontrivial_stalk_pushforward_of_affine i M y h

end DKInequality