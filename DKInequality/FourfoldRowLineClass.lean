module

public import DKInequality.FourfoldRowLineEquations
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Computing the class of a row ideal by cancelling one coordinate divisor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Scheme}

/-- A section nonvanishing somewhere on an integral scheme cuts out the
effective Cartier divisor with inverse ideal class. -/
theorem row_section_class [IsIntegral X] (L : InvertibleSheaf X) (s : LineSection L)
    (x : X) (hx : x ∉ (sectionZeroIdeal _ s).support) :
    ∃ hI : (sectionZeroIdeal L s).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
  let e : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ _) := eqToIso (InvertibleSheaf.dual_obj L)
  let ψ := (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  have hψ : ψ ≠ 0 := by
    intro hz
    have hs : s = 0 := by
      rw [← (Scheme.Modules.dualHomUnitEquiv L.obj).apply_symm_apply s]
      change Scheme.Modules.dualHomUnitEquiv L.obj ψ = 0
      rw [hz, Scheme.Modules.dualHomUnitEquiv_zero]
    rw [hs, sectionZeroIdeal_zero, support_bot] at hx
    exact hx trivial
  have hφ : e.hom ≫ ψ ≠ 0 := fun h ↦ hψ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp h)
  have := L.dual.mono_of_ne_zero_to_unit _ hφ
  let hI := L.dual.isEffectiveCartier_imageIdealSheaf (e.hom ≫ ψ)
  exact ⟨hI, (L.dual.mk_toInvertibleSheaf_imageIdealSheaf (e.hom ≫ ψ)).trans
    (LineBundleClass.inv_mk L).symm⟩

/-- Multiplying the row ideal by a nonzero coordinate ideal gives a section
ideal of the original line bundle. The positive twist is the ideal line
bundle after the original line has been trivialized. -/
theorem row_ideal_class [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (L M : InvertibleSheaf X) (s : Fin 3 → LineSection L) (t : Fin 3 → LineSection M)
    (ht : (⨆ k, sectionZeroIdeal _ (t k)) = ⊤)
    (he : ∀ k, I * sectionZeroIdeal _ (t k) = sectionZeroIdeal _ (s k)) :
    LineBundleClass.mk hI.toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ * LineBundleClass.mk M := by
  have := hI.isSchemeTheoreticallyDominant_support_compl_ι
  obtain ⟨x⟩ := (Scheme.Opens.ι I.support.compl).denseRange.nonempty
  have hx : x.val ∉ I.support := x.property
  obtain ⟨k, hk⟩ : ∃ k, x.val ∉ (sectionZeroIdeal _ (t k)).support := by
    by_contra! hh
    have hz : x.val ∈ (⨆ k, sectionZeroIdeal _ (t k)).support := by
      rw [support_iSup]
      exact TopologicalSpace.Closeds.mem_iInf.mpr hh
    rw [ht, (support_eq_bot_iff (⊤ : X.IdealSheafData)).mpr rfl] at hz
    exact hz
  have hs : x.val ∉ (sectionZeroIdeal _ (s k)).support := by
    rw [← he, support_mul]
    rintro (h | h)
    · exact hx h
    · exact hk h
  obtain ⟨ht', htc⟩ := row_section_class M (t k) x.val hk
  obtain ⟨hs', hsc⟩ := row_section_class L (s k) x.val hs
  have hclass := LineBundleClass.mk_toInvertibleSheaf_congr
    (TauCeti.isEffectiveCartier_mul hI ht') hs' (he k)
  rw [LineBundleClass.mk_toInvertibleSheaf_mul hI ht', htc, hsc] at hclass
  exact mul_inv_eq_iff_eq_mul.mp hclass

/-- A local generator over the base trivializes the restriction of its line bundle. -/
theorem frame_restriction_class (L : InvertibleSheaf Y) (V : Y.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val) :
    LineBundleClass.pullback V.val.ι (LineBundleClass.mk L) = 1 := by
  have : IsAffine V.val.toScheme := V.property
  let U : V.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let M := (InvertibleSheaf.pullback V.val.ι).obj L
  have hu : U.val ≤ V.val.ι ⁻¹ᵁ V.val := fun x _ ↦ x.property
  let s : Γ(M.obj, ⊤) := V.val.ι.pullbackSectionsLE L.obj V.val U.val hu v
  have hs : ⊤ ≤ M.obj.nonvanishingLocus s :=
    (nonvanishingLocus_pullback_affine_frame V.val.ι L V U hu v hv).ge
  have := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M.obj.sectionsEquivTop.symm s)
    fun W ↦ by
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs W.unop W.unop.leTop
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_one_iff.mpr
    ⟨(asIso (M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm s))).symm⟩

end DKInequality.ProjectiveFourfold
