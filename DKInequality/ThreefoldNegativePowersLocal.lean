module

public import DKInequality.ThreefoldNegativePowersInjective
import DKInequality.FourfoldImageDualFrame

/-! Local formulas for the action of infinitesimal variations. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section
variable {X : Scheme.{0}} {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
  (n : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) {W : X.Opens}

/-- The contraction evaluates the left tensor factor. -/
theorem multiply_product_app (u : Γ(I.sheaf,W)) (v : Γ((I^n).sheaf,W)) :
    (multiply hI n φ).app W ((productIso hI n).hom.app W (tmulRight I.sheaf v u)) =
      (show Γ(X,W) from φ.app W u) • v := by
  let r : Γ(X,W) := φ.app W u
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, productIso_multiply,
    Hom.comp_app, ConcreteCategory.comp_apply, whiskerRight_app_tmul]
  have hr : tmulRight (𝟙_ X.Modules) v (φ.app W u) =
      r • tmulRight (𝟙_ X.Modules) v (1 : Γ(X,W)) := by
    exact (congrArg (tmulRight (𝟙_ X.Modules) v) (mul_one r).symm).trans
      ((tmulRight (𝟙_ X.Modules) v).map_smul r (1 : Γ(X,W)))
  rw [hr, ← leftUnitor_inv_app_tmul, Hom.app_smul, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app]
  rfl

theorem product_app (u : Γ(I.sheaf,W)) (v : Γ((I^n).sheaf,W)) :
    (I^(n+1)).sheafι.app W ((productIso hI n).hom.app W (tmulRight I.sheaf v u)) =
      (show Γ(X,W) from I.sheafι.app W u) * (show Γ(X,W) from (I^n).sheafι.app W v) := by
  have he := multiply_product_app hI n I.sheafι u v
  rw [multiply_inclusion] at he
  rw [← inclusion_sheafι I n, Hom.comp_app, ConcreteCategory.comp_apply, he, Hom.app_smul]
  rfl

/-- One-step contraction sends a local expression f^(n+1) a to r f^n a.
No generation condition on f is necessary. -/
theorem multiply_app (hw : IsAffineOpen W) (f r a : Γ(X,W)) (hf : f ∈ I.sections W)
    (hφ : φ.app W (I.sectionMk f hf) = r) (x : Γ((I^(n+1)).sheaf,W))
    (hx : (I^(n+1)).sheafι.app W x = f^(n+1)*a) :
    (I^n).sheafι.app W ((multiply hI n φ).app W x) = r*f^n*a := by
  have hn : f^n*a ∈ (I^n).sections W := by
    rw [(I^n).sections_eq_ideal ⟨W,hw⟩, ideal_pow, Pi.pow_apply, ← I.sections_eq_ideal]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf n)
  let u := I.sectionMk f hf
  let v := (I^n).sectionMk _ hn
  have he : x = (productIso hI n).hom.app W (tmulRight I.sheaf v u) := by
    apply (I^(n+1)).sheafι_app_injective W
    rw [hx, product_app, show I.sheafι.app W u = f from I.sheafι_app_sectionMk _ _,
      show (I^n).sheafι.app W v = f^n*a from (I^n).sheafι_app_sectionMk _ _,
      pow_succ', mul_assoc]
  rw [he, multiply_product_app, Hom.app_smul, show φ.app W u = r from hφ,
    show (I^n).sheafι.app W v = f^n*a from (I^n).sheafι_app_sectionMk _ _]
  exact (mul_assoc r (f^n) a).symm

end

local notation "A" => threefoldAbelianBase.toScheme
local notation "L" => threefoldSurfaceLine
variable (σ : LineSection L) (hσ : σ ≠ 0)
local notation "I" => (threefoldSurfaceInclusion σ).ker

theorem local_frame {W : (A).Opens} (hw : IsAffineOpen W) (v : Γ((L).obj,W))
    (hv : (L).obj.nonvanishingLocus v = W) :
    ∃ e : Γ((A),W) ≃ₗ[Γ((A),W)] Γ((L).dual.obj,W), ∀ (t : LineSection L) (c : Γ((A),W)),
      t.app W (1 : Γ((A),W)) = c • v → (dualFunctional t).app W (e 1) = c := by
  let U : (A).affineOpens := ⟨W,hw⟩
  have hg : ∀ (B : (A).Opens) (i : B ⟶ W),
      Function.Bijective fun r : Γ((A), B) ↦ r • (L).obj.presheaf.map i.op v := by
    intro B i
    simpa only [Category.comp_id] using
      (le_nonvanishingLocus_iff v (𝟙 W)).mp hv.ge B i
  let e := normalizedDualFrameOfGenerator L U v hg
  exact ⟨e, fun t c h ↦ sectionCoefficient_eq_of_app_one L t U e v c
    (normalizedDualFrameOfGenerator_pairing L U v hg) h⟩

/-- The local equation of the surface generates its ideal. -/
theorem equation_sections {W : (A).Opens} (hw : IsAffineOpen W) (v : Γ((L).obj,W))
    (hv : (L).obj.nonvanishingLocus v = W) (f : Γ((A),W))
    (hσf : σ.app W (1 : Γ((A),W)) = f • v) :
    (I).sections W = Ideal.span {f} := by
  obtain ⟨e, he⟩ := local_frame hw v hv
  have hc : sectionCoefficient L σ ⟨W,hw⟩ e = f := he σ f hσf
  rw [threefoldSurfaceInclusion, ker_subschemeι, sections_eq_ideal _ ⟨W,hw⟩,
    sectionZeroIdeal_ideal_eq_span_coefficient L σ ⟨W,hw⟩ e, hc]

/-- In a common frame where the equation and variation have coefficients
f and r, the induced functional on the ideal sends f to r. -/
theorem variation_app (s : Γ((L).obj,⊤)) {W : (A).Opens} (hw : IsAffineOpen W)
    (v : Γ((L).obj,W)) (hv : (L).obj.nonvanishingLocus v = W) (f r : Γ((A),W))
    (hσf : σ.app W (1 : Γ((A),W)) = f • v)
    (hsr : (L).obj.presheaf.map W.leTop.op s = r • v)
    (hf : f ∈ (I).sections W) :
    (variation σ hσ s).app W ((I).sectionMk f hf) = r := by
  obtain ⟨d, hd⟩ := local_frame hw v hv
  have he : (I).sectionMk f hf = (idealIso σ hσ).hom.app W (d 1) := by
    apply (I).sheafι_app_injective W
    rw [sheafι_app_sectionMk, ← ConcreteCategory.comp_apply, ← Hom.comp_app, idealIso_ι]
    exact (hd σ f hσf).symm
  rw [he, ← ConcreteCategory.comp_apply, ← Hom.comp_app, variation, Iso.hom_inv_id_assoc]
  apply hd
  let t : LineSection L := (L).obj.unitHomEquivTop.symm s
  have heval : t.app ⊤ (1 : Γ((A),⊤)) = s :=
    (unitHomEquivTop_apply (L).obj _).symm.trans (Equiv.apply_symm_apply _ _)
  change t.app W (1 : Γ((A),W)) = _
  rw [← LineSection.restrict_app_one, heval, hsr]

/-- Local equation for multiplication by a variation on each ideal power. -/
theorem variation_multiply_app (s : Γ((L).obj,⊤)) (n : ℕ) {W : (A).Opens}
    (hw : IsAffineOpen W) (v : Γ((L).obj,W)) (hv : (L).obj.nonvanishingLocus v = W)
    (f r a : Γ((A),W)) (hσf : σ.app W (1 : Γ((A),W)) = f • v)
    (hsr : (L).obj.presheaf.map W.leTop.op s = r • v)
    (x : Γ(((I)^(n+1)).sheaf,W)) (hx : ((I)^(n+1)).sheafι.app W x = f^(n+1)*a) :
    ((I)^n).sheafι.app W
      ((multiply (surfaceCartier σ hσ) n (variation σ hσ s)).app W x) = r*f^n*a := by
  have hf : f ∈ (I).sections W := by
    rw [equation_sections σ hw v hv f hσf]
    exact Ideal.subset_span (Set.mem_singleton f)
  exact multiply_app (surfaceCartier σ hσ) n (variation σ hσ s) hw f r a hf
    (variation_app σ hσ s hw v hv f r hσf hsr hf) x hx

end DKInequality.ThreefoldNegativePowers
