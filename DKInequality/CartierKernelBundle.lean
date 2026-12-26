module

public import DKInequality.BundleResolution
public import DKInequality.ThreefoldDerivedResolution
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension

/-!
# Elementary transformations along an effective Cartier divisor

On each affine open the direct image of a vector bundle on the divisor is a
summand of finitely many copies of the direct image of its structure sheaf.
The Cartier ideal resolves the latter in length one. We verify finite generation
of the kernel on affine opens, so no Noetherian assumption is needed.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace LocalProjectiveBound

private theorem restrictScalars_projective {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : ModuleCat.{0} S) [Module.Finite S P] [Module.Projective S P]
    {d : ℕ} (h : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars φ).obj (ModuleCat.of S S)) d) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars φ).obj P) d := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S P
  let G := ModuleCat.restrictScalars.{0} φ
  let Q := ModuleCat.of S (Fin n → S)
  let r : Retract (G.obj P) (G.obj Q) :=
    ⟨G.map (ModuleCat.ofHom g), G.map (ModuleCat.ofHom f), by
      rw [← G.map_comp, ← G.map_id]
      apply congrArg G.map
      exact ModuleCat.hom_ext hfg⟩
  let A := fun _ : Fin n ↦ G.obj (ModuleCat.of S S)
  have hA : HasProjectiveDimensionLT (∐ A) (d + 1) :=
    hasProjectiveDimensionLT_of_isColimit_cofan (coproductIsCoproduct A) _ (fun _ ↦ h)
  let e : ∐ A ≅ G.obj Q := (biproduct.isoCoproduct A).symm ≪≫ ModuleCat.biproductIsoPi A
  have : HasProjectiveDimensionLT (G.obj Q) (d + 1) :=
    hasProjectiveDimensionLT_of_iso e _
  exact r.hasProjectiveDimensionLT (d + 1)

variable {D Y : Scheme.{0}} (i : D ⟶ Y)

/-- For an affine morphism, a projective dimension bound on the direct image
of its structure sheaf also bounds the direct images of all vector bundles. -/
theorem affinePushforward [IsAffineHom i] {d : ℕ}
    (h : LocalProjectiveBound ((pushforward i).obj (SheafOfModules.unit D.ringCatSheaf)) d)
    (E : FiniteLocallyFreeSheaf D) :
    LocalProjectiveBound ((pushforward i).obj E.obj) d := by
  intro U hU
  let P := (sectionsFunctor (i ⁻¹ᵁ U)).obj E.obj
  obtain ⟨hfin, hproj⟩ : Module.Finite Γ(D, i ⁻¹ᵁ U) P ∧ Module.Projective Γ(D, i ⁻¹ᵁ U) P :=
    (isFiniteLocallyFree_iff_forall_isAffineOpen E.obj).mp E.property _ (hU.preimage i)
  exact restrictScalars_projective (i.app U).hom P (d := d) (h U hU)

open CoherentDerived

variable [IsClosedImmersion i]

/-- The defining sequence of an effective Cartier divisor is a resolution
of its structure sheaf by two line bundles. -/
theorem cartierStructure (hi : i.ker.IsEffectiveCartier) :
    LocalProjectiveBound ((pushforward i).obj (SheafOfModules.unit D.ringCatSheaf)) 1 := by
  intro U hU
  let F : Y.Modules ⥤ ModuleCat Γ(Y, U) :=
    SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation Y.ringCatSheaf _))
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hs := closedSequence_shortExact i
  have hS : ((closedSequence i).map F).ShortExact :=
    { exact := hs.exact.map_of_mono_of_preservesKernel F hs.mono_f inferInstance
      mono_f := F.map_mono i.ker.sheafι
      epi_g := (ModuleCat.epi_iff_surjective (F.map (restrictClosed i))).mpr
        (i.app_surjective U hU) }
  have hp : Projective (F.obj (closedSequence i).X₂) :=
    (IsProjective.iff_projective _).mp
      (inferInstanceAs (Module.Projective Γ(Y, U) Γ(Y, U)))
  have hI : Projective (F.obj i.ker.sheaf) := by
    rw [← hi.toInvertibleSheaf_obj]
    let L := (InvertibleSheaf.toFiniteLocallyFree Y).obj hi.toInvertibleSheaf
    exact (IsProjective.iff_projective _).mp
      (((isFiniteLocallyFree_iff_forall_isAffineOpen L.obj).mp L.property U hU).2)
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 hp).mpr
    ((projective_iff_hasProjectiveDimensionLE_zero _).mp hI)

/-- A bundle supported on an effective Cartier divisor has local projective
dimension at most one on the ambient scheme. -/
theorem cartierPushforward (hi : i.ker.IsEffectiveCartier) (E : FiniteLocallyFreeSheaf D) :
    LocalProjectiveBound ((pushforward i).obj E.obj) 1 :=
  affinePushforward i (cartierStructure i hi) E

end LocalProjectiveBound

variable {D Y : Scheme.{0}}

/-- A bundle surjecting onto a finitely presented module of local projective
dimension at most one has a finite locally free kernel. -/
theorem LocalProjectiveBound.kernel_bundle {M : Y.Modules} [M.IsFinitePresentation]
    (h : LocalProjectiveBound M 1) (V : FiniteLocallyFreeSheaf Y) (f : V.obj ⟶ M)
    [Epi f] : Scheme.Modules.isFiniteLocallyFree Y (Limits.kernel f) := by
  have hk := h.kernel (d := 0) V f
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen (Limits.kernel f)).mpr
  intro U hU
  refine ⟨?_, (IsProjective.iff_projective _).mpr
    ((projective_iff_hasProjectiveDimensionLE_zero _).mpr (hk U hU))⟩
  let F : Y.Modules ⥤ ModuleCat Γ(Y, U) :=
    SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation Y.ringCatSheaf _))
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : Module.Finite Γ(Y, U) (F.obj V.obj) :=
    ((isFiniteLocallyFree_iff_forall_isAffineOpen V.obj).mp V.property U hU).1
  have : Module.FinitePresentation Γ(Y, U) (F.obj M) :=
    M.finitePresentation_sections_of_isAffineOpen U hU
  have hs : Function.Surjective (F.map f).hom := f.app_surjective_of_epi_of_isAffineOpen U hU
  have : Module.Finite Γ(Y, U) (LinearMap.ker (F.map f).hom) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker _ hs)
  let e := PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)
  exact Module.Finite.equiv e.toLinearEquiv.symm

variable (i : D ⟶ Y) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (V : FiniteLocallyFreeSheaf Y) (E : FiniteLocallyFreeSheaf D)

include hi in
/-- Finite presentation for a bundle pushed forward along a Cartier immersion. -/
theorem cartierPushforward_isFinitePresentation :
    ((pushforward i).obj E.obj).IsFinitePresentation := by
  have : LocallyOfFinitePresentation i := by
    apply IsClosedImmersion.locallyOfFinitePresentation_iff_exists_fg.mpr
    intro x
    obtain ⟨U, hx, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff i.ker).mp hi x
    refine ⟨U, hx, ?_⟩
    rw [hUa]
    exact Submodule.fg_span_singleton a
  infer_instance

include hi in
/-- The elementary transformation of a vector bundle along a quotient bundle
on an effective Cartier divisor is again a vector bundle. -/
theorem cartierKernel_isFiniteLocallyFree
    (f : V.obj ⟶ (pushforward i).obj E.obj) [Epi f] :
    Scheme.Modules.isFiniteLocallyFree Y (Limits.kernel f) := by
  have := cartierPushforward_isFinitePresentation i hi E
  exact (LocalProjectiveBound.cartierPushforward i hi E).kernel_bundle V f

/-- The kernel with its vector bundle structure. -/
def cartierKernelBundle (h : i.ker.IsEffectiveCartier)
    (f : V.obj ⟶ (pushforward i).obj E.obj) [Epi f] : FiniteLocallyFreeSheaf Y :=
  ⟨Limits.kernel f, cartierKernel_isFiniteLocallyFree i h V E f⟩

include hi in
/-- The short exact sequence form, for a kernel given by its inclusion. -/
theorem cartierKernel_isFiniteLocallyFree_of_shortExact
    {K : Y.Modules} (j : K ⟶ V.obj) (f : V.obj ⟶ (pushforward i).obj E.obj)
    (w : j ≫ f = 0) (hs : (ShortComplex.mk j f w).ShortExact) :
    Scheme.Modules.isFiniteLocallyFree Y K := by
  have : Epi f := hs.epi_g
  let e : kernel f ≅ K := (kernelIsKernel f).conePointUniqueUpToIso hs.fIsKernel
  exact (Scheme.Modules.isFiniteLocallyFree Y).prop_of_iso e
    (cartierKernel_isFiniteLocallyFree i hi V E f)

end DKInequality