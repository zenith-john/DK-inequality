module

public import DKInequality.TwistTraceGeneric
public import DKInequality.TwistTransport
public import DKInequality.SupportStalk
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import DKInequality.BundleResolution
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import all DKInequality.ThreefoldTwistDescent
import all DKInequality.TwistTrace
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-! A retraction after twisting by a coherent sheaf of positive generic rank can
be tested on its dual on a large open. The normalized trace there gives a retraction
which extends by the Hartogs theorem for the structure sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {X : Scheme.{0}} [IsIntegral X]

/-- A retraction of a map out of the unit extends across a closed set of
codimension at least two on a locally Noetherian normal integral scheme. -/
theorem splitMono_of_large_open [IsLocallyNoetherian X] [IsNormalScheme X]
    (U : X.Opens) (hu : ∀ x : X, Order.coheight x ≤ 1 → x ∈ U)
    {V : X.Modules} (a : 𝟙_ X.Modules ⟶ V)
    (ha : IsSplitMono ((Scheme.Modules.pullback U.ι).map a)) : IsSplitMono a :=
  split_of_pullback_isIso_app U.ι (hartogs_isIso_app U hu) a ha

omit [IsIntegral X] in
/-- Dualizing the restriction to the open is the same as restricting the dual. -/
private theorem dual_bundle_restrict (U : X.Opens)
    (M : X.Modules) [M.IsFinitePresentation]
    (hb : isFiniteLocallyFree U.toScheme
      ((Scheme.Modules.pullback U.ι).obj ((ihom M).obj (𝟙_ X.Modules)))) :
    isFiniteLocallyFree U.toScheme
      ((ihom ((Scheme.Modules.pullback U.ι).obj M)).obj (𝟙_ U.toScheme.Modules)) := by
  let F := Scheme.Modules.pullback U.ι
  have : IsIso ((pullbackIhomComparison M U.ι).app (𝟙_ X.Modules)) :=
    U.ι.isIso_pullbackIhomComparison_app M (𝟙_ X.Modules)
  let e : F.obj ((ihom M).obj (𝟙_ X.Modules)) ≅
      (ihom (F.obj M)).obj (𝟙_ U.toScheme.Modules) :=
    asIso ((pullbackIhomComparison M U.ι).app (𝟙_ X.Modules)) ≪≫
      (ihom (F.obj M)).mapIso (pullbackObjUnitIso U.ι)
  exact (isFiniteLocallyFree _).prop_of_iso e hb

/-- The trace computation needs a bundle only on an open containing all points
of codimension zero and one. The original sheaf may have torsion. -/
theorem splitMono_of_tensor_on_large_open [IsLocallyNoetherian X] [IsNormalScheme X]
    (p : X ⟶ Spec (.of ℂ)) {V : X.Modules} (a : 𝟙_ X.Modules ⟶ V)
    (M : X.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint X))) (ha : IsSplitMono (a ▷ M))
    (U : X.Opens) (hu : ∀ x : X, Order.coheight x ≤ 1 → x ∈ U)
    (hb : isFiniteLocallyFree U.toScheme
      ((Scheme.Modules.pullback U.ι).obj ((ihom M).obj (𝟙_ X.Modules)))) :
    IsSplitMono a := by
  refine splitMono_of_large_open U hu a ?_
  have : Nonempty U.toScheme := ⟨⟨genericPoint X, hu _
    ((Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint).trans_le
      zero_le_one)⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let F := Scheme.Modules.pullback U.ι
  let e := pullbackObjUnitIso U.ι
  let f := e.inv ≫ F.map a
  have hn : Nontrivial ((F.obj M).presheaf.stalk (genericPoint U.toScheme)) := by
    apply (nontrivial_stalk_pullback_of_finiteType U.ι M _).mpr
    rw [genericPoint_eq_of_isOpenImmersion U.ι]
    exact hm
  have hf : IsSplitMono (f ▷ F.obj M) := by
    have : IsSplitMono (F.map a ▷ F.obj M) := splitTensor_pullback U.ι a M ha
    unfold f
    rw [comp_whiskerRight]
    infer_instance
  let N : FiniteLocallyFreeSheaf U.toScheme := ⟨_, dual_bundle_restrict U M hb⟩
  have hN : ¬ IsZero N.obj := dual_not_isZero (F.obj M) hn
  let _ := schemeGroundFieldLinear (U.ι ≫ p)
  let := N.exactPairingObjDual
  have : IsSplitMono f := splitMono_of_invertible_dimension f N.obj N.dual.obj
    (dimension_isIso N hN) (splitMono_tensor_dual (F.obj M) f hf)
  have he : F.map a = e.hom ≫ f := by simp [f]
  change IsSplitMono (F.map a)
  rw [he]
  infer_instance

end DKInequality.TwistTrace

namespace DKInequality.TwistTrace

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X : Scheme.{0}} (N : X.Modules) [N.IsQuasicoherent]

/-- The module free locus on an affine chart agrees with freeness of the stalk. -/
private theorem mem_freeLocus_iff {W : X.Opens} (hW : IsAffineOpen W) (x : W) :
    hW.primeIdealOf x ∈ Module.freeLocus Γ(X, W) Γ(N, W) ↔
      Module.Free (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  have := hW.isLocalization_stalk x
  have := N.isLocalizedModule_germₗ x hW
  let := N.moduleSectionStalk x
  exact Module.mem_freeLocus_of_isLocalization (hW.primeIdealOf x)
    (X.presheaf.stalk x) (N.presheaf.stalk x) (N.germₗ x)

omit [N.IsQuasicoherent] in
private theorem sections_injection {P : X.Modules} (i : N ⟶ P) [Mono i] (W : X.Opens) :
    ∃ f : Γ(N, W) →ₗ[Γ(X, W)] Γ(P, W), Function.Injective f := by
  let F : X.Modules ⥤ ModuleCat Γ(X, W) :=
    SheafOfModules.evaluation X.ringCatSheaf (Opposite.op W)
  have : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf _))
  exact ⟨(F.map i).hom, (ModuleCat.mono_iff_injective _).mp (F.map_mono i)⟩

variable [IsLocallyNoetherian X] (B : FiniteLocallyFreeSheaf X)
    (i : N ⟶ B.obj) [Mono i]

include i in
omit [N.IsQuasicoherent] in
private theorem finitePresentation_sections_of_mono {W : X.Opens} (hW : IsAffineOpen W) :
    Module.FinitePresentation Γ(X, W) Γ(N, W) := by
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have := ((isFiniteLocallyFree_iff_forall_isAffineOpen B.obj).mp B.property W hW).1
  obtain ⟨f, hf⟩ := sections_injection N i W
  have : Module.Finite Γ(X, W) Γ(N, W) := Module.Finite.of_injective f hf
  exact Module.finitePresentation_of_finite _ _

include i in
private theorem isOpen_free_stalk_of_mono :
    IsOpen {x : X | Module.Free (X.presheaf.stalk x) (N.presheaf.stalk x)} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let T : Set W := hW.primeIdealOf ⁻¹' Module.freeLocus Γ(X, W) Γ(N, W)
  have ht : IsOpen T := by
    have := finitePresentation_sections_of_mono N B i hW
    exact Module.isOpen_freeLocus.preimage
      (show Continuous hW.primeIdealOf from hW.isoSpec.hom.continuous)
  refine ⟨Scheme.Opens.ι W '' T, ?_, (Scheme.Opens.ι W).isOpenMap T ht, ⟨⟨x, hxW⟩,
    (mem_freeLocus_iff N hW ⟨x, hxW⟩).mpr hx, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (mem_freeLocus_iff N hW y).mp hy

include i in
private theorem bundle_on_free_open (U : X.Opens)
    (hU : ∀ x ∈ U, Module.Free (X.presheaf.stalk x) (N.presheaf.stalk x)) :
    isFiniteLocallyFree U.toScheme ((Scheme.Modules.pullback U.ι).obj N) := by
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen _).mpr
  intro V hV
  let W := U.ι ''ᵁ V
  have hW : IsAffineOpen W := hV.image_of_isOpenImmersion U.ι
  have := finitePresentation_sections_of_mono N B i hW
  have hp : Module.Projective Γ(X, W) Γ(N, W) := by
    apply Module.freeLocus_eq_univ_iff.mp
    refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
    let y : W := hW.isoSpec.inv q
    have hy : hW.primeIdealOf y = q := Scheme.inv_hom_apply hW.isoSpec q
    have hmem : (y : X) ∈ U := by
      obtain ⟨z, _, hz⟩ := y.property
      exact hz ▸ z.property
    exact hy ▸ (mem_freeLocus_iff N hW y).mpr (hU y hmem)
  have hb := (isFiniteLocallyFree_pullback_fromSpec_iff N hW).mpr ⟨inferInstance, hp⟩
  have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  have hr : Set.range (hV.fromSpec ≫ U.ι) ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact ⟨hV.fromSpec z, hV.range_fromSpec.le ⟨z, rfl⟩, rfl⟩
  let g := IsOpenImmersion.lift hW.fromSpec (hV.fromSpec ≫ U.ι) hr
  have hg : g ≫ hW.fromSpec = hV.fromSpec ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  let e := pullbackComp g hW.fromSpec ≪≫ pullbackCongr hg ≪≫ (pullbackComp hV.fromSpec U.ι).symm
  apply (isFiniteLocallyFree_pullback_fromSpec_iff _ hV).mp
  apply (isFiniteLocallyFree _).prop_of_iso (e.app N)
  obtain ⟨_, _⟩ := hb
  exact ⟨isLocallyFree_pullback g _, isFinitePresentation_pullback g _⟩

variable [IsIntegral X] [IsNormalScheme X]

include i in
private theorem free_stalk_of_mono (x : X) (hx : Order.coheight x ≤ 1) :
    Module.Free (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  rcases eq_or_lt_of_le hx with hx | hx
  · obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    let y : W := ⟨x, hxW⟩
    let R := X.presheaf.stalk x
    let P := hW.primeIdealOf y
    let : Algebra Γ(X, W) R := TopCat.Presheaf.algebra_section_stalk X.presheaf y
    have : IsLocalization.AtPrime R P.asIdeal := hW.isLocalization_stalk y
    have : Module.Flat Γ(X, W) R := IsLocalization.flat R P.asIdeal.primeCompl
    have : IsDiscreteValuationRing R := IsNormalScheme.isDiscreteValuationRing_stalk x hx
    have := finitePresentation_sections_of_mono N B i hW
    obtain ⟨hfin, hp⟩ := (isFiniteLocallyFree_iff_forall_isAffineOpen B.obj).mp B.property W hW
    have hB : Module.Free R (R ⊗[Γ(X, W)] Γ(B.obj, W)) :=
      (Module.mem_freeLocus_iff_tensor P R).mp
        (Set.eq_univ_iff_forall.mp Module.freeLocus_eq_univ P)
    obtain ⟨g, hg⟩ := sections_injection N i W
    let f := g.baseChange R
    have hf : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap g hg
    have : Module.IsTorsionFree R (R ⊗[Γ(X, W)] Γ(N, W)) :=
      hf.moduleIsTorsionFree f (map_smul f)
    apply (mem_freeLocus_iff N hW y).mp
    apply (Module.mem_freeLocus_iff_tensor P R).mpr
    exact Module.free_of_finite_type_torsion_free'
  · have h : x = genericPoint X := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hx))
    subst x
    let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    infer_instance

include i in
/-- A quasi-coherent subsheaf of a vector bundle on a locally Noetherian normal
integral scheme is a vector bundle on an open containing every point of codimension
at most one. -/
theorem exists_large_open_bundle_of_mono :
    ∃ U : X.Opens, (∀ x : X, Order.coheight x ≤ 1 → x ∈ U) ∧
      isFiniteLocallyFree U.toScheme ((Scheme.Modules.pullback U.ι).obj N) := by
  let U : X.Opens := ⟨_, isOpen_free_stalk_of_mono N B i⟩
  exact ⟨U, free_stalk_of_mono N B i, bundle_on_free_open N B i U (fun _ hx ↦ hx)⟩

/-- A presentation by a vector bundle embeds the dual into a bundle. The large
open trace criterion therefore applies already on a normal projective variety. -/
theorem splitMono_of_tensor_normal [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {V : X.Modules} (a : 𝟙_ X.Modules ⟶ V)
    (M : X.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint X))) (ha : IsSplitMono (a ▷ M)) :
    IsSplitMono a := by
  obtain ⟨E, p, hp⟩ := exists_bundle_cover ℂ M
  obtain ⟨U, hu, hb⟩ := exists_large_open_bundle_of_mono
    ((ihom M).obj (𝟙_ X.Modules)) E.dual ((pre p).app (𝟙_ X.Modules))
  exact splitMono_of_tensor_on_large_open (X ↘ Spec (.of ℂ)) a M hm ha U hu hb

/-- On an integral smooth projective complex variety of any dimension, tensoring
by a coherent sheaf with nonzero generic stalk detects split maps out of the unit. -/
theorem splitMono_of_tensor_smooth {n : ℕ} (Y : SmoothProjectiveComplex n)
    {V : Y.scheme.Modules} (a : 𝟙_ Y.scheme.Modules ⟶ V)
    (M : Y.scheme.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint Y.scheme))) (ha : IsSplitMono (a ▷ M)) :
    IsSplitMono a := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : Smooth Y.toBase := SmoothOfRelativeDimension.smooth n (Y.scheme ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : TauCeti.AlgebraicGeometry.IsRegular Y.scheme :=
    ⟨isRegularLocalRing_stalk_of_smooth Y.toBase⟩
  exact splitMono_of_tensor_normal a M hm ha

/-- By transposing a section of a twisted vector bundle quotient, one also
detects split epimorphisms onto the unit. -/
theorem splitEpi_of_tensor_smooth {n : ℕ} (Y : SmoothProjectiveComplex n)
    (V : FiniteLocallyFreeSheaf Y.scheme) (b : V.obj ⟶ 𝟙_ Y.scheme.Modules)
    (M : Y.scheme.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint Y.scheme)))
    (hb : IsSplitEpi (b ▷ M)) : IsSplitEpi b :=
  splitEpi_of_mate V.exactPairingObjDual b
    (splitMono_of_tensor_smooth Y _ M hm (splitMono_mate V.exactPairingObjDual b M hb))

end DKInequality.TwistTrace