module

public import DKInequality.SelfExtensionBundle
public import DKInequality.ThreefoldOpenGraph
public import DKInequality.ThreefoldPointBlowupSmooth
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! Detection of split inclusions by the projection of the elementary transform to the
original surface. The constant section at infinity on the trivial locus gives a retraction
over the punctured surface. Hartogs' theorem for regular functions extends it to the surface. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Surface
variable {S : Scheme.{u}}

private theorem hartogs_isIso_app [IsIntegral S] [IsLocallyNoetherian S] [IsNormalScheme S]
    (U : S.Opens) (hu : ∀ x : S, Order.coheight x ≤ 1 → x ∈ U)
    (W : S.Opens) : IsIso (U.ι.app W) := by
  by_cases hw : Nonempty W
  · let V := U.ι.opensRange ⊓ W
    have hV : Nonempty V := by
      refine ⟨⟨genericPoint S, ?_, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W⟩⟩
      rw [Scheme.Opens.opensRange_ι]
      exact hu _ ((Order.coheight_eq_zero.mpr
        TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint).trans_le zero_le_one)
    let ρ := S.presheaf.map (homOfLE (inf_le_right : V ≤ W)).op
    have hρ (a : Γ(S, W)) : S.germToFunctionField V (ρ a) = S.germToFunctionField W a :=
      S.presheaf.germ_res_apply (homOfLE (show V ≤ W from inf_le_right)) (genericPoint S)
        (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V) a
    have : IsIso ρ := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro a b hab
        apply S.germToFunctionField_injective W
        rw [← hρ a, ← hρ b, hab]
      · intro b
        obtain ⟨a, ha⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme
          (U := W) (f := S.germToFunctionField V b) (by
            intro x hx
            apply TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg
            refine ⟨?_, hx⟩
            rw [Scheme.Opens.opensRange_ι]
            exact hu _ x.property.le)
        exact ⟨a, S.germToFunctionField_injective V ((hρ a).trans ha)⟩
    rw [← IsOpenImmersion.map_ΓIso_inv]
    exact inferInstanceAs (IsIso (ρ ≫ (IsOpenImmersion.ΓIso U.ι W).inv))
  · exact U.ι.isIso_app W (fun x hx ↦ (hw ⟨⟨x, hx⟩⟩).elim)

private theorem split_of_pullback_isIso_app {D : Scheme.{u}} (j : D ⟶ S)
    (hj : ∀ W : S.Opens, IsIso (j.app W)) {M : S.Modules} (l : 𝟙_ S.Modules ⟶ M)
    (hl : IsSplitMono ((Scheme.Modules.pullback j).map l)) : IsSplitMono l := by
  let u : 𝟙_ S.Modules ⟶ (pushforward j).obj (𝟙_ D.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  have : IsIso u := by
    apply (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := u)).mpr
    intro W
    have := hj W
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (j.app W))
  let r := retraction ((Scheme.Modules.pullback j).map l)
  let adj := pullbackPushforwardAdjunction j
  let t := adj.homEquiv M (𝟙_ D.Modules) (r ≫ (pullbackObjUnitIso j).hom)
  have ht : l ≫ t = u := by
    unfold t r
    rw [← adj.homEquiv_naturality_left, IsSplitMono.id_assoc]
    exact pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j
  exact IsSplitMono.mk' ⟨t ≫ inv u, by rw [← Category.assoc, ht, IsIso.hom_inv_id]⟩

variable {k : Type u} [Field k] {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)

/-- The punctured surface used to trivialize the elementary transform. -/
abbrev threefoldPointComplement : S.Opens := (threefoldPointIdeal o).support.compl

/-- Removing the center of the point blowup preserves regular functions on every open. -/
theorem threefoldPointComplement_isIso_app [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    (W : S.Opens) : IsIso ((threefoldPointComplement o).ι.app W) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have : TauCeti.AlgebraicGeometry.IsRegular S := ⟨isRegularLocalRing_stalk_of_smooth p⟩
  refine hartogs_isIso_app _ ?_ W
  intro x hx
  change x ∉ ((threefoldPointIdeal o).support : Set S)
  rw [threefoldPointIdeal_support, Set.mem_singleton_iff]
  intro hx₀
  subst x
  have hdim := threefoldCenterPoint_ringKrullDim o
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  rw [WithBot.coe_eq_ofNat] at hdim
  rw [hdim] at hx
  exact (by decide : ¬ (2 : ENat) ≤ 1) hx

/-- The complement of the exceptional divisor is precisely the inverse image of
the punctured surface. This follows from the cartesian description of the fiber. -/
theorem threefoldTransformOpen_eq_preimage :
    threefoldTransformOpen o = threefoldBaseBlowupMap o ⁻¹ᵁ threefoldPointComplement o := by
  have h : threefoldExceptionalIdeal o =
      (threefoldPointIdeal o).comap (threefoldBaseBlowupMap o) := by
    have : IsClosedImmersion o.left := isClosedImmersion_of_comp_eq_id p o.left (Over.w o)
    calc
      _ = (threefoldExceptionalι o).ker := (Scheme.IdealSheafData.ker_subschemeι _).symm
      _ = _ := by
        rw [← threefoldExceptionalFiberIso_hom_fst o, Scheme.Hom.ker_comp_of_isIso,
          Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, threefoldPointIdeal_eq_ker]
  rw [threefoldTransformOpen, h, Scheme.IdealSheafData.compl_support_comap]

private theorem pointComplement_lift :
    ∃ t : (threefoldPointComplement o).toScheme ⟶ (threefoldTransformOpen o).toScheme,
      t ≫ (threefoldTransformOpen o).ι ≫ threefoldBaseBlowupMap o =
        (threefoldPointComplement o).ι := by
  rw [threefoldTransformOpen_eq_preimage]
  let g := threefoldBaseBlowupMap o
  let U := threefoldPointComplement o
  have : IsIso (g ∣_ U) :=
    (threefoldPointIdeal o).isIso_blowupToBase_restrict_compl_support
  refine ⟨inv (g ∣_ U), ?_⟩
  change inv (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι ≫ g = U.ι
  rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]

variable (m : ℕ) (a c : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a c))

/-- On the complement of the point, transport the constant section at infinity through
the trivialization of the elementary transform. -/
theorem threefoldTarget_pointComplement_section :
    ∃ s : (threefoldPointComplement o).toScheme ⟶ threefoldTarget o m a c hV,
      s ≫ threefoldTargetProjection o m a c hV ≫ threefoldBaseBlowupMap o =
        (threefoldPointComplement o).ι := by
  obtain ⟨t, ht⟩ := pointComplement_lift o
  let D := threefoldTransformOpen o
  let q := D.ι ≫ threefoldBaseBlowupMap o ≫ p
  let π := TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)
  have hs : projectiveLine.infinitySection k ≫ π = 𝟙 (Spec (.of k)) :=
    projectiveLine.infinitySection_over k
  let r : D.toScheme ⟶ threefoldProduct q :=
    pullback.lift (𝟙 _) (q ≫ projectiveLine.infinitySection k)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hr : r ≫ pullback.fst q π = 𝟙 _ := pullback.lift_fst _ _ _
  let e := (threefoldOpenTransformIso o m a c hV).val
  have he : e.hom ≫ pullback.fst q π = (threefoldTargetProjection o m a c hV ∣_ D) :=
    (threefoldOpenTransformIso o m a c hV).property
  refine ⟨t ≫ r ≫ e.inv ≫ (threefoldTargetTransformOpen o m a c hV).ι, ?_⟩
  simp only [Category.assoc]
  rw [← morphismRestrict_ι_assoc (threefoldTargetProjection o m a c hV) D, ← he,
    Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc r, hr, Category.id_comp]
  exact ht

/-- The projection of the actual threefold target to the surface detects splitting
of every map out of the unit, in particular the inclusion of a self-extension. -/
theorem threefoldTarget_isSplitMono_of_pullback [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    {M : S.Modules} (l : 𝟙_ S.Modules ⟶ M)
    (hl : IsSplitMono ((Scheme.Modules.pullback
      (threefoldTargetProjection o m a c hV ≫ threefoldBaseBlowupMap o)).map l)) :
    IsSplitMono l := by
  obtain ⟨s, hs⟩ := threefoldTarget_pointComplement_section o m a c hV
  refine split_of_pullback_isIso_app _ (threefoldPointComplement_isIso_app o) l ?_
  rw [← hs]
  let h := threefoldTargetProjection o m a c hV ≫ threefoldBaseBlowupMap o
  let F := Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback s
  let G := Scheme.Modules.pullback (s ≫ h)
  let e := pullbackComp s h
  have he : G.map l = e.inv.app _ ≫ F.map l ≫ e.hom.app _ := by
    rw [← cancel_epi (e.hom.app _), e.hom_inv_id_app_assoc]
    exact (e.hom.naturality l).symm
  have : IsSplitMono (F.map l) := by
    change IsSplitMono ((Scheme.Modules.pullback s).map ((Scheme.Modules.pullback h).map l))
    infer_instance
  change IsSplitMono (G.map l)
  rw [he]
  infer_instance

/-- Splitting is detected also after identifying the pulled-back unit with the
unit of the target, as in the pulled-back sequence of a self-extension. -/
theorem threefoldTarget_selfExtension_splits_iff [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    {M : S.Modules} (l : 𝟙_ S.Modules ⟶ M) :
    let h := threefoldTargetProjection o m a c hV ≫ threefoldBaseBlowupMap o
    IsSplitMono ((pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map l) ↔
      IsSplitMono l := by
  intro h
  let e := pullbackObjUnitIso h
  let F := Scheme.Modules.pullback h
  constructor
  · intro hl
    apply threefoldTarget_isSplitMono_of_pullback o m a c hV l
    change IsSplitMono (F.map l)
    have he : F.map l = e.hom ≫ e.inv ≫ F.map l := by simp
    rw [he]
    infer_instance
  · intro hl
    infer_instance

end Surface

/-- A nonsplit self-extension on the surface pulls back to a nonsplit self-extension on
the target. The statement uses the quotient map to match the cohomological construction
of a nonsplit extension. -/
theorem threefoldTarget_selfExtension_not_isSplitEpi
    {k : Type} [Field k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}
    [IsIntegral S] [SmoothOfRelativeDimension 2 p] (o : ThreefoldRationalPoint p)
    (m : ℕ) (a c : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a c))
    {M : S.Modules} {l : 𝟙_ S.Modules ⟶ M} {q : M ⟶ 𝟙_ S.Modules} {w : l ≫ q = 0}
    (hs : (ShortComplex.mk l q w).ShortExact) (hn : ¬ IsSplitEpi q) :
    let h := threefoldTargetProjection o m a c hV ≫ threefoldBaseBlowupMap o
    ¬ IsSplitEpi ((Scheme.Modules.pullback h).map q ≫ (pullbackObjUnitIso h).hom) := by
  intro h hq
  obtain ⟨w', hs'⟩ := selfExtension_pullback hs h
  let e := pullbackObjUnitIso h
  let F := Scheme.Modules.pullback h
  let z := ShortComplex.Splitting.ofExactOfSection
    (ShortComplex.mk (e.inv ≫ F.map l) (F.map q ≫ e.hom) w') hs'.exact
    (section_ (F.map q ≫ e.hom)) (IsSplitEpi.id _) hs'.mono_f
  have : IsSplitMono l := (threefoldTarget_selfExtension_splits_iff o m a c hV l).mp
    z.isSplitMono_f
  let s := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.mk l q w)
    hs.exact (retraction l) (IsSplitMono.id _) hs.epi_g
  exact hn s.isSplitEpi_g

end DKInequality