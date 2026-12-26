module

public import DKInequality.ThreefoldAmbientProjective

/-! Affine graph comparisons for the elementary transformation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Polynomial
open scoped nonZeroDivisors

public section
noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

set_option quotPrecheck false
local notation "B" => threefoldBlownUpBase o
local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j₀" => (threefoldTransformOpen o).ι
local notation "Q₀" => threefoldAmbientDual o
local notation "Qopen₀" => ((QuasicoherentSheaf.pullback j₀).obj Q₀)

variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)
local notation "Q" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V))
local notation "Qopen" => ((QuasicoherentSheaf.pullback j₀).obj Q)
local notation "A" => threefoldTargetAlgebra o m a b hV
local notation "π" => (A).obj.relativeProjToBase
local notation "Yopen" => threefoldTargetTransformOpen o m a b hV

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The two projectivized-inclusion charts have the same polynomial variable as
the corresponding ambient charts over the original base. The first chart
has scale `t` and the second has scale `1/t` on the Cartier complement. -/
theorem threefoldOpenTransformToAmbient_cartierChart (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let W := affinePreimageChart j₀ C₀
    let R := Γ(B, C₀.toOpens)
    let T := Γ(D, W.toOpens)
    ∃ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, C₀.toOpens))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, C₀.toOpens))
      (w : Module.Basis (Fin 2) T Γ((Qopen).obj, W.toOpens)) (t : Tˣ),
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      (t : T) = (j₀).app U.val c.t ∧
      (threefoldTargetCenterIdeal o m a b hV).comap (threefoldTargetPolynomialChartι o m a b hV C₀ v 1) =
        Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C c.t, X} : Set R[X])).map
          (Scheme.ΓSpecIso (.of R[X])).inv.hom) ∧
      (∀ y : threefoldTargetCenter o m a b hV,
        threefoldExceptionalι o (threefoldTargetCenterProjection o m a b hV y) ∈ U.val →
        threefoldTargetCenterι o m a b hV y ∈ (threefoldTargetPolynomialChartι o m a b hV C₀ v 1).opensRange) ∧
      ∀ l : Fin 2,
        IsPullback (threefoldOpenTargetPolynomialChartι o m a b hV C₀ w l)
          (polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI)
          (Yopen).ι (threefoldTargetPolynomialChartι o m a b hV C₀ v l) ∧
        let u : Fin 2 → Tˣ := fun n ↦ if n = 0 then 1 else t
        threefoldOpenTargetPolynomialChartι o m a b hV C₀ w l ≫ threefoldOpenTransformToAmbient o m a b hV =
          Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : T →+* T[X]).comp ((j₀).app U.val).hom)
            (C ((u l.rev : T) * ↑(u l)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R l ≫
              threefoldAmbientProjectiveChart o C₀ v₀ := by
  intro C₀ W R T
  obtain ⟨v₀, v, w₀E, wE, hv₀, hv₁, _, hwE, hw₀E, hw₁E⟩ :=
    threefoldResidualDualInclusion_exists_bases o m a b hV U c hI
  obtain ⟨_, w₀, w, t, hw₀, hw, ht, h⟩ :=
    threefoldProjectivizedDualInclusionOnOpen_cartierChart_of_bases o m a b hV U c.t hI v₀ v hv₀ hv₁
  refine ⟨v₀, v, w, t, hv₁, ht, ?_, ?_, fun l ↦ ⟨?_, ?_⟩⟩
  · exact threefoldTargetCenterIdeal_secondChart o m a b hV C₀ c.t hI v w₀E wE hwE hw₀E hw₁E
  · exact threefoldTargetCenter_mem_secondChart o m a b hV C₀ v w₀E wE hwE hw₀E hw₁E
  · exact threefoldOpenTargetPolynomialChartι_isPullback o m a b hV C₀ c.t hI v w hw l
  · let u : Fin 2 → Tˣ := fun n ↦ if n = 0 then 1 else t
    let scale : T[X] := C ((u l.rev : T) * (((u l)⁻¹ : Tˣ) : T)) * X
    let ψ := eval₂RingHom (C : T →+* T[X]) scale
    let φ := ((j₀).app U.val).hom
    let e := threefoldOpenTargetComparison o m a b hV
    have hl := congrArg (· ≫ threefoldAmbientProjectiveRestriction o) (h l)
    have hr := threefoldAmbientProjectiveChart_polynomial_restrict o C₀ v₀ w₀ hw₀ l
    change (projectiveLine.polynomialChartι T l ≫ (symmetricBasisProjIso Qopen W w).inv ≫
      ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjCover.f W ≫ e.hom) ≫
        (e.inv ≫ (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom ≫
          threefoldAmbientProjectiveRestriction o) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have he := (by simpa only [Category.assoc, C₀, W, T, affinePreimageChart, ψ, scale, u] using hl :
      projectiveLine.polynomialChartι T l ≫ (symmetricBasisProjIso Qopen W w).inv ≫
        ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjCover.f W ≫
        (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom ≫
        threefoldAmbientProjectiveRestriction o =
      Spec.map (CommRingCat.ofHom ψ) ≫ projectiveLine.polynomialChartι T l ≫
        (symmetricBasisProjIso Qopen₀ W w₀).inv ≫
        ((gradedSymmetricAlgebra D).obj Qopen₀).obj.relativeProjCover.f W ≫
        threefoldAmbientProjectiveRestriction o)
    rw [he, hr, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    apply congrArg (· ≫ projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change ψ ((C r).map φ) = eval₂RingHom (C.comp φ) scale (C r)
      rw [Polynomial.map_C]
      simp [ψ]
      rfl
    · change ψ (Polynomial.X.map φ) = eval₂RingHom (C.comp φ) scale X
      simp [ψ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- On each adapted second chart, the actual graph closure and the target-center
blowup have the same affine graph model, over the same ambient target chart. -/
theorem threefoldAmbientTransformGraph_targetCenterBlowup_chart (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let R := Γ(B, U.val)
    let f := Spec.algebraMap R R[X]
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    let J := threefoldTargetCenterIdeal o m a b hV
    let G := threefoldAmbientTransformGraph o m a b hV
    let pG := graphClosureFst π (threefoldAmbientProjectiveToBase o) Yopen (threefoldOpenTransformToAmbient o m a b hV)
      (threefoldOpenTransformToAmbient_over o m a b hV)
    ∃ (θ : Spec (.of R[X]) ⟶ threefoldTarget o m a b hV) (_ : IsOpenImmersion θ),
      (∀ y : threefoldTargetCenter o m a b hV,
        threefoldExceptionalι o (threefoldTargetCenterProjection o m a b hV y) ∈ U.val →
        threefoldTargetCenterι o m a b hV y ∈ Set.range θ) ∧
      ∃ (ℓG : graphClosure f q U' g hg ⟶ G) (ℓJ : graphClosure f q U' g hg ⟶ J.blowup),
        IsPullback ℓG (graphClosureFst f q U' g hg) pG θ ∧
        IsPullback ℓJ (graphClosureFst f q U' g hg) J.blowupToBase θ := by
  intro R f q U' g hg J G pG
  obtain ⟨v₀, v, w, t, _, ht, hJ, hmem, h⟩ := threefoldOpenTransformToAmbient_cartierChart o m a b hV U c hI
  let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
  let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v 1
  let ρ := threefoldAmbientProjectiveChart o C₀ v₀
  let d := threefoldOpenTargetPolynomialChartι o m a b hV C₀ w 1
  let e := threefoldOpenChartGraphDomainIso o U c.t hI
  have hθ : θ ≫ π = f ≫ U.property.fromSpec := by
    exact threefoldTargetPolynomialChartι_over o m a b hV C₀ v 1
  have hρ : IsPullback ρ q (threefoldAmbientProjectiveToBase o) U.property.fromSpec := by
    change IsPullback ρ
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))
      (threefoldAmbientProjectiveToBase o) C₀.property.fromSpec
    exact threefoldAmbientProjectiveChart_cartesian o C₀ v₀
  have hd : IsPullback d (e.hom ≫ U'.ι) (Yopen).ι θ := by
    rw [threefoldOpenChartGraphDomainIso_hom_ι o U c.t hI]
    exact (h 1).1
  have hmap : d ≫ threefoldOpenTransformToAmbient o m a b hV = e.hom ≫ g ≫ ρ := by
    rw [← Category.assoc e.hom g ρ]
    have h' := (h 1).2
    simp only [show (1 : Fin 2).rev = 0 by decide, eq_self, ite_true,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, one_mul] at h'
    have hmodel := congrArg (· ≫ ρ) (threefoldOpenChartGraphDomainIso_comp o U c.t hI t ht)
    exact h'.trans (by
      simpa only [Category.assoc, affinePreimageChart] using hmodel.symm)
  have : IsAffineHom (Yopen).ι := by
    exact MorphismProperty.of_isPullback (isPullback_morphismRestrict π (threefoldTransformOpen o))
      (show IsAffineHom j₀ from inferInstance)
  have : IsSeparated (threefoldAmbientProjectiveToBase o) :=
    inferInstanceAs (IsSeparated (((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProjToBase))
  obtain ⟨ℓG, hG, _⟩ := exists_isPullback_graphClosureFst_of_chartIso π (threefoldAmbientProjectiveToBase o)
    Yopen (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    f q U' g hg θ ρ U.property.fromSpec hθ hρ d e hd hmap
  obtain ⟨ℓJ, hℓJ⟩ := threefoldTargetCenterBlowup_graphChart o m a b hV c.t c.regular θ hJ
  exact ⟨θ, inferInstance, hmem, ℓG, ℓJ, hG, hℓJ.flip⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Both graph models with the equations of the target center, the adapted
dual coordinate, and both graph projections specified. -/
theorem threefoldAmbientTransformGraph_chartModels_withEquations (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let J := threefoldTargetCenterIdeal o m a b hV
    let G := threefoldAmbientTransformGraph o m a b hV
    let F := threefoldAmbientTransformGraphToTarget o m a b hV
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    ∃ (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val))
      (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (ℓ : Spec (.of R[X]) ⟶ G),
      let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v
      (IsPullback ℓ (𝟙 _) F (θ 0) ∧
      ℓ ≫ graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
        (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) =
        elementaryGraphRegularChartMap c.t ≫ threefoldAmbientProjectiveChart o C₀ v₀) ∧
      J.comap (θ 0) = ⊤ ∧
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      J.comap (θ 1) = Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span ({C c.t, X} : Set R[X])).map (Scheme.ΓSpecIso (.of R[X])).inv.hom) ∧
      ∃ (ℓG : graphClosure f q U' g hg ⟶ G) (ℓJ : graphClosure f q U' g hg ⟶ J.blowup),
        IsPullback ℓG (graphClosureFst f q U' g hg) F (θ 1) ∧
        IsPullback ℓJ (graphClosureFst f q U' g hg) J.blowupToBase (θ 1) ∧
        ℓG ≫ graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
          (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) =
          graphClosureSnd f q U' g hg ≫ threefoldAmbientProjectiveChart o C₀ v₀ := by
  intro C₀ R J G F f q U' g hg
  obtain ⟨v₀, v, w, t, hv₁, ht, hJ, hmem, h⟩ := threefoldOpenTransformToAmbient_cartierChart o m a b hV U c hI
  let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v
  let ρ := threefoldAmbientProjectiveChart o C₀ v₀
  let d := threefoldOpenTargetPolynomialChartι o m a b hV C₀ w
  let g₀ := U'.ι ≫ elementaryGraphRegularChartMap c.t
  let hg₀ : g₀ ≫ q = U'.ι ≫ f :=
    (Category.assoc _ _ _).trans (congrArg (U'.ι ≫ ·) (elementaryGraphRegularChartMap_over c.t))
  let e := threefoldOpenChartGraphDomainIso o U c.t hI
  have hθ (l : Fin 2) : θ l ≫ π = f ≫ U.property.fromSpec :=
    threefoldTargetPolynomialChartι_over o m a b hV C₀ v l
  have hρ : IsPullback ρ q (threefoldAmbientProjectiveToBase o) U.property.fromSpec := by
    change IsPullback ρ (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))
      (threefoldAmbientProjectiveToBase o) C₀.property.fromSpec
    exact threefoldAmbientProjectiveChart_cartesian o C₀ v₀
  have hd (l : Fin 2) : IsPullback (d l) (e.hom ≫ U'.ι) (Yopen).ι (θ l) := by
    rw [threefoldOpenChartGraphDomainIso_hom_ι o U c.t hI]
    exact (h l).1
  have hmap₀ : d 0 ≫ threefoldOpenTransformToAmbient o m a b hV = e.hom ≫ g₀ ≫ ρ := by
    have h' := (h 0).2
    simp only [show (0 : Fin 2).rev = 1 by decide, eq_self, ite_true,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), inv_one, Units.val_one, mul_one, ht] at h'
    have hmodel := congrArg (· ≫ ρ) (threefoldOpenChartGraphDomainIso_regular_comp o U c.t hI)
    exact h'.trans (by
      simpa only [Category.assoc, affinePreimageChart, e, g₀, U', ρ, C₀] using hmodel.symm)
  have : IsAffineHom (Yopen).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π (threefoldTransformOpen o))
      (show IsAffineHom j₀ from inferInstance)
  have : IsSeparated (threefoldAmbientProjectiveToBase o) :=
    inferInstanceAs (IsSeparated (((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProjToBase))
  obtain ⟨η, hη, hη₂⟩ := exists_isPullback_graphClosureFst_of_chartIso π (threefoldAmbientProjectiveToBase o)
    Yopen (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    f q U' g₀ hg₀ (θ 0) ρ U.property.fromSpec (hθ 0) hρ (d 0) e (hd 0) hmap₀
  obtain ⟨s, hs₁, hs₂⟩ := elementaryGraph_regularChartClosure c.t c.regular
  refine ⟨v, v₀, s.hom ≫ η, ⟨?_, ?_⟩, ?_, hv₁, hJ, ?_⟩
  · exact hη.of_iso' s (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (hs₁.trans (Category.comp_id _).symm) (by simp [F]) (by simp [θ])
  · rw [Category.assoc, hη₂, ← Category.assoc]
    exact congrArg (· ≫ ρ) hs₂
  · exact threefoldTargetCenterIdeal_firstChart o m a b hV C₀ c.t v hJ hmem
  · have hmap : d 1 ≫ threefoldOpenTransformToAmbient o m a b hV = e.hom ≫ g ≫ ρ := by
      rw [← Category.assoc e.hom g ρ]
      have h' := (h 1).2
      simp only [show (1 : Fin 2).rev = 0 by decide, eq_self, ite_true,
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, one_mul] at h'
      have hmodel := congrArg (· ≫ ρ) (threefoldOpenChartGraphDomainIso_comp o U c.t hI t ht)
      exact h'.trans (by
        simpa only [Category.assoc, affinePreimageChart, C₀] using hmodel.symm)
    obtain ⟨ℓG, hℓG, hℓG₂⟩ := exists_isPullback_graphClosureFst_of_chartIso π (threefoldAmbientProjectiveToBase o)
      Yopen (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
      f q U' g hg (θ 1) ρ U.property.fromSpec (hθ 1) hρ (d 1) e (hd 1) hmap
    obtain ⟨ℓJ, hℓJ⟩ := threefoldTargetCenterBlowup_graphChart o m a b hV c.t c.regular (θ 1) hJ
    exact ⟨ℓG, ℓJ, hℓG, hℓJ.flip, hℓG₂⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Both graph models in a single pair of bases, so the two model charts cover
the whole inverse image of the affine chart of the base. -/
theorem threefoldAmbientTransformGraph_chartModels (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let J := threefoldTargetCenterIdeal o m a b hV
    let G := threefoldAmbientTransformGraph o m a b hV
    let F := threefoldAmbientTransformGraphToTarget o m a b hV
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    ∃ (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val))
      (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (ℓ : Spec (.of R[X]) ⟶ G),
      let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v
      (IsPullback ℓ (𝟙 _) F (θ 0) ∧
      ℓ ≫ graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
        (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) =
        elementaryGraphRegularChartMap c.t ≫ threefoldAmbientProjectiveChart o C₀ v₀) ∧
      J.comap (θ 0) = ⊤ ∧
      ∃ (ℓG : graphClosure f q U' g hg ⟶ G) (ℓJ : graphClosure f q U' g hg ⟶ J.blowup),
        IsPullback ℓG (graphClosureFst f q U' g hg) F (θ 1) ∧
        IsPullback ℓJ (graphClosureFst f q U' g hg) J.blowupToBase (θ 1) := by
  obtain ⟨v, v₀, ℓ, hℓ, h₀, _, _, ℓG, ℓJ, hG, hJ, _⟩ :=
    threefoldAmbientTransformGraph_chartModels_withEquations o m a b hV U c hI
  exact ⟨v, v₀, ℓ, hℓ, h₀, ℓG, ℓJ, hG, hJ⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the regular adapted target chart the actual graph projection is an
isomorphism, with the global formula `[1:ty]` in the ambient projective line. -/
theorem threefoldAmbientTransformGraph_regularChart (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    ∃ (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val))
      (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (ℓ : Spec (.of R[X]) ⟶ threefoldAmbientTransformGraph o m a b hV),
      let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v 0
      IsPullback ℓ (𝟙 _) (threefoldAmbientTransformGraphToTarget o m a b hV) θ ∧
      ℓ ≫ graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
        (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) =
        elementaryGraphRegularChartMap c.t ≫ threefoldAmbientProjectiveChart o C₀ v₀ := by
  obtain ⟨v, v₀, ℓ, h, _, _⟩ := threefoldAmbientTransformGraph_chartModels o m a b hV U c hI
  exact ⟨v, v₀, ℓ, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The common graph and blowup charts reach every point of the actual target
center for a generating pair of sections. -/
theorem threefoldAmbientTransformGraph_targetCenterBlowup_local
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (y : threefoldTargetCenter o m a b hV) :
    let J := threefoldTargetCenterIdeal o m a b hV
    ∃ (U : (B).affineOpens)
      (θ : Spec (.of (Γ(B, U.val))[X]) ⟶ threefoldTarget o m a b hV) (_ : IsOpenImmersion θ),
      threefoldTargetCenterι o m a b hV y ∈ Set.range θ ∧
      Nonempty (pullback (threefoldAmbientTransformGraphToTarget o m a b hV) θ ≅
        pullback J.blowupToBase θ) := by
  intro J
  obtain ⟨U, hU, c, hI⟩ := threefoldElementaryKernel_exists_CartierChart o (threefoldExceptionalTwist o m)
    a b hab (threefoldExceptionalι o (threefoldTargetCenterProjection o m a b hV y))
  obtain ⟨θ, hθ, hy, ℓG, ℓJ, hG, hJ⟩ :=
    threefoldAmbientTransformGraph_targetCenterBlowup_chart o m a b hV U c hI
  exact ⟨U, θ, hθ, hy y hU, ⟨hG.isoPullback.symm ≪≫ hJ.isoPullback⟩⟩

end DKInequality
