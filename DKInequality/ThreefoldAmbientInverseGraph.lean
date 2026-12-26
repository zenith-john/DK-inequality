module

public import DKInequality.ThreefoldAmbientGraphBlowup
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Affine models for the other projection of an elementary-transform graph. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Polynomial

public section
noncomputable section

namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison for the second projection of a graph closure. The
local graph is described over the chart of the second factor. -/
theorem exists_isPullback_graphClosureSnd_of_chartIso
    {X S P X' S' P' D' : Scheme.{u}} (f : X ⟶ S) (q : P ⟶ S)
    (U : X.Opens) (g : U.toScheme ⟶ P) (hg : g ≫ q = U.ι ≫ f)
    (f' : X' ⟶ S') (q' : P' ⟶ S')
    (U' : X'.Opens) (g' : U'.toScheme ⟶ P') (hg' : g' ≫ q' = U'.ι ≫ f')
    (a : X' ⟶ P) [IsOpenImmersion a] (b : P' ⟶ X) (c : S' ⟶ S)
    (ha : a ≫ q = f' ≫ c) (hb : IsPullback b q' f c)
    (d : D' ⟶ U.toScheme) (e : D' ≅ U'.toScheme)
    (hd : IsPullback d (e.hom ≫ U'.ι) g a)
    (hmap : d ≫ U.ι = e.hom ≫ g' ≫ b)
    [QuasiCompact (opensGraph f q U g hg)] :
    ∃ ℓ : graphClosure f' q' U' g' hg' ⟶ graphClosure f q U g hg,
      IsPullback ℓ (graphClosureFst f' q' U' g' hg') (graphClosureSnd f q U g hg) a ∧
      ℓ ≫ graphClosureFst f q U g hg = graphClosureSnd f' q' U' g' hg' ≫ b := by
  let w₀ := pullback.map f' q' q f a b c ha.symm hb.w.symm
  let s := pullbackSymmetry q f
  let w := w₀ ≫ s.hom
  have hw : IsPullback w (pullback.fst f' q') (pullback.snd f q) a := by
    refine (isPullback_graphAmbientMap ha hb).of_iso'
      (Iso.refl _) s.symm (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_ (by simp)
    · simp [w, w₀, s]
    · simp [s]
  have hf : w ≫ pullback.fst f q = pullback.snd f' q' ≫ b := by
    simp [w, w₀, s, pullback.map]
  have : IsOpenImmersion w := MorphismProperty.of_isPullback hw.flip (show IsOpenImmersion a from inferInstance)
  let v := e.inv ≫ d
  have hU : IsPullback U'.ι v a g := by
    refine hd.flip.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp [Iso.inv_hom_id_assoc]
    · exact (Category.comp_id _).symm
  have H : opensGraph f' q' U' g' hg' ≫ w = v ≫ opensGraph f q U g hg := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hf, opensGraph_snd_assoc, opensGraph_fst]
      change g' ≫ b = (e.inv ≫ d) ≫ U.ι
      rw [Category.assoc, hmap, Iso.inv_hom_id_assoc]
    · simpa only [Category.assoc, hw.w, opensGraph_fst_assoc, opensGraph_snd] using hU.w
  have houter : IsPullback (opensGraph f' q' U' g' hg' ≫ pullback.fst f' q') v a
      (opensGraph f q U g hg ≫ pullback.snd f q) := by
    simpa only [opensGraph_fst, opensGraph_snd] using hU
  have hker := Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion w
    (houter.of_right H hw.flip)
  refine ⟨Scheme.IdealSheafData.subschemeMap _ _ w (hker ▸
    (Scheme.Hom.ker (opensGraph f q U g hg)).le_map_comap w), ?_, ?_⟩
  · simp only [graphClosureFst_def, graphClosureSnd_def]
    exact Scheme.IdealSheafData.isPullback_subschemeMap_of_eq hker hw
  · rw [graphClosureFst_def, graphClosureSnd_def, Scheme.IdealSheafData.subschemeMap_subschemeι_assoc,
      hf, Category.assoc]

section PolynomialScale

variable {R T : Type u} [CommRing R] [CommRing T]

private def polynomialScale (s : T) : T[X] →+* T[X] :=
  eval₂RingHom C (C s * X)

private theorem polynomialScale_comp (φ : R →+* T) (s z : T) :
    (polynomialScale s).comp (eval₂RingHom (C.comp φ) (C z * X)) =
      eval₂RingHom (C.comp φ) (C (z * s) * X) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [polynomialScale]
  · simp [polynomialScale, mul_assoc]

private theorem polynomialScale_one (φ : R →+* T) :
    eval₂RingHom (C.comp φ) (C (1 : T) * X) = Polynomial.mapRingHom φ := by
  apply Polynomial.ringHom_ext
  · intro r
    change (C r).eval₂ (C.comp φ) (C (1 : T) * X) = (C r).map φ
    rw [eval₂_C, Polynomial.map_C]
    rfl
  · change X.eval₂ (C.comp φ) (C (1 : T) * X) = X.map φ
    simp

private theorem specPolynomialScale_comp (φ : R →+* T) (s z : T) :
    Spec.map (CommRingCat.ofHom (polynomialScale s)) ≫
      Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ) (C z * X))) =
    Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ) (C (z * s) * X))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, polynomialScale_comp]

private def specPolynomialScaleIso (s : Tˣ) : Spec (.of T[X]) ≅ Spec (.of T[X]) where
  hom := Spec.map (CommRingCat.ofHom (polynomialScale (s : T)))
  inv := Spec.map (CommRingCat.ofHom (polynomialScale (↑s⁻¹ : T)))
  hom_inv_id := by
    change _ ≫ Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp (RingHom.id T)) (C (↑s⁻¹ : T) * X))) = _
    rw [specPolynomialScale_comp, Units.inv_mul, polynomialScale_one, Polynomial.mapRingHom_id,
      CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    change _ ≫ Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp (RingHom.id T)) (C (s : T) * X))) = _
    rw [specPolynomialScale_comp, Units.mul_inv, polynomialScale_one, Polynomial.mapRingHom_id,
      CommRingCat.ofHom_id, Spec.map_id]

end PolynomialScale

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
set_option maxHeartbeats 1200000 in
/-- In the inverse direction the ambient polynomial chart pulls the open transform
back to the Cartier complement. Its target coordinate has reciprocal scale. -/
theorem threefoldOpenTransformToAmbient_inverse_chart (U : (B).affineOpens)
    (x : Γ(B, U.val)) (hx : (threefoldExceptionalIdeal o).ideal U = Ideal.span {x}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    let φ := ((j₀).app U.val).hom
    let i := polynomialCartierComplement (threefoldExceptionalIdeal o) U x hx
    let g := threefoldOpenTransformToAmbient o m a b hV
    ∀ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val)) (l : Fin 2)
      (d : Spec (.of T[X]) ⟶ (Yopen).toScheme) (z : Tˣ),
      let θ := projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀
      let ψ := threefoldTargetPolynomialChartι o m a b hV C₀ v l
      IsPullback d i (Yopen).ι ψ →
      d ≫ g = Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ) (C (z : T) * X))) ≫ θ →
      ∃ d' : Spec (.of T[X]) ⟶ (Yopen).toScheme, IsPullback d' i g θ ∧
        d' ≫ (Yopen).ι =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ) (C (↑z⁻¹ : T) * X))) ≫ ψ := by
  intro C₀ R T φ i g v₀ v l d z θ ψ hd hg
  have : IsOpenImmersion g := by
    unfold g threefoldOpenTransformToAmbient
    infer_instance
  let e := specPolynomialScaleIso z⁻¹
  refine ⟨e.hom ≫ d, ?_, ?_⟩
  · apply IsOpenImmersion.isPullback
    · symm
      rw [Category.assoc, hg, ← Category.assoc e.hom]
      change (Spec.map (CommRingCat.ofHom (polynomialScale (↑z⁻¹ : T))) ≫ _) ≫ θ = _
      rw [specPolynomialScale_comp, Units.mul_inv, polynomialScale_one]
      rfl
    · have hr := Scheme.preimage_opensRange_of_isPullback
        (threefoldOpenTransformToAmbient_cartesian o m a b hV)
      have hbase : θ ≫ threefoldAmbientProjectiveToBase o =
          ψ ≫ threefoldTargetProjection o m a b hV := by
        unfold θ ψ
        rw [Category.assoc, (threefoldAmbientProjectiveChart_cartesian o C₀ v₀).w,
          ← TauCeti.SymmetricAlgebra.over_eq_projToSpec, projectiveLine.polynomialChartι_over_assoc,
          threefoldTargetPolynomialChartι_over, Polynomial.algebraMap_eq]
      change θ ⁻¹ᵁ (threefoldOpenTransformToAmbient o m a b hV).opensRange = _
      rw [← hr, Scheme.Opens.opensRange_ι, ← Scheme.Hom.comp_preimage, hbase,
        Scheme.Hom.comp_preimage]
      simpa only [Scheme.Opens.opensRange_ι] using Scheme.preimage_opensRange_of_isPullback hd
  · rw [Category.assoc, hd.w, ← Category.assoc]
    change (Spec.map (CommRingCat.ofHom (polynomialScale (↑z⁻¹ : T))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) ≫ ψ = _
    rw [← polynomialScale_one φ, specPolynomialScale_comp, one_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The same adapted bases give inverse coordinates X/t on chart zero and
tX on chart one. Both comparisons are cartesian over the ambient chart. -/
theorem threefoldOpenTransformToAmbient_inverse_cartierChart_adapted (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    let φ := ((j₀).app U.val).hom
    let i := polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI
    ∃ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val)) (t : Tˣ),
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      (t : T) = φ c.t ∧ ∀ l : Fin 2,
      ∃ d : Spec (.of T[X]) ⟶ (Yopen).toScheme,
        IsPullback d i (threefoldOpenTransformToAmbient o m a b hV)
          (projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀) ∧
        d ≫ (Yopen).ι =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ)
            (C (if l = 0 then (↑t⁻¹ : T) else (t : T)) * X))) ≫
          threefoldTargetPolynomialChartι o m a b hV C₀ v l := by
  intro C₀ R T φ i
  obtain ⟨v₀, v, w, t, hv₁, ht, _, _, h⟩ := threefoldOpenTransformToAmbient_cartierChart o m a b hV U c hI
  change Tˣ at t
  refine ⟨v₀, v, t, hv₁, ht, fun l ↦ ?_⟩
  let u : Fin 2 → Tˣ := fun n ↦ if n = 0 then 1 else t
  have hz : (↑(u l.rev * (u l)⁻¹)⁻¹ : T) = if l = 0 then (↑t⁻¹ : T) else (t : T) := by
    fin_cases l <;> simp [u, show (0 : Fin 2).rev = 1 by decide, show (1 : Fin 2).rev = 0 by decide]
  rw [← hz]
  exact threefoldOpenTransformToAmbient_inverse_chart o m a b hV U c.t hI v₀ v l _
    (u l.rev * (u l)⁻¹) (h l).1 (h l).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem threefoldOpenTransformToAmbient_inverse_cartierChart (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    let φ := ((j₀).app U.val).hom
    let i := polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI
    ∃ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val)) (t : Tˣ),
      (t : T) = φ c.t ∧ ∀ l : Fin 2,
      ∃ d : Spec (.of T[X]) ⟶ (Yopen).toScheme,
        IsPullback d i (threefoldOpenTransformToAmbient o m a b hV)
          (projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀) ∧
        d ≫ (Yopen).ι =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ)
            (C (if l = 0 then (↑t⁻¹ : T) else (t : T)) * X))) ≫
          threefoldTargetPolynomialChartι o m a b hV C₀ v l := by
  obtain ⟨v₀, v, t, _, ht, h⟩ := threefoldOpenTransformToAmbient_inverse_cartierChart_adapted o m a b hV U c hI
  exact ⟨v₀, v, t, ht, h⟩

end DKInequality
