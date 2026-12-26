module

public import DKInequality.ThreefoldLocalizedCanonicalImage
public import DKInequality.ThreefoldCanonicalCover
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! The exceptional points of the actual first resolution have canonical image charts. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Polynomial

namespace DKInequality

universe u

noncomputable section

variable {k : Type u} [Field k]
  {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
  {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
  (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

theorem SmoothCurveCenter.exists_canonicalFrameChart
    {U₀ E₀ : Scheme.{u}} {s₀ : U₀ ⟶ Spec (.of k)} {ι₀ : E₀ ⟶ U₀}
    [IsClosedImmersion ι₀] (H : SmoothCurveCenter s₀ ι₀)
    (x : ι₀.ker.blowup)
    (hx : ι₀.ker.blowupToBase x ∈
      Set.range (ι₀)) :
    let U := U₀
    let J := ι₀.ker
    ∃ (V : U.affineOpens) (a b t d : Γ(U, V)) (hd : d ∈ J.ideal V),
      (d = a ∨ d = b) ∧
      (let R := Γ(U, V)
        let T := Localization.Away t
        letI := (affineStructureMap (s₀) V.val).hom.toAlgebra
        letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
        (J.ideal V).map (algebraMap R T) =
          (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T) ∧
          SmoothPlaneBlowupDifferentialFrames k T) ∧
      x ∈ Set.range (localizedCanonicalBlowupChart J V.property hd t) := by
  let U := U₀
  let J := ι₀.ker
  obtain ⟨y, hy⟩ := hx
  obtain ⟨V, hV, a, b, hJ, t, ht, hframes⟩ :=
    H.exists_local_blowupDifferentialFrames y
  have hxV : J.blowupToBase x ∈ V.val := hy ▸ hV
  have hxt : t ∉ (V.property.primeIdealOf ⟨J.blowupToBase x, hxV⟩).asIdeal := by
    have hpt : (⟨J.blowupToBase x, hxV⟩ : V.val) = ⟨ι₀ y, hV⟩ :=
      Subtype.ext hy.symm
    rw [hpt]
    exact ht
  obtain ⟨d, hd, hgen, hrange⟩ :=
    localizedCanonicalBlowupChart_exists_mem_range J V.property hJ t x hxV hxt
  exact ⟨V, a, b, t, d, hd, hgen, hframes, hrange⟩

/-- Each point above the actual center lies in a principal affine chart
carrying the differential frames that compute the canonical image. -/
theorem threefoldFirstResolution_exists_canonicalFrameChart
    [SmoothOfRelativeDimension 2 p]
    (x : threefoldFirstResolution o σ₁ σ₂ hσ)
    (hx : threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ x ∈
      Set.range (threefoldCenterι o σ₁ σ₂ hσ)) :
    let U := threefoldIntermediate o
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    ∃ (V : U.affineOpens) (a b t d : Γ(U, V)) (hd : d ∈ J.ideal V),
      (d = a ∨ d = b) ∧
      (let R := Γ(U, V)
        let T := Localization.Away t
        letI := (affineStructureMap (threefoldIntermediateToField o) V.val).hom.toAlgebra
        letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
        (J.ideal V).map (algebraMap R T) =
          (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T) ∧
          SmoothPlaneBlowupDifferentialFrames k T) ∧
      x ∈ Set.range (localizedCanonicalBlowupChart J V.property hd t) := by
  exact (threefoldCenter_smoothCurveCenter o σ₁ σ₂ hσ).exists_canonicalFrameChart x hx

set_option backward.isDefEq.respectTransparency false in
/-- The canonical image is the full canonical line away from the support of
the center, since the morphism of the first resolution is an isomorphism there. -/
theorem isIso_canonicalPullbackMap_blowup_offCenter
    {Y : Scheme.{u}} (J : Y.IdealSheafData) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] (n : ℕ) :
    let q := J.blowupToBase
    letI : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (Y ↘ Spec (.of k))⟩
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    IsIso ((Scheme.Modules.pullback (q ⁻¹ᵁ J.support.compl).ι).map (canonicalPullbackMap k q n)) := by
  intro q
  let V : Y.Opens := J.support.compl
  let i := (q ⁻¹ᵁ V).ι
  let g := q ∣_ V
  let s := Y ↘ Spec (.of k)
  let : J.blowup.Over (Spec (.of k)) := ⟨q ≫ s⟩
  have : q.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : V.toScheme.Over (Spec (.of k)) := ⟨V.ι ≫ s⟩
  let : (q ⁻¹ᵁ V).toScheme.Over (Spec (.of k)) := ⟨i ≫ q ≫ s⟩
  have : V.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hg : i ≫ q = g ≫ V.ι := (morphismRestrict_ι q V).symm
  have : g.IsOver (Spec (.of k)) := ⟨((reassoc_of% hg) s).symm⟩
  have : IsIso g := inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))
  have : IsOpenImmersion g := inferInstance
  exact isIso_canonicalPullbackMap_pullback_of_openSquare k q i V.ι g hg n

end

end DKInequality
