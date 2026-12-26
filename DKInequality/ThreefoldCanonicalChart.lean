module

public import DKInequality.ThreefoldCanonicalMap
public import DKInequality.ThreefoldFirstResolutionSmooth
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! Local formulas for the actual canonical sheaf map on blowup charts. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Localization Opposite

namespace DKInequality

universe u

noncomputable section

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val) {a b : Γ(U, V)}

/-- The standard affine chart of the blowup corresponding to b in J(V). -/
def blowupCanonicalChart (hb : b ∈ J.ideal V) :
    Spec (.of ((J.ideal V).affineBlowup b (Localization.Away b))) ⟶ J.blowup :=
  affineBlowupι (Localization.Away b) hb ≫ J.blowupChart hV

instance (hb : b ∈ J.ideal V) : IsOpenImmersion (blowupCanonicalChart J hV hb) := by
  unfold blowupCanonicalChart
  infer_instance

theorem blowupCanonicalChart_toBase (hb : b ∈ J.ideal V) :
    blowupCanonicalChart J hV hb ≫ J.blowupToBase =
      Spec.algebraMap Γ(U, V) ((J.ideal V).affineBlowup b (Localization.Away b)) ≫ hV.fromSpec := by
  rw [blowupCanonicalChart, Category.assoc, J.blowupChart_blowupToBase hV,
    toSpecCoeff_reesAlgebra, ← Category.assoc, affineBlowupι_toSpecZero]

theorem blowupCanonicalChart_image_le (hb : b ∈ J.ideal V) :
    blowupCanonicalChart J hV hb ''ᵁ ⊤ ≤ J.blowupToBase ⁻¹ᵁ V.val := by
  let c := blowupCanonicalChart J hV hb
  intro x hx
  obtain ⟨y, _, rfl⟩ := hx
  have hh := congrArg (fun u : Spec (.of ((J.ideal V).affineBlowup b (Localization.Away b))) ⟶ U ↦ u y)
    (blowupCanonicalChart_toBase J hV hb)
  change J.blowupToBase (c y) ∈ V.val
  change J.blowupToBase (c y) = hV.fromSpec _ at hh
  rw [hh]
  have hm : hV.fromSpec (Spec.algebraMap Γ(U, V) ((J.ideal V).affineBlowup b
      (Localization.Away b)) y) ∈ hV.fromSpec.opensRange := ⟨_, rfl⟩
  rwa [hV.opensRange_fromSpec] at hm

/-- Sections on the standard affine open are its affine blowup algebra. -/
def blowupCanonicalChartRingIso (hb : b ∈ J.ideal V) :
    Γ(J.blowup, blowupCanonicalChart J hV hb ''ᵁ ⊤) ≅
      CommRingCat.of ((J.ideal V).affineBlowup b (Localization.Away b)) :=
  ((blowupCanonicalChart J hV hb).appIso ⊤) ≪≫ Scheme.ΓSpecIso _

theorem blowupCanonicalChart_appLE (hb : b ∈ J.ideal V) :
    J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) ≫
      (blowupCanonicalChartRingIso J hV hb).hom =
      CommRingCat.ofHom (algebraMap Γ(U, V) ((J.ideal V).affineBlowup b (Localization.Away b))) := by
  let c := blowupCanonicalChart J hV hb
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let φ := CommRingCat.ofHom (algebraMap Γ(U, V) B)
  let e := blowupCanonicalChart_image_le J hV hb
  have h : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V.val := hV.fromSpec_preimage_self.ge
  have hc : ⊤ ≤ (c ≫ J.blowupToBase) ⁻¹ᵁ V.val :=
    (c.preimage_image_eq ⊤).ge.trans ((TopologicalSpace.Opens.map c.base).map (homOfLE e)).le
  have hn := Scheme.Hom.appLE_ΓSpecIso_hom_naturality hV.fromSpec φ
    (blowupCanonicalChart_toBase J hV hb) h hc
  change J.blowupToBase.appLE V.val (c ''ᵁ ⊤) e ≫
      (c.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of B)).hom = φ
  rw [← Category.assoc, c.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact hn.trans (by rw [hV.fromSpec_appLE_self h, Iso.inv_hom_id, Category.id_comp])

/-- The ratio a/b as a section on the actual standard open of the blowup. -/
def blowupCanonicalChartSlope (ha : a ∈ J.ideal V) (hb : b ∈ J.ideal V) :
    Γ(J.blowup, blowupCanonicalChart J hV hb ''ᵁ ⊤) :=
  (blowupCanonicalChartRingIso J hV hb).inv ⟨divBy a b, (J.ideal V).divBy_mem_affineBlowup ha⟩

/-- The two original functions restrict to the product relation on the blowup chart. -/
theorem blowupCanonicalChart_appLE_mul (ha : a ∈ J.ideal V) (hb : b ∈ J.ideal V) :
    J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) a =
      J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) b *
        blowupCanonicalChartSlope J hV ha hb := by
  let e := blowupCanonicalChartRingIso J hV hb
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom _ = e.hom (_ * _)
  rw [map_mul, blowupCanonicalChartSlope]
  have h (z : Γ(U, V)) : e.hom
      (J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) z) =
      algebraMap Γ(U, V) ((J.ideal V).affineBlowup b (Localization.Away b)) z :=
    ConcreteCategory.congr_hom (blowupCanonicalChart_appLE J hV hb) z
  rw [h, h, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  exact ((J.ideal V).algebraMap_mul_algHom_divBy
    (AlgHom.id Γ(U, V) ((J.ideal V).affineBlowup b (Localization.Away b))) ha).symm

/-- The factor on the differential wedge is the generator of the actual
exceptional ideal of the blowup on the standard chart. -/
theorem blowupCanonicalChart_exceptionalIdeal (hb : b ∈ J.ideal V) :
    let c := blowupCanonicalChart J hV hb
    let a := J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) b
    (J.comap J.blowupToBase).comap c =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {(c.appIso ⊤).hom a}) := by
  let c := blowupCanonicalChart J hV hb
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let a := J.blowupToBase.appLE V.val _ (blowupCanonicalChart_image_le J hV hb) b
  have ha : (c.appIso ⊤).hom a = (Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(U, V) B b) := by
    apply (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (.of B)).hom ((c.appIso ⊤).hom a) =
      (Scheme.ΓSpecIso (.of B)).hom ((Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(U, V) B b))
    rw [show (Scheme.ΓSpecIso (.of B)).hom
      ((Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(U, V) B b)) = algebraMap Γ(U, V) B b by
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl]
    exact ConcreteCategory.congr_hom (blowupCanonicalChart_appLE J hV hb) b
  change (J.comap J.blowupToBase).comap c = _
  rw [← Scheme.IdealSheafData.comap_comp, blowupCanonicalChart_toBase J hV hb]
  dsimp only [Spec.algebraMap]
  rw [J.comap_SpecMap_fromSpec_eq_ofIdealTop hV]
  simp only [CommRingCat.hom_ofHom]
  rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away b) hb,
    Ideal.map_span, Set.image_singleton, ha]
section Canonical

variable (k : Type u) [CommRing k] [U.Over (Spec (.of k))]

local instance : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ (U ↘ Spec (.of k))⟩

local instance : J.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the b-chart of a blowup, the canonical map sends db ∧ da ∧ dz to
b db ∧ d(a/b) ∧ dz. The formula evaluates the actual adjoint canonical
map of the blowup morphism and then restricts it to the chart open. -/
theorem blowupCanonicalChart_pullback_wedge (ha : a ∈ J.ideal V) (hb : b ∈ J.ideal V)
    (z : Γ(U, V)) :
    let q := J.blowupToBase
    let O := blowupCanonicalChart J hV hb ''ᵁ ⊤
    let e := blowupCanonicalChart_image_le J hV hb
    let dW := (J.blowup.universalDerivation k).d
    let dU := (U.universalDerivation k).d
    ((SheafOfModules.exteriorPower J.blowup.sheaf 3).obj (J.blowup.relativeDifferentials k)).val.map
        (homOfLE e).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _)
          (canonicalPullbackMap k q 3)).app V.val
          (wedgeSection (U.relativeDifferentials k) V.val ![dU b, dU a, dU z])) =
      q.appLE V.val O e b • wedgeSection (J.blowup.relativeDifferentials k) O
        ![dW (q.appLE V.val O e b), dW (blowupCanonicalChartSlope J hV ha hb),
          dW (q.appLE V.val O e z)] := by
  dsimp only
  let e := blowupCanonicalChart_image_le J hV hb
  have h := canonicalPullbackMap_adjunct_restrict_wedge_factor k J.blowupToBase
    (n := 1) V.val e ![b, a, z] (blowupCanonicalChartSlope J hV ha hb)
    (blowupCanonicalChart_appLE_mul J hV ha hb)
  convert h using 3
  · congr 1
    funext i
    fin_cases i <;> rfl
  · rfl
  · funext i
    fin_cases i <;> rfl

end Canonical
section Threefold

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The actual map from the pulled-back canonical sheaf of the intermediate
threefold to the canonical sheaf of its first resolution. -/
def threefoldFirstResolutionCanonicalMap :
    let U := threefoldIntermediate o
    let W := threefoldFirstResolution o σ₁ σ₂ hσ
    let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
    letI : U.Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldIntermediateToField o⟩
    (Scheme.Modules.pullback q).obj
        ((SheafOfModules.exteriorPower U.sheaf 3).obj (U.relativeDifferentials k)) ⟶
      (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k) := by
  dsimp only
  letI : (threefoldIntermediate o).Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  letI : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ threefoldIntermediateToField o⟩
  have : J.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact canonicalPullbackMap k J.blowupToBase 3

set_option backward.isDefEq.respectTransparency false in
/-- The factor calculation on the actual first resolution is the chart
formula for its center ideal. -/
theorem threefoldFirstResolutionCanonicalChart_pullback_wedge
    (V : (threefoldIntermediate o).affineOpens)
    (a b z : Γ(threefoldIntermediate o, V))
    (ha : a ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V) :
    let U := threefoldIntermediate o
    let W := threefoldFirstResolution o σ₁ σ₂ hσ
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
    letI : U.Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldIntermediateToField o⟩
    let O := blowupCanonicalChart J V.property hb ''ᵁ ⊤
    let e := blowupCanonicalChart_image_le J V.property hb
    let dW := (W.universalDerivation k).d
    let dU := (U.universalDerivation k).d
    ((SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)).val.map
        (homOfLE e).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _)
          (threefoldFirstResolutionCanonicalMap o σ₁ σ₂ hσ)).app V.val
          (wedgeSection (U.relativeDifferentials k) V.val ![dU b, dU a, dU z])) =
      q.appLE V.val O e b • wedgeSection (W.relativeDifferentials k) O
        ![dW (q.appLE V.val O e b), dW (blowupCanonicalChartSlope J V.property ha hb),
          dW (q.appLE V.val O e z)] := by
  let _ : (threefoldIntermediate o).Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
  exact blowupCanonicalChart_pullback_wedge (threefoldCenterIdeal o σ₁ σ₂ hσ) V.property k ha hb z
end Threefold
end

end DKInequality