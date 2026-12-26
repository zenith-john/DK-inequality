module

public import DKInequality.FourfoldImagePivotAt
import DKInequality.LineBundleProducts
import Mathlib.Tactic.FinCases

/-! Affine comparisons with the actual determinantal zero scheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

private def pivotMinor {R : Type} [CommRing R] (M : PivotMatrix R) (q : Fin 3 × Fin 3) : R :=
  M.baseEntry 0 q.1 * M.baseEntry 1 q.2 - M.baseEntry 0 q.2 * M.baseEntry 1 q.1

private theorem pivotMinor_span {R : Type} [CommRing R] (M : PivotMatrix R) :
    Ideal.span (Set.range (pivotMinor M)) = M.determinantIdeal := by
  rw [PivotMatrix.determinantIdeal]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨j, l⟩, rfl⟩
    fin_cases j <;> fin_cases l <;> simp [pivotMinor, PivotMatrix.baseEntry]
    all_goals first
      | apply Ideal.subset_span
        simp
        done
      | apply (Ideal.span _).neg_mem_iff.mp
        rw [neg_sub]
        exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    intro r hr
    apply Ideal.subset_span
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(0, 2), rfl⟩
    · exact ⟨(1, 2), rfl⟩

private def signedPivotMinor {R : Type} [CommRing R] (M : PivotMatrix R)
    (ρ : Fin 2 ≃ Fin 2) (q : Fin 3 × Fin 3) : R :=
  if ρ 0 = 0 then pivotMinor M q else -pivotMinor M q

private theorem signedPivotMinor_span {R : Type} [CommRing R] (M : PivotMatrix R)
    (ρ : Fin 2 ≃ Fin 2) : Ideal.span (Set.range (signedPivotMinor M ρ)) = M.determinantIdeal := by
  rw [← pivotMinor_span M]
  change Ideal.span (Set.range fun q ↦ if ρ 0 = 0 then pivotMinor M q else -pivotMinor M q) = _
  by_cases h : ρ 0 = 0
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      exact (Ideal.span (Set.range (pivotMinor M))).neg_mem (Ideal.subset_span (Set.mem_range_self q))
    · rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      exact (Ideal.span (Set.range fun i ↦ -pivotMinor M i)).neg_mem_iff.mp
        (Ideal.subset_span (Set.mem_range_self q))

variable {A : Scheme} {L : InvertibleSheaf A}

private def determinantEquation (f : SectionMatrix L) (q : Fin 3 × Fin 3) :
    LineSection (L.tensorProduct L) :=
  tensorLineSection (f 0 q.1) (f 1 q.2) - tensorLineSection (f 0 q.2) (f 1 q.1)

private theorem determinantalIdeal_eq_iSup_reindex (f : SectionMatrix L) (σ : Fin 3 ≃ Fin 3) :
    determinantalIdeal f = ⨆ q : Fin 3 × Fin 3, sectionZeroIdeal (L.tensorProduct L)
      (determinantEquation f (σ q.1, σ q.2)) := by
  apply le_antisymm
  · refine iSup_le fun j ↦ iSup_le fun l ↦ le_iSup_of_le (σ.symm j, σ.symm l) ?_
    simp [determinantEquation]
  · refine iSup_le fun q ↦ ?_
    exact le_iSup_of_le (σ q.1) (le_iSup_of_le (σ q.2) le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The actual determinantal subscheme restricted to an affine base chart
has the expected affine presentation, with its projection to the base. -/
def determinantalPivotIsoOverBase (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (σ j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    { E : ((determinantalIdeal f).subschemeι ⁻¹ᵁ V.val).toScheme ≅
        Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec =
        ((determinantalIdeal f).subschemeι ⁻¹ᵁ V.val).ι ≫ (determinantalIdeal f).subschemeι } := by
  let K := L.tensorProduct L
  let e := InvertibleSheaf.tensorProductObjIso L L
  let w : Γ(K.obj, V) := e.inv.app V (Scheme.Modules.tmulRight L.obj v v)
  have hs : K.obj.nonvanishingLocus w = V.val := by
    have h := nonvanishingLocus_tensorSectionOn (L := L) (M := L) v v
    change _ = _ ⊓ _ at h
    rw [hv, inf_idem] at h
    exact h
  have hw (S : _) (i : S ⟶ V.val) :
      Function.Bijective fun r : Γ(A, S) ↦ r • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 V.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K V w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K V w hw
  have hprod (i i' : Fin 2) (j l : Fin 3) :
      sectionCoefficient K (tensorLineSection (f (ρ i) (σ j)) (f (ρ i') (σ l))) V frame =
        M.baseEntry i j * M.baseEntry i' l := by
    apply sectionCoefficient_eq_of_app_one K _ V frame w _ hnorm
    have h := tensorLineSection_app_one (f (ρ i) (σ j)) (f (ρ i') (σ l)) V.val
    rw [hentries i j, hentries i' l, Scheme.Modules.tmulRight_smul, map_smul, smul_smul] at h
    have h' := congrArg (e.inv.app V) h
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id, Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.app_smul] at h'
    simpa only [ConcreteCategory.id_apply, mul_comm (M.baseEntry i' l) (M.baseEntry i j), w] using h'
  let s := fun q : Fin 3 × Fin 3 ↦ determinantEquation f (σ q.1, σ q.2)
  have hcoeff (q : Fin 3 × Fin 3) :
      sectionCoefficient K (s q) V frame = signedPivotMinor M ρ q := by
    dsimp only [s, determinantEquation]
    rw [sectionCoefficient_sub, signedPivotMinor, pivotMinor]
    have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hcases (ρ 0) with h₀ | h₀
    · have h₁ : ρ 1 = 1 := by
        rcases hcases (ρ 1) with h | h
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (ρ.injective (h₀.trans h.symm)))
        · exact h
      have h := hprod 0 1 q.1 q.2
      have h' := hprod 0 1 q.2 q.1
      simp only [h₀, h₁] at h h'
      simp [h, h', h₀]
    · have h₁ : ρ 1 = 0 := by
        rcases hcases (ρ 1) with h | h
        · exact h
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (ρ.injective (h₀.trans h.symm)))
      have h := hprod 1 0 q.1 q.2
      have h' := hprod 1 0 q.2 q.1
      simp only [h₀, h₁] at h h'
      simp only [h, h', h₀, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_sub]
      ring
  let P (I : A.IdealSheafData) :=
    { E : (I.subschemeι ⁻¹ᵁ V.val).toScheme ≅ Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec = (I.subschemeι ⁻¹ᵁ V.val).ι ≫ I.subschemeι }
  change P (determinantalIdeal f)
  rw [determinantalIdeal_eq_iSup_reindex f σ]
  have hV : V.val ≤ (𝟙 A) ⁻¹ᵁ V.val := by simp
  have hb (r : Γ(A, V)) : Scheme.Hom.appLE (𝟙 A) V.val V.val hV r = r := by
    erw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
    rfl
  exact ⟨(sectionFamily_affineChartIsoOverBase K s V frame (RingEquiv.refl _) (signedPivotMinor M ρ)
    hcoeff (𝟙 A) V hV hb (Ideal.quotientEquivAlgOfEq Γ(A, V) (signedPivotMinor_span M ρ))).val,
    by simpa only [Category.comp_id] using
      (sectionFamily_affineChartIsoOverBase K s V frame (RingEquiv.refl _) (signedPivotMinor M ρ)
        hcoeff (𝟙 A) V hV hb (Ideal.quotientEquivAlgOfEq Γ(A, V) (signedPivotMinor_span M ρ))).property⟩

section IncidenceComparisons

variable (k : Type) [Field k] (a : A ⟶ Spec (.of k))

private theorem compareIso_comm {X Y S B : Scheme} (e : X ≅ S) (d : Y ≅ S)
    {x : X ⟶ B} {y : Y ⟶ B} {s : S ⟶ B}
    (he : e.hom ≫ s = x) (hd : d.hom ≫ s = y) :
    (e ≪≫ d.symm).hom ≫ y = x := by
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← hd, Iso.inv_hom_id_assoc, he]

/-- The image-incidence pivot chart maps isomorphically to the corresponding
open of the actual determinantal scheme, over the base scheme. -/
def imageIncidenceDeterminantalPivotIso (c : Fin 2) (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (σ : Fin 3 ≃ Fin 3) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (projectivePivotIndex c i) (σ j)).app V (1 : Γ(A, V)) =
      M.baseEntry i j • v) :
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val
    let W := (determinantalIdeal f).subschemeι ⁻¹ᵁ V.val
    { E : U.toScheme ≅ W.toScheme //
      E.hom ≫ W.ι ≫ (determinantalIdeal f).subschemeι = U.ι ≫ imageIncidenceToBase a f } := by
  intro U W
  let e := imageIncidencePivotIsoAtOverBase k c a V v hv σ f M hentries
  let d := determinantalPivotIsoOverBase f V v hv (projectivePivotIndex c) σ M hentries
  refine ⟨e.val ≪≫ d.val.symm, ?_⟩
  exact compareIso_comm e.val d.val e.property d.property

/-- The row-incidence pivot chart maps isomorphically to the corresponding
open of the actual determinantal scheme, over the base scheme. -/
def rowIncidenceDeterminantalPivotIso (c : Fin 3) (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (ρ : Fin 2 ≃ Fin 2) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (rowPivotColumn c j)).app V (1 : Γ(A, V)) =
      M.baseEntry i j • v) :
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val
    let W := (determinantalIdeal f).subschemeι ⁻¹ᵁ V.val
    { E : U.toScheme ≅ W.toScheme //
      E.hom ≫ W.ι ≫ (determinantalIdeal f).subschemeι = U.ι ≫ rowIncidenceToBase a f } := by
  intro U W
  let e := rowIncidencePivotIsoAtOverBase k c a V v hv ρ f M hentries
  let d := determinantalPivotIsoOverBase f V v hv ρ (rowPivotColumn c) M hentries
  refine ⟨e.val ≪≫ d.val.symm, ?_⟩
  exact compareIso_comm e.val d.val e.property d.property

end IncidenceComparisons

/-- The morphisms to the determinantal closed scheme agree on overlaps
whenever they identify the projections to the base. -/
theorem determinantalPivotMaps_agree {T : Scheme} (f : SectionMatrix L) (b : T ⟶ A)
    {U₁ U₂ W : T.Opens} (h₁ : W ≤ U₁) (h₂ : W ≤ U₂)
    (g₁ : U₁.toScheme ⟶ (determinantalIdeal f).subscheme)
    (g₂ : U₂.toScheme ⟶ (determinantalIdeal f).subscheme)
    (hg₁ : g₁ ≫ (determinantalIdeal f).subschemeι = U₁.ι ≫ b)
    (hg₂ : g₂ ≫ (determinantalIdeal f).subschemeι = U₂.ι ≫ b) :
    Scheme.homOfLE T h₁ ≫ g₁ = Scheme.homOfLE T h₂ ≫ g₂ := by
  rw [← cancel_mono (determinantalIdeal f).subschemeι]
  simp only [Category.assoc, hg₁, hg₂, Scheme.homOfLE_ι_assoc]

/-- Morphisms from an open cover to the determinantal closed scheme glue
as soon as they have the prescribed projection to the base. -/
def glueDeterminantalPivotMaps {T : Scheme} (f : SectionMatrix L) (b : T ⟶ A)
    (𝒰 : T.OpenCover) (g : ∀ i, 𝒰.X i ⟶ (determinantalIdeal f).subscheme)
    (hg : ∀ i, g i ≫ (determinantalIdeal f).subschemeι = 𝒰.f i ≫ b) :
    { d : T ⟶ (determinantalIdeal f).subscheme //
      (∀ i, 𝒰.f i ≫ d = g i) ∧ d ≫ (determinantalIdeal f).subschemeι = b } := by
  have h (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    rw [← cancel_mono (determinantalIdeal f).subschemeι]
    simp only [Category.assoc, hg, pullback.condition_assoc]
  let d := 𝒰.glueMorphisms g h
  have hd (i : 𝒰.I₀) : 𝒰.f i ≫ d = g i := 𝒰.ι_glueMorphisms g h i
  refine ⟨d, hd, ?_⟩
  apply 𝒰.hom_ext
  intro i
  rw [← Category.assoc, hd, hg]

/-- Glue the affine pivot maps on their union inside the incidence scheme. -/
def glueOpenDeterminantalPivotMaps {T : Scheme} {ι : Type*} (f : SectionMatrix L) (b : T ⟶ A)
    (U : ι → T.Opens) (g : ∀ i, (U i).toScheme ⟶ (determinantalIdeal f).subscheme)
    (hg : ∀ i, g i ≫ (determinantalIdeal f).subschemeι = (U i).ι ≫ b) :
    { d : (⨆ i, U i).toScheme ⟶ (determinantalIdeal f).subscheme //
      (∀ i, T.homOfLE (le_iSup U i) ≫ d = g i) ∧
        d ≫ (determinantalIdeal f).subschemeι = (⨆ i, U i).ι ≫ b } :=
  glueDeterminantalPivotMaps f ((⨆ i, U i).ι ≫ b) (Scheme.Opens.iSupOpenCover U) g fun i ↦ by
    change g i ≫ (determinantalIdeal f).subschemeι = T.homOfLE (le_iSup U i) ≫ (⨆ i, U i).ι ≫ b
    simpa only [Scheme.homOfLE_ι_assoc] using hg i

end DKInequality.ProjectiveFourfold
