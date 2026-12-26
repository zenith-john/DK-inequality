module

public import DKInequality.FourfoldDeterminantalPivot
public import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Restrict

/-! Global comparison on the union of the matrix-entry nonvanishing loci. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A T : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- Glue comparisons to the determinantal scheme on full inverse images of
base opens. Those comparisons give an isomorphism over the union. -/
def determinantalIsoOnUnionOverBase {ι : Type*} (f : SectionMatrix L) (b : T ⟶ A) (V : ι → A.Opens)
    (e : ∀ i, (b ⁻¹ᵁ V i).toScheme ≅ ((determinantalIdeal f).subschemeι ⁻¹ᵁ V i).toScheme)
    (he : ∀ i, (e i).hom ≫ ((determinantalIdeal f).subschemeι ⁻¹ᵁ V i).ι ≫
      (determinantalIdeal f).subschemeι = (b ⁻¹ᵁ V i).ι ≫ b) :
    let U := b ⁻¹ᵁ (⨆ i, V i)
    let W := (determinantalIdeal f).subschemeι ⁻¹ᵁ (⨆ i, V i)
    { E : U.toScheme ≅ W.toScheme //
      E.hom ≫ W.ι ≫ (determinantalIdeal f).subschemeι = U.ι ≫ b } := by
  intro U₀ W₀
  let d := (determinantalIdeal f).subschemeι
  let U := fun i ↦ b ⁻¹ᵁ V i
  let W := fun i ↦ d ⁻¹ᵁ V i
  let S := ⨆ i, U i
  let D := ⨆ i, W i
  let g := glueOpenDeterminantalPivotMaps f b U (fun i ↦ (e i).hom ≫ (W i).ι)
    (fun i ↦ (Category.assoc _ _ _).trans (he i))
  have hg (i : ι) : g.val ⁻¹ᵁ W i = S.ι ⁻¹ᵁ U i := by
    change g.val ⁻¹ᵁ d ⁻¹ᵁ V i = S.ι ⁻¹ᵁ b ⁻¹ᵁ V i
    rw [← Scheme.Hom.comp_preimage, g.property.2, Scheme.Hom.comp_preimage]
  have hi (i : ι) : IsIso (g.val ∣_ W i) := by
    let j := T.homOfLE (le_iSup U i)
    have hcomp : j ≫ g.val = (e i).hom ≫ (W i).ι := g.property.1 i
    have hpre : g.val ⁻¹ᵁ W i ≤ j.opensRange := by
      rw [hg i]
      exact (Scheme.opensRange_homOfLE (le_iSup U i)).ge
    apply g.val.isIso_morphismRestrict_of_isIso_comp j hpre
    rw [hcomp]
    apply Scheme.Hom.isIso_morphismRestrict_of_le_opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  have hD : g.val ⁻¹ᵁ D = ⊤ := by
    rw [g.val.preimage_iSup W, iSup_congr hg]
    exact (S.ι.preimage_iSup U).symm.trans S.ι_preimage_self
  have hIso : IsIso (g.val ∣_ D) := g.val.isIso_morphismRestrict_iSup W hi
  let eU := T.isoOfEq (b.preimage_iSup V)
  let eD := (determinantalIdeal f).subscheme.isoOfEq (d.preimage_iSup V).symm
  let eTop := S.toScheme.isoOfEq hD.symm
  refine ⟨eU ≪≫ S.toScheme.topIso.symm ≪≫ eTop ≪≫ asIso (g.val ∣_ D) ≪≫ eD, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  change eU.hom ≫ S.toScheme.topIso.inv ≫ eTop.hom ≫ (g.val ∣_ D) ≫ eD.hom ≫ W₀.ι ≫ d =
    U₀.ι ≫ b
  have hDι : eD.hom ≫ W₀.ι = D.ι :=
    Scheme.isoOfEq_hom_ι _ _
  have hTopι : eTop.hom ≫ (g.val ⁻¹ᵁ D).ι = (⊤ : S.toScheme.Opens).ι :=
    Scheme.isoOfEq_hom_ι _ _
  have hUι : eU.hom ≫ S.ι = U₀.ι := Scheme.isoOfEq_hom_ι _ _
  have hTopId : S.toScheme.topIso.inv ≫ (⊤ : S.toScheme.Opens).ι = 𝟙 _ :=
    Scheme.toIso_inv_ι _
  simp only [← Category.assoc eD.hom W₀.ι, hDι, morphismRestrict_ι_assoc,
    ← Category.assoc eTop.hom (g.val ⁻¹ᵁ D).ι, hTopι,
    ← Category.assoc S.toScheme.topIso.inv (⊤ : S.toScheme.Opens).ι, hTopId, Category.id_comp]
  erw [g.property.2, ← Category.assoc eU.hom S.ι, hUι]

/-- The base open where at least one matrix entry is nonzero. Its inverse
image in the determinantal scheme is the rank-one locus. -/
@[expose] def matrixNonzeroOpen (f : SectionMatrix L) : A.Opens :=
  ⨆ q : Fin 2 × Fin 3, lineSectionOpen (f q.1 q.2)

theorem matrixNonzeroOpen_eq_vertex_support_compl (f : SectionMatrix L) :
    matrixNonzeroOpen f = (vertexIdeal f).support.compl := by
  classical
  rw [matrixNonzeroOpen, vertexIdeal, iSup_prod', Scheme.IdealSheafData.support_iSup]
  ext x
  change (x ∈ ⨆ q : Fin 2 × Fin 3, lineSectionOpen (f q.1 q.2)) ↔
    x ∉ (⨅ q : Fin 2 × Fin 3, (sectionZeroIdeal L (f q.1 q.2)).support)
  simp only [TopologicalSpace.Opens.mem_iSup, lineSectionOpen_eq_support_compl,
    TopologicalSpace.Closeds.mem_iInf, not_forall]
  rfl

private abbrev PivotAffineOpen (f : SectionMatrix L) :=
  { q : (Fin 2 × Fin 3) × A.affineOpens // q.2.val ≤ lineSectionOpen (f q.1.1 q.1.2) }

private theorem iSup_pivotAffineOpen (f : SectionMatrix L) :
    (⨆ q : PivotAffineOpen f, q.val.2.val) = matrixNonzeroOpen f := by
  apply le_antisymm
  · exact iSup_le fun q ↦
      q.property.trans (le_iSup (fun p : Fin 2 × Fin 3 ↦ lineSectionOpen (f p.1 p.2)) q.val.1)
  · intro x hx
    obtain ⟨q, hq⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVq⟩ :=
      A.isBasis_affineOpens.exists_subset_of_mem_open hq (lineSectionOpen (f q.1 q.2)).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(q, ⟨V, hV⟩), hVq⟩, hxV⟩

private def pivotSection (f : SectionMatrix L) (q : PivotAffineOpen f) : Γ(L.obj, q.val.2) :=
  (f q.val.1.1 q.val.1.2).app q.val.2 (1 : Γ(A, q.val.2))

set_option backward.isDefEq.respectTransparency false in
private theorem pivotSection_nonvanishing (f : SectionMatrix L) (q : PivotAffineOpen f) :
    L.obj.nonvanishingLocus (pivotSection f q) = q.val.2.val := by
  unfold pivotSection
  erw [lineSectionOpen_restrict]
  exact inf_eq_left.mpr q.property

private def pivotFrame (f : SectionMatrix L) (q : PivotAffineOpen f) :
    Γ(A, q.val.2) ≃ₗ[Γ(A, q.val.2)] Γ(L.obj, q.val.2) :=
  LinearEquiv.ofBijective ((LinearMap.id : Γ(A, q.val.2) →ₗ[Γ(A, q.val.2)] Γ(A, q.val.2)).smulRight
    (pivotSection f q)) (by
      have h := (Scheme.Modules.le_nonvanishingLocus_iff (pivotSection f q) (𝟙 q.val.2.val)).mp
        (pivotSection_nonvanishing f q).ge _ (𝟙 q.val.2.val)
      rw [Category.comp_id] at h
      unfold Scheme.Modules at *
      erw [show (𝟙 q.val.2.val).op = 𝟙 _ from rfl, L.obj.presheaf.map_id, ConcreteCategory.id_apply] at h
      exact h)

private def pivotCoefficient (f : SectionMatrix L) (q : PivotAffineOpen f) (i : Fin 2) (j : Fin 3) :
    Γ(A, q.val.2) :=
  (pivotFrame f q).symm ((f (projectivePivotIndex q.val.1.1 i) (rowPivotColumn q.val.1.2 j)).app
    q.val.2 (1 : Γ(A, q.val.2)))

private theorem pivotCoefficient_zero (f : SectionMatrix L) (q : PivotAffineOpen f) :
    pivotCoefficient f q 0 0 = 1 := by
  apply (pivotFrame f q).injective
  rw [pivotCoefficient, LinearEquiv.apply_symm_apply, projectivePivotIndex_zero,
    projectivePivotIndex_zero]
  rw [pivotFrame, LinearEquiv.ofBijective_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul]
  rfl

private def pivotMatrixOn (f : SectionMatrix L) (q : PivotAffineOpen f) :
    PivotMatrix Γ(A, q.val.2) :=
  ⟨1, pivotCoefficient f q 0 1, pivotCoefficient f q 0 2,
    pivotCoefficient f q 1 0, pivotCoefficient f q 1 1, pivotCoefficient f q 1 2⟩

private theorem pivotMatrixOn_entries (f : SectionMatrix L) (q : PivotAffineOpen f) (i : Fin 2) (j : Fin 3) :
    (f (projectivePivotIndex q.val.1.1 i) (rowPivotColumn q.val.1.2 j)).app q.val.2 (1 : Γ(A, q.val.2)) =
      (pivotMatrixOn f q).baseEntry i j • pivotSection f q := by
  have h := (pivotFrame f q).apply_symm_apply
    ((f (projectivePivotIndex q.val.1.1 i) (rowPivotColumn q.val.1.2 j)).app q.val.2 (1 : Γ(A, q.val.2)))
  change pivotCoefficient f q i j • pivotSection f q = _ at h
  rw [← h]
  congr 1
  fin_cases i <;> fin_cases j <;> first | exact pivotCoefficient_zero f q | rfl

variable (k : Type) [Field k] (a : A ⟶ Spec (.of k))

set_option backward.isDefEq.respectTransparency false in
/-- The image-incidence resolution is isomorphic to the determinantal
scheme over the open where the matrix is nonzero. -/
def imageIncidenceRankOneIsoOverBase (f : SectionMatrix L) :
    let U := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
    let W := (determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f
    { E : U.toScheme ≅ W.toScheme //
      E.hom ≫ W.ι ≫ (determinantalIdeal f).subschemeι = U.ι ≫ imageIncidenceToBase a f } := by
  have localIso (q : PivotAffineOpen f) :
      { E : (imageIncidenceToBase a f ⁻¹ᵁ q.val.2.val).toScheme ≅
          ((determinantalIdeal f).subschemeι ⁻¹ᵁ q.val.2.val).toScheme //
        E.hom ≫ ((determinantalIdeal f).subschemeι ⁻¹ᵁ q.val.2.val).ι ≫
            (determinantalIdeal f).subschemeι =
          (imageIncidenceToBase a f ⁻¹ᵁ q.val.2.val).ι ≫ imageIncidenceToBase a f } := by
    rw [imageIncidence_unitPivot_preimage_eq a f q.val.1.1 q.val.1.2 q.val.2 q.property]
    exact imageIncidenceDeterminantalPivotIso k a q.val.1.1 f q.val.2 (pivotSection f q)
      (pivotSection_nonvanishing f q) (rowPivotColumn q.val.1.2) (pivotMatrixOn f q)
      (pivotMatrixOn_entries f q)
  intro U W
  let P (O : A.Opens) :=
    { E : (imageIncidenceToBase a f ⁻¹ᵁ O).toScheme ≅
        ((determinantalIdeal f).subschemeι ⁻¹ᵁ O).toScheme //
      E.hom ≫ ((determinantalIdeal f).subschemeι ⁻¹ᵁ O).ι ≫ (determinantalIdeal f).subschemeι =
        (imageIncidenceToBase a f ⁻¹ᵁ O).ι ≫ imageIncidenceToBase a f }
  change P (matrixNonzeroOpen f)
  rw [← iSup_pivotAffineOpen f]
  exact determinantalIsoOnUnionOverBase f (imageIncidenceToBase a f) (fun q : PivotAffineOpen f ↦ q.val.2.val)
    (fun q ↦ (localIso q).val) (fun q ↦ (localIso q).property)

def imageIncidenceRankOneIso (f : SectionMatrix L) :
    (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).toScheme ≅
      ((determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f).toScheme :=
  (imageIncidenceRankOneIsoOverBase k a f).val

theorem imageIncidenceRankOneIso_over_base (f : SectionMatrix L) :
    (imageIncidenceRankOneIso k a f).hom ≫
        ((determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f).ι ≫
          (determinantalIdeal f).subschemeι =
      (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι ≫ imageIncidenceToBase a f :=
  (imageIncidenceRankOneIsoOverBase k a f).property

set_option backward.isDefEq.respectTransparency false in
/-- The row-incidence resolution is isomorphic to the determinantal
scheme over the open where the matrix is nonzero. -/
def rowIncidenceRankOneIsoOverBase (f : SectionMatrix L) :
    let U := rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
    let W := (determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f
    { E : U.toScheme ≅ W.toScheme //
      E.hom ≫ W.ι ≫ (determinantalIdeal f).subschemeι = U.ι ≫ rowIncidenceToBase a f } := by
  have localIso (q : PivotAffineOpen f) :
      { E : (rowIncidenceToBase a f ⁻¹ᵁ q.val.2.val).toScheme ≅
          ((determinantalIdeal f).subschemeι ⁻¹ᵁ q.val.2.val).toScheme //
        E.hom ≫ ((determinantalIdeal f).subschemeι ⁻¹ᵁ q.val.2.val).ι ≫
            (determinantalIdeal f).subschemeι =
          (rowIncidenceToBase a f ⁻¹ᵁ q.val.2.val).ι ≫ rowIncidenceToBase a f } := by
    rw [rowIncidence_unitPivot_preimage_eq a f q.val.1.1 q.val.1.2 q.val.2 q.property]
    exact rowIncidenceDeterminantalPivotIso k a q.val.1.2 f q.val.2 (pivotSection f q)
      (pivotSection_nonvanishing f q) (projectivePivotIndex q.val.1.1) (pivotMatrixOn f q)
      (pivotMatrixOn_entries f q)
  intro U W
  let P (O : A.Opens) :=
    { E : (rowIncidenceToBase a f ⁻¹ᵁ O).toScheme ≅
        ((determinantalIdeal f).subschemeι ⁻¹ᵁ O).toScheme //
      E.hom ≫ ((determinantalIdeal f).subschemeι ⁻¹ᵁ O).ι ≫ (determinantalIdeal f).subschemeι =
        (rowIncidenceToBase a f ⁻¹ᵁ O).ι ≫ rowIncidenceToBase a f }
  change P (matrixNonzeroOpen f)
  rw [← iSup_pivotAffineOpen f]
  exact determinantalIsoOnUnionOverBase f (rowIncidenceToBase a f) (fun q : PivotAffineOpen f ↦ q.val.2.val)
    (fun q ↦ (localIso q).val) (fun q ↦ (localIso q).property)

def rowIncidenceRankOneIso (f : SectionMatrix L) :
    (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).toScheme ≅
      ((determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f).toScheme :=
  (rowIncidenceRankOneIsoOverBase k a f).val

theorem rowIncidenceRankOneIso_over_base (f : SectionMatrix L) :
    (rowIncidenceRankOneIso k a f).hom ≫
        ((determinantalIdeal f).subschemeι ⁻¹ᵁ matrixNonzeroOpen f).ι ≫
          (determinantalIdeal f).subschemeι =
      (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι ≫ rowIncidenceToBase a f :=
  (rowIncidenceRankOneIsoOverBase k a f).property

/-- The two incidence resolutions agree over the rank-one open. -/
def incidenceRankOneIso (f : SectionMatrix L) :
    (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).toScheme ≅
      (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).toScheme :=
  imageIncidenceRankOneIso k a f ≪≫ (rowIncidenceRankOneIso k a f).symm

theorem incidenceRankOneIso_over_base (f : SectionMatrix L) :
    (incidenceRankOneIso k a f).hom ≫
        (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι ≫ rowIncidenceToBase a f =
      (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι ≫ imageIncidenceToBase a f := by
  have h := congrArg ((rowIncidenceRankOneIso k a f).inv ≫ ·)
    (rowIncidenceRankOneIso_over_base k a f).symm
  simp only [Iso.inv_hom_id_assoc] at h
  unfold incidenceRankOneIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact (congrArg ((imageIncidenceRankOneIso k a f).hom ≫ ·) h).trans
    (imageIncidenceRankOneIso_over_base k a f)

end DKInequality.ProjectiveFourfold
