module

public import DKInequality.FourfoldRowProductChart
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.Tactic.FinCases

/-! The image-line incidence chart at any matrix pivot. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k] (c : Fin 2) {A : Scheme} (a : A ⟶ Spec (.of k))
  {L : InvertibleSheaf A}

private theorem imageIncidenceIdeal_eq_iSup_reindex (f : SectionMatrix L) (σ : Fin 3 ≃ Fin 3) :
    imageIncidenceIdeal a f = ⨆ j : Fin 3, sectionZeroIdeal (incidenceLineBundle a L 1)
      (imageIncidenceEquation k a f (σ j)) := by
  apply le_antisymm
  · refine iSup_le fun j ↦ le_iSup_of_le (σ.symm j) ?_
    rw [Equiv.apply_symm_apply]
    rfl
  · refine iSup_le fun j ↦ ?_
    exact le_iSup (fun d ↦ sectionZeroIdeal _ (imageIncidenceEquation k a f d)) (σ j)

private def imagePivotSignedPolynomial {R : Type} [CommRing R] (M : PivotMatrix R) (j : Fin 3) :
    MvPolynomial Unit R :=
  if c = 0 then M.imagePivotPolynomial j else -M.imagePivotPolynomial j

private theorem imagePivotSignedPolynomial_span {R : Type} [CommRing R] (M : PivotMatrix R) :
    Ideal.span (Set.range (imagePivotSignedPolynomial c M)) = M.imageGraphIdeal := by
  rw [← M.imagePivotPolynomial_span]
  change Ideal.span (Set.range fun j ↦ if c = 0 then M.imagePivotPolynomial j
    else -M.imagePivotPolynomial j) = _
  by_cases hc : c = 0
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Ideal.span (Set.range M.imagePivotPolynomial)).neg_mem
        (Ideal.subset_span (Set.mem_range_self j))
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Ideal.span (Set.range fun i ↦ -M.imagePivotPolynomial i)).neg_mem_iff.mp
        (Ideal.subset_span (Set.mem_range_self j))

set_option backward.isDefEq.respectTransparency false in
/-- The actual image-incidence chart on a unit-pivot base open at matrix
entry `(c, σ 0)`. -/
def imageIncidencePivotIsoAtOverBase (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (σ : Fin 3 ≃ Fin 3) (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (projectivePivotIndex c i) (σ j)).app V (1 : Γ(A, V)) =
      M.baseEntry i j • v) :
    { E : ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val).toScheme ≅
        Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec =
        ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val).ι ≫
          imageIncidenceToBase a f } := by
  let U := incidenceAmbientChartAt k 1 c a V
  let b := incidenceBaseProjection a 1
  let p := incidenceProjectiveProjection a 1
  let W := projectiveChartAt k 1 c
  let g := projectiveHomogeneousCoordinate k 1 c
  let Q := projectiveOOne k 1
  let t : Γ(Q.obj, W) := Proj.twistingSheaf.chartGenerator 1 g.val g.property W.val le_rfl
  let K := incidenceLineBundle a L 1
  let L' := (InvertibleSheaf.pullback b).obj L
  let Q' := (InvertibleSheaf.pullback p).obj Q
  let hV := incidenceAmbientChartAt_le_base k 1 c a V
  let hP := incidenceAmbientChartAt_le_projective k 1 c a V
  let x := b.pullbackSectionsLE L.obj V.val U.val hV v
  let y := p.pullbackSectionsLE Q.obj W.val U.val hP t
  let w : Γ(K.obj, U) :=
    (InvertibleSheaf.tensorProductObjIso L' Q').inv.app U (Scheme.Modules.tmulRight L'.obj y x)
  have ht : Q.obj.nonvanishingLocus t = W.val :=
    Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 g.property W.val le_rfl
  have hx := nonvanishingLocus_pullback_affine_frame b L V U hV v hv
  have hy := nonvanishingLocus_pullback_affine_frame p Q W U hP t ht
  have hs : K.obj.nonvanishingLocus w = U.val := by
    have h := nonvanishingLocus_tensorSectionOn (L := L') (M := Q') x y
    change _ = _ ⊓ _ at h
    rw [hx, hy, inf_idem] at h
    exact h
  have hw (S : _) (i : S ⟶ U.val) :
      Function.Bijective fun r : Γ(projectiveSpaceProduct a 1, S) ↦
        r • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K U w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K U w hw
  let e₀ := incidenceAmbientChartRingIsoAt k 1 c a V
  let q := (renameEquiv Γ(A, V) finOneEquiv).toRingEquiv
  let e := e₀.trans q
  have hm (i j : _) (l : Fin 2) :
      e (sectionCoefficient K (incidenceMonomial a 1
        (f (projectivePivotIndex c i) (σ j)) (projectivePivotIndex c l)) U frame) =
        C (M.baseEntry i j) * (![1, X ()] l : MvPolynomial Unit Γ(A, V)) := by
    have h := incidenceMonomial_coefficient_onChart k a 1 c (f (projectivePivotIndex c i) (σ j))
      (projectivePivotIndex c l) V.val U hV hP v (M.baseEntry i j) (hentries i j) frame hnorm
    change q (e₀ _) = _
    erw [h, map_mul, incidenceAmbientChartRingIsoAt_base, incidenceAmbientChartRingIsoAt_ratio,
      map_mul]
    change rename finOneEquiv (C (M.baseEntry i j)) *
      rename finOneEquiv (normalizedProjectiveCoordinates 1 l) = _
    rw [rename_C]
    congr 1
    fin_cases l <;> simp [normalizedProjectiveCoordinates]
  let s := fun j ↦ imageIncidenceEquation k a f (σ j)
  have hpoly (j : Fin 3) : M.imagePivotPolynomial j =
      C (M.baseEntry 1 j) - C (M.baseEntry 0 j) * X () := by
    fin_cases j <;> rfl
  have hcoeff (j : Fin 3) : e (sectionCoefficient K (s j) U frame) =
      imagePivotSignedPolynomial c M j := by
    have h₁ := hm 1 j 0
    have h₂ := hm 0 j 1
    dsimp only [s, imageIncidenceEquation]
    rw [sectionCoefficient_sub, map_sub, imagePivotSignedPolynomial, hpoly]
    fin_cases c
    · change _ = C (M.baseEntry 1 j) - C (M.baseEntry 0 j) * X ()
      erw [h₁, h₂]
      simp
    · change _ = -(C (M.baseEntry 1 j) - C (M.baseEntry 0 j) * X ())
      erw [h₂, h₁]
      simp
  have hbase (r : Γ(A, V)) : e (b.appLE V.val U.val hV r) =
      algebraMap Γ(A, V) (MvPolynomial Unit Γ(A, V)) r := by
    change q (e₀ (b.appLE V.val U.val hV r)) = _
    erw [incidenceAmbientChartRingIsoAt_base k 1 c a V r]
    exact rename_C _ _
  let P (I : (projectiveSpaceProduct a 1).IdealSheafData) :=
    { E : (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec = (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b }
  change P (imageIncidenceIdeal a f)
  rw [imageIncidenceIdeal_eq_iSup_reindex k a f σ]
  exact sectionFamily_affineChartIsoOverBase K s U frame e (imagePivotSignedPolynomial c M)
    hcoeff b V hV hbase
    ((Ideal.quotientEquivAlgOfEq Γ(A, V) (imagePivotSignedPolynomial_span c M)).trans M.imageGraphEquiv)

def imageIncidencePivotIsoAt_of_base_frame (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (σ : Fin 3 ≃ Fin 3) (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (projectivePivotIndex c i) (σ j)).app V (1 : Γ(A, V)) =
      M.baseEntry i j • v) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) :=
  (imageIncidencePivotIsoAtOverBase k c a V v hv σ f M hentries).val

end DKInequality.ProjectiveFourfold
