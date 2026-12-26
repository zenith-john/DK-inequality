module

public import DKInequality.FourfoldVertexRowChart
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.Tactic.FinCases

/-! Affine incidence charts in every projective coordinate, including above vertices. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

private def signedImageChartEquation {R : Type} [CommRing R] (c : Fin 2)
    (r : Fin 2 → Fin 3 → R) (j : Fin 3) : MvPolynomial Unit R :=
  if c = 0 then imageChartEquation r j else -imageChartEquation r j

private theorem signedImageChartEquation_span {R : Type} [CommRing R] (c : Fin 2) (r : Fin 2 → Fin 3 → R) :
    Ideal.span (Set.range (signedImageChartEquation c r)) = Ideal.span (Set.range (imageChartEquation r)) := by
  change Ideal.span (Set.range fun j ↦ if c = 0 then imageChartEquation r j
    else -imageChartEquation r j) = _
  by_cases hc : c = 0
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Ideal.span (Set.range (imageChartEquation r))).neg_mem
        (Ideal.subset_span (Set.mem_range_self j))
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Ideal.span (Set.range fun i ↦ -imageChartEquation r i)).neg_mem_iff.mp
        (Ideal.subset_span (Set.mem_range_self j))


set_option backward.isDefEq.respectTransparency false in
/-- Any image-incidence chart is cut out by three equations in one
variable, using the order of rows determined by the chosen coordinate. -/
def imageVertexChartIsoOverBase (c : Fin 2) (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f (projectivePivotIndex c i) j).app V (1 : Γ(A, V)) = r i j • v) :
    { E : ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val).toScheme ≅
        Spec (CommRingCat.of (ImageChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (ImageChartQuotient r))) ≫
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
        (f (projectivePivotIndex c i) j) (projectivePivotIndex c l)) U frame) =
        C (r i j) * (![1, X ()] l : MvPolynomial Unit Γ(A, V)) := by
    have h := incidenceMonomial_coefficient_onChart k a 1 c (f (projectivePivotIndex c i) j)
      (projectivePivotIndex c l) V.val U hV hP v (r i j) (hr i j) frame hnorm
    change q (e₀ _) = _
    erw [h, map_mul, incidenceAmbientChartRingIsoAt_base, incidenceAmbientChartRingIsoAt_ratio,
      map_mul]
    change rename finOneEquiv (C (r i j)) *
      rename finOneEquiv (normalizedProjectiveCoordinates 1 l) = _
    rw [rename_C]
    congr 1
    fin_cases l <;> simp [normalizedProjectiveCoordinates]
  have hcoeff (j : Fin 3) :
      e (sectionCoefficient K (imageIncidenceEquation k a f j) U frame) =
        signedImageChartEquation c r j := by
    have h₁ := hm 1 j 0
    have h₂ := hm 0 j 1
    dsimp only [imageIncidenceEquation]
    rw [sectionCoefficient_sub, map_sub, signedImageChartEquation, imageChartEquation]
    fin_cases c
    · change _ = C (r 1 j) - C (r 0 j) * X ()
      erw [h₁, h₂]
      simp
    · change _ = -(C (r 1 j) - C (r 0 j) * X ())
      erw [h₂, h₁]
      simp
  have hbase (r : Γ(A, V)) : e (b.appLE V.val U.val hV r) =
      algebraMap Γ(A, V) (MvPolynomial Unit Γ(A, V)) r := by
    change q (e₀ (b.appLE V.val U.val hV r)) = _
    erw [incidenceAmbientChartRingIsoAt_base k 1 c a V r]
    exact rename_C _ _
  exact sectionFamily_affineChartIsoOverBase K (imageIncidenceEquation k a f) U frame e
    (signedImageChartEquation c r) hcoeff b V hV hbase
    (Ideal.quotientEquivAlgOfEq Γ(A, V) (signedImageChartEquation_span c r))

set_option backward.isDefEq.respectTransparency false in
/-- Any row-incidence chart is the same polynomial quotient after
ordering the columns by the chosen projective coordinate. -/
def rowVertexChartIsoOverBase (c : Fin 3) (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i (rowPivotColumn c j)).app V (1 : Γ(A, V)) = r i j • v) :
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val
    { E : U.toScheme ≅ Spec (CommRingCat.of (RowChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (RowChartQuotient r))) ≫
          V.property.fromSpec = U.ι ≫ rowIncidenceToBase a f } := by
  intro U₀
  let U := rowAmbientChartAt k c a V
  let b := incidenceBaseProjection a 2
  let p := incidenceProjectiveProjection a 2
  let W := projectiveChartAt k 2 c
  let g := projectiveHomogeneousCoordinate k 2 c
  let Q := projectiveOOne k 2
  let t : Γ(Q.obj, W) := Proj.twistingSheaf.chartGenerator 1 g.val g.property W.val le_rfl
  let K := incidenceLineBundle a L 2
  let L' := (InvertibleSheaf.pullback b).obj L
  let Q' := (InvertibleSheaf.pullback p).obj Q
  let hV := incidenceAmbientChartAt_le_base k 2 c a V
  let hP := incidenceAmbientChartAt_le_projective k 2 c a V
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
      Function.Bijective fun c : Γ(projectiveSpaceProduct a 2, S) ↦
        c • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K U w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K U w hw
  let e := incidenceAmbientChartRingIsoAt k 2 c a V
  have hm (i : Fin 2) (j l : Fin 3) :
      e (sectionCoefficient K (incidenceMonomial a 2 (f i (rowPivotColumn c j))
        (rowPivotColumn c l)) U frame) = C (r i j) * firstRowCoordinates l := by
    have h := incidenceMonomial_coefficient_onChart k a 2 c (f i (rowPivotColumn c j))
      (rowPivotColumn c l) V.val U hV hP v (r i j) (hr i j) frame hnorm
    erw [h, map_mul, incidenceAmbientChartRingIsoAt_base, incidenceAmbientChartRingIsoAt_ratio,
      normalizedProjectiveCoordinates_two]
  let s (q : Fin 2 × Fin 3 × Fin 3) :=
    rowIncidenceEquation a f (q.1, rowPivotColumn c q.2.1, rowPivotColumn c q.2.2)
  have hcoeff (q : Fin 2 × Fin 3 × Fin 3) :
      e (sectionCoefficient K (s q) U frame) = rowChartEquation r q := by
    dsimp only [s, rowIncidenceEquation]
    rw [sectionCoefficient_sub, map_sub, hm, hm]
    rfl
  let P (I : (projectiveSpaceProduct a 2).IdealSheafData) :=
    { E : (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of (RowChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (RowChartQuotient r))) ≫
          V.property.fromSpec = (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b }
  change P (rowIncidenceIdeal a f)
  rw [rowIncidenceIdeal_eq_iSup_reindex a f (Equiv.refl _) (rowPivotColumn c)]
  exact sectionFamily_affineChartIsoOverBase K s U frame e
    (rowChartEquation r) hcoeff b V hV (incidenceAmbientChartRingIsoAt_base k 2 c a V) (AlgEquiv.refl)

end DKInequality.ProjectiveFourfold
