module

public import DKInequality.FourfoldImageDualFrame
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.Tactic.FinCases

/-! The row incidence equations on the first projective coordinate chart. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

def normalizedProjectiveCoordinates {R : Type*} [CommRing R] (m : ℕ) :
    Fin (m + 1) → MvPolynomial (Fin m) R :=
  Fin.cons 1 X

def firstRowCoordinates {R : Type*} [CommRing R] : Fin 3 → MvPolynomial (Fin 2) R :=
  ![1, X 0, X 1]

theorem normalizedProjectiveCoordinates_two {R : Type*} [CommRing R] (i : Fin 3) :
    (normalizedProjectiveCoordinates 2 i : MvPolynomial (Fin 2) R) = firstRowCoordinates i := by
  fin_cases i <;> rfl

/-- Order the projective coordinates with the pivot first. -/
def projectivePivotIndex {m : ℕ} (c : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' c).symm

abbrev rowPivotColumn (c : Fin 3) := projectivePivotIndex c

@[simp] theorem projectivePivotIndex_zero {m : ℕ} (c : Fin (m + 1)) :
    projectivePivotIndex c 0 = c := by
  simp [projectivePivotIndex]

theorem projectivePivotIndex_succAbove {m : ℕ} (c : Fin (m + 1)) (i : Fin m) :
    projectivePivotIndex c ((0 : Fin (m + 1)).succAbove i) = c.succAbove i := by
  simp only [projectivePivotIndex, Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

def PivotMatrix.rowPivotPolynomial {R : Type*} [CommRing R] (M : PivotMatrix R)
    (q : Fin 2 × Fin 3 × Fin 3) : MvPolynomial (Fin 2) R :=
  C (M.baseEntry q.1 q.2.1) * firstRowCoordinates q.2.2 -
    C (M.baseEntry q.1 q.2.2) * firstRowCoordinates q.2.1

theorem PivotMatrix.rowPivotPolynomial_span {R : Type*} [CommRing R] (M : PivotMatrix R) :
    Ideal.span (Set.range M.rowPivotPolynomial) = M.rowGraphIdeal := by
  rw [M.rowGraphIdeal_all_minors]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨i, j, l⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [PivotMatrix.rowPivotPolynomial, PivotMatrix.baseEntry, firstRowCoordinates, mul_one]
    all_goals first
      | apply Ideal.subset_span
        simp
        done
      | apply (Ideal.span _).neg_mem_iff.mp
        rw [neg_sub]
        exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    apply Ideal.subset_span
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 1, 0), by simp [PivotMatrix.rowPivotPolynomial, PivotMatrix.baseEntry,
        firstRowCoordinates]⟩
    · exact ⟨(0, 2, 0), by simp [PivotMatrix.rowPivotPolynomial, PivotMatrix.baseEntry,
        firstRowCoordinates]⟩
    · exact ⟨(1, 1, 0), by simp [PivotMatrix.rowPivotPolynomial, PivotMatrix.baseEntry,
        firstRowCoordinates]⟩
    · exact ⟨(1, 2, 0), by simp [PivotMatrix.rowPivotPolynomial, PivotMatrix.baseEntry,
        firstRowCoordinates]⟩
    · exact ⟨(0, 1, 2), rfl⟩
    · exact ⟨(1, 1, 2), rfl⟩

variable {k : Type} [Field k] {A : Scheme} (a : A ⟶ Spec (CommRingCat.of k))
  {L : InvertibleSheaf A}

def rowIncidenceEquation {k : Type} [Field k] {A : Scheme}
    (a : A ⟶ Spec (CommRingCat.of k)) {L : InvertibleSheaf A}
    (f : SectionMatrix L) (q : Fin 2 × Fin 3 × Fin 3) :
    LineSection (incidenceLineBundle a L 2) :=
  incidenceMonomial a 2 (f q.1 q.2.1) q.2.2 - incidenceMonomial a 2 (f q.1 q.2.2) q.2.1

theorem rowIncidenceIdeal_eq_iSup (f : SectionMatrix L) :
    rowIncidenceIdeal a f = ⨆ q, sectionZeroIdeal (incidenceLineBundle a L 2)
      (rowIncidenceEquation a f q) := by
  apply le_antisymm
  · refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun l ↦ ?_
    exact le_iSup (fun q ↦ sectionZeroIdeal _ (rowIncidenceEquation a f q)) (i, j, l)
  · refine iSup_le fun q ↦ ?_
    exact le_iSup_of_le q.1 (le_iSup_of_le q.2.1 (le_iSup_of_le q.2.2 le_rfl))

theorem rowIncidenceIdeal_eq_iSup_reindex (f : SectionMatrix L)
    (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) :
    rowIncidenceIdeal a f = ⨆ q : Fin 2 × Fin 3 × Fin 3, sectionZeroIdeal
      (incidenceLineBundle a L 2) (rowIncidenceEquation a f (ρ q.1, σ q.2.1, σ q.2.2)) := by
  rw [rowIncidenceIdeal_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun q ↦ le_iSup_of_le (ρ.symm q.1, σ.symm q.2.1, σ.symm q.2.2) ?_
    simp
  · refine iSup_le fun q ↦ ?_
    exact le_iSup (fun t ↦ sectionZeroIdeal _ (rowIncidenceEquation a f t))
      (ρ q.1, σ q.2.1, σ q.2.2)

/-- The unit-pivot row-incidence chart is the determinantal affine scheme
when the local equations are expressed in the polynomial chart. -/
def rowIncidenceAffinePivotIso {R : Type} [CommRing R] (M : PivotMatrix R) (f : SectionMatrix L)
    (U : (projectiveSpaceProduct a 2).affineOpens)
    (frame : Γ(projectiveSpaceProduct a 2, U) ≃ₗ[Γ(projectiveSpaceProduct a 2, U)]
      Γ((InvertibleSheaf.dual (incidenceLineBundle a L 2)).obj, U))
    (e : Γ(projectiveSpaceProduct a 2, U) ≃+* MvPolynomial (Fin 2) R)
    (hcoeff : ∀ q, e (sectionCoefficient (incidenceLineBundle a L 2)
            (rowIncidenceEquation a f q) U frame) = M.rowPivotPolynomial q) :
    ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ U.val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) := by
  rw [rowIncidenceIdeal_eq_iSup]
  let e₀ := sectionFamily_affineChartIso (incidenceLineBundle a L 2)
    (rowIncidenceEquation a f) U frame e M.rowPivotPolynomial hcoeff
  let e₁ : Spec (CommRingCat.of (MvPolynomial (Fin 2) R ⧸
      Ideal.span (Set.range M.rowPivotPolynomial))) ≅ Spec (CommRingCat.of M.RowGraphRing) :=
    Scheme.Spec.mapIso
      (Ideal.quotientEquivAlgOfEq R M.rowPivotPolynomial_span).toRingEquiv.toCommRingCatIso.symm.op
  exact e₀ ≪≫ e₁ ≪≫ M.rowGraphSchemeIso

set_option backward.isDefEq.respectTransparency false in
/-- The first row chart comparison uses only the base generator and the
coordinate identities of the polynomial chart. -/
def rowIncidenceAffinePivotIso_of_base_frame (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f i j).app V (1 : Γ(A, V)) = M.baseEntry i j • v)
    (U : (projectiveSpaceProduct a 2).affineOpens)
    (hV : U.val ≤ incidenceBaseProjection a 2 ⁻¹ᵁ V.val)
    (hP : U.val ≤ incidenceProjectiveProjection a 2 ⁻¹ᵁ (firstProjectiveChart k 2).val)
    (e : Γ(projectiveSpaceProduct a 2, U) ≃+* MvPolynomial (Fin 2) Γ(A, V))
    (hbase : ∀ r : Γ(A, V), e ((incidenceBaseProjection a 2).appLE V.val U.val hV r) = C r)
    (hratio : ∀ j, e ((incidenceProjectiveProjection a 2).appLE
      (firstProjectiveChart k 2).val U.val hP (projectiveCoordinateRatio k 2 j)) =
        firstRowCoordinates j) :
    ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ U.val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) := by
  let b := incidenceBaseProjection a 2
  let p := incidenceProjectiveProjection a 2
  let W := firstProjectiveChart k 2
  let g := projectiveHomogeneousCoordinate k 2 0
  let Q := projectiveOOne k 2
  let t : Γ(Q.obj, W) := Proj.twistingSheaf.chartGenerator 1 g.val g.property W.val le_rfl
  let K := incidenceLineBundle a L 2
  let L' := (InvertibleSheaf.pullback b).obj L
  let Q' := (InvertibleSheaf.pullback p).obj Q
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
      Function.Bijective fun r : Γ(projectiveSpaceProduct a 2, S) ↦
        r • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K U w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K U w hw
  have hm (i : Fin 2) (j l : Fin 3) :
      e (sectionCoefficient K (incidenceMonomial a 2 (f i j) l) U frame) =
        C (M.baseEntry i j) * firstRowCoordinates l := by
    have h := incidenceMonomial_coefficient_of_trivialization k a 2 (f i j) l V.val U hV hP
      v (M.baseEntry i j) (hentries i j) frame hnorm
    erw [h, map_mul, hbase, hratio]
  apply rowIncidenceAffinePivotIso a M f U frame e
  intro q
  rw [rowIncidenceEquation, sectionCoefficient_sub, map_sub, hm, hm]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The row-incidence comparison at an arbitrary projective coordinate and
matrix row, given the polynomial coordinates of the ambient affine chart. -/
def rowIncidenceReindexedAffinePivotIsoOverBase (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (c : Fin 3) (ρ : Fin 2 ≃ Fin 2) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (rowPivotColumn c j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v)
    (U : (projectiveSpaceProduct a 2).affineOpens)
    (hV : U.val ≤ incidenceBaseProjection a 2 ⁻¹ᵁ V.val)
    (hP : U.val ≤ incidenceProjectiveProjection a 2 ⁻¹ᵁ (projectiveChartAt k 2 c).val)
    (e : Γ(projectiveSpaceProduct a 2, U) ≃+* MvPolynomial (Fin 2) Γ(A, V))
    (hbase : ∀ r : Γ(A, V), e ((incidenceBaseProjection a 2).appLE V.val U.val hV r) = C r)
    (hratio : ∀ j, e ((incidenceProjectiveProjection a 2).appLE
      (projectiveChartAt k 2 c).val U.val hP
        (projectiveCoordinateRatioAt k 2 c (rowPivotColumn c j))) = firstRowCoordinates j) :
    { E : ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ U.val).toScheme ≅
        Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec =
        ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ U.val).ι ≫ rowIncidenceToBase a f } := by
  let b := incidenceBaseProjection a 2
  let p := incidenceProjectiveProjection a 2
  let W := projectiveChartAt k 2 c
  let g := projectiveHomogeneousCoordinate k 2 c
  let Q := projectiveOOne k 2
  let t : Γ(Q.obj, W) := Proj.twistingSheaf.chartGenerator 1 g.val g.property W.val le_rfl
  let K := incidenceLineBundle a L 2
  let L' := (InvertibleSheaf.pullback b).obj L
  let Q' := (InvertibleSheaf.pullback p).obj Q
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
      Function.Bijective fun r : Γ(projectiveSpaceProduct a 2, S) ↦
        r • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K U w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K U w hw
  have hm (i : Fin 2) (j l : Fin 3) :
      e (sectionCoefficient K (incidenceMonomial a 2
        (f (ρ i) (rowPivotColumn c j)) (rowPivotColumn c l)) U frame) =
        C (M.baseEntry i j) * firstRowCoordinates l := by
    have h := incidenceMonomial_coefficient_onChart k a 2 c (f (ρ i) (rowPivotColumn c j))
      (rowPivotColumn c l) V.val U hV hP v (M.baseEntry i j) (hentries i j) frame hnorm
    erw [h, map_mul, hbase, hratio]
  let s := fun q : Fin 2 × Fin 3 × Fin 3 ↦
    rowIncidenceEquation a f (ρ q.1, rowPivotColumn c q.2.1, rowPivotColumn c q.2.2)
  have hcoeff (q : Fin 2 × Fin 3 × Fin 3) :
      e (sectionCoefficient K (s q) U frame) = M.rowPivotPolynomial q := by
    dsimp only [s, rowIncidenceEquation]
    rw [sectionCoefficient_sub, map_sub, hm, hm]
    rfl
  let P (I : (projectiveSpaceProduct a 2).IdealSheafData) :=
    { E : (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec = (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b }
  change P (rowIncidenceIdeal a f)
  rw [rowIncidenceIdeal_eq_iSup_reindex a f ρ (rowPivotColumn c)]
  exact sectionFamily_affineChartIsoOverBase K s U frame e M.rowPivotPolynomial hcoeff b V hV
    hbase ((Ideal.quotientEquivAlgOfEq Γ(A, V) M.rowPivotPolynomial_span).trans M.rowGraphEquiv)

end DKInequality.ProjectiveFourfold
