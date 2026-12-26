module

public import DKInequality.HigherDimensional
public import DKInequality.LineBundleProducts
public import DKInequality.SectionZeroLocus
public import DKInequality.Blowup
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

/-! The global determinantal and incidence schemes of the fourfold construction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

universe u
variable {k : Type u} [Field k]
variable {A : Scheme.{u}}

/-- The matrix of sections used in the determinantal construction. -/
abbrev SectionMatrix (L : InvertibleSheaf A) := Fin 2 → Fin 3 → LineSection L

variable {L : InvertibleSheaf A}

/-- The common zero scheme of the six entries. -/
def vertexIdeal (f : SectionMatrix L) : A.IdealSheafData :=
  ⨆ (i : Fin 2) (j : Fin 3), sectionZeroIdeal L (f i j)

/-- The determinantal locus is cut out by the two-by-two minors, viewed as
sections of the tensor square of the given line bundle. -/
def determinantalIdeal (f : SectionMatrix L) : A.IdealSheafData :=
  ⨆ (i : Fin 3) (j : Fin 3), sectionZeroIdeal (InvertibleSheaf.tensorProduct L L)
    (tensorLineSection (f 0 i) (f 1 j) - tensorLineSection (f 0 j) (f 1 i))

abbrev projectiveGrading (k : Type u) [Field k] (m : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (m + 1) → k)

/-- The standard positive twist on projective space. -/
def projectiveOOne (k : Type u) [Field k] (m : ℕ) :
    InvertibleSheaf (Proj (projectiveGrading k m)) :=
  ⟨Proj.twistingSheaf (projectiveGrading k m) 1, inferInstance⟩

theorem projectiveOOne_hasAffineNonvanishingCover (k : Type u) [Field k] (m : ℕ) :
    HasAffineNonvanishingCover (projectiveOOne k m) := by
  let F := Fin (m + 1) → k
  let v := SymmetricAlgebra.ι k F
  have hv := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k F
  have hcover := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k F id (by simp)
  intro x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
  let c : projectiveGrading k m 1 := ⟨v i, hv i⟩
  let s := Proj.toTwistingSheaf (projectiveGrading k m) (rfl : (1 : ℤ) = 1) ⊤ c
  have hD : (projectiveOOne k m).obj.nonvanishingLocus s =
      Proj.basicOpen (projectiveGrading k m) (c : SymmetricAlgebra k F) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf v hv hcover 1 c
  exact ⟨s, hD ▸ hi, hD ▸ Proj.isAffineOpen_basicOpen _ _ c.property one_pos⟩

/-- The section of O(1) from the i-th standard basis vector of the symmetric algebra. -/
def projectiveCoordinate (k : Type u) [Field k] (m : ℕ) (i : Fin (m + 1)) :
    LineSection (projectiveOOne k m) :=
  (projectiveOOne k m).obj.unitHomEquivTop.symm
    (Proj.toTwistingSheaf (projectiveGrading k m) (rfl : (1 : ℤ) = 1) ⊤
      ⟨SymmetricAlgebra.ι k (Fin (m + 1) → k) (Pi.basisFun k (Fin (m + 1)) i),
        TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (m + 1) → k) _⟩)

variable (a : A ⟶ Spec (.of k))

abbrev incidenceBaseProjection (m : ℕ) : projectiveSpaceProduct a m ⟶ A :=
  pullback.fst a (projectiveSpaceMap k m)

abbrev incidenceProjectiveProjection (m : ℕ) :
    projectiveSpaceProduct a m ⟶ Proj (projectiveGrading k m) :=
  pullback.snd a (projectiveSpaceMap k m)

/-- The exterior product of the matrix line bundle and O(1). -/
def incidenceLineBundle (L : InvertibleSheaf A) (m : ℕ) :
    InvertibleSheaf (projectiveSpaceProduct a m) :=
  InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback (incidenceBaseProjection a m)).obj L)
    ((InvertibleSheaf.pullback (incidenceProjectiveProjection a m)).obj (projectiveOOne k m))

theorem incidenceLineBundle_ample (L : InvertibleSheaf A) (m : ℕ) [IsProper a]
    (hL : HasAffineNonvanishingCover L) : (LineBundleClass.mk (incidenceLineBundle a L m)).IsAmple := by
  have h := exteriorProduct_hasAffineNonvanishing (IsPullback.of_hasPullback a (projectiveSpaceMap k m))
    hL (projectiveOOne_hasAffineNonvanishingCover k m)
  have := QuasiCompact.compactSpace_of_compactSpace (incidenceBaseProjection a m ≫ a)
  exact h.isAmple

def incidenceMonomial (m : ℕ) (s : LineSection L) (i : Fin (m + 1)) :
    LineSection (incidenceLineBundle a L m) :=
  tensorLineSection (pullbackLineSection (incidenceBaseProjection a m) s)
    (pullbackLineSection (incidenceProjectiveProjection a m) (projectiveCoordinate k m i))

/-- Incidence scheme of lines containing the image of the matrix. Its three
equations are sf₂ⱼ − tf₁ⱼ. -/
def imageIncidenceIdeal (f : SectionMatrix L) : (projectiveSpaceProduct a 1).IdealSheafData :=
  ⨆ j : Fin 3, sectionZeroIdeal (incidenceLineBundle a L 1)
    (incidenceMonomial a 1 (f 1 j) 0 - incidenceMonomial a 1 (f 0 j) 1)

/-- Incidence scheme of lines containing the rows of the matrix. For each row
all two-by-two minors of that row and the projective coordinate row vanish. -/
def rowIncidenceIdeal (f : SectionMatrix L) : (projectiveSpaceProduct a 2).IdealSheafData :=
  ⨆ (i : Fin 2) (j : Fin 3) (l : Fin 3), sectionZeroIdeal (incidenceLineBundle a L 2)
    (incidenceMonomial a 2 (f i j) l - incidenceMonomial a 2 (f i l) j)

abbrev imageIncidence (f : SectionMatrix L) := (imageIncidenceIdeal a f).subscheme
abbrev rowIncidence (f : SectionMatrix L) := (rowIncidenceIdeal a f).subscheme

def imageIncidenceToBase (f : SectionMatrix L) : imageIncidence a f ⟶ A :=
  (imageIncidenceIdeal a f).subschemeι ≫ incidenceBaseProjection a 1

def rowIncidenceToBase (f : SectionMatrix L) : rowIncidence a f ⟶ A :=
  (rowIncidenceIdeal a f).subschemeι ≫ incidenceBaseProjection a 2

/-- Both incidence schemes are projective over the ground field when the base is projective. -/
theorem incidences_projective (f : SectionMatrix L) (ha : @Scheme.IsProjectiveOver k _ A ⟨a⟩) :
    @Scheme.IsProjectiveOver k _ (imageIncidence a f) ⟨imageIncidenceToBase a f ≫ a⟩ ∧
      @Scheme.IsProjectiveOver k _ (rowIncidence a f) ⟨rowIncidenceToBase a f ≫ a⟩ := by
  have onAmbient (m : ℕ) (I : (projectiveSpaceProduct a m).IdealSheafData) :
      @Scheme.IsProjectiveOver k _ I.subscheme
        ⟨(I.subschemeι ≫ incidenceBaseProjection a m) ≫ a⟩ := by
    let _ : (projectiveSpaceProduct a m).Over (Spec (.of k)) :=
      ⟨incidenceBaseProjection a m ≫ a⟩
    let _ : I.subscheme.Over (Spec (.of k)) :=
      ⟨(I.subschemeι ≫ incidenceBaseProjection a m) ≫ a⟩
    have : (projectiveSpaceProduct a m).IsProjectiveOver k :=
      projectiveSpaceProduct_projective a m ha
    have : I.subschemeι.IsOver (Spec (.of k)) := ⟨(Category.assoc _ _ _).symm⟩
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  exact ⟨onAmbient 1 _, onAmbient 2 _⟩

/-- The three equations on the base used to cut out the blowup center. -/
def centerBaseIdeal (f : SectionMatrix L) : A.IdealSheafData :=
  sectionZeroIdeal L (f 0 2) ⊔ sectionZeroIdeal L (f 1 2) ⊔
    sectionZeroIdeal L (f 0 0 + f 1 1)

/-- The proposed center is the scheme-theoretic inverse image of the three base equations. -/
def centerIdeal (f : SectionMatrix L) : (imageIncidence a f).IdealSheafData :=
  (centerBaseIdeal f).comap (imageIncidenceToBase a f)

abbrev center (f : SectionMatrix L) := (centerIdeal a f).subscheme

/-- The scheme constructed by blowing up the incidence scheme along the chosen center. -/
abbrev blownUpIncidence (f : SectionMatrix L) := (centerIdeal a f).blowup

def blownUpIncidenceToBase (f : SectionMatrix L) : blownUpIncidence a f ⟶ A :=
  (centerIdeal a f).blowupToBase ≫ imageIncidenceToBase a f

/-- The simultaneous incidence scheme, with its given maps to both incidence schemes. -/
abbrev simultaneousIncidence (f : SectionMatrix L) :=
  pullback (imageIncidenceToBase a f) (rowIncidenceToBase a f)

def simultaneousToImage (f : SectionMatrix L) : simultaneousIncidence a f ⟶ imageIncidence a f :=
  pullback.fst _ _

def simultaneousToRow (f : SectionMatrix L) : simultaneousIncidence a f ⟶ rowIncidence a f :=
  pullback.snd _ _

/-- The simultaneous incidence is a closed subscheme of the product of the two incidence
schemes over the ground field, using the diagonal of the separated base. -/
theorem simultaneousIncidence_projective (f : SectionMatrix L)
    (ha : @Scheme.IsProjectiveOver k _ A ⟨a⟩) :
    @Scheme.IsProjectiveOver k _ (simultaneousIncidence a f)
      ⟨simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a⟩ := by
  let _ : A.Over (Spec (.of k)) := ⟨a⟩
  have : A.IsProjectiveOver k := ha
  have : IsProper a := Scheme.IsProjectiveOver.isProper k
  let p := imageIncidenceToBase a f
  let q := rowIncidenceToBase a f
  let _ : (imageIncidence a f).Over (Spec (.of k)) := ⟨p ≫ a⟩
  let _ : (rowIncidence a f).Over (Spec (.of k)) := ⟨q ≫ a⟩
  let _ : (simultaneousIncidence a f).Over (Spec (.of k)) :=
    ⟨simultaneousToImage a f ≫ p ≫ a⟩
  have hp := (incidences_projective a f ha).1
  have hq := (incidences_projective a f ha).2
  let _ : (pullback (p ≫ a) (q ≫ a)).Over (Spec (.of k)) := ⟨pullback.fst _ _ ≫ p ≫ a⟩
  have : (pullback (p ≫ a) (q ≫ a)).IsProjectiveOver k :=
    @isProjectiveOver_pullback_of_over k _ (imageIncidence a f) (rowIncidence a f)
      ⟨p ≫ a⟩ ⟨q ≫ a⟩ hp hq ⟨pullback.fst _ _ ≫ p ≫ a⟩ rfl
  let j := pullback.mapDesc p q a
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.mapDesc p q a))
  have : j.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change pullback.mapDesc p q a ≫ pullback.fst (p ≫ a) (q ≫ a) ≫ p ≫ a =
      simultaneousToImage a f ≫ p ≫ a
    rw [← Category.assoc, pullback.mapDesc, pullback.lift_fst]
    rfl
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k j

/-- The prescribed center in the image incidence is projective over the ground field. -/
theorem center_projective (f : SectionMatrix L) (ha : @Scheme.IsProjectiveOver k _ A ⟨a⟩) :
    @Scheme.IsProjectiveOver k _ (center a f)
      ⟨(centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f ≫ a⟩ := by
  let _ : (imageIncidence a f).Over (Spec (.of k)) := ⟨imageIncidenceToBase a f ≫ a⟩
  let _ : (center a f).Over (Spec (.of k)) :=
    ⟨(centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f ≫ a⟩
  have : (imageIncidence a f).IsProjectiveOver k := (incidences_projective a f ha).1
  have : (centerIdeal a f).subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k (centerIdeal a f).subschemeι

theorem imageIncidenceToBase_proper (f : SectionMatrix L) : IsProper (imageIncidenceToBase a f) := by
  unfold imageIncidenceToBase
  infer_instance

theorem rowIncidenceToBase_proper (f : SectionMatrix L) : IsProper (rowIncidenceToBase a f) := by
  unfold rowIncidenceToBase
  infer_instance

theorem simultaneousToImage_proper (f : SectionMatrix L) : IsProper (simultaneousToImage a f) := by
  let _ := rowIncidenceToBase_proper a f
  unfold simultaneousToImage
  infer_instance

theorem simultaneousToRow_proper (f : SectionMatrix L) : IsProper (simultaneousToRow a f) := by
  let _ := imageIncidenceToBase_proper a f
  unfold simultaneousToRow
  infer_instance

theorem center_cartesian (f : SectionMatrix L) :
    IsPullback (centerIdeal a f).subschemeι
      ((centerIdeal a f).subschemeMap (centerBaseIdeal f) (imageIncidenceToBase a f)
        ((centerBaseIdeal f).le_map_comap (imageIncidenceToBase a f)))
      (imageIncidenceToBase a f) (centerBaseIdeal f).subschemeι := by
  unfold centerIdeal
  let I := centerBaseIdeal f
  let g := imageIncidenceToBase a f
  exact IsPullback.of_iso_pullback ⟨(I.comap g).subschemeMap_subschemeι I g _ |>.symm⟩
    (I.comapIso g) (I.comapIso_hom_fst g) (I.comapIso_hom_snd g)

theorem blownUpIncidenceToBase_proper (f : SectionMatrix L)
    [IsLocallyNoetherian A] : IsProper (blownUpIncidenceToBase a f) := by
  let _ := imageIncidenceToBase_proper a f
  have : IsLocallyNoetherian (imageIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (imageIncidenceToBase a f)
  unfold blownUpIncidenceToBase
  infer_instance

/-- The construction stays proper over a proper ground-field base. -/
theorem blownUpIncidence_proper_over_ground (f : SectionMatrix L)
    [IsLocallyNoetherian A] [IsProper a] :
    IsProper (blownUpIncidenceToBase a f ≫ a) := by
  let _ := blownUpIncidenceToBase_proper a f
  infer_instance

/-- In the simultaneous incidence scheme, the exceptional locus over the
matrix-zero subscheme is defined by the pulled-back vertex ideal. -/
def simultaneousVertexIdeal (f : SectionMatrix L) : (simultaneousIncidence a f).IdealSheafData :=
  (vertexIdeal f).comap (simultaneousToImage a f ≫ imageIncidenceToBase a f)

/-- The strict transform of the center is the schematic closure in the
simultaneous incidence scheme of its inverse image off the vertex locus. -/
def strictCenterIdeal (f : SectionMatrix L) : (simultaneousIncidence a f).IdealSheafData :=
  let I := (centerIdeal a f).comap (simultaneousToImage a f)
  let U := I.subschemeι ⁻¹ᵁ (simultaneousVertexIdeal a f).support.compl
  (U.ι ≫ I.subschemeι).ker

/-- The candidate common resolution is the blowup of the strict transform in
the simultaneous incidence scheme. -/
abbrev commonRoof (f : SectionMatrix L) := (strictCenterIdeal a f).blowup

def commonRoofToRow (f : SectionMatrix L) : commonRoof a f ⟶ rowIncidence a f :=
  (strictCenterIdeal a f).blowupToBase ≫ simultaneousToRow a f

/-- The flag ideal identity and effectivity of the pulled-back exceptional
ideal give the second map from the candidate common resolution. -/
theorem commonRoof_lift (f : SectionMatrix L)
    (hflag : (centerIdeal a f).comap (simultaneousToImage a f) =
      simultaneousVertexIdeal a f * strictCenterIdeal a f)
    (hE : Scheme.IdealSheafData.IsEffectiveCartier
      ((simultaneousVertexIdeal a f).comap (strictCenterIdeal a f).blowupToBase)) :
    ∃! q : commonRoof a f ⟶ blownUpIncidence a f,
      q ≫ (centerIdeal a f).blowupToBase =
        (strictCenterIdeal a f).blowupToBase ≫ simultaneousToImage a f :=
  flag_resolution_lift (simultaneousToImage a f) (centerIdeal a f)
    (simultaneousVertexIdeal a f) (strictCenterIdeal a f) hflag hE

end DKInequality.ProjectiveFourfold
