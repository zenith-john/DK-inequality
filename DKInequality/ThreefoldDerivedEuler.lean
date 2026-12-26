module

public import DKInequality.ThreefoldDerivedSelf
public import DKInequality.ThreefoldDerivedMixed
public import DKInequality.ThreefoldSectionFinite
public import DKInequality.DerivedObstructions

/-! Euler characteristics of the actual source sheaves from their positive Ext groups. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ThreefoldDerived

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable (σ : LineSection threefoldSurfaceLine)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "X" => threefoldExampleSource σ
local notation "x" => threefoldExampleSourceToComplex σ
local notation "F" => fiberModule σ b
local notation "H" => sectionModule σ
abbrev structureModule : (X).Modules := SheafOfModules.unit (X).ringCatSheaf
local notation "O" => structureModule σ

local instance : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian x

omit [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
theorem section_fiber_ranks :
    letI := schemeGroundFieldLinear x
    CoherentDerived.PositiveExtRanks ℂ H F 1 0 0 := by
  let _ := schemeGroundFieldLinear x
  have h₁ := section_fiber_ext_one σ b
  have hv (n : ℕ) (hn : 1 < n) : Subsingleton (Ext.{1} H F n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n from hn)
    rw [Nat.add_comm]
    exact section_fiber_ext_above σ b m
  refine ⟨?_, h₁, ?_, ?_, fun n hn ↦ hv n (by omega)⟩
  · intro n hn
    by_cases h : n = 1
    · subst n
      exact Module.finite_of_finrank_eq_succ h₁
    have := hv n (by omega)
    infer_instance
  · have := hv 2 (by decide)
    exact Module.finrank_zero_of_subsingleton
  · have := hv 3 (by decide)
    exact Module.finrank_zero_of_subsingleton

omit [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
/-- The signed pairing from the section to a fiber equals minus one. -/
theorem section_fiber_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (sectionObj σ) (fiber σ b) = -1 := by
  let _ := schemeGroundFieldLinear x
  have := section_fiber_zero σ b
  exact (CoherentDerived.homEuler_of_positiveExtRanks ℂ H F (section_fiber_ranks σ b)).trans
    (by norm_num [Module.finrank_zero_of_subsingleton])

/-- Finiteness and boundedness needed for the structure sheaf of the
section. No value of either of its positive cohomology dimensions is used. -/
def SectionFiniteness : Prop :=
  letI := schemeGroundFieldLinear x
  (∀ n : ℕ, Module.Finite ℂ (Ext.{1} O H n)) ∧
    (∀ n : ℕ, 2 < n → Subsingleton (Ext.{1} O H n))

include b in
/-- Projectivity supplies finite cohomology and the three affine charts
give the degree bound required for the section. -/
theorem sectionFiniteness : SectionFiniteness σ :=
  ⟨section_ext_finite σ b, section_ext_above σ⟩

open CoherentDerived in
include b in
theorem section_self_ranks :
    letI := schemeGroundFieldLinear x
    ∃ u v : ℕ, PositiveExtRanks ℂ H H (1 + u) (u + v) v := by
  let _ := schemeGroundFieldLinear x
  have h := sectionFiniteness σ b
  let S := closedSequence (sectionι σ)
  have hS := closedSequence_shortExact (sectionι σ)
  have e := extIdealEquiv ℂ (sectionι σ) (section_cartier σ) (section_conormal_trivial σ)
  have hf : ∀ n : ℕ, Module.Finite ℂ (Ext.{1} S.X₂ S.X₃ n) := h.1
  have hv : ∀ n : ℕ, 2 < n → Subsingleton (Ext.{1} S.X₂ S.X₃ n) := h.2
  let d (n : ℕ) := Module.finrank ℂ (LinearMap.range (precompLast ℂ S.X₃ S n))
  have hd (n : ℕ) : Module.finrank ℂ (Ext.{1} S.X₃ S.X₃ (n + 1)) = d n + d (n + 1) :=
    finrank_last ℂ hS S.X₃ e hf n
  have hd₀ : d 0 = 1 :=
    (finrank_range_precompLast_zero ℂ hS S.X₃).trans (section_end_finrank σ b)
  have hd₃ : d 3 = 0 := by
    have := hv 3 (by decide)
    exact Module.finrank_zero_of_subsingleton
  refine ⟨d 1, d 2, ?_, (hd 0).trans (by rw [hd₀]), hd 1,
    (hd 2).trans (by rw [show 2 + 1 = (3 : ℕ) from rfl, hd₃, Nat.add_zero]),
    subsingleton_last_above ℂ hS S.X₃ e hv⟩
  rintro (_ | n) hn
  · omega
  exact finite_last ℂ hS S.X₃ e hf n

include b in
/-- The normal line of the section is trivial, so the terms in its
self-Euler pairing cancel for all possible surface cohomology dimensions. -/
theorem section_self_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (sectionObj σ) (sectionObj σ) = 0 := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨u, v, hHH⟩ := section_self_ranks σ b
  refine (CoherentDerived.homEuler_of_positiveExtRanks ℂ H H hHH).trans ?_
  rw [section_end_finrank σ b]
  omega

/-- Source equalities of the modular obstruction, including the two
directions of each mixed pairing individually. -/
theorem source_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (fiber σ b) (fiber σ b) = 0 ∧
    homEuler ℂ (sectionObj σ) (sectionObj σ) = 0 ∧
    homEuler ℂ (structureObj σ) (fiber σ b) = 1 ∧
    homEuler ℂ (fiber σ b) (structureObj σ) = 1 ∧
    homEuler ℂ (sectionObj σ) (fiber σ b) = -1 ∧
    homEuler ℂ (fiber σ b) (sectionObj σ) = 1 := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨hFO, hFH⟩ := fiber_mixed_euler σ b
  exact ⟨fiber_self_euler σ b, section_self_euler σ b,
    structure_fiber_euler σ b, hFO, section_fiber_euler σ b, hFH⟩

variable {K P : Type*} [AddCommGroup K] [AddCommGroup P] {m : ℤ}

/-- Instantiate the comparison with the indicated fiber over the surface
point, the section at infinity and the source structure sheaf. -/
def comparison (Y : SmoothProjectiveComplex 3)
    (D : ThreefoldEulerData K P m) (classOf : CoherentDerived Y.scheme → K)
    (classEuler : ∀ U V, D.euler (classOf U) (classOf V) = homEuler ℂ U V)
    (locate : ∀ (G : CoherentDerived (threefoldSourceVariety σ).scheme ⥤ CoherentDerived Y.scheme)
      [G.Additive] [G.Linear ℂ] [G.CommShift ℤ],
      G.FullyFaithful → CoherentDerived.PreservesDistinguished G →
      let q := classOf (G.obj (fiber σ b))
      D.rank q = 0 ∧ D.xiCoeff q = 0 ∧ D.baseClass q = 0)
    (rr : ∀ Q, let q := classOf Q
      D.rank q = 0 → D.xiCoeff q = 0 → D.baseClass q = 0 → D.exceptionalCoeff q = 0 →
        ∃ kγ a e : ℤ, (∀ w, D.euler w q + D.euler q w = -(D.rank w) * kγ) ∧
          (∀ w, D.rank w = 0 → D.euler w q = -(D.xiCoeff w * a + D.exceptionalCoeff w * e))) :
    ThreefoldEulerComparison (threefoldSourceVariety σ) Y D := by
  obtain ⟨hFF, hHH, hOF, hFO, hHF, hFH⟩ := source_euler σ b
  exact ⟨fiber σ b, sectionObj σ, structureObj σ, classOf, classEuler, hFF, hHH,
    (congrArg₂ (· + ·) hOF hFO).trans (by decide),
    (congrArg₂ (· + ·) hHF hFH).trans (by decide), hHF, locate, rr⟩

end ThreefoldDerived
end DKInequality