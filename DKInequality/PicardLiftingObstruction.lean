module

public import DKInequality.PicardLiftingCharts
public import DKInequality.ThreefoldNegativePowersIdeal
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-! The obstruction class on the associated graded of a Cartier ideal.
We use exactness on affine opens to lift primitives back to regular functions. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open DKInequality.ThreefoldNegativePowers

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {n k : ℕ} {I : X.IdealSheafData}

abbrev project (I : X.IdealSheafData) (n : ℕ) : (I^n).sheaf ⟶ piece I n :=
  cokernel.π (inclusion I n)

theorem project_zero_iff {W : X.Opens} (hw : IsAffineOpen W) (x : Γ((I^n).sheaf,W)) :
    (project I n).app W x = 0 ↔
      (I^n).sheafι.app W x ∈ (I^(n+1)).sections W := by
  have : (pieceSequence I n).X₁.IsQuasicoherent :=
    inferInstanceAs ((I^(n+1)).sheaf.IsQuasicoherent)
  have : (pieceSequence I n).X₂.IsQuasicoherent :=
    inferInstanceAs ((I^n).sheaf.IsQuasicoherent)
  have : (pieceSequence I n).X₃.IsQuasicoherent :=
    inferInstanceAs (piece I n).IsQuasicoherent
  have h : Function.Exact ((inclusion I n).app W) ((project I n).app W) :=
    exact_app_of_isAffineOpen (pieceSequence_exact I n).exact W hw
  have he (y : Γ((I^(n+1)).sheaf,W)) :
      (I^n).sheafι.app W ((inclusion I n).app W y) = (I^(n+1)).sheafι.app W y := by
    rw [← ConcreteCategory.comp_apply,← Hom.comp_app,inclusion_sheafι]
  rw [h x]
  constructor
  · rintro ⟨y,rfl⟩
    rw [he]
    exact (I^(n+1)).sheafι_app_mem W y
  · intro hz
    refine ⟨(I^(n+1)).sectionMk _ hz,(I^n).sheafι_app_injective W ?_⟩
    rw [he,Scheme.IdealSheafData.sheafι_app_sectionMk]

def regular (x : Cochain U I.sheaf k) : Functions U k :=
  fun a ↦ I.sheafι.app _ (x a)

theorem regular_mem (x : Cochain U I.sheaf k) (a) : regular x a ∈ I.sections (meet U a) :=
  I.sheafι_app_mem _ _

theorem regular_face (x : Cochain U I.sheaf k) (a : Fin (k+2) → J) (i : Fin (k+2)) :
    I.sheafι.app _ (face x a i) = drop (regular x) a i := by
  unfold face
  rw [Scheme.IdealSheafData.sheafι_app_map]
  rfl

theorem regular_delta_one (x : Cochain U I.sheaf 1) (a : Fin 3 → J) :
    regular (delta x) a = drop (regular x) a 0 - drop (regular x) a 1 +
      drop (regular x) a 2 := by
  unfold regular
  rw [delta_one,map_add,map_sub,regular_face,regular_face,regular_face]
  rfl

theorem regular_delta_two (x : Cochain U I.sheaf 2) (a : Fin 4 → J) :
    regular (delta x) a = drop (regular x) a 0 - drop (regular x) a 1 +
      drop (regular x) a 2 - drop (regular x) a 3 := by
  unfold regular
  rw [delta_two,map_sub,map_add,map_sub,regular_face,regular_face,regular_face,regular_face]
  rfl

namespace Transitions
variable (t : Transitions U I n)

def errorSections : Cochain U (I^n).sheaf 2 :=
  fun a ↦ (I^n).sectionMk (t.error a) (t.error_mem a)

theorem regular_error : regular t.errorSections = t.error := by
  funext a
  exact (I^n).sheafι_app_sectionMk _ _

def obstruction : Cochain U (piece I n) 2 :=
  mapCochain (project I n) t.errorSections

variable [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j)) (hn : 0 < n)

include hu hn in
theorem obstruction_closed : delta t.obstruction = 0 := by
  rw [obstruction,delta_map]
  funext a
  apply (project_zero_iff (meet_affine hu a) _).mpr
  change regular (delta t.errorSections) a ∈ _
  rw [regular_delta_two,regular_error]
  exact t.cocycle hu hn a

include hu hn in
theorem lift_of_boundary
    (h : ∃ y : Cochain U (piece I n) 1, delta y = t.obstruction) :
    ∃ v : Transitions U I (n+1), ∀ a, v.g a - t.g a ∈ (I^n).sections (meet U a) := by
  obtain ⟨y,hy⟩ := h
  choose z hz using fun a ↦
    (project I n).app_surjective_of_epi_of_isAffineOpen _ (meet_affine hu a) (y a)
  have he : mapCochain (project I n) z = y := funext hz
  rw [← he,delta_map,obstruction] at hy
  refine t.lift_of_primitive hu hn (regular z) (regular_mem z) ?_
  intro a
  have hz' : (project I n).app _ (delta z a - t.errorSections a) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun hy a
  have h := (project_zero_iff (meet_affine hu a) _).mp hz'
  rw [map_sub] at h
  change regular (delta z) a - regular t.errorSections a ∈ _ at h
  rwa [regular_delta_one,regular_error] at h

end Transitions
end DKInequality.PicardLifting
