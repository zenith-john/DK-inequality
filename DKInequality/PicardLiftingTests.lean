module

public import DKInequality.PicardLiftingObstruction
import Mathlib.Algebra.Algebra.Rat

/-! Iteration of detection on the infinitesimal layers. A test of
length n is an ordered list of n variations of the equation. -/

open CategoryTheory MonoidalCategory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ThreefoldNegativePowers

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Scheme.{0}} {J T : Type} {U : J → X.Opens} {n : ℕ} {I : X.IdealSheafData}

def alternating (b : Functions U 1) : Functions U 2 :=
  fun a ↦ drop b a 0 - drop b a 1 + drop b a 2

/-- On every triple intersection x = f^n a. Each ordered product
of n variations times a is an additive coboundary modulo I. -/
def Tests (I : X.IdealSheafData) (n : ℕ) (f : Functions U 2) (r : T → Functions U 2)
    (x : Functions U 2) : Prop :=
  ∀ l : List T, l.length = n → ∃ b : Functions U 1, ∀ a, ∃ z : Γ(X,meet U a),
    x a = f a ^ n * z ∧ alternating b a - (l.map fun i ↦ r i a).prod * z ∈ I.sections (meet U a)

theorem boundary_zero_layer [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j))
    (f : Functions U 2) (r : T → Functions U 2)
    (x : Cochain U (I^0).sheaf 2) (h : Tests I 0 f r (regular x)) :
    ∃ y : Cochain U (piece I 0) 1, delta y = mapCochain (project I 0) x := by
  obtain ⟨b,hb⟩ := h [] rfl
  have hmem (a) : b a ∈ (I^0).sections (meet U a) := by
    rw [sections_power I _ (meet_affine hu a),pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  let y : Cochain U (I^0).sheaf 1 := fun a ↦ (I^0).sectionMk (b a) (hmem a)
  have hy : regular y = b := funext fun _ ↦ (I^0).sheafι_app_sectionMk _ _
  refine ⟨mapCochain (project I 0) y, ?_⟩
  rw [delta_map]
  funext a
  obtain ⟨z,hz,he⟩ := hb a
  simp only [pow_zero,one_mul] at hz
  simp only [List.map_nil,List.prod_nil,one_mul,← hz] at he
  unfold mapCochain
  rw [← sub_eq_zero,← map_sub]
  apply (project_zero_iff (meet_affine hu a) _).mpr
  rw [map_sub]
  change regular (delta y) a - regular x a ∈ (I^(0+1)).sections _
  rw [regular_delta_one,hy,pow_one]
  exact he

variable (hI : I.IsEffectiveCartier) (φ : T → (I.sheaf ⟶ 𝟙_ X.Modules))

theorem project_multiply (t : T) (x : Cochain U (I^(n+1)).sheaf 2) :
    mapCochain (onPiece hI n (φ t)) (mapCochain (project I (n+1)) x) =
      mapCochain (project I n) (mapCochain (multiply hI n (φ t)) x) := by
  funext a
  unfold mapCochain
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Hom.comp_app,← Hom.comp_app]
  simp [onPiece,project,cokernel.map]

variable (f : Functions U 2) (r : T → Functions U 2)

/-- Local formula for contracting one copy of the defining ideal. -/
def Contractions : Prop :=
  ∀ (n : ℕ) (t : T) (a : Fin 3 → J) (x : Γ((I^(n+1)).sheaf,meet U a)) (z : Γ(X,meet U a)),
    (I^(n+1)).sheafι.app _ x = f a ^ (n+1) * z →
      (I^n).sheafι.app _ ((multiply hI n (φ t)).app _ x) = r t a * f a ^ n * z

theorem tests_multiply (hm : Contractions hI φ f r) (t : T)
    (x : Cochain U (I^(n+1)).sheaf 2) (h : Tests I (n+1) f r (regular x)) :
    Tests I n f r (regular (mapCochain (multiply hI n (φ t)) x)) := by
  intro l hl
  obtain ⟨b,hb⟩ := h (t :: l) (by simp [hl])
  refine ⟨b,fun a ↦ ?_⟩
  obtain ⟨z,hz,he⟩ := hb a
  refine ⟨r t a * z, (hm n t a (x a) z hz).trans (by ring), ?_⟩
  rw [List.map_cons,List.prod_cons,mul_comm (r t a) _,mul_assoc] at he
  exact he

theorem boundary_of_tests [X.IsSeparated] [Finite J] (hu : ∀ j, IsAffineOpen (U j))
    (hc : ⨆ i, U i = ⊤)
    (hm : Contractions hI φ f r)
    (hd : ∀ m (z : Cohomology (piece I (m+1)) 2),
      (∀ t, cohomologyMap (onPiece hI m (φ t)) 2 z = 0) → z = 0)
    (x : Cochain U (I^n).sheaf 2) (hx : delta (mapCochain (project I n) x) = 0)
    (h : Tests I n f r (regular x)) :
    ∃ y : Cochain U (piece I n) 1, delta y = mapCochain (project I n) x := by
  induction n with
  | zero => exact boundary_zero_layer hu f r x h
  | succ n ih =>
    have ha (s : Finset J) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
      rw [Finset.inf_eq_iInf]
      exact IsAffineOpen.biInf _ s.finite_toSet hs fun j _ ↦ hu j
    apply primitive_of_detected ha hc (fun t ↦ onPiece hI n (φ t)) (hd n) _ hx
    intro t
    rw [project_multiply]
    refine ih _ ?_ (tests_multiply hI φ f r hm t x h)
    rw [← project_multiply hI φ t x,delta_map,hx]
    funext a
    exact map_zero _

end DKInequality.PicardLifting
