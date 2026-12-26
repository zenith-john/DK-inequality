module

public import DKInequality.PicardLiftingTests
public import DKInequality.ThreefoldNegativePowersInjective
import Mathlib.Algebra.Algebra.Rat

/-! Differentiating transition functions kills every test. Only the
derivations on double and triple intersections are needed. -/

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ThreefoldNegativePowers

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Algebra
variable {T R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def normalized (d : T → Derivation ℚ R R) (i : T) (l : List T) (x y : R) : R :=
  algebraMap ℚ R (((l.length+1).factorial : ℚ)⁻¹) *
    iterate (l.map d) (logDerivative (d i) x y)

theorem normalized_map (p : R →+* S) (d : T → Derivation ℚ R R) (e : T → Derivation ℚ S S)
    (h : ∀ i x, e i (p x) = p (d i x)) (i : T) (l : List T) (x y : R) :
    p (normalized d i l x y) = normalized e i l (p x) (p y) := by
  have it (l : List T) (a : R) : p (iterate (l.map d) a) = iterate (l.map e) (p a) := by
    induction l generalizing a with
    | nil => rfl
    | cons t ts ih =>
      change p (iterate (ts.map d) (d t a)) = iterate (ts.map e) (e t (p a))
      rw [h,ih]
  rw [normalized,normalized,map_mul,RingHom.map_rat_algebraMap,it,logDerivative,
    logDerivative,map_mul,h]

theorem normalized_coboundary (d : T → Derivation ℚ R R) (i : T) (l : List T)
    {f x y w x' y' w' z : R}
    (hx : f ^ (l.length+1) ∣ x * x' - 1) (hy : f ^ (l.length+1) ∣ y * y' - 1)
    (hw : f ^ (l.length+1) ∣ w * w' - 1) (h : f ^ (l.length+1) ∣ x*y-w)
    (hz : defect x y w w' = f ^ (l.length+1) * z) :
    f ∣ normalized d i l y y' - normalized d i l w w' + normalized d i l x x' -
      ((i :: l).map fun j ↦ d j f).prod * z := by
  have e := log_defect_coboundary (d i) (l.map d) (f := f) (x := x) (y := y)
    (w := w) (x' := x') (y' := y') (w' := w') (a := z) (by simpa using hx) (by simpa using hy)
    (by simpa using hw) (by simpa using h) (by simpa using hz)
  simp only [List.length_map,List.map_map,Function.comp_def] at e
  let c := algebraMap ℚ R (((l.length+1).factorial : ℚ)⁻¹)
  have hc : c * ((l.length+1).factorial : R) = 1 := by
    unfold c
    rw [← map_natCast (algebraMap ℚ R),← map_mul,inv_mul_cancel₀,map_one]
    exact_mod_cast (Nat.factorial_pos _).ne'
  have he := dvd_mul_of_dvd_right e c
  rw [mul_sub,mul_add,mul_sub,← mul_assoc c _ z,← mul_assoc c _ _,hc,one_mul] at he
  exact he

end Algebra

variable {X : Scheme.{0}} {J T : Type} {U : J → X.Opens} {n : ℕ} {I : X.IdealSheafData}

section Derivations

variable [∀ a : Fin 2 → J, Algebra ℚ Γ(X,meet U a)]
    [∀ a : Fin 3 → J, Algebra ℚ Γ(X,meet U a)]
    (d : ∀ a : Fin 2 → J, T → Derivation ℚ Γ(X,meet U a) Γ(X,meet U a))
    (e : ∀ a : Fin 3 → J, T → Derivation ℚ Γ(X,meet U a) Γ(X,meet U a))

def Compatible : Prop :=
  ∀ a (i : Fin 3) t x, e a t (restrict (submeet a i.succAbove) x) =
    restrict (submeet a i.succAbove) (d (a ∘ i.succAbove) t x)

theorem normalized_drop (hc : Compatible d e) (g h : Functions U 1)
    (t : T) (l : List T) (a : Fin 3 → J) (i : Fin 3) :
    drop (U := U) (fun b ↦ normalized (d b) t l (g b) (h b)) a i =
      normalized (e a) t l (drop g a i) (drop h a i) :=
  normalized_map _ _ _ (hc a i) _ _ _ _

theorem Transitions.tests [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j))
    (f : Functions U 2) (r : T → Functions U 2)
    (hf : ∀ a, I.sections (meet U a) = Ideal.span {f a})
    (hc : Compatible d e) (he : ∀ a i, e a i (f a) = r i a)
    (t : Transitions U I n) (hn : 0 < n) :
    Tests I n f r t.error := by
  rintro (_ | ⟨i,l⟩) hl
  · simp [← hl] at hn
  simp only [List.length_cons] at hl
  subst n
  refine ⟨fun b ↦ normalized (d b) i l (t.g b) (t.inv b),fun a ↦ ?_⟩
  have hu' (k : Fin 3) : drop t.g a k * drop t.inv a k - 1 ∈
      (I^(l.length+1)).sections (meet U a) := t.unit_at a k.succAbove
  have h := t.law a
  have hz := t.error_mem a
  simp only [sections_power I _ (meet_affine hu a),hf, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h hu' hz
  obtain ⟨z,hz⟩ := hz
  refine ⟨z,hz,?_⟩
  rw [hf,Ideal.mem_span_singleton,alternating,normalized_drop d e hc,
    normalized_drop d e hc,normalized_drop d e hc]
  simp_rw [← he a]
  exact normalized_coboundary (e a) i l (hu' 2) (hu' 0) (hu' 1) h hz

end Derivations

end DKInequality.PicardLifting
