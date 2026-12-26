module

public import DKInequality.Category
public import Mathlib.Data.Int.NatPrime
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The modular obstruction in (prop:three-modular) and its specialization modulo three. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

@[expose] public section

namespace DKInequality

/-- The divisibility deduction following Noether–Lefschetz in (thm:three-general).
The restriction map is surjective and the intersection on the surface is given by the
ambient intersection with its divisor class. -/
theorem intersection_divisible_of_restriction {A P : Type*} (d : ℕ)
    (restrict : A → P) (surj : Function.Surjective restrict)
    (surface : P → P → ℤ) (ambient : A → A → ℤ)
    (restrict_formula : ∀ a b, surface (restrict a) (restrict b) = (d : ℤ) * ambient a b) :
    ∀ x y, (d : ℤ) ∣ surface x y := by
  intro x y
  obtain ⟨a, rfl⟩ := surj x
  obtain ⟨b, rfl⟩ := surj y
  exact ⟨ambient a b, restrict_formula a b⟩

/-- The primitive isotropic pair in (prop:three-modular) produces a square modulo `d`.
The Bézout identity is supplied by the two integral intersections with `γ`. -/
theorem neg_square_mod_of_primitive {d : ℕ} {m n a x y : ℤ}
    (hprimitive : n * x + a * y = 1) (hdiv : (d : ℤ) ∣ m * n ^ 2 + a ^ 2) :
    ∃ r : ZMod d, r ^ 2 = -(m : ZMod d) := by
  have hcop : n.natAbs.Coprime d := by
    by_contra h
    obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd (show n.natAbs.gcd d ≠ 1 from h)
    have hpn := hg.trans (Nat.gcd_dvd_left n.natAbs d)
    have hpd := hg.trans (Nat.gcd_dvd_right n.natAbs d)
    have hpn' : (p : ℤ) ∣ n := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpn)
    have hsum : (p : ℤ) ∣ m * n ^ 2 + a ^ 2 :=
      (Int.natCast_dvd_natCast.mpr hpd).trans hdiv
    have hsq : (p : ℤ) ∣ a ^ 2 :=
      (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpn' (by decide : 2 ≠ 0)) m)).mp hsum
    have hpa : (p : ℤ) ∣ a := Int.dvd_natAbs.mp
      (Int.natCast_dvd_natCast.mpr (Int.Prime.dvd_natAbs_of_coe_dvd_sq hp a hsq))
    have hone : (p : ℤ) ∣ (1 : ℤ) :=
      hprimitive ▸ dvd_add (dvd_mul_of_dvd_left hpn' x) (dvd_mul_of_dvd_left hpa y)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hone))
  have habs : IsUnit (n.natAbs : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hn : IsUnit (n : ZMod d) := by
    rcases Int.natAbs_eq n with hn | hn
    · have hcast := congrArg (fun z : ℤ ↦ (z : ZMod d)) hn
      rwa [hcast, Int.cast_natCast]
    · have hcast := congrArg (fun z : ℤ ↦ (z : ZMod d)) hn
      rw [hcast, Int.cast_neg, Int.cast_natCast]
      exact habs.neg
  obtain ⟨u, hu⟩ := hn
  have heq : (m : ZMod d) * (n : ZMod d) ^ 2 + (a : ZMod d) ^ 2 = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdiv
  use (a : ZMod d) * (↑(u⁻¹) : ZMod d)
  have ha : (a : ZMod d) ^ 2 = -(m : ZMod d) * (n : ZMod d) ^ 2 := by
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact heq
  rw [mul_pow, ha, ← hu, mul_assoc, ← mul_pow]
  simp

theorem neg_not_square_mod_three {m : ℤ} (hm : (m : ZMod 3) = 1) :
    ¬ ∃ r : ZMod 3, r ^ 2 = -(m : ZMod 3) := by
  rw [hm]
  rintro ⟨r, hr⟩
  fin_cases r <;> contradiction

/-- The target rank, Picard coordinates and Euler form in (three-chi).
`P` represents `Pic(Σ)` and `intersection` is the surface intersection pairing. -/
structure ThreefoldEulerData (K P : Type*) [AddCommGroup K] [AddCommGroup P] (m : ℤ) where
  euler : K →+ K →+ ℤ
  rank : K →+ ℤ
  xiCoeff : K →+ ℤ
  exceptionalCoeff : K →+ ℤ
  baseClass : K →+ P
  canonical : P
  intersection : P →+ P →+ ℤ
  selfEuler : ∀ v, rank v = 0 →
    euler v v = m * (xiCoeff v) ^ 2 + (exceptionalCoeff v) ^ 2 +
      xiCoeff v * intersection canonical (baseClass v) - intersection (baseClass v) (baseClass v)

namespace ThreefoldEulerData

variable {K P : Type*} [AddCommGroup K] [AddCommGroup P] {m : ℤ}
  (Y : ThreefoldEulerData K P m)

/-- The deduction from the surface intersection form and the target Riemann–Roch formulas.
`q` is the image of the fiber sheaf, `w` represents the image of the section class, and
`v₀` is the image of the structure sheaf. The two formulas evaluated on `γ` are inputs. -/
theorem modular_obstruction {d : ℕ}
    (intersectionDivisible : ∀ b c, (d : ℤ) ∣ Y.intersection b c)
    {q w v₀ : K} (hqRank : Y.rank q = 0) (hqXi : Y.xiCoeff q = 0)
    (hqBase : Y.baseClass q = 0)
    (hRR : Y.exceptionalCoeff q = 0 → ∃ (kγ x y : ℤ),
      (∀ v, Y.euler v q + Y.euler q v = -(Y.rank v) * kγ) ∧
      (∀ v, Y.rank v = 0 →
        Y.euler v q = -(Y.xiCoeff v * x + Y.exceptionalCoeff v * y)))
    (hqq : Y.euler q q = 0) (hww : Y.euler w w = 0)
    (hvq : Y.euler v₀ q + Y.euler q v₀ = 2)
    (hwqSymm : Y.euler w q + Y.euler q w = 0) (hwq : Y.euler w q = -1) :
    ∃ r : ZMod d, r ^ 2 = -(m : ZMod d) := by
  have hqE : Y.exceptionalCoeff q = 0 := by
    have hh := Y.selfEuler q hqRank
    simp [hqq, hqXi, hqBase] at hh
    exact sq_eq_zero_iff.mp hh.symm
  obtain ⟨kγ, x, y, hsym, hmixed⟩ := hRR hqE
  have hkγ : kγ ≠ 0 := by
    intro hk
    rw [hsym, hk, mul_zero] at hvq
    norm_num at hvq
  have hwRank : Y.rank w = 0 := by
    rw [hsym, mul_eq_zero, neg_eq_zero] at hwqSymm
    exact hwqSymm.resolve_right hkγ
  have hprimitive : Y.xiCoeff w * x + Y.exceptionalCoeff w * y = 1 := by
    rw [hmixed w hwRank] at hwq
    linarith
  have hsum : (d : ℤ) ∣
      Y.intersection (Y.baseClass w) (Y.baseClass w) -
        Y.xiCoeff w * Y.intersection Y.canonical (Y.baseClass w) :=
    dvd_sub (intersectionDivisible _ _) (dvd_mul_of_dvd_right (intersectionDivisible _ _) _)
  have hh := Y.selfEuler w hwRank
  rw [hww] at hh
  apply neg_square_mod_of_primitive hprimitive
  convert hsum using 1
  linarith

section Category

variable (k : Type*) [Field k]
variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Conditional categorical form of (prop:three-modular).
`locate` supplies the rank and Picard-coordinate consequences of (lem:three-point-support).
`w` is the source section sheaf, which represents the class `[𝒪_X(1)] - [𝒪_X]`. -/
theorem square_of_exactEmbedding {d : ℕ}
    (intersectionDivisible : ∀ b c, (d : ℤ) ∣ Y.intersection b c)
    (classOf : D → K)
    (classEuler : ∀ U V : D, Y.euler (classOf U) (classOf V) = homEuler k U V)
    (q w v₀ : C)
    (locate : ∀ (F : C ⥤ D) [F.Additive] [F.Linear k] [F.CommShift ℤ] [F.IsTriangulated],
      F.FullyFaithful → Y.rank (classOf (F.obj q)) = 0 ∧
        Y.xiCoeff (classOf (F.obj q)) = 0 ∧ Y.baseClass (classOf (F.obj q)) = 0)
    (RR : ∀ q' : D, Y.rank (classOf q') = 0 → Y.xiCoeff (classOf q') = 0 →
      Y.baseClass (classOf q') = 0 → Y.exceptionalCoeff (classOf q') = 0 →
      ∃ (kγ x y : ℤ),
        (∀ v, Y.euler v (classOf q') + Y.euler (classOf q') v = -(Y.rank v) * kγ) ∧
        (∀ v, Y.rank v = 0 →
          Y.euler v (classOf q') = -(Y.xiCoeff v * x + Y.exceptionalCoeff v * y)))
    (hqq : homEuler k q q = 0) (hww : homEuler k w w = 0)
    (hvq : homEuler k v₀ q + homEuler k q v₀ = 2)
    (hwqSymm : homEuler k w q + homEuler k q w = 0) (hwq : homEuler k w q = -1)
    (h : HasExactEmbedding k C D) : ∃ r : ZMod d, r ^ 2 = -(m : ZMod d) := by
  obtain ⟨F, hA, hL, hS, hT, ⟨hF⟩⟩ := h
  obtain ⟨hr, hx, hb⟩ := locate F hF
  exact Y.modular_obstruction intersectionDivisible (w := classOf (F.obj w))
    (v₀ := classOf (F.obj v₀)) hr hx hb (RR (F.obj q) hr hx hb)
    (by simpa only [classEuler, homEuler_obj k F hF] using hqq)
    (by simpa only [classEuler, homEuler_obj k F hF] using hww)
    (by simpa only [classEuler, homEuler_obj k F hF] using hvq)
    (by simpa only [classEuler, homEuler_obj k F hF] using hwqSymm)
    (by simpa only [classEuler, homEuler_obj k F hF] using hwq)

end Category
end ThreefoldEulerData

/-- The final contradiction in (thm:three-general), including `m = 1`. -/
theorem threefold_no_embedding_mod_three {m : ℤ} {Embedding : Prop}
    (hm : (m : ZMod 3) = 1)
    (obstruction : Embedding → ∃ r : ZMod 3, r ^ 2 = -(m : ZMod 3)) : ¬ Embedding :=
  fun h ↦ neg_not_square_mod_three hm (obstruction h)

end DKInequality
