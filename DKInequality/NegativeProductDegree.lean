module

public import DKInequality.NegativeProductAffine
import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-! External products without global sections on either factor.
Only the second factor must be a smooth proper curve. Embedding the line
bundle there in a line bundle of degree greater than twice the genus minus
two supplies the acyclic middle term for the relative extension criterion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.NegativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {X Y Z : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
    [IsProper (Y ↘ Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of ℂ))]
    [ConnectedSpace Y]

/-- Increase a divisor at a single point until its first cohomology vanishes. -/
theorem exists_embedding (B : InvertibleSheaf Y) :
    ∃ (P : InvertibleSheaf Y) (u : B.obj ⟶ P.obj), Mono u ∧
      Subsingleton (Cohomology P.obj 1) := by
  let y := Y ↘ Spec (.of ℂ)
  have := SmoothOfRelativeDimension.smooth 1 y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : ∀ t : Y, IsRegularLocalRing (Y.presheaf.stalk t) :=
    isRegularLocalRing_stalk_of_smooth y
  have : IsIntegral Y := isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  have := Scheme.IsCurveOver.of_smooth ℂ Y
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian ℂ Y
  have : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated y
  have := isDiscreteValuationRing_stalk_of_smooth (X := Y) ℂ
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := ℂ) (X := Y)
  have hF := Scheme.IsCurveOver.isFunctionField (k := ℂ) (X := Y)
  have hk : IsIntegrallyClosedIn ℂ Y.functionField := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨s, hs, _⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem y
    (Set.univ_nonempty : (Set.univ : Set Y).Nonempty)
  let a : CodimensionOnePoint Y :=
    ⟨s (IsLocalRing.closedPoint ℂ), Scheme.IsCurveOver.coheight_section_eq_one ℂ hs⟩
  have hd : SchemeWeilDivisor.relativeDegree y (WeilDivisor.ofPoint a) = 1 :=
    relativeDegree_ofPoint_of_section hs (y := IsLocalRing.closedPoint ℂ) rfl
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim B
  let g := Module.finrank ℂ (Cohomology (InvertibleSheaf.trivial Y).obj 1)
  let d := SchemeWeilDivisor.relativeDegree y D
  let n := (2 * (g : ℤ) - d).toNat
  let E := D + n • WeilDivisor.ofPoint a
  have hle : D ≤ E := le_add_of_nonneg_right (nsmul_nonneg (WeilDivisor.ofPoint_nonneg a) _)
  let P := SchemeWeilDivisor.toInvertibleSheaf hdim E
  let i : P.obj ≅ SchemeWeilDivisor.sheaf E :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim E)
  refine ⟨P, e.hom ≫ SchemeWeilDivisor.sheafHomOfLE hle ≫ i.inv, inferInstance, ?_⟩
  apply InvertibleSheaf.subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
    hdim hF hk P
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree ℂ hdim i]
  change 2 * (g : ℤ) - 2 < SchemeWeilDivisor.relativeDegree y (D + n • WeilDivisor.ofPoint a)
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, mul_one]
  change 2 * (g : ℤ) - 2 < d + (↑n : ℤ)
  unfold n
  omega

/-- If both factors have no sections, their external product has vanishing
first cohomology. There is no properness or dimension assumption on the first factor. -/
theorem vanishing {x : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X} {q : Z ⟶ Y}
    (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : InvertibleSheaf X) (B : InvertibleSheaf Y) (hA : Subsingleton Γ(A.obj, ⊤))
    (hB : Subsingleton Γ(B.obj, ⊤)) :
    Subsingleton (Cohomology (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj A)
      ((InvertibleSheaf.pullback q).obj B)).obj 1) := by
  obtain ⟨P, u, hu, hp⟩ := exists_embedding B
  exact vanishing_of_embedding H A B hA hB P.obj u hp

end DKInequality.NegativeProduct