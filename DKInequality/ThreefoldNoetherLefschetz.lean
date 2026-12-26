module

public import DKInequality.VeryGeneralPolynomial
public import DKInequality.ThreefoldAbelianCanonical
public import DKInequality.ThreefoldVeryAmple

/-! Reduction of the threefold example to the Noether–Lefschetz theorem
cited in main.tex. The external statement is a proposition, used only as
an explicit hypothesis. Its exceptional sets are given by nonzero
polynomials in coordinates on the complete space of global sections. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The countable-exception conclusion of Brevik–Nollet, Corollary 2,
in affine coordinates on the cone over the complete linear system. -/
def BrevikNolletCorollaryTwo : Prop :=
  ∀ (X : SmoothProjectiveComplex 3) (n d : ℕ) (f : X.scheme ⟶ Proj (projectiveGrading ℂ n))
    (H : InvertibleSheaf X.scheme), IsClosedImmersion f → f ≫ projectiveSpaceMap ℂ n = X.toBase →
    LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ n)) = LineBundleClass.mk H →
    1 < d →
    (∃ s : Γ((X.canonicalLineBundle.tensorProduct (H.tensorPow d)).obj, ⊤), s ≠ 0) →
    ∀ (N : ℕ) (b : Γ((H.tensorPow d).obj, ⊤) ≃ₗ[ℂ] (Fin N → ℂ)),
      ∃ p : ℕ → MvPolynomial (Fin N) ℂ, (∀ i, p i ≠ 0) ∧
        ∀ σ : LineSection (H.tensorPow d), σ ≠ 0 →
          (∀ i, MvPolynomial.eval (b ((H.tensorPow d).obj.unitHomEquivTop σ)) (p i) ≠ 0) →
          Function.Bijective (LineBundleClass.pullback (sectionZeroIdeal (H.tensorPow d) σ).subschemeι)

/-- The precise geometric hypotheses of Corollary 2 hold on the chosen
abelian variety with its product polarization and d = 3. -/
theorem threefold_noetherLefschetz_hypotheses :
    ∃ f : SurfaceEuler.abelian.scheme ⟶ Proj (projectiveGrading ℂ 26),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceMap ℂ 26 = SurfaceEuler.abelian.toBase ∧
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ 26)) =
        LineBundleClass.mk threefoldHyperplane ∧
      1 < (3 : ℕ) ∧
      ∃ s : Γ((SurfaceEuler.abelian.canonicalLineBundle.tensorProduct
        (threefoldHyperplane.tensorPow 3)).obj, ⊤), s ≠ 0 := by
  obtain ⟨f,hf,he,hH⟩ := threefoldHyperplane_veryAmple
  exact ⟨f,hf,he,hH,by decide,threefoldAbelian_canonical_tensor_exists_section⟩

theorem exists_surface_of_brevikNollet (h : BrevikNolletCorollaryTwo) :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      Function.Bijective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) := by
  obtain ⟨f,hf,he,hH,hd,hs⟩ := threefold_noetherLefschetz_hypotheses
  obtain ⟨N,⟨b⟩⟩ := VeryGeneral.section_coordinates
  obtain ⟨p,hp,hpic⟩ := h SurfaceEuler.abelian 26 3 f threefoldHyperplane hf he hH hd hs N b
  obtain ⟨σ,hσ,hi,hsm,ho,_,havoid⟩ := VeryGeneral.exists_surface_avoiding b p hp
  exact ⟨σ,hσ,hi,hsm,ho,hpic σ hσ havoid⟩

/-- All the points and admissible pencils on a single member give the
claimed examples, assuming the cited Noether–Lefschetz theorem. -/
theorem threefold_family_of_brevikNollet (h : BrevikNolletCorollaryTwo) :
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          (∃ q, HasPrimeCanonicalDifference X Y W (threefoldFirstResolutionToSource o a b hab) q 2) ∧
            ¬ HasComplexDerivedEmbedding X Y := by
  obtain ⟨σ,hσ,hi,hsm,ho,hpic⟩ := exists_surface_of_brevikNollet h
  exact ⟨σ,hσ,hi,hsm,ho,fun o m hm a b hab ↦
    ThreefoldModular.counterexample_of_lineTest σ o m a b hab hσ hm
      (SurfaceEuler.lineTest_of_noetherLefschetz σ hσ hpic.surjective)⟩

theorem paperThreefold_of_brevikNollet (h : BrevikNolletCorollaryTwo) : PaperThreefold := by
  obtain ⟨σ,hσ,_,_,_,hpic⟩ := exists_surface_of_brevikNollet h
  exact ThreefoldModular.paperThreefold_of_noetherLefschetz σ hσ hpic.surjective

end DKInequality
