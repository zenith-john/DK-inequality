module

public import DKInequality.NegativeProductProjection
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology

/-! Affine flat base change on the first factor and the relative extension argument. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.NegativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X Y Z : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
  {x : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X} {q : Z ⟶ Y}

theorem affine_preimage [CompactSpace Y] [QuasiSeparatedSpace Y]
    (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (P : Y.Modules) [P.IsQuasicoherent] (hp : Subsingleton (Cohomology P 1))
    {V : X.Opens} (hv : IsAffineOpen V) :
    Subsingleton (Cohomology (((Scheme.Modules.pullback q).obj P).restrict (p ⁻¹ᵁ V).ι) 1) := by
  let R := Γ(X, V)
  let φ := Spec.preimage (hv.fromSpec ≫ x)
  let _ : Algebra ℂ R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = hv.fromSpec ≫ x :=
    Spec.map_preimage _
  let W := pullback hv.fromSpec p
  let j := pullback.snd hv.fromSpec p
  let r := pullback.fst hv.fromSpec p
  let _ : W.Over (Spec (.of R)) := ⟨r⟩
  have hc : IsPullback r j hv.fromSpec p := IsPullback.of_hasPullback _ _
  have h : IsPullback (j ≫ q) (W ↘ Spec (.of R)) (Y ↘ Spec (.of ℂ))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
    rw [hφ]
    exact hc.flip.paste_horiz H
  have : IsOpenImmersion hv.fromSpec := hv.isOpenImmersion_fromSpec
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (pullback.snd hv.fromSpec p))
  have he : j.opensRange = p ⁻¹ᵁ V := by
    unfold j
    rw [Scheme.Hom.opensRange_pullbackSnd, hv.opensRange_fromSpec]
  let M := (Scheme.Modules.pullback q).obj P
  let e := cohomologyOnOpensRangeIso j M 1 ≪≫ (cohomologyFunctor W 1).mapIso
    ((restrictFunctorIsoPullback j).app M ≪≫ (pullbackComp j q).app P)
  have hbc : Subsingleton (Cohomology ((Scheme.Modules.pullback (j ≫ q)).obj P) 1) :=
    (cohomologyBaseChangeLinearEquiv h P 1).symm.injective.subsingleton
  have hz : Subsingleton (cohomologyOn M 1 j.opensRange) :=
    @Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective hbc
  rw [he] at hz
  have e' := cohomologyOnOpensRangeIso (p ⁻¹ᵁ V).ι M 1
  rw [Scheme.Opens.opensRange_ι] at e'
  exact e'.symm.addCommGroupIsoToAddEquiv.injective.subsingleton

theorem local_vanishing [CompactSpace Y] [QuasiSeparatedSpace Y]
    (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : InvertibleSheaf X) (P : Y.Modules) [P.IsQuasicoherent]
    (hp : Subsingleton (Cohomology P 1)) (U : X.Opens) (a : X) (ha : a ∈ U) :
    ∃ V : X.Opens, a ∈ V ∧ V ≤ U ∧ Subsingleton (Cohomology
      (((Scheme.Modules.pullback p).obj A.obj ⊗ (Scheme.Modules.pullback q).obj P).restrict
        (p ⁻¹ᵁ V).ι) 1) := by
  obtain ⟨D, t, hd⟩ := exists_mem_trivialization A.obj a
  obtain ⟨V, hv, hV, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show a ∈ U ⊓ D from ⟨ha, hd⟩)
  refine ⟨V, hV, le_trans hsub inf_le_left, ?_⟩
  let W := p ⁻¹ᵁ V
  let M := (Scheme.Modules.pullback p).obj A.obj
  let N := (Scheme.Modules.pullback q).obj P
  have hW : W ≤ p ⁻¹ᵁ D := fun _ h ↦ (hsub h).2
  let e : (Scheme.Modules.pullback W.ι).obj M ≅ 𝟙_ W.toScheme.Modules :=
    ((restrictFunctorIsoPullback W.ι).app M).symm ≪≫
      (unitIsoRestrictPullback p hW (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm
  let d : (M ⊗ N).restrict W.ι ≅ N.restrict W.ι :=
    (restrictFunctorIsoPullback W.ι).app _ ≪≫ (pullbackTensorLeftIso W.ι M).app N ≪≫
      (tensorRight _).mapIso e ≪≫ λ_ _ ≪≫ ((restrictFunctorIsoPullback W.ι).app N).symm
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor W.toScheme 1).mapIso d).addCommGroupIsoToAddEquiv.injective
    (affine_preimage H P hp hv)

variable [IsProper (Y ↘ Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of ℂ))]
  [ConnectedSpace Y]

private def sectionsEquiv (Q : Y.Modules) :
    Γ(Q, ⊤) ≃ₗ[ℂ] moduleSpecΓFunctor.obj ((pushforward (Y ↘ Spec (.of ℂ))).obj Q) where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    let y := Y ↘ Spec (.of ℂ)
    let S := Spec (.of ℂ)
    let z := (Scheme.ΓSpecIso (.of ℂ)).inv r
    change r • a = (y.appTop (S.presheaf.map (⊤ : S.Opens).leTop.op z)) • a
    rw [show (⊤ : S.Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _,
      S.presheaf.map_id, CommRingCat.id_apply, base_smul_globalSections,
      baseRingToGlobalSections_apply]

private def externalIso (p : Z ⟶ X) (q : Z ⟶ Y)
    (A : InvertibleSheaf X) (B : InvertibleSheaf Y) :
    (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj A)
      ((InvertibleSheaf.pullback q).obj B)).obj ≅
    (externalFunctor p q ((InvertibleSheaf.toFiniteLocallyFree X).obj A)).obj B.obj :=
  InvertibleSheaf.tensorProductObjIso _ _ ≪≫ eqToIso (by
    change _ = ((FiniteLocallyFreeSheaf.pullback p).obj
      ((InvertibleSheaf.toFiniteLocallyFree X).obj A)).obj ⊗ _
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj,
      InvertibleSheaf.pullback_obj_obj]
    rfl)

private theorem finite_sections (Q : Y.Modules) [Q.IsFinitePresentation] :
    Module.Finite ℂ (moduleSpecΓFunctor.obj ((pushforward (Y ↘ Spec (.of ℂ))).obj Q)) := by
  have := finiteDimensional_cohomology_of_smooth ℂ Q 0
  exact Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv ℂ Y Q).trans (sectionsEquiv Q))

/-- A sectionless first factor suffices in degree zero. -/
theorem no_sections (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : InvertibleSheaf X) (B : InvertibleSheaf Y) (hA : Subsingleton Γ(A.obj, ⊤)) :
    Subsingleton Γ((InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj A)
      ((InvertibleSheaf.pullback q).obj B)).obj, ⊤) := by
  have := finite_sections B.obj
  have : Flat x := inferInstance
  have := no_sections_external H ((InvertibleSheaf.toFiniteLocallyFree X).obj A) hA B.obj
  let e := (sectionsFunctor ⊤).mapIso (externalIso p q A B)
  exact @Function.Injective.subsingleton _ _ _ e.toLinearEquiv.injective this

theorem vanishing_of_embedding (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : InvertibleSheaf X) (B : InvertibleSheaf Y) (hA : Subsingleton Γ(A.obj, ⊤))
    (hB : Subsingleton Γ(B.obj, ⊤)) (P : Y.Modules) [P.IsFinitePresentation]
    (u : B.obj ⟶ P) [Mono u] (hp : Subsingleton (Cohomology P 1)) :
    Subsingleton (Cohomology (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj A)
      ((InvertibleSheaf.pullback q).obj B)).obj 1) := by
  let L := (InvertibleSheaf.toFiniteLocallyFree X).obj A
  let y := Y ↘ Spec (.of ℂ)
  have : CompactSpace Y := compactSpace_of_universallyClosed y
  have := Scheme.IsSeparated.of_isSeparated y
  have : QuasiSeparatedSpace Y := inferInstance
  have : Flat x := inferInstance
  have : Flat q := MorphismProperty.of_isPullback H.flip ‹Flat x›
  let S := ShortComplex.mk u _ (cokernel.condition u)
  have hs : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u) }
  have : (cokernel u).IsFinitePresentation := by infer_instance
  have := finite_sections (cokernel u)
  have ht := shortExact_map_tensorLeft ((FiniteLocallyFreeSheaf.pullback p).obj L).obj
    (q.shortExact_map_pullback_of_flat S hs)
  have hz := no_sections_external H L hA (cokernel u)
  have hv := split_pushforward_external H L (u := u) (v := cokernel.π u)
    (w := cokernel.condition u) hs hB
  have he (M : Y.Modules) : (externalFunctor p q L).obj M =
      (Scheme.Modules.pullback p).obj A.obj ⊗ (Scheme.Modules.pullback q).obj M := by
    change ((FiniteLocallyFreeSheaf.pullback p).obj L).obj ⊗ _ = _
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    rfl
  have h₁ : Subsingleton (Cohomology ((externalFunctor p q L).obj B.obj) 1) :=
    vanishing_of_relative_sequence p (p ≫ x) (u := (externalFunctor p q L).map u)
      (v := (externalFunctor p q L).map (cokernel.π u))
      (w := (S.map (externalFunctor p q L)).zero) ht hz (by
        rw [he P]
        exact local_vanishing H A P hp) hv
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor Z 1).mapIso (externalIso p q A B)).addCommGroupIsoToAddEquiv.injective h₁

end DKInequality.NegativeProduct