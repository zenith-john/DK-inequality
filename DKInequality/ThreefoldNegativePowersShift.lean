module

public import DKInequality.ThreefoldNegativePowersCech
public import DKInequality.NegativeProductDegree
import all DKInequality.NegativeProductAffine
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! Vanishing for exterior products with a sectionless line bundle on a curve. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.NegativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {X Y Z : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
  {x : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X} {q : Z ⟶ Y}

private theorem affine_preimage_any [CompactSpace Y] [QuasiSeparatedSpace Y]
    (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (P : Y.Modules) [P.IsQuasicoherent] (n : ℕ) (hp : Subsingleton (Cohomology P n))
    {V : X.Opens} (hv : IsAffineOpen V) :
    Subsingleton (cohomologyOn ((Scheme.Modules.pullback q).obj P) n (p ⁻¹ᵁ V)) := by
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
  let e := cohomologyOnOpensRangeIso j M n ≪≫ (cohomologyFunctor W n).mapIso
    ((restrictFunctorIsoPullback j).app M ≪≫ (pullbackComp j q).app P)
  have hbc : Subsingleton (Cohomology ((Scheme.Modules.pullback (j ≫ q)).obj P) n) :=
    (cohomologyBaseChangeLinearEquiv h P n).symm.injective.subsingleton
  have hz : Subsingleton (cohomologyOn M n j.opensRange) :=
    @Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective hbc
  rw [he] at hz
  exact hz

private theorem zero_of_unit (F : (Spec (.of ℂ)).Modules ⥤ AddCommGrpCat.{0}) [F.Additive]
    (h : IsZero (F.obj (𝟙_ (Spec (.of ℂ)).Modules)))
    (M : (Spec (.of ℂ)).Modules) [M.IsQuasicoherent] [Module.Finite ℂ (moduleSpecΓFunctor.obj M)] :
    IsZero (F.obj M) := by
  let b := Module.finBasis ℂ (moduleSpecΓFunctor.obj M)
  let I := Fin (Module.finrank ℂ (moduleSpecΓFunctor.obj M))
  let e : M ≅ (FiniteLocallyFreeSheaf.free (Spec (.of ℂ)) I).obj :=
    (@asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)).symm ≪≫
      (tilde.functor (.of ℂ)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp I ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (Spec (.of ℂ)) I).symm
  apply IsZero.of_iso _ (F.mapIso e)
  let c := FiniteLocallyFreeSheaf.freeBicone (Spec (.of ℂ)) I
  have ht : ∑ i : I, c.π i ≫ c.ι i = 𝟙 c.pt :=
    IsBilimit.total (FiniteLocallyFreeSheaf.isBilimitFreeBicone (Spec (.of ℂ)) I)
  change IsZero (F.obj c.pt)
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← ht, F.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [F.map_comp, h.eq_of_tgt (F.map (c.π i)) 0, zero_comp]

variable [IsProper (Y ↘ Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of ℂ))]
  [ConnectedSpace Y]

private theorem acyclic (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : FiniteLocallyFreeSheaf X) (P : Y.Modules) [P.IsQuasicoherent]
    (hp : Subsingleton (Cohomology P 1)) :
    AcyclicCoefficients p ((externalFunctor p q A).obj P) := by
  have : CompactSpace Y := compactSpace_of_universallyClosed (Y ↘ Spec (.of ℂ))
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of ℂ))
  have : QuasiSeparatedSpace Y := inferInstance
  have hz : AcyclicCoefficients p ((Scheme.Modules.pullback q).obj P) := by
    refine fun a ↦ ⟨⊤, by simp, fun U _ hU n ↦ affine_preimage_any H P (n+1) ?_ hU⟩
    cases n with
    | zero => exact hp
    | succ n => exact subsingleton_cohomology_of_two_le_of_smooth ℂ P _ (by omega)
  change AcyclicCoefficients p (((FiniteLocallyFreeSheaf.pullback p).obj A).obj ⊗ _)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact hz.tensor A

variable [X.IsSeparated] [CompactSpace X]

private theorem vanish_external_acyclic (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : FiniteLocallyFreeSheaf X) (Q : Y.Modules) [Q.IsFinitePresentation]
    (hq : Subsingleton (Cohomology Q 1)) (n : ℕ) (hA : Subsingleton (Cohomology A.obj n)) :
    Subsingleton (Cohomology ((externalFunctor p q A).obj Q) n) := by
  let _ : X.Over (Spec (.of ℂ)) := ⟨x⟩
  let _ : Z.Over (Spec (.of ℂ)) := ⟨p ≫ x⟩
  have : p.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : Flat x := inferInstance
  have : A.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj A).property
  let y := Y ↘ Spec (.of ℂ)
  let F := Scheme.Modules.pullback x ⋙ tensorLeft A.obj
  let T := F.obj ((pushforward y).obj Q)
  have : T.IsQuasicoherent := by
    change (A.obj ⊗ (Scheme.Modules.pullback x).obj ((pushforward y).obj Q)).IsQuasicoherent
    infer_instance
  obtain ⟨e⟩ := (acyclic H A Q hq).cohomology ℂ T (asIso ((comparison H A).app Q)) n
  have := finite_sections Q
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual A
  let adj : tensorLeft A.dual.obj ⊣ tensorLeft A.obj := tensorLeftAdjunction A.obj A.dual.obj
  have : PreservesLimits (tensorLeft A.obj) := adj.rightAdjoint_preservesLimits
  have : (tensorLeft A.obj).Additive := Functor.additive_of_preserves_binary_products _
  have h₀ : IsZero ((cohomologyFunctor X n).obj T) := by
    apply zero_of_unit (F ⋙ cohomologyFunctor X n) _ ((pushforward y).obj Q)
    let d : F.obj (𝟙_ (Spec (.of ℂ)).Modules) ≅ A.obj :=
      (tensorLeft A.obj).mapIso (pullbackObjUnitIso x) ≪≫ ρ_ _
    exact IsZero.of_iso (@AddCommGrpCat.isZero_of_subsingleton _ hA)
      ((cohomologyFunctor X n).mapIso d)
  have : Subsingleton (Cohomology T n) := AddCommGrpCat.subsingleton_of_isZero h₀
  exact e.symm.injective.subsingleton

/-- Exterior product with a sectionless line on a smooth proper curve shifts
any vanishing degree on the first factor up by one. -/
theorem vanishing_succ (H : IsPullback q p (Y ↘ Spec (.of ℂ)) x)
    (A : InvertibleSheaf X) (B : InvertibleSheaf Y) (n : ℕ)
    (hA : Subsingleton (Cohomology A.obj n)) (hB : Subsingleton Γ(B.obj, ⊤)) :
    Subsingleton (Cohomology (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj A)
      ((InvertibleSheaf.pullback q).obj B)).obj (n+1)) := by
  obtain ⟨P,u,hu,hp⟩ := exists_embedding B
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
  have ht := shortExact_map_tensorLeft ((FiniteLocallyFreeSheaf.pullback p).obj L).obj
    (q.shortExact_map_pullback_of_flat S hs)
  have hQ : Subsingleton (Cohomology (cokernel u) 1) :=
    subsingleton_cohomology_X₃ hs 1 2 rfl hp
      (subsingleton_cohomology_of_two_le_of_smooth ℂ B.obj 2 le_rfl)
  have hv := split_pushforward_external H L (u := u) (v := cokernel.π u)
    (w := cokernel.condition u) hs hB
  have hqc (M : Y.Modules) [M.IsQuasicoherent] :
      ((pushforward p).obj ((externalFunctor p q L).obj M)).IsQuasicoherent := by
    have : IsIso ((comparison H L).app M) := comparison_isIso H L M
    refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (asIso ((comparison H L).app M)) ?_
    change (A.obj ⊗ (Scheme.Modules.pullback x).obj ((pushforward y).obj M)).IsQuasicoherent
    infer_instance
  have : ((pushforward p).obj (S.map (externalFunctor p q L)).X₂).IsQuasicoherent := hqc P.obj
  have : ((pushforward p).obj (S.map (externalFunctor p q L)).X₃).IsQuasicoherent :=
    hqc (cokernel u)
  have : IsSplitMono ((pushforward p).map (S.map (externalFunctor p q L)).g) := hv
  have hz := vanish_external_acyclic H L (cokernel u) hQ n hA
  have h₁ : Subsingleton (Cohomology ((externalFunctor p q L).obj B.obj) (n+1)) :=
    AcyclicCoefficients.vanish_kernel (S := S.map (externalFunctor p q L)) ht
      (acyclic H L P.obj hp) (acyclic H L (cokernel u) hQ) n hz
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor Z (n+1)).mapIso (externalIso p q A B)).addCommGroupIsoToAddEquiv.injective h₁

end DKInequality.NegativeProduct
