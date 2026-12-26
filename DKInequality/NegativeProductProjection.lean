module

public import DKInequality.NegativeProductExtension
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-! Direct images of external tensor products along one of the projections. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.NegativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {X Y Z : Scheme.{0}}

private theorem linear_split {U V : ModuleCat ℂ} (f : U ⟶ V) [Mono f] : IsSplitMono f := by
  have hi : Function.Injective f.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨r,hr⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact IsSplitMono.mk' ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

private theorem split_of_mono {M N : (Spec (.of ℂ)).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (v : M ⟶ N) [Mono v] : IsSplitMono v := by
  let G := moduleSpecΓFunctor (R := .of ℂ)
  let T := tilde.functor (.of ℂ)
  have : G.IsRightAdjoint := (tilde.adjunction (R := .of ℂ)).isRightAdjoint
  have hm : Mono (G.map v) := G.map_mono _
  have : IsSplitMono (G.map v) := linear_split _
  have hr' := IsSplitMono.id (G.map v)
  have := isIso_fromTildeΓ_of_isQuasicoherent M
  have := isIso_fromTildeΓ_of_isQuasicoherent N
  have he : T.map (G.map v) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ v :=
    (fromTildeΓNatTrans (R := .of ℂ)).naturality v
  refine IsSplitMono.mk' ⟨inv N.fromTildeΓ ≫ T.map (retraction (G.map v)) ≫ M.fromTildeΓ, ?_⟩
  rw [← cancel_epi M.fromTildeΓ, ← Category.assoc, ← he, Category.assoc,
    IsIso.hom_inv_id_assoc, ← T.map_comp_assoc, hr', T.map_id, Category.id_comp, Category.comp_id]

private theorem no_sections_of_iso {M N : X.Modules} (e : M ≅ N)
    (h : Subsingleton Γ(N, ⊤)) : Subsingleton Γ(M, ⊤) :=
  by
    have : Subsingleton (𝟙_ X.Modules ⟶ N) := N.unitHomEquivTop.injective.subsingleton
    have : Subsingleton (𝟙_ X.Modules ⟶ M) :=
      (Iso.homCongr (Iso.refl _) e).injective.subsingleton
    exact M.unitHomEquivTop.symm.injective.subsingleton

/-- An additive functor on sheaves on the point sends every finite dimensional
vector space to a sheaf without global sections if it does so on the unit. -/
theorem no_sections_of_unit (F : (Spec (.of ℂ)).Modules ⥤ X.Modules) [F.Additive]
    (h : Subsingleton Γ(F.obj (𝟙_ (Spec (.of ℂ)).Modules), ⊤))
    (M : (Spec (.of ℂ)).Modules) [M.IsQuasicoherent] [Module.Finite ℂ (moduleSpecΓFunctor.obj M)] :
    Subsingleton Γ(F.obj M, ⊤) := by
  let b := Module.finBasis ℂ (moduleSpecΓFunctor.obj M)
  let I := Fin (Module.finrank ℂ (moduleSpecΓFunctor.obj M))
  let e : M ≅ (FiniteLocallyFreeSheaf.free (Spec (.of ℂ)) I).obj :=
    (@asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)).symm ≪≫
      (tilde.functor (.of ℂ)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp I ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (Spec (.of ℂ)) I).symm
  apply no_sections_of_iso (F.mapIso e)
  let c := FiniteLocallyFreeSheaf.freeBicone (Spec (.of ℂ)) I
  have ht : ∑ i : I, c.π i ≫ c.ι i = 𝟙 c.pt :=
    IsBilimit.total (FiniteLocallyFreeSheaf.isBilimitFreeBicone (Spec (.of ℂ)) I)
  have hz (s : 𝟙_ X.Modules ⟶ F.obj c.pt) : s = 0 := by
    have : Subsingleton (𝟙_ X.Modules ⟶ F.obj (𝟙_ (Spec (.of ℂ)).Modules)) :=
      (F.obj (𝟙_ (Spec (.of ℂ)).Modules)).unitHomEquivTop.injective.subsingleton
    rw [← Category.comp_id s, ← F.map_id, ← ht, F.map_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero (fun i _ ↦ by
      rw [F.map_comp, ← Category.assoc, show s ≫ F.map (c.π i) = 0 from
        Subsingleton.elim _ _, zero_comp])
  have : Subsingleton (𝟙_ X.Modules ⟶ F.obj c.pt) := ⟨fun a d ↦ (hz a).trans (hz d).symm⟩
  exact (F.obj c.pt).unitHomEquivTop.symm.injective.subsingleton

variable {x : X ⟶ (Spec (.of ℂ))} {y : Y ⟶ (Spec (.of ℂ))} {p : Z ⟶ X} {q : Z ⟶ Y}
  [QuasiCompact y] [QuasiSeparated y] [Flat x]

abbrev externalFunctor (p : Z ⟶ X) (q : Z ⟶ Y) (A : FiniteLocallyFreeSheaf X) :=
  Scheme.Modules.pullback q ⋙ tensorLeft ((FiniteLocallyFreeSheaf.pullback p).obj A).obj

def comparison (H : IsPullback q p y x) (A : FiniteLocallyFreeSheaf X) :
    pushforward y ⋙ Scheme.Modules.pullback x ⋙ tensorLeft A.obj ⟶
      externalFunctor p q A ⋙ pushforward p where
  app M := (tensorLeft A.obj).map ((pushforwardBaseChange H.toCommSq).app M) ≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso p A).hom.app
      ((Scheme.Modules.pullback q).obj M)
  naturality M N f := by
    let D := tensorLeft A.obj
    let C := pushforwardBaseChange H.toCommSq
    let E := (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso p A).hom
    have h := C.naturality f
    have he := E.naturality ((Scheme.Modules.pullback q).map f)
    change D.map ((Scheme.Modules.pullback x).map ((pushforward y).map f)) ≫
      D.map (C.app N) ≫ E.app _ = (D.map (C.app M) ≫ E.app _) ≫ _
    rw [← D.map_comp_assoc, show (Scheme.Modules.pullback x).map ((pushforward y).map f) ≫
      C.app N = C.app M ≫ (pushforward p).map ((Scheme.Modules.pullback q).map f) from h,
      D.map_comp_assoc, Category.assoc]
    exact congrArg (D.map (C.app M) ≫ ·) he

instance comparison_isIso (H : IsPullback q p y x) (A : FiniteLocallyFreeSheaf X)
    (M : Y.Modules) [M.IsQuasicoherent] : IsIso ((comparison H A).app M) := by
  have := isIso_pushforwardBaseChange_app H M
  unfold comparison
  dsimp only
  infer_instance

theorem no_sections_external (H : IsPullback q p y x) (A : FiniteLocallyFreeSheaf X)
    (h : Subsingleton Γ(A.obj, ⊤)) (Q : Y.Modules) [Q.IsQuasicoherent]
    [Module.Finite ℂ (moduleSpecΓFunctor.obj ((pushforward y).obj Q))] :
    Subsingleton Γ((externalFunctor p q A).obj Q, ⊤) := by
  change Subsingleton Γ((pushforward p).obj ((externalFunctor p q A).obj Q), ⊤)
  apply no_sections_of_iso (asIso ((comparison H A).app Q)).symm
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual A
  let adj : tensorLeft A.dual.obj ⊣ tensorLeft A.obj := tensorLeftAdjunction A.obj A.dual.obj
  have : PreservesLimits (tensorLeft A.obj) := adj.rightAdjoint_preservesLimits
  have : (tensorLeft A.obj).Additive := Functor.additive_of_preserves_binary_products _
  apply no_sections_of_unit (Scheme.Modules.pullback x ⋙ tensorLeft A.obj) _ ((pushforward y).obj Q)
  exact no_sections_of_iso ((tensorLeft A.obj).mapIso (pullbackObjUnitIso x) ≪≫ ρ_ _) h

theorem split_pushforward_external (H : IsPullback q p y x) (A : FiniteLocallyFreeSheaf X)
    {B P Q : Y.Modules} [B.IsQuasicoherent] [P.IsQuasicoherent] [Q.IsQuasicoherent]
    {u : B ⟶ P} {v : P ⟶ Q} {w : u ≫ v = 0} (ht : (ShortComplex.mk u v w).ShortExact)
    (hB : Subsingleton Γ(B, ⊤)) :
    IsSplitMono ((pushforward p).map ((externalFunctor p q A).map v)) := by
  let G := pushforward y
  have : Subsingleton Γ(G.obj B, ⊤) := hB
  have hm : Mono (G.map v) :=
    (ht.exact.map_of_mono_of_preservesKernel G ht.mono_f inferInstance).mono_g
      ((G.obj B).isZero_of_subsingleton_sections_top.eq_of_src _ _)
  have : IsSplitMono (G.map v) := split_of_mono _
  let F := Scheme.Modules.pullback x ⋙ tensorLeft A.obj
  let C := comparison H A
  have he : (pushforward p).map ((externalFunctor p q A).map v) =
      inv (C.app P) ≫ F.map (G.map v) ≫ C.app Q := by
    rw [← cancel_epi (C.app P), IsIso.hom_inv_id_assoc]
    exact (C.naturality v).symm
  rw [he]
  infer_instance

end DKInequality.NegativeProduct