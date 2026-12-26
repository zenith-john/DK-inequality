module

public import DKInequality.PointEuler
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal

/-! Moving the second copy of a point fiber, with arbitrary coefficients
on the other factor. Tensor products of pullbacks compare by restriction
to each copy. The resolution only needs to be taken on the first factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n d : ℕ} (Y : SmoothProjectiveComplex n)
  {T : Scheme.{0}} (i j : T ⟶ Y.scheme)

theorem sheafEuler_iso_left {M N : Y.scheme.Modules} (e : M ≅ N) (F : Y.scheme.Modules) :
    sheafEuler Y M F = sheafEuler Y N F := by
  let G := singleFunctor Y.scheme.Modules 0
  unfold sheafEuler homEuler
  congr 1
  funext l
  rw [(Linear.homCongr ℂ (G.mapIso e) (Iso.refl ((G.obj F)⟦l⟧))).finrank_eq]

/-- A vector bundle tests the direct image only through its restriction. -/
theorem bundle_sheafEuler_restrict [IsClosedImmersion i] (E : FiniteLocallyFreeSheaf Y.scheme)
    (F : T.Modules) [F.IsFinitePresentation] :
    letI : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
    sheafEuler Y E.obj ((pushforward i).obj F) =
      eulerCharBelow ℂ T (((FiniteLocallyFreeSheaf.pullback i).obj E).dual.obj ⊗ F) (n+1) := by
  let _ : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  let a := (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso i E)
  let b := (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E.dual).app F ≪≫
    (pushforward i).mapIso ((tensorRight F).mapIso a)
  rw [bundle_sheafEuler]
  exact (eulerCharBelow_congr ℂ b _).trans (i.eulerCharBelow_pushforward ℂ _ _)

theorem bundle_sheafEuler_move [IsClosedImmersion i] [IsClosedImmersion j]
    (h : i ≫ Y.toBase = j ≫ Y.toBase)
    (E : FiniteLocallyFreeSheaf Y.scheme)
    (e : (Scheme.Modules.pullback i).obj E.obj ≅ (Scheme.Modules.pullback j).obj E.obj)
    (F : T.Modules) [F.IsFinitePresentation] :
    sheafEuler Y E.obj ((pushforward i).obj F) = sheafEuler Y E.obj ((pushforward j).obj F) := by
  let _ : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
  let a : (FiniteLocallyFreeSheaf.pullback i).obj E ≅
      (FiniteLocallyFreeSheaf.pullback j).obj E :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E) ≪≫ e ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j E)).symm)
  let b := (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso a.symm.op)
  rw [bundle_sheafEuler_restrict, bundle_sheafEuler_restrict]
  rw [← h]
  exact eulerCharBelow_congr ℂ ((tensorRight F).mapIso b) _

variable (X : SmoothProjectiveComplex d) (p : Y.scheme ⟶ X.scheme)
  (b : T ⟶ Spec (.of ℂ)) (y z : Spec (.of ℂ) ⟶ X.scheme)

private def rationalFiberIso (A : FiniteLocallyFreeSheaf X.scheme) :
    (Scheme.Modules.pullback y).obj A.obj ≅ (Scheme.Modules.pullback z).obj A.obj := by
  let r := A.rank (genericPoint X.scheme)
  have hf (u : Spec (.of ℂ) ⟶ X.scheme) : Nonempty ((Scheme.Modules.pullback u).obj A.obj ≅
      (FiniteLocallyFreeSheaf.free (Spec (.of ℂ)) (ULift (Fin r))).obj) := by
    obtain ⟨e⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum
      ((FiniteLocallyFreeSheaf.pullback u).obj A) (n := r) (fun t ↦ by
        rw [FiniteLocallyFreeSheaf.rank_pullback_apply]
        exact A.rank.apply_eq_of_preconnectedSpace _ _)
    exact ⟨(eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj u A)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e⟩
  exact (hf y).some ≪≫ (hf z).some.symm

private def externalRestrictionIso
    (hi : i ≫ p = b ≫ y) (hj : j ≫ p = b ≫ z)
    (H : FiniteLocallyFreeSheaf Y.scheme)
    (hH : (Scheme.Modules.pullback i).obj H.obj ≅ (Scheme.Modules.pullback j).obj H.obj)
    (A : FiniteLocallyFreeSheaf X.scheme) :
    (Scheme.Modules.pullback i).obj (H.obj ⊗ (Scheme.Modules.pullback p).obj A.obj) ≅
      (Scheme.Modules.pullback j).obj (H.obj ⊗ (Scheme.Modules.pullback p).obj A.obj) := by
  let e := (pullbackComp i p).app A.obj ≪≫ (pullbackCongr hi).app A.obj ≪≫
    ((pullbackComp b y).app A.obj).symm ≪≫
    (Scheme.Modules.pullback b).mapIso (rationalFiberIso X y z A) ≪≫
    (pullbackComp b z).app A.obj ≪≫ ((pullbackCongr hj).app A.obj).symm ≪≫
    ((pullbackComp j p).app A.obj).symm
  exact (pullbackTensorLeftIso i H.obj).app _ ≪≫ (hH ⊗ᵢ e) ≪≫
    ((pullbackTensorLeftIso j H.obj).app _).symm

theorem sheafEuler_move_external [IsClosedImmersion i] [IsClosedImmersion j] [Flat p]
    (hn : 0 < n) (h : i ≫ Y.toBase = j ≫ Y.toBase)
    (hi : i ≫ p = b ≫ y) (hj : j ≫ p = b ≫ z)
    (H : FiniteLocallyFreeSheaf Y.scheme)
    (hH : (Scheme.Modules.pullback i).obj H.obj ≅ (Scheme.Modules.pullback j).obj H.obj)
    (F : T.Modules) [F.IsFinitePresentation] (M : X.scheme.Modules) [M.IsFinitePresentation] :
    let A := H.obj ⊗ (Scheme.Modules.pullback p).obj M
    sheafEuler Y A ((pushforward i).obj F) = sheafEuler Y A ((pushforward j).obj F) := by
  have : X.scheme.IsProjectiveOver ℂ := X.projective
  have : IsProper X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension d (X.scheme ↘ Spec (.of ℂ)) := X.smoothDimension
  have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.toBase
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : H.obj.IsLocallyFree := H.property.1
  have : H.obj.IsFinitePresentation := H.property.2
  let G := fun A : X.scheme.Modules ↦ H.obj ⊗ (Scheme.Modules.pullback p).obj A
  have hfp (A : X.scheme.Modules) [A.IsFinitePresentation] : (G A).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := H.obj) (N := (Scheme.Modules.pullback p).obj A)
  have hfree (A : FiniteLocallyFreeSheaf X.scheme) :
      Scheme.Modules.isFiniteLocallyFree Y.scheme (G A.obj) := by
    unfold G
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (H ⊗ (FiniteLocallyFreeSheaf.pullback p).obj A).property
  let L := (pushforward i).obj F
  let R := (pushforward j).obj F
  refine bundle_resolution_induction ℂ (fun A ↦ sheafEuler Y (G A) L = sheafEuler Y (G A) R)
    ?_ ?_ d M (smooth_localProjectiveBound ℂ d M)
  · intro A
    exact bundle_sheafEuler_move Y i j h ⟨G A.obj, hfree A⟩
      (externalRestrictionIso Y i j X p b y z hi hj H hH A) F
  · intro A hA E f hf ih
    have : (kernel f).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) f
    have : (G (kernel f)).IsFinitePresentation := hfp _
    have : (G A).IsFinitePresentation := hfp _
    have hs : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_kernel f }
    have ht := shortExact_map_tensorLeft H.obj (p.shortExact_map_pullback_of_flat _ hs)
    have ha (N : Y.scheme.Modules) [N.IsFinitePresentation] :
        sheafEuler Y (G E.obj) N = sheafEuler Y (G (kernel f)) N + sheafEuler Y (G A) N :=
      @sheafEuler_add_left n Y hn _ ht (hfp (kernel f)) (hfp A) N inferInstance
    have he : sheafEuler Y (G E.obj) L = sheafEuler Y (G E.obj) R :=
      bundle_sheafEuler_move Y i j h ⟨G E.obj, hfree E⟩
        (externalRestrictionIso Y i j X p b y z hi hj H hH E) F
    rw [ha, ha, ih] at he
    exact add_left_cancel he

end DKInequality
