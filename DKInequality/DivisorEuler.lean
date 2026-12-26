module

public import DKInequality.ExternalEuler

/-! Numerical restriction along a divisor. A two-term resolution upstairs
and the two short exact sequences obtained by restriction give the formula
on bundles. Resolution induction then allows arbitrary coherent coefficients. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n d : ℕ} (Y : SmoothProjectiveComplex n) (D : SmoothProjectiveComplex d)
  (i : D.scheme ⟶ Y.scheme) [IsClosedImmersion i]

theorem sheafEuler_iso_right (E : Y.scheme.Modules) {M N : Y.scheme.Modules} (e : M ≅ N) :
    sheafEuler Y E M = sheafEuler Y E N := by
  let G := singleFunctor Y.scheme.Modules 0
  unfold sheafEuler homEuler
  congr 1
  funext l
  rw [(Linear.homCongr ℂ (Iso.refl (G.obj E))
    ((shiftFunctor _ l).mapIso (G.mapIso e))).finrank_eq]

theorem sheafEuler_restrict (hi : i ≫ Y.toBase = D.toBase)
    (E : FiniteLocallyFreeSheaf Y.scheme) (F : D.scheme.Modules) [F.IsFinitePresentation] :
    sheafEuler Y E.obj ((pushforward i).obj F) =
      sheafEuler D ((Scheme.Modules.pullback i).obj E.obj) F := by
  have : D.scheme.IsProjectiveOver ℂ := D.projective
  have : IsProper D.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian D.scheme := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  have : CompactSpace D.scheme := QuasiCompact.compactSpace_of_compactSpace D.toBase
  have : AlgebraicGeometry.IsNoetherian D.scheme := ⟨⟩
  have : D.scheme.IsSeparated := ⟨by rw [← terminal.comp_from D.toBase]; infer_instance⟩
  have : SmoothOfRelativeDimension d D.toBase := D.smoothDimension
  have : SmoothOfRelativeDimension n Y.toBase := Y.smoothDimension
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension D.toBase (n := d)
  have hle := i.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  rw [hd, topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.toBase (n := n)] at hle
  have hdn : d ≤ n := by exact_mod_cast hle
  let H := (FiniteLocallyFreeSheaf.pullback i).obj E
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj, bundle_sheafEuler D, bundle_sheafEuler_restrict, hi]
  have : H.dual.obj.IsFinitePresentation := H.dual.property.2
  have : (H.dual.obj ⊗ F).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := D.scheme.sheaf)
      (M := H.dual.obj) (N := F)
  suffices ∀ r : ℕ, d ≤ r →
      eulerCharBelow ℂ D.scheme (H.dual.obj ⊗ F) (r+1) =
        eulerCharBelow ℂ D.scheme (H.dual.obj ⊗ F) (d+1) from this n hdn
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have := projective_cohomology_vanish ℂ (H.dual.obj ⊗ F) (r+1)
      (by rw [hd]; exact_mod_cast Nat.lt_succ_of_le hr)
    rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton]
    simp

/-- The Euler self-intersection identity for a given conormal bundle. -/
def EulerRestriction (L : FiniteLocallyFreeSheaf D.scheme) : Prop :=
  ∀ (E F : D.scheme.Modules) [E.IsFinitePresentation] [F.IsFinitePresentation],
    ambientEuler Y i E F =
      sheafEuler D E F - sheafEuler D (L.obj ⊗ E) F

theorem eulerRestriction_of_bundles (hn : 0 < n) (hd : 0 < d)
    (L : FiniteLocallyFreeSheaf D.scheme)
    (hb : ∀ (E : FiniteLocallyFreeSheaf D.scheme)
      (F : D.scheme.Modules) [F.IsFinitePresentation],
      ambientEuler Y i E.obj F =
        sheafEuler D E.obj F - sheafEuler D (L.obj ⊗ E.obj) F) :
    EulerRestriction Y D i L := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : D.scheme.IsProjectiveOver ℂ := D.projective
  have : IsProper D.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian D.scheme := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  have : SmoothOfRelativeDimension d (D.scheme ↘ Spec (.of ℂ)) := D.smoothDimension
  have : PreservesFiniteColimits (pushforward i) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  have : L.obj.IsLocallyFree := L.property.1
  have : L.obj.IsFinitePresentation := L.property.2
  have hfp (A : D.scheme.Modules) [A.IsFinitePresentation] : (L.obj ⊗ A).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := D.scheme.sheaf)
      (M := L.obj) (N := A)
  intro E F hE hF
  refine bundle_resolution_induction ℂ (fun A ↦ ambientEuler Y i A F =
    sheafEuler D A F - sheafEuler D (L.obj ⊗ A) F)
    (fun V ↦ hb V F) ?_ d E (smooth_localProjectiveBound ℂ d E)
  intro A hA V p hp ih
  have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := V.obj) p
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have h₁ : ambientEuler Y i V.obj F = ambientEuler Y i (kernel p) F + ambientEuler Y i A F :=
    @sheafEuler_add_left n Y hn _ (hs.map_of_exact (pushforward i))
      (inferInstanceAs ((pushforward i).obj (kernel p)).IsFinitePresentation)
      (inferInstanceAs ((pushforward i).obj A).IsFinitePresentation) ((pushforward i).obj F) inferInstance
  have h₂ : sheafEuler D V.obj F = sheafEuler D (kernel p) F + sheafEuler D A F :=
    sheafEuler_add_left D hd hs F
  have h₃ : sheafEuler D (L.obj ⊗ V.obj) F =
      sheafEuler D (L.obj ⊗ kernel p) F + sheafEuler D (L.obj ⊗ A) F :=
    @sheafEuler_add_left d D hd _ (shortExact_map_tensorLeft L.obj hs)
      (hfp (kernel p)) (hfp A) F hF
  rw [hb, ih, h₂, h₃] at h₁
  omega


theorem ambientEuler_of_shortExact (hn : 0 < n) (hd : 0 < d) (hi : i ≫ Y.toBase = D.toBase)
    (E F : D.scheme.Modules) [E.IsFinitePresentation] [F.IsFinitePresentation]
    (K V : FiniteLocallyFreeSheaf Y.scheme)
    {f : K.obj ⟶ V.obj} {g : V.obj ⟶ (pushforward i).obj E} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact)
    {A W : D.scheme.Modules} [A.IsFinitePresentation]
    {α : A ⟶ (Scheme.Modules.pullback i).obj K.obj}
    {β : (Scheme.Modules.pullback i).obj K.obj ⟶ W} {u : α ≫ β = 0}
    (hK : (ShortComplex.mk α β u).ShortExact)
    {γ : W ⟶ (Scheme.Modules.pullback i).obj V.obj}
    {δ : (Scheme.Modules.pullback i).obj V.obj ⟶ E} {v : γ ≫ δ = 0}
    (hV : (ShortComplex.mk γ δ v).ShortExact) :
    ambientEuler Y i E F = sheafEuler D E F - sheafEuler D A F := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : D.scheme.IsProjectiveOver ℂ := D.projective
  have : IsProper D.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian D.scheme := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  have : W.IsFinitePresentation := by
    let e : kernel δ ≅ W :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit _) hV.fIsKernel
    exact (SheafOfModules.isFinitePresentation D.scheme.ringCatSheaf).prop_of_iso e
      (isFinitePresentation_kernel (M := (Scheme.Modules.pullback i).obj V.obj) δ)
  have h₁ : sheafEuler Y V.obj ((pushforward i).obj F) =
      sheafEuler Y K.obj ((pushforward i).obj F) + ambientEuler Y i E F :=
    @sheafEuler_add_left n Y hn _ h K.property.2
      (inferInstanceAs ((pushforward i).obj E).IsFinitePresentation) ((pushforward i).obj F) inferInstance
  have h₂ : sheafEuler D ((Scheme.Modules.pullback i).obj K.obj) F =
      sheafEuler D A F + sheafEuler D W F := sheafEuler_add_left D hd hK F
  have h₃ : sheafEuler D ((Scheme.Modules.pullback i).obj V.obj) F =
      sheafEuler D W F + sheafEuler D E F := sheafEuler_add_left D hd hV F
  rw [sheafEuler_restrict Y D i hi, sheafEuler_restrict Y D i hi, h₂, h₃] at h₁
  omega

omit [IsClosedImmersion i] in
/-- A second closed immersion inside a divisor contributes the difference
of two Euler pairings on the divisor, by the projection formula. -/
theorem EulerRestriction.comp {L : FiniteLocallyFreeSheaf D.scheme}
    (h : EulerRestriction Y D i L) {T : Scheme.{0}} (j : T ⟶ D.scheme)
    [IsClosedImmersion j] (E F : T.Modules) [E.IsFinitePresentation] [F.IsFinitePresentation] :
    ambientEuler Y (j ≫ i) E F =
      ambientEuler D j E F -
        ambientEuler D j (((FiniteLocallyFreeSheaf.pullback j).obj L).obj ⊗ E) F := by
  have : D.scheme.IsProjectiveOver ℂ := D.projective
  have : IsProper D.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian D.scheme := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  let a (M : T.Modules) := ((pushforwardComp j i).app M).symm
  change sheafEuler Y ((pushforward (j ≫ i)).obj E) ((pushforward (j ≫ i)).obj F) = _
  refine (sheafEuler_iso_left Y (a E) _).trans ((sheafEuler_iso_right Y _ (a F)).trans ?_)
  refine (h ((pushforward j).obj E) ((pushforward j).obj F)).trans ?_
  exact congrArg (sheafEuler D ((pushforward j).obj E) ((pushforward j).obj F) - ·)
    (sheafEuler_iso_left D ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j L).app E) _)

end DKInequality
