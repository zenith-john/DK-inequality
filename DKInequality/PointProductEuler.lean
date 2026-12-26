module

public import DKInequality.ExternalEuler

/-! Vanishing of the ambient Euler pairing on point fibers times projective
space, by flat base change and moving one factor. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {n d : ℕ} (Y : SmoothProjectiveComplex n)
  {T : Scheme.{0}} (i j : T ⟶ Y.scheme)

private def retractBundleIso (q : Y.scheme ⟶ T) (h : i ≫ q = 𝟙 _)
    (E : FiniteLocallyFreeSheaf T) :
    (Scheme.Modules.pullback i).obj ((FiniteLocallyFreeSheaf.pullback q).obj E).obj ≅ E.obj :=
  (Scheme.Modules.pullback i).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)) ≪≫
    (pullbackComp i q).app _ ≪≫ (pullbackCongr h).app _ ≪≫ (pullbackId T).app _

/-- Suppose the two disjoint copies of T are sections of the same projection.
If one is a flat inverse image of a point and the second lies over another
point, any two vector bundles on the first have zero ambient Euler pairing. -/
theorem ambientEuler_zero_of_move [IsClosedImmersion i] [IsClosedImmersion j]
    (hn : 0 < n) (h : i ≫ Y.toBase = j ≫ Y.toBase)
    (hdis : Disjoint (Set.range i) (Set.range j))
    (q : Y.scheme ⟶ T) (hqi : i ≫ q = 𝟙 _) (hqj : j ≫ q = 𝟙 _)
    (X : SmoothProjectiveComplex d) (p : Y.scheme ⟶ X.scheme) [Flat p]
    (b : T ⟶ Spec (.of ℂ)) (y z : Spec (.of ℂ) ⟶ X.scheme) [IsClosedImmersion y]
    (hi : IsPullback i b p y) (hj : j ≫ p = b ≫ z)
    (E F : FiniteLocallyFreeSheaf T) : ambientEuler Y i E.obj F.obj = 0 := by
  have : X.scheme.IsProjectiveOver ℂ := X.projective
  have : IsProper X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.toBase
  have : F.obj.IsFinitePresentation := F.property.2
  let H := (FiniteLocallyFreeSheaf.pullback q).obj E
  let e := retractBundleIso Y i q hqi E
  let e' := retractBundleIso Y j q hqj E
  let O : (Spec (.of ℂ)).Modules := SheafOfModules.unit _
  let M := (pushforward y).obj O
  have := isIso_pushforwardBaseChange_app hi.flip O
  let a : (Scheme.Modules.pullback p).obj M ≅ (pushforward i).obj (𝟙_ T.Modules) :=
    asIso ((pushforwardBaseChange hi.flip.toCommSq).app O) ≪≫
      (pushforward i).mapIso (pullbackObjUnitIso b)
  let c : H.obj ⊗ (Scheme.Modules.pullback p).obj M ≅ (pushforward i).obj E.obj :=
    (tensorLeft H.obj).mapIso a ≪≫ FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i H ≪≫
      (pushforward i).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i H) ≪≫ e)
  exact (sheafEuler_iso_left Y c.symm _).trans
    ((sheafEuler_move_external Y i j X p b y z hn h hi.w hj H (e ≪≫ e'.symm) F.obj M).trans
      ((sheafEuler_iso_left Y c _).trans (sheafEuler_disjoint Y i j hdis E.obj F.obj)))

variable (X : SmoothProjectiveComplex d) (m : ℕ)
local notation "Xm" => projectiveProductVariety X m (projectiveProductGeometry X m)
local notation "π" => projectiveSpaceMap ℂ m

theorem point_times_projectiveSpace (hd : 0 < d)
    (y : Spec (.of ℂ) ⟶ X.scheme) [IsClosedImmersion y] (hy : y ≫ X.toBase = 𝟙 _) :
    PushforwardEulerIn (Xm) (projectiveSpaceProductMap X.toBase y m) {0} := by
  have : X.scheme.IsProjectiveOver ℂ := X.projective
  have : IsProper X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have hy₀ : SmoothOfRelativeDimension 0 (y ≫ X.toBase) := by rw [hy]; infer_instance
  obtain ⟨hiso,z,hz,he,hdis⟩ := move_point X y hd hy₀
  let p := pullback.fst X.toBase π
  let t := pullback.snd X.toBase π
  let b := pullback.fst (y ≫ X.toBase) π
  let s := pullback.snd (y ≫ X.toBase) π
  have : IsIso s := (IsPullback.of_hasPullback (y ≫ X.toBase) π).isIso_snd_of_isIso
  have : SmoothOfRelativeDimension m π := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have : Smooth π := SmoothOfRelativeDimension.smooth m _
  have : Flat p := inferInstanceAs (Flat (pullback.fst X.toBase π))
  let i := projectiveSpaceProductMap X.toBase y m
  have hi : IsPullback i b p y := projectiveSpaceProductMap_cartesian X.toBase y m
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hi.flip inferInstance
  let q := t ≫ inv s
  have hit : i ≫ t = s := pullback.lift_snd _ _ _
  have hqi : i ≫ q = 𝟙 _ := by unfold q; rw [← Category.assoc, hit, IsIso.hom_inv_id]
  have hsq : (b ≫ z) ≫ X.toBase = s ≫ π := by
    rw [Category.assoc, ← he]; exact pullback.condition
  let j := pullback.lift (b ≫ z) s hsq
  have hj : j ≫ p = b ≫ z := pullback.lift_fst _ _ _
  have hjt : j ≫ t = s := pullback.lift_snd _ _ _
  have hqj : j ≫ q = 𝟙 _ := by unfold q; rw [← Category.assoc, hjt, IsIso.hom_inv_id]
  have : IsClosedImmersion j := j.isClosedImmersion_of_comp_eq_id hqj
  have hb : i ≫ (Xm).toBase = b ≫ (y ≫ X.toBase) := by
    change i ≫ p ≫ X.toBase = _
    rw [← Category.assoc, hi.w, Category.assoc]
  have heq : i ≫ (Xm).toBase = j ≫ (Xm).toBase := by
    rw [hb]
    change _ = j ≫ p ≫ X.toBase
    rw [← Category.assoc j, hj, Category.assoc]
    exact congrArg (b ≫ ·) he
  have hdis' : Disjoint (Set.range i) (Set.range j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    have h₁ : p (i u) ∈ Set.range y := ⟨b u, congrArg (fun f ↦ f u) hi.w.symm⟩
    apply Set.disjoint_left.mp hdis h₁
    rw [← hv]
    exact ⟨b v, congrArg (fun f ↦ f v) hj.symm⟩
  have hd' : SmoothOfRelativeDimension m (i ≫ (Xm).toBase) := by
    rw [hb]
    simpa only [zero_add] using projectiveSpaceProduct_smoothDimension (y ≫ X.toBase) m (n := 0)
  have : IsIntegral (projectiveSpaceProduct (y ≫ X.toBase) m) :=
    projectiveSpaceProduct_integral _ _
  apply pushforwardEulerIn_of_bundles (Xm) i (by omega) m hd'
  · simp
  · exact fun E F ↦ ambientEuler_zero_of_move (Xm) i j (by omega) heq hdis' q hqi hqj
      X p b y z hi hj E F

end DKInequality
