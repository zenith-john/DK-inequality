module

public import DKInequality.ThreefoldTwistRestriction
public import DKInequality.ThreefoldNegative

/-! Transfer of independent twists by pullback. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

theorem linear_pushforward {X Y : Scheme.{0}} {k : Type} [Field k]
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) :
    letI := schemeGroundFieldLinear p
    letI := schemeGroundFieldLinear (f ≫ p)
    (pushforward f).Linear k := by
  let _ := schemeGroundFieldLinear p
  let _ := schemeGroundFieldLinear (f ≫ p)
  refine ⟨fun {A B} g c ↦ ?_⟩
  let a := (Scheme.ΓSpecIso (.of k)).inv c
  change (pushforward f).map ((schemeFunctionCenter (f ≫ p) a).app A ≫ g) =
    (schemeFunctionCenter p a).app _ ≫ _
  rw [Functor.map_comp]
  congr 1
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change (f ≫ p).appLE ⊤ (f ⁻¹ᵁ U) (by simp) a • (show Γ(A, f ⁻¹ᵁ U) from s) =
    p.appLE ⊤ U (by simp) a • s
  have he : p.appLE ⊤ U (by simp) ≫ f.app U = (f ≫ p).appLE ⊤ (f ⁻¹ᵁ U) (by simp) := by
    rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [pushforward_obj_smul, ← he, CommRingCat.comp_apply]

theorem linear_pullback {X Y : Scheme.{0}} {k : Type} [Field k]
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) (q : X ⟶ Spec (.of k)) (h : f ≫ p = q) :
    letI := schemeGroundFieldLinear p
    letI := schemeGroundFieldLinear q
    (Scheme.Modules.pullback f).Linear k := by
  subst q
  let _ := schemeGroundFieldLinear p
  let _ := schemeGroundFieldLinear (f ≫ p)
  have := linear_pushforward f p
  let adj := pullbackPushforwardAdjunction f
  refine ⟨fun {A B} g c ↦ ?_⟩
  apply (adj.homEquiv A _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, (pushforward f).map_smul, adj.unit_naturality,
    Linear.comp_smul, adj.unit_naturality, Linear.smul_comp]

local instance transferLinear (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] : Linear ℂ Y.Modules :=
  schemeGroundFieldLinear (Y ↘ Spec (.of ℂ))

/-- No nonzero linear combination of the given sections lifts to V. -/
structure IndependentFamily (Y : SmoothProjectiveComplex 3) (d : ℕ) where
  V : FiniteLocallyFreeSheaf Y.scheme
  W : FiniteLocallyFreeSheaf Y.scheme
  a : 𝟙_ Y.scheme.Modules ⟶ V.obj
  b : V.obj ⟶ W.obj
  w : a ≫ b = 0
  exact : (ShortComplex.mk a b w).ShortExact
  u : (Fin d → ℂ) →ₗ[ℂ] (𝟙_ Y.scheme.Modules ⟶ W.obj)
  independent : ∀ x, Lifts (u x) b → x = 0

theorem independent_family_of_descent (Y : SmoothProjectiveComplex 3)
    (f : Y.scheme ⟶ abelianThreefold.scheme) (hf : f ≫ abelianThreefold.toBase = Y.toBase)
    (desc : ∀ R : UnitExtension abelianThreefold.scheme,
      IsSplitMono ((Scheme.Modules.pullback f).map R.a) → IsSplitMono R.a) :
    Nonempty (IndependentFamily Y 3) := by
  let A := abelianThreefold
  obtain ⟨T,hn,ho⟩ := independent_elliptic_twists
  obtain ⟨P⟩ := exists_presentation T
  let _ := schemeGroundFieldLinear threefoldAbelianBase.toOver.hom
  let F := Scheme.Modules.pullback f
  let e := pullbackObjUnitIso f
  have : F.Linear ℂ := linear_pullback f A.toBase Y.toBase hf
  let V : FiniteLocallyFreeSheaf A.scheme := ⟨P.V, P.bundle⟩
  let W : FiniteLocallyFreeSheaf A.scheme := ⟨_, copies_bundle A.scheme 3⟩
  let U := coordinate (𝟙_ A.scheme.Modules) 3
  let u := (Linear.leftComp ℂ (F.obj W.obj) e.inv).comp ((F.mapLinearMap ℂ).comp U)
  let w : (e.inv ≫ F.map P.a) ≫ F.map P.b = 0 := by
    rw [Category.assoc, ← F.map_comp, P.zero, F.map_zero, comp_zero]
  have hs : (ShortComplex.mk _ _ w).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (P.pullback_exact f)
    exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
      (by change e.hom ≫ e.inv ≫ F.map P.a = F.map P.a ≫ 𝟙 _; simp)
      (by change 𝟙 _ ≫ F.map P.b = F.map P.b ≫ 𝟙 _; simp)
  obtain ⟨hv₁,hv₂⟩ := V.property
  obtain ⟨hw₁,hw₂⟩ := W.property
  have hv : isFiniteLocallyFree Y.scheme (F.obj V.obj) :=
    ⟨isLocallyFree_pullback f V.obj, isFinitePresentation_pullback f V.obj⟩
  have hw : isFiniteLocallyFree Y.scheme (F.obj W.obj) :=
    ⟨isLocallyFree_pullback f W.obj, isFinitePresentation_pullback f W.obj⟩
  refine ⟨⟨⟨_,hv⟩, ⟨_,hw⟩, _, _, w, hs, u, ?_⟩⟩
  rintro x ⟨l,hl⟩
  have h : Lifts (F.map (U x)) (F.map P.b) := by
    change e.inv ≫ F.map (U x) = l ≫ F.map P.b at hl
    exact ⟨e.hom ≫ l, by rw [Category.assoc, ← hl, e.hom_inv_id_assoc]⟩
  let S := ShortComplex.mk P.a P.b P.zero
  let R : UnitExtension A.scheme :=
    ⟨_, (S.pull (U x)).f, (S.pull (U x)).g, (S.pull (U x)).zero, P.exact.pull _⟩
  have hr : IsSplitMono R.a := desc R (Lifts.split_pull S (U x) F (P.pullback_exact f) h)
  funext i
  have hp : IsSplitMono ((Scheme.Modules.pullback (axis i)).map R.a) := by infer_instance
  exact P.detect_coordinate (Scheme.Modules.pullback (axis i)) i (P.pullback_exact (axis i))
    (hn i) (ho i) x (P.lifts_of_split _ _ hp)

end DKInequality.InfinitesimalTwist
