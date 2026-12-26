module

public import DKInequality.EllipticAxes

/-! The three elliptic twists give a detected family on E³. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : Scheme.{0}} {d : ℕ} {T : Fin d → UnitExtension X} (P : Presentation T)

theorem Presentation.lifts_of_split (f : Y ⟶ X) (u : 𝟙_ X.Modules ⟶ copies (𝟙_ X.Modules) d)
    (h : IsSplitMono ((Scheme.Modules.pullback f).map
      ((ShortComplex.mk P.a P.b P.zero).pull u).f)) :
    Lifts ((Scheme.Modules.pullback f).map u) ((Scheme.Modules.pullback f).map P.b) := by
  let S := ShortComplex.mk P.a P.b P.zero
  let F := Scheme.Modules.pullback f
  have he : ((S.pull u).map F).ShortExact := selfExtension_shortExact_pullback
    (i := (S.pull u).f) (p := (S.pull u).g) (w := (S.pull u).zero) (P.exact.pull u) f
  have : IsSplitMono ((S.pull u).map F).f := h
  let s := ShortComplex.Splitting.ofExactOfRetraction _ he.exact
    (retraction (F.map (S.pull u).f)) (IsSplitMono.id _) he.epi_g
  refine ⟨s.s ≫ F.map (pullback.snd u P.b), ?_⟩
  have h₀ : s.s ≫ F.map (pullback.fst u P.b) = 𝟙 _ := s.s_g
  change F.map u = _ ≫ F.map P.b
  rw [Category.assoc, ← F.map_comp, ← pullback.condition, F.map_comp, ← Category.assoc,
    h₀]
  exact (Category.id_comp (F.map u)).symm

def abelianThreefold : SmoothProjectiveComplex 3 where
  scheme := threefoldAbelianBase.toScheme
  toBase := threefoldAbelianBase.toOver.hom
  integral := inferInstance
  smoothDimension := inferInstance
  projective := threefoldAbelianBase_projective

local instance axesLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

theorem exists_abelian_family : Nonempty (DetectedFamily abelianThreefold 3) := by
  let A := abelianThreefold
  obtain ⟨T,hn,ho⟩ := independent_elliptic_twists
  obtain ⟨P⟩ := exists_presentation T
  refine ⟨⟨⟨P.V, P.bundle⟩, ⟨_, copies_bundle A.scheme 3⟩, P.a, P.b, P.zero, P.exact,
    coordinate (𝟙_ A.scheme.Modules) 3, ?_⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨ellipticFactor, axis i, fun h ↦ hi ?_⟩
  let _ := schemeGroundFieldLinear threefoldAbelianBase.toOver.hom
  exact P.detect_coordinate (Scheme.Modules.pullback (axis i)) i (P.pullback_exact (axis i))
    (hn i) (ho i) x (P.lifts_of_split _ _ h)

local instance axesDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

/-- Every complex of full support on the abelian threefold has at least
three independent first-order deformations. -/
theorem abelian_self_ext (P : CoherentDerived abelianThreefold.scheme) (n : ℤ)
    (hm : Nontrivial (((DerivedCategory.homologyFunctor _ n).obj P.obj).presheaf.stalk
      (genericPoint abelianThreefold.scheme))) :
    3 ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧) := by
  obtain ⟨D⟩ := exists_abelian_family
  exact D.le_self_ext P n hm

end DKInequality.InfinitesimalTwist
