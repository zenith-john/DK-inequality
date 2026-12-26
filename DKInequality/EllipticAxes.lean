module

public import DKInequality.SimultaneousBundle
public import DKInequality.EllipticSupport
import Mathlib.Tactic.FinCases

/-! Three independent infinitesimal twists on the actual abelian threefold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y Z : Scheme.{0}}

abbrev UnitExtension (X : Scheme.{0}) := SelfExt (𝟙_ X.Modules)

def SelfExt.baseChange (T : UnitExtension X) (f : Y ⟶ X) : UnitExtension Y where
  V := (Scheme.Modules.pullback f).obj T.V
  a := (pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map T.a
  b := (Scheme.Modules.pullback f).map T.b ≫ (pullbackObjUnitIso f).hom
  zero := (selfExtension_pullback T.exact f).choose
  exact := (selfExtension_pullback T.exact f).choose_spec

theorem SelfExt.affine_split (T : UnitExtension X) [IsAffine X] : IsSplitEpi T.b := by
  have : Epi T.b := T.exact.epi_g
  exact split_affine_bundle ⟨_, selfExtension_isFiniteLocallyFree T.exact⟩
    (𝟙_ (FiniteLocallyFreeSheaf X)) T.b

theorem SelfExt.split_of_retraction (T : UnitExtension X) (h : IsSplitMono T.a) :
    IsSplitEpi T.b :=
  (ShortComplex.Splitting.ofExactOfRetraction _ T.exact.exact
    (retraction T.a) (IsSplitMono.id _) T.exact.epi_g).isSplitEpi_g

theorem SelfExt.diagonal (T : UnitExtension X) (hn : ¬ IsSplitEpi T.b)
    (p : Y ⟶ X) (i : X ⟶ Y) (hi : i ≫ p = 𝟙 X) :
    ¬ IsSplitMono ((Scheme.Modules.pullback i).map (T.baseChange p).a) := by
  intro h
  let F := Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback i
  let e : F ≅ 𝟭 X.Modules := pullbackComp i p ≪≫ pullbackCongr hi ≪≫ pullbackId X
  let s := (Scheme.Modules.pullback i).mapIso (pullbackObjUnitIso p)
  have he : F.map T.a = s.hom ≫ (Scheme.Modules.pullback i).map (T.baseChange p).a := by
    change _ = _ ≫ (Scheme.Modules.pullback i).map ((pullbackObjUnitIso p).inv ≫ _)
    rw [Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ F.map T.a) s.hom_inv_id).trans (Category.id_comp _ ) |>.symm
  have : IsSplitMono (F.map T.a) := by rw [he]; infer_instance
  have he' : T.a = e.inv.app _ ≫ F.map T.a ≫ e.hom.app _ := by
    rw [e.hom.naturality, e.inv_hom_id_app_assoc]; rfl
  apply hn
  apply T.split_of_retraction
  rw [he']
  infer_instance

theorem SelfExt.constant (T : UnitExtension X) (p : Y ⟶ X) (i : Z ⟶ Y)
    {S : Scheme.{0}} [IsAffine S] (q : S ⟶ X) (r : Z ⟶ S) (hi : i ≫ p = r ≫ q) :
    IsSplitEpi ((Scheme.Modules.pullback i).map (T.baseChange p).b) := by
  let F := Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback i
  let G := Scheme.Modules.pullback q ⋙ Scheme.Modules.pullback r
  let e : F ≅ G := pullbackComp i p ≪≫ pullbackCongr hi ≪≫ (pullbackComp r q).symm
  have := (T.baseChange q).affine_split
  have hb : IsSplitEpi ((Scheme.Modules.pullback q).map T.b) := by
    rw [show (Scheme.Modules.pullback q).map T.b =
        (T.baseChange q).b ≫ (pullbackObjUnitIso q).inv from by
      change _ = (_ ≫ _) ≫ _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    infer_instance
  have : IsSplitEpi (G.map T.b) :=
    inferInstanceAs (IsSplitEpi ((Scheme.Modules.pullback r).map ((Scheme.Modules.pullback q).map T.b)))
  have : IsSplitEpi (F.map T.b) := by
    rw [show F.map T.b = e.hom.app _ ≫ G.map T.b ≫ e.inv.app _ from by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]]
    infer_instance
  change IsSplitEpi ((Scheme.Modules.pullback i).map (_ ≫ (pullbackObjUnitIso p).hom))
  rw [Functor.map_comp]
  exact inferInstanceAs (IsSplitEpi (F.map T.b ≫ (Scheme.Modules.pullback i).map
    (pullbackObjUnitIso p).hom))

local notation "E" => baseEllipticCurve
local notation "B" => baseEllipticCurve.prod baseEllipticCurve
local notation "A" => threefoldAbelianBase

def prodLift (G H : AbelianVariety ℂ) (g : X ⟶ G.toScheme) (h : X ⟶ H.toScheme)
    (w : g ≫ G.toOver.hom = h ≫ H.toOver.hom) : X ⟶ (G.prod H).toScheme :=
  pullback.lift g h w ≫ eqToHom (AbelianVariety.prod_toScheme G H).symm

@[reassoc (attr := simp)]
theorem prodLift_fst (G H : AbelianVariety ℂ) (g : X ⟶ G.toScheme) (h : X ⟶ H.toScheme)
    (w : g ≫ G.toOver.hom = h ≫ H.toOver.hom) :
    prodLift G H g h w ≫ prodSectionFst G H = g := by
  simp [prodLift, prodSectionFst]

@[reassoc (attr := simp)]
theorem prodLift_snd (G H : AbelianVariety ℂ) (g : X ⟶ G.toScheme) (h : X ⟶ H.toScheme)
    (w : g ≫ G.toOver.hom = h ≫ H.toOver.hom) :
    prodLift G H g h w ≫ prodSectionSnd G H = h := by
  simp [prodLift, prodSectionSnd]

def factor (i : Fin 3) : (A).toScheme ⟶ (E).toScheme :=
  if i = 0 then prodSectionFst (B) E ≫ prodSectionFst E E else
  if i = 1 then prodSectionFst (B) E ≫ prodSectionSnd E E else prodSectionSnd (B) E

def axisEntry (i j : Fin 3) : (E).toScheme ⟶ (E).toScheme :=
  if j = i then 𝟙 _ else (E).toOver.hom ≫ (E).zeroSection

theorem axisEntry_over (i j : Fin 3) : axisEntry i j ≫ (E).toOver.hom = (E).toOver.hom := by
  unfold axisEntry
  split <;> simp

def axis (i : Fin 3) : (E).toScheme ⟶ (A).toScheme :=
  prodLift (B) E (prodLift E E (axisEntry i 0) (axisEntry i 1)
      ((axisEntry_over i 0).trans (axisEntry_over i 1).symm)) (axisEntry i 2) (by
    have h := Over.w (eqToHom (AbelianVariety.prod_toOver E E))
    rw [Over.eqToHom_left, Over.tensorObj_hom] at h
    have h' : prodSectionFst E E ≫ (E).toOver.hom = (B).toOver.hom := by
      rw [prodSectionFst, Category.assoc]
      exact h
    rw [← h', prodLift_fst_assoc, axisEntry_over, axisEntry_over])

theorem axis_factor (i j : Fin 3) : axis i ≫ factor j = axisEntry i j := by
  fin_cases j <;> simp [axis, factor]

theorem independent_elliptic_twists :
    ∃ T : Fin 3 → UnitExtension (A).toScheme,
      (∀ i, ¬ IsSplitMono ((Scheme.Modules.pullback (axis i)).map (T i).a)) ∧
      ∀ i j, j ≠ i → IsSplitEpi ((Scheme.Modules.pullback (axis i)).map (T j).b) := by
  obtain ⟨V,a,b,w,hs,hn⟩ := exists_elliptic_nonsplit_extension
  let T : UnitExtension (E).toScheme := ⟨V,a,b,w,hs⟩
  refine ⟨fun i ↦ T.baseChange (factor i), fun i ↦ T.diagonal hn _ _
    (by rw [axis_factor, axisEntry, ite_eq_left rfl]), ?_⟩
  intro i j hij
  exact T.constant _ _ (E).zeroSection (E).toOver.hom
    (by rw [axis_factor, axisEntry, ite_eq_right hij])

end DKInequality.InfinitesimalTwist
