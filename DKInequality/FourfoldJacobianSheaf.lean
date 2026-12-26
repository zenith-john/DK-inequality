module

public import DKInequality.FourfoldJacobian
public import DKInequality.ThreefoldCanonicalImageGluing
public import DKInequality.ProductCanonicalMap

/-! Passing from the Jacobian ideal to the image on the canonical sheaf. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Pointwise MonoidalCategory

namespace DKInequality.ProjectiveFourfold

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (p : X ⟶ Y) [p.IsOver (Spec (.of k))] (K : X.IdealSheafData) (n : ℕ)

theorem canonical_image_on_chart
    (R S : CommRingCat.{u}) [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (i : Spec S ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
    (j : Spec R ⟶ Y) [j.IsOver (Spec (.of k))] [IsOpenImmersion j]
    (h : i ≫ p = affineCanonicalSpecMap R S ≫ j)
    (I : Ideal S) (hK : K.comap i = affineIdealSheaf I)
    (hr : LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := S) n) =
      I • (⊤ : Submodule S (⋀[S]^n (KaehlerDifferential k S)))) :
    let F := Scheme.Modules.pullback i
    imageSubobject (F.map (canonicalPullbackMap k p n)) =
      imageSubobject (F.map (idealAction K (forms k X n))) := by
  obtain ⟨e, he⟩ := affineTilde_exists_imageSubobject_of_iso _ _ _
    ((moduleHom_range_iso_comp _ _).trans hr)
    (canonicalPullbackMap_openAffineSquare k p R S i j h n)
  exact pullback_image_eq_idealAction i K _ I e hK he

theorem canonical_image_on_open {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (i : T ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
    [IsOpenImmersion (i ≫ p)] (hK : K.comap i = ⊤) :
    let F := Scheme.Modules.pullback i
    imageSubobject (F.map (canonicalPullbackMap k p n)) =
      imageSubobject (F.map (idealAction K (forms k X n))) := by
  let F := Scheme.Modules.pullback i
  let P := F.obj (forms k X n)
  let f := F.map (canonicalPullbackMap k p n)
  let g := idealAction ⊤ P
  have hf : IsIso f := by
    obtain ⟨e₁, e₂, he⟩ := canonicalPullbackMap_openSquare k p i (𝟙 Y) (i ≫ p)
      (Category.comp_id _).symm n
    have hc := isIso_canonicalPullbackMap_of_isOpenImmersion k (i ≫ p) n
    have hh : IsIso (f ≫ e₂.hom) := he ▸ IsIso.comp_isIso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e₂.hom e₂.isIso_hom hh
  have ha : IsIso g := by
    let m : (⊤ : T.IdealSheafData).sheaf ⟶ 𝟙_ _ :=
      (⊤ : T.IdealSheafData).sheafι
    change IsIso ((m ▷ P) ≫ (λ_ P).hom)
    have hm : IsIso m := Scheme.IdealSheafData.isIso_sheafι_top
    have hh : IsIso (m ▷ P) := inferInstanceAs (IsIso ((MonoidalCategory.tensorRight P).map m))
    exact IsIso.comp_isIso
  refine Eq.trans ?_ (idealAction_pullback_imageSubobject i K (forms k X n)).symm
  rw [hK]
  change imageSubobject f = imageSubobject g
  rw [imageSubobject_mono, imageSubobject_mono]
  exact Subobject.mk_eq_mk_of_comm f g (asIso f ≪≫ (asIso g).symm) (by simp)

end DKInequality.ProjectiveFourfold
