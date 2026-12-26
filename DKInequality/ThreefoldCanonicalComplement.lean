module

public import DKInequality.AffineIdealAction
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! The canonical image over the complement of the blowup center. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace DKInequality

universe u

noncomputable section

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  (k : Type u) [Field k] [U.Over (Spec (.of k))]

/-- Over the complement of the center, the restriction of the canonical
map of the blowup is an isomorphism. -/
theorem canonicalPullbackMap_blowup_complement_isIso (n : ℕ) :
    let q := J.blowupToBase
    letI : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (U ↘ Spec (.of k))⟩
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let i := (q ⁻¹ᵁ J.support.compl).ι
    IsIso ((Scheme.Modules.pullback i).map (canonicalPullbackMap k q n)) := by
  dsimp only
  let q := J.blowupToBase
  let D : U.Opens := J.support.compl
  let T := q ⁻¹ᵁ D
  let i := T.ι
  let j := D.ι
  let g := q ∣_ D
  let s := U ↘ Spec (.of k)
  let _ : J.blowup.Over (Spec (.of k)) := ⟨q ≫ s⟩
  let _ : D.toScheme.Over (Spec (.of k)) := ⟨j ≫ s⟩
  let _ : T.toScheme.Over (Spec (.of k)) := ⟨i ≫ q ≫ s⟩
  have hq : q.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hj : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hi : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hs : i ≫ q = g ≫ j := (morphismRestrict_ι q D).symm
  have hg : g.IsOver (Spec (.of k)) := ⟨by
    change g ≫ j ≫ s = i ≫ q ≫ s
    rw [← Category.assoc, ← hs, Category.assoc]⟩
  have hIso : IsIso g := inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))
  have hgOpen : IsOpenImmersion g := IsOpenImmersion.of_isIso _
  obtain ⟨e₁, e₂, h⟩ := canonicalPullbackMap_openSquare k q i j g hs n
  have hc : IsIso (canonicalPullbackMap k g n) := isIso_canonicalPullbackMap_of_isOpenImmersion k g n
  have hcomp : IsIso ((Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ e₂.hom) :=
    h ▸ IsIso.comp_isIso
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e₂.hom e₂.isIso_hom hcomp

/-- The exceptional ideal restricts to the unit ideal over the complement
of the center. -/
theorem blowupExceptionalIdeal_comap_complement :
    let q := J.blowupToBase
    (J.comap q).comap (q ⁻¹ᵁ J.support.compl).ι = ⊤ := by
  dsimp only
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_comap]
  ext x
  exact ⟨fun h ↦ x.property h, False.elim⟩

/-- Over the complement, the intrinsic exceptional ideal action and the
canonical map both have full image. -/
theorem canonicalPullbackMap_blowup_complement_image :
    let q := J.blowupToBase
    letI : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (U ↘ Spec (.of k))⟩
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let N := (SheafOfModules.exteriorPower J.blowup.sheaf 3).obj
      (J.blowup.relativeDifferentials k)
    let F := Scheme.Modules.pullback (q ⁻¹ᵁ J.support.compl).ι
    imageSubobject (F.map (canonicalPullbackMap k q 3)) =
      imageSubobject (F.map (idealAction (J.comap q) N)) := by
  dsimp only
  let q := J.blowupToBase
  let _ : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (U ↘ Spec (.of k))⟩
  let i := (q ⁻¹ᵁ J.support.compl).ι
  let F := Scheme.Modules.pullback i
  let N : J.blowup.Modules := (SheafOfModules.exteriorPower J.blowup.sheaf 3).obj
    (J.blowup.relativeDifferentials k)
  let P := F.obj N
  let K := J.comap q
  let g := idealAction ⊤ P
  have hq : q.IsOver (Spec (.of k)) := ⟨rfl⟩
  let f := F.map (canonicalPullbackMap k q 3)
  have hc : IsIso f := canonicalPullbackMap_blowup_complement_isIso J k 3
  have ha : IsIso g := by
    let m : (⊤ : (q ⁻¹ᵁ J.support.compl).toScheme.IdealSheafData).sheaf ⟶ 𝟙_ _ :=
      (⊤ : (q ⁻¹ᵁ J.support.compl).toScheme.IdealSheafData).sheafι
    change IsIso ((m ▷ P) ≫ (λ_ P).hom)
    have hm : IsIso m := Scheme.IdealSheafData.isIso_sheafι_top
    have hh : IsIso (m ▷ P) := inferInstanceAs (IsIso ((MonoidalCategory.tensorRight P).map m))
    exact IsIso.comp_isIso
  have hr : imageSubobject (F.map (idealAction K N)) = imageSubobject g := by
    refine (idealAction_pullback_imageSubobject i K N).trans ?_
    exact congrArg (fun I ↦ imageSubobject (idealAction I P)) (blowupExceptionalIdeal_comap_complement J)
  change imageSubobject f = imageSubobject (F.map (idealAction K N))
  refine Eq.trans ?_ hr.symm
  rw [imageSubobject_mono, imageSubobject_mono]
  exact Subobject.mk_eq_mk_of_comm f g (asIso f ≪≫ (asIso g).symm) (by simp)

end

end DKInequality