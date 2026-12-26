module

public import DKInequality.ThreefoldAffineCanonicalComparison
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

/-! Composition and open-chart restriction of the canonical map. -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

noncomputable section

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  (g : Y ⟶ Z) [g.IsOver (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of differential forms is compatible with composition. -/
theorem differentialPullbackMap_comp :
    differentialPullbackMap k (f ≫ g) =
      (Scheme.Modules.pullbackComp f g).inv.app (Z.relativeDifferentials k) ≫
        (Scheme.Modules.pullback f).map (differentialPullbackMap k g) ≫
        differentialPullbackMap k f := by
  let af := Scheme.Modules.pullbackPushforwardAdjunction f
  let ag := Scheme.Modules.pullbackPushforwardAdjunction g
  let ac := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  apply (ac.homEquiv _ _).injective
  have hact : (ac.homEquiv _ _) (differentialPullbackMap k (f ≫ g)) =
      differentialPushforwardMap k (f ≫ g) := differentialPullbackMap_adjunct k (f ≫ g)
  rw [hact]
  have h := Adjunction.homEquiv_conjugateEquiv (ag.comp af) ac
    (Scheme.Modules.pullbackComp f g).inv
    ((Scheme.Modules.pullback f).map (differentialPullbackMap k g) ≫ differentialPullbackMap k f)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_homEquiv] at h
  rw [← h]
  change _ = (ag.homEquiv _ _) ((af.homEquiv _ _)
    ((Scheme.Modules.pullback f).map (differentialPullbackMap k g) ≫ differentialPullbackMap k f)) ≫ _
  rw [af.homEquiv_naturality_left, differentialPullbackMap_adjunct,
    ag.homEquiv_naturality_right, differentialPullbackMap_adjunct]
  apply Scheme.relativeDifferentials_hom_ext
  intro U a
  change (differentialPushforwardMap k (f ≫ g)).app U.unop ((Z.universalDerivation k).d a) =
    (differentialPushforwardMap k f).app (g ⁻¹ᵁ U.unop)
      ((differentialPushforwardMap k g).app U.unop ((Z.universalDerivation k).d a))
  rw [differentialPushforwardMap_app_d, differentialPushforwardMap_app_d,
    differentialPushforwardMap_app_d]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map is functorial for composites over the ground ring. -/
theorem canonicalPullbackMap_comp (n : ℕ) :
    canonicalPullbackMap k (f ≫ g) n =
      (Scheme.Modules.pullbackComp f g).inv.app
          ((SheafOfModules.exteriorPower Z.sheaf n).obj (Z.relativeDifferentials k)) ≫
        (Scheme.Modules.pullback f).map (canonicalPullbackMap k g n) ≫
        canonicalPullbackMap k f n := by
  let W := SheafOfModules.exteriorPower X.sheaf n
  let cf := Scheme.Modules.pullbackExteriorPowerComparison f n
  have hn := cf.naturality (differentialPullbackMap k g)
  change (Scheme.Modules.pullback f).map
      ((SheafOfModules.exteriorPower Y.sheaf n).map (differentialPullbackMap k g)) ≫ _ =
    _ ≫ W.map ((Scheme.Modules.pullback f).map (differentialPullbackMap k g)) at hn
  rw [canonicalPullbackMap, differentialPullbackMap_comp, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, pullbackExteriorPowerComparison_comp f g n (Z.relativeDifferentials k)]
  simp only [canonicalPullbackMap, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (cf.app _), ← hn, Category.assoc]

end

section Open

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsOpenImmersion f]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of differentials along an open immersion is the restriction
isomorphism. -/
theorem differentialPullbackMap_open :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (Y.relativeDifferentials k) ≫
      differentialPullbackMap k f = (relativeDifferentialsRestrictIso k f).hom := by
  let adj := Scheme.Modules.restrictAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right]
  have hunit := Adjunction.homEquiv_leftAdjointUniq_hom_app adj
    (Scheme.Modules.pullbackPushforwardAdjunction f) (Y.relativeDifferentials k)
  change (adj.homEquiv _ _) ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app
    (Y.relativeDifferentials k)) = _ at hunit
  rw [hunit]
  have hdf := differentialPullbackMap_adjunct k f
  rw [Adjunction.homEquiv_apply] at hdf
  rw [hdf]
  apply Scheme.relativeDifferentials_hom_ext
  intro U a
  rw [Adjunction.homEquiv_apply]
  change (differentialPushforwardMap k f).app U.unop ((Y.universalDerivation k).d a) =
    (relativeDifferentialsRestrictIso k f).hom.app (f ⁻¹ᵁ U.unop)
      ((Y.relativeDifferentials k).presheaf.map (homOfLE (f.image_preimage_le U.unop)).op
        ((Y.universalDerivation k).d a))
  have hr : (Y.relativeDifferentials k).presheaf.map
      (homOfLE (f.image_preimage_le U.unop)).op ((Y.universalDerivation k).d a) =
      (Y.universalDerivation k).d (Y.presheaf.map (homOfLE (f.image_preimage_le U.unop)).op a) :=
    ((Y.universalDerivation k).d_map (homOfLE (f.image_preimage_le U.unop)).op a).symm
  have hrel := relativeDifferentialsRestrictIso_hom_app_d k f (f ⁻¹ᵁ U.unop)
    (Y.presheaf.map (homOfLE (f.image_preimage_le U.unop)).op a)
  rw [differentialPushforwardMap_app_d, hr]
  refine Eq.trans ?_ hrel.symm
  congr 1
  let e := f.appIso (f ⁻¹ᵁ U.unop)
  have he : e.inv (f.app U.unop a) =
      Y.presheaf.map (homOfLE (f.image_preimage_le U.unop)).op a :=
    ConcreteCategory.congr_hom (f.app_appIso_inv U.unop) a
  calc
    _ = e.hom (e.inv (f.app U.unop a)) := by rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
    _ = _ := congrArg e.hom he

theorem isIso_differentialPullbackMap_of_isOpenImmersion :
    IsIso (differentialPullbackMap k f) := by
  rw [← isIso_comp_left_iff ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app _),
    differentialPullbackMap_open]
  infer_instance

/-- The canonical map is an isomorphism along any open immersion. -/
theorem isIso_canonicalPullbackMap_of_isOpenImmersion (n : ℕ) :
    IsIso (canonicalPullbackMap k f n) := by
  have := isIso_differentialPullbackMap_of_isOpenImmersion k f
  have hC := isIso_pullbackExteriorPowerComparison_app f n (Y.relativeDifferentials k)
  let W : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf n
  change IsIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app _ ≫ W.map (differentialPullbackMap k f))
  infer_instance
end Open

section Square

variable (k : Type u) [CommRing k] {X Y X' Y' : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))] [Y'.Over (Spec (.of k))]
  (q : X ⟶ Y) [q.IsOver (Spec (.of k))]
  (i : X' ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
  (j : Y' ⟶ Y) [j.IsOver (Spec (.of k))] [IsOpenImmersion j]
  (g : X' ⟶ Y') [g.IsOver (Spec (.of k))]

private theorem canonicalPullbackMap_congr {f f' : X' ⟶ Y}
    [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] (h : f = f') (n : ℕ) :
    canonicalPullbackMap k f n =
      eqToHom (congrArg (fun q' ↦ (Scheme.Modules.pullback q').obj
        ((SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k))) h) ≫
        canonicalPullbackMap k f' n := by
  subst f'
  rw [eqToHom_refl]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- In a commutative square of morphisms with open chart embeddings, the
restriction of the global canonical map is the canonical map of the chart. -/
theorem canonicalPullbackMap_openSquare (h : i ≫ q = g ≫ j) (n : ℕ) :
    let WY := (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)
    let WY' := (SheafOfModules.exteriorPower Y'.sheaf n).obj (Y'.relativeDifferentials k)
    ∃ e₁ : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback q).obj WY) ≅
        (Scheme.Modules.pullback g).obj WY',
      ∃ e₂ : (Scheme.Modules.pullback i).obj
          ((SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k)) ≅
            (SheafOfModules.exteriorPower X'.sheaf n).obj (X'.relativeDifferentials k),
        (Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ e₂.hom =
          e₁.hom ≫ canonicalPullbackMap k g n := by
  let WY := (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)
  have hi := isIso_canonicalPullbackMap_of_isOpenImmersion k i n
  have hj := isIso_canonicalPullbackMap_of_isOpenImmersion k j n
  let e₁ := (Scheme.Modules.pullbackComp i q).app WY ≪≫
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj WY) h) ≪≫
    ((Scheme.Modules.pullbackComp g j).app WY).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (asIso (canonicalPullbackMap k j n))
  refine ⟨e₁, asIso (canonicalPullbackMap k i n), ?_⟩
  have hiq :
      (Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ canonicalPullbackMap k i n =
      ((Scheme.Modules.pullbackComp i q).app WY).hom ≫ canonicalPullbackMap k (i ≫ q) n := by
    rw [canonicalPullbackMap_comp k i q n, ← Category.assoc]
    change _ = (((Scheme.Modules.pullbackComp i q).app WY).hom ≫
      ((Scheme.Modules.pullbackComp i q).app WY).inv) ≫ _
    rw [Iso.hom_inv_id, Category.id_comp]
  change (Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫
    canonicalPullbackMap k i n = _
  rw [hiq, canonicalPullbackMap_congr k h n, canonicalPullbackMap_comp k g j n]
  simp only [e₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map is invertible on a chart square where the restricted
morphism is an open immersion. -/
theorem isIso_canonicalPullbackMap_pullback_of_openSquare [IsOpenImmersion g]
    (h : i ≫ q = g ≫ j) (n : ℕ) :
    IsIso ((Scheme.Modules.pullback i).map (canonicalPullbackMap k q n)) := by
  obtain ⟨e₁, e₂, he⟩ := canonicalPullbackMap_openSquare k q i j g h n
  have := isIso_canonicalPullbackMap_of_isOpenImmersion k g n
  have : IsIso ((Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ e₂.hom) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e₂.hom

end Square

section AffineSquare

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (q : X ⟶ Y) [q.IsOver (Spec (.of k))]
  (R S : CommRingCat.{u}) [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  (i : Spec S ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
  (j : Spec R ⟶ Y) [j.IsOver (Spec (.of k))] [IsOpenImmersion j]

set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart square, the restriction of the global canonical map
is identified with the sheafification of the affine Kähler top map. -/
theorem canonicalPullbackMap_openAffineSquare (h : i ≫ q = affineCanonicalSpecMap R S ≫ j) (n : ℕ) :
    let WY := (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)
    let WX := (SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k)
    let M := (ModuleCat.of R (KaehlerDifferential k R)).exteriorPower n
    ∃ e₁ : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback q).obj WY) ≅
        tilde ((ModuleCat.extendScalars (algebraMap R S)).obj M),
      ∃ e₂ : (Scheme.Modules.pullback i).obj WX ≅
          tilde ((ModuleCat.of S (KaehlerDifferential k S)).exteriorPower n),
        (Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ e₂.hom =
          e₁.hom ≫ tilde.map ((ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).hom ≫
            ModuleCat.ofHom (affineTopDifferentialMap (k := k) (R := R) (A := S) n)) := by
  obtain ⟨e₁, e₂, he⟩ := canonicalPullbackMap_openSquare k q i j (affineCanonicalSpecMap R S) h n
  let a := affineCanonicalPullbackSheafIso k R S n
  let b := affineCanonicalSheafIso k S n
  refine ⟨e₁ ≪≫ a, e₂ ≪≫ b.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, he, Category.assoc,
    affineCanonicalSpecMap_eq_tilde k R S n]
  change e₁.hom ≫ (a.hom ≫ _ ≫ b.hom) ≫ b.inv = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
  rfl

end AffineSquare

end DKInequality
