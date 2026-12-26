module

public import DKInequality.FourfoldProductVertexReduced
public import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.Order.SupIndep

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The sum of the two pulled-back ideals on a fiber product defines the
fiber product of the closed subschemes. -/
def subscheme_comap_fst_sup_comap_snd_iso {X Y S : Scheme}
    (a : X ⟶ S) (b : Y ⟶ S) (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    ((I.comap (pullback.fst a b)) ⊔ (J.comap (pullback.snd a b))).subscheme ≅
      pullback (I.subschemeι ≫ a) (J.subschemeι ≫ b) := by
  let l := pullback.fst a b
  let r := pullback.snd a b
  let H := I.comap l ⊔ J.comap r
  have hl : I.subschemeι.ker ≤ (H.subschemeι ≫ l).ker := by
    rw [I.ker_subschemeι, ← Scheme.IdealSheafData.map_ker, H.ker_subschemeι,
      Scheme.IdealSheafData.le_map_iff_comap_le]
    exact le_sup_left
  have hr : J.subschemeι.ker ≤ (H.subschemeι ≫ r).ker := by
    rw [J.ker_subschemeι, ← Scheme.IdealSheafData.map_ker, H.ker_subschemeι,
      Scheme.IdealSheafData.le_map_iff_comap_le]
    exact le_sup_right
  let f := IsClosedImmersion.lift I.subschemeι (H.subschemeι ≫ l) hl
  let g := IsClosedImmersion.lift J.subschemeι (H.subschemeι ≫ r) hr
  have hfg : f ≫ I.subschemeι ≫ a = g ≫ J.subschemeι ≫ b := by
    simp only [f, g, IsClosedImmersion.lift_fac_assoc, Category.assoc]
    exact congrArg (H.subschemeι ≫ ·) pullback.condition
  let u := pullback.lift f g hfg
  let p := pullback.fst (I.subschemeι ≫ a) (J.subschemeι ≫ b)
  let q := pullback.snd (I.subschemeι ≫ a) (J.subschemeι ≫ b)
  have hpq : (p ≫ I.subschemeι) ≫ a = (q ≫ J.subschemeι) ≫ b := by
    simpa only [Category.assoc] using (pullback.condition (f := I.subschemeι ≫ a)
      (g := J.subschemeι ≫ b))
  let k := pullback.lift (p ≫ I.subschemeι) (q ≫ J.subschemeι) hpq
  have hkl : k ≫ l = p ≫ I.subschemeι :=
    pullback.lift_fst (p ≫ I.subschemeι) (q ≫ J.subschemeι) hpq
  have hkr : k ≫ r = q ≫ J.subschemeι :=
    pullback.lift_snd (p ≫ I.subschemeι) (q ≫ J.subschemeι) hpq
  have hk : H.subschemeι.ker ≤ k.ker := by
    rw [H.ker_subschemeι]
    change I.comap l ⊔ J.comap r ≤ k.ker
    apply sup_le
    · apply (Scheme.IdealSheafData.le_map_iff_comap_le (I := k.ker) (f := l) (J := I)).mp
      calc
        I = I.subschemeι.ker := I.ker_subschemeι.symm
        _ ≤ (p ≫ I.subschemeι).ker := Scheme.Hom.le_ker_comp p I.subschemeι
        _ = (k ≫ l).ker := congrArg Scheme.Hom.ker hkl.symm
        _ = k.ker.map l := (Scheme.IdealSheafData.map_ker k l).symm
    · apply (Scheme.IdealSheafData.le_map_iff_comap_le (I := k.ker) (f := r) (J := J)).mp
      calc
        J = J.subschemeι.ker := J.ker_subschemeι.symm
        _ ≤ (q ≫ J.subschemeι).ker := Scheme.Hom.le_ker_comp q J.subschemeι
        _ = (k ≫ r).ker := congrArg Scheme.Hom.ker hkr.symm
        _ = k.ker.map r := (Scheme.IdealSheafData.map_ker k r).symm
  let v := IsClosedImmersion.lift H.subschemeι k hk
  have hv : v ≫ H.subschemeι = k := IsClosedImmersion.lift_fac ..
  have hfl : f ≫ I.subschemeι = H.subschemeι ≫ l := IsClosedImmersion.lift_fac ..
  have hgr : g ≫ J.subschemeι = H.subschemeι ≫ r := IsClosedImmersion.lift_fac ..
  have hup : u ≫ p = f := pullback.lift_fst f g hfg
  have huq : u ≫ q = g := pullback.lift_snd f g hfg
  have hu : u ≫ k = H.subschemeι := by
    apply pullback.hom_ext
    · change (u ≫ k) ≫ l = H.subschemeι ≫ l
      rw [Category.assoc, hkl, ← Category.assoc, hup, hfl]
    · change (u ≫ k) ≫ r = H.subschemeι ≫ r
      rw [Category.assoc, hkr, ← Category.assoc, huq, hgr]
  refine ⟨u, v, ?_, ?_⟩
  · rw [← cancel_mono H.subschemeι, Category.assoc, hv, hu, Category.id_comp]
  · apply pullback.hom_ext
    · rw [← cancel_mono I.subschemeι]
      change ((v ≫ u) ≫ p) ≫ I.subschemeι = (𝟙 _ ≫ p) ≫ I.subschemeι
      rw [Category.assoc v, hup, Category.id_comp, Category.assoc, hfl, ← Category.assoc, hv, hkl]
    · rw [← cancel_mono J.subschemeι]
      change ((v ≫ u) ≫ q) ≫ J.subschemeι = (𝟙 _ ≫ q) ≫ J.subschemeι
      rw [Category.assoc v, huq, Category.id_comp, Category.assoc, hgr, ← Category.assoc, hv, hkr]

set_option backward.isDefEq.respectTransparency false in
private theorem isReduced_subscheme_prod {A B : AbelianVariety ℂ}
    (I : A.toScheme.IdealSheafData) (J : B.toScheme.IdealSheafData)
    [IsReduced I.subscheme] [IsReduced J.subscheme] :
    IsReduced (I.comap (prodSectionFst A B) ⊔ J.comap (prodSectionSnd A B)).subscheme := by
  let a := A.toOver.hom
  let b := B.toOver.hom
  let L := I.comap (pullback.fst a b) ⊔ J.comap (pullback.snd a b)
  have : IsLocallyNoetherian J.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (J.subschemeι ≫ b)
  have : IsReduced L.subscheme := isReduced_of_isOpenImmersion
    (subscheme_comap_fst_sup_comap_snd_iso a b I J).hom
  let e := (eqToIso (AbelianVariety.prod_toScheme A B)).hom
  have : IsIso e := inferInstanceAs (IsIso (eqToIso (AbelianVariety.prod_toScheme A B)).hom)
  change IsReduced (I.comap (e ≫ pullback.fst a b) ⊔ J.comap (e ≫ pullback.snd a b)).subscheme
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_sup]
  exact isReduced_of_isOpenImmersion ((L.comapIso e).hom ≫ pullback.snd e L.subschemeι)

private theorem iSup_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    (⨆ i, f i) = f 0 ⊔ f 1 := by
  apply le_antisymm
  · apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup f 0) (le_iSup f 1)

set_option backward.isDefEq.respectTransparency false in
private theorem isReduced_subscheme_sixfold
    (D : Fin 2 × Fin 3 → baseEllipticCurve.toScheme.IdealSheafData)
    [∀ p, IsReduced (D p).subscheme] :
    IsReduced (⨆ p, (D p).comap (abelianProductFactor p)).subscheme := by
  let E := baseEllipticCurve
  let E₂ := E.prod E
  let E₃ := threefoldAbelianBase
  let P (i : Fin 2) := (D (i, 0)).comap (prodSectionFst E E) ⊔
    (D (i, 1)).comap (prodSectionSnd E E)
  let Q (i : Fin 2) : E₃.toScheme.IdealSheafData :=
    (P i).comap (prodSectionFst E₂ E) ⊔
    (D (i, 2)).comap (prodSectionSnd E₂ E)
  have (i : Fin 2) : IsReduced (P i).subscheme := isReduced_subscheme_prod (D (i, 0)) (D (i, 1))
  have (i : Fin 2) : IsReduced (Q i).subscheme := isReduced_subscheme_prod (P i) (D (i, 2))
  have h : (⨆ p, (D p).comap (abelianProductFactor p)) =
      (Q 0).comap (prodSectionFst E₃ E₃) ⊔ (Q 1).comap (prodSectionSnd E₃ E₃) := by
    refine (iSup_prod' (fun i j ↦ (D (i, j)).comap (abelianProductFactor (i, j)))).symm.trans ?_
    simp only [iSup_fin_two, iSup_fin_three, abelianProductFactor, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, P, Q, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_sup]
    rfl
  rw [h]
  exact isReduced_subscheme_prod (Q 0) (Q 1)

set_option backward.isDefEq.respectTransparency false in
/-- The projective matrix-zero scheme of the explicit horizontal product
matrix is reduced. -/
theorem abelianHorizontalProductVertex_reduced :
    IsReduced (vertexIdeal abelianHorizontalProductMatrix).subscheme := by
  rw [vertexIdeal_abelianHorizontalProductMatrix_eq_iInf]
  apply (Scheme.IdealSheafData.isReduced_subscheme_iff_isRadical_ideal _).mpr
  intro U
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply Ideal.isRadical_iInf
  intro e
  let D (p : Fin 2 × Fin 3) := sectionZeroIdeal _
    (ellipticHorizontalMatrix (e.symm p).1 (e.symm p).2)
  have (p : Fin 2 × Fin 3) : IsReduced (D p).subscheme := by
    change IsReduced (sectionZeroIdeal _ (ellipticHorizontalSection
      ((finProdFinEquiv ((e.symm p).1, (e.symm p).2)).val : ℂ))).subscheme
    exact ellipticHorizontalZeroScheme_reduced (finProdFinEquiv ((e.symm p).1, (e.symm p).2))
  have h := isReduced_subscheme_sixfold D
  have he := e.iSup_comp (g := fun p ↦ (D p).comap (abelianProductFactor p))
  simp only [D, e.symm_apply_apply] at he
  rw [← he] at h
  exact (Scheme.IdealSheafData.isReduced_subscheme_iff_isRadical_ideal _).mp h U

end DKInequality.ProjectiveFourfold
