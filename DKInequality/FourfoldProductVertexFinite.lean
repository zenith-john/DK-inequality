module

public import DKInequality.FourfoldEllipticPencil

/-! Finiteness of the vertex scheme of the explicit product matrix. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false in
private theorem prodSectionFst_over (A B : AbelianVariety ℂ) :
    prodSectionFst A B ≫ A.toOver.hom = (A.prod B).toOver.hom := by
  have h := Over.w (eqToHom (AbelianVariety.prod_toOver A B))
  rw [Over.eqToHom_left, Over.tensorObj_hom] at h
  rw [prodSectionFst, Category.assoc]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_finite_range_prod (A B : AbelianVariety ℂ)
    {U V : Scheme} (u : U ⟶ A.toScheme) (v : V ⟶ B.toScheme)
    [IsFinite (u ≫ A.toOver.hom)] [IsFinite (v ≫ B.toOver.hom)] :
    ∃ (W : Scheme) (w : W ⟶ (A.prod B).toScheme),
      IsFinite (w ≫ (A.prod B).toOver.hom) ∧
      Set.range w = prodSectionFst A B ⁻¹' Set.range u ∩
        prodSectionSnd A B ⁻¹' Set.range v := by
  let a := A.toOver.hom
  let b := B.toOver.hom
  let E := eqToIso (AbelianVariety.prod_toScheme A B)
  let m := pullback.map (u ≫ a) (v ≫ b) a b u v (𝟙 _) (by simp) (by simp)
  let w := m ≫ E.inv
  refine ⟨_, w, ?_, ?_⟩
  · change IsFinite ((m ≫ E.inv) ≫ (A.prod B).toOver.hom)
    rw [← prodSectionFst_over, prodSectionFst, Category.assoc, Category.assoc,
      ← Category.assoc E.inv]
    change IsFinite (m ≫ (E.inv ≫ E.hom) ≫ pullback.fst a b ≫ a)
    rw [E.inv_hom_id, Category.id_comp]
    have hm : m ≫ pullback.fst a b ≫ a = pullback.fst (u ≫ a) (v ≫ b) ≫ u ≫ a := by
      simp [m]
    rw [hm]
    infer_instance
  · have hm := Scheme.Pullback.range_map (u ≫ a) (v ≫ b) a b u v (𝟙 _)
      (by simp) (by simp)
    ext x
    change (∃ z, E.inv (m z) = x) ↔ _
    have he (z : _) : E.inv (m z) = x ↔ m z = E.hom x := by
      constructor <;> intro h
      · simpa [← Scheme.Hom.comp_apply] using
          congrArg E.hom h
      · simpa [← Scheme.Hom.comp_apply] using
          congrArg E.inv h
    simp only [he]
    change E.hom x ∈ Set.range m ↔ _
    rw [hm]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_finite_range_triple
    (D : Fin 3 → baseEllipticCurve.toScheme.IdealSheafData)
    [∀ j, IsFinite ((D j).subschemeι ≫ baseEllipticCurve.toOver.hom)] :
    ∃ (W : Scheme) (w : W ⟶ threefoldAbelianBase.toScheme),
      IsFinite (w ≫ threefoldAbelianBase.toOver.hom) ∧
      Set.range w =
        prodSectionFst (baseEllipticCurve.prod baseEllipticCurve) baseEllipticCurve ⁻¹'
          (prodSectionFst baseEllipticCurve baseEllipticCurve ⁻¹' (D 0).support ∩
           prodSectionSnd baseEllipticCurve baseEllipticCurve ⁻¹' (D 1).support) ∩
        prodSectionSnd (baseEllipticCurve.prod baseEllipticCurve) baseEllipticCurve ⁻¹' (D 2).support := by
  let E := baseEllipticCurve
  obtain ⟨U, u, hu, hr⟩ := exists_finite_range_prod E E (D 0).subschemeι (D 1).subschemeι
  obtain ⟨W, w, hw, hw'⟩ := exists_finite_range_prod (E.prod E) E u (D 2).subschemeι
  refine ⟨W, w, hw, ?_⟩
  rw [hr, Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι] at hw'
  exact hw'

set_option backward.isDefEq.respectTransparency false in
private theorem finite_abelianProductFactor_locus
    (D : Fin 2 × Fin 3 → baseEllipticCurve.toScheme.IdealSheafData)
    [∀ j, IsFinite ((D j).subschemeι ≫ baseEllipticCurve.toOver.hom)] :
    {x : fourfoldAbelianBase.toScheme | ∀ j, abelianProductFactor j x ∈ (D j).support}.Finite := by
  obtain ⟨U, u, hu, hu'⟩ := exists_finite_range_triple (fun j ↦ D (0, j))
  obtain ⟨V, v, hv, hv'⟩ := exists_finite_range_triple (fun j ↦ D (1, j))
  obtain ⟨W, w, hw, hw'⟩ := exists_finite_range_prod threefoldAbelianBase threefoldAbelianBase u v
  have hr : Set.range w =
      {x : fourfoldAbelianBase.toScheme | ∀ j, abelianProductFactor j x ∈ (D j).support} := by
    rw [hw', hu', hv']
    ext x
    change _ ↔ ∀ j, abelianProductFactor j x ∈ (D j).support
    have htwo : (1 : Fin 2).succ = (2 : Fin 3) := by decide
    simp only [Set.mem_inter_iff, Set.mem_preimage, Prod.forall,
      Fin.forall_fin_succ, Fin.isValue, Fin.forall_fin_zero, and_true, abelianProductFactor,
      Fin.succ_zero_eq_one, htwo, Fin.reduceEq, ite_true, ite_false, Scheme.Hom.comp_apply, and_assoc]
    rfl
  rw [← hr]
  have hfin := (w ≫ (threefoldAbelianBase.prod threefoldAbelianBase).toOver.hom).finite_preimage_singleton
    (IsLocalRing.closedPoint ℂ)
  have htop : (w ≫ (threefoldAbelianBase.prod threefoldAbelianBase).toOver.hom) ⁻¹'
      {IsLocalRing.closedPoint ℂ} = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  rw [htop] at hfin
  simpa only [Set.image_univ] using hfin.image w

set_option backward.isDefEq.respectTransparency false in
/-- The actual closed vertex scheme of the explicit horizontal product
matrix is finite over ℂ. -/
theorem abelianHorizontalProductVertex_finite :
    IsFinite ((vertexIdeal abelianHorizontalProductMatrix).subschemeι ≫
      fourfoldAbelianBase.toOver.hom) := by
  let I := vertexIdeal abelianHorizontalProductMatrix
  have hI : (I.support : Set fourfoldAbelianBase.toScheme) =
      ⋃ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3),
        {x | ∀ j, abelianProductFactor (e j) x ∈
          (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).support} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact mem_support_abelianHorizontalProductVertex_iff x
  have hfinite (e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3)) :
      {x : fourfoldAbelianBase.toScheme | ∀ j, abelianProductFactor (e j) x ∈
        (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).support}.Finite := by
    let D (j : Fin 2 × Fin 3) := sectionZeroIdeal _
      (ellipticHorizontalMatrix (e.symm j).1 (e.symm j).2)
    have (j : Fin 2 × Fin 3) : IsFinite ((D j).subschemeι ≫ baseEllipticCurve.toOver.hom) := by
      change IsFinite ((sectionZeroIdeal _ (ellipticHorizontalSection
        ((finProdFinEquiv ((e.symm j).1, (e.symm j).2)).val : ℂ))).subschemeι ≫
        baseEllipticCurve.toOver.hom)
      exact ellipticHorizontalZeroScheme_finite _
    refine (finite_abelianProductFactor_locus D).subset fun x hx j ↦ ?_
    simpa only [e.apply_symm_apply, D] using hx (e.symm j)
  have hsupport : (I.support : Set fourfoldAbelianBase.toScheme).Finite := by
    rw [hI]
    exact Set.finite_iUnion hfinite
  rw [← I.range_subschemeι] at hsupport
  have : Finite (Set.range I.subschemeι) := hsupport
  have : Finite I.subscheme := Finite.of_injective
    (fun z ↦ (⟨I.subschemeι z, Set.mem_range_self z⟩ : Set.range I.subschemeι))
    (fun _ _ h ↦ I.subschemeι.isClosedEmbedding.injective
      (congrArg (fun z : Set.range I.subschemeι ↦ z.val) h))
  let f := I.subschemeι ≫ fourfoldAbelianBase.toOver.hom
  have : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact IsFinite.of_locallyQuasiFinite f

end DKInequality.ProjectiveFourfold
