module

public import DKInequality.FourfoldProductVertexFinite
import DKInequality.FourfoldImageDualFrame
import DKInequality.SectionTensorCoefficients
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.RingTheory.LocalProperties.Basic

/-! Scheme-theoretic equations for the product vertex. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false in
private theorem sectionZeroIdeal_ideal_eq_span_smul {X : Scheme} (L : InvertibleSheaf X)
    (s : LineSection L) (V : X.affineOpens) (w : Γ(L.obj, V))
    (hw : L.obj.nonvanishingLocus w = V.val) (r : Γ(X, V))
    (hr : s.app V (1 : Γ(X, V)) = r • w) :
    (sectionZeroIdeal L s).ideal V = Ideal.span {r} := by
  have hgen (U : X.Opens) (i : U ⟶ V.val) :
      Function.Bijective fun z : Γ(X, U) ↦ z • L.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (le_nonvanishingLocus_iff w (𝟙 V.val)).mp hw.ge U i
  let e := normalizedDualFrameOfGenerator L V w hgen
  rw [sectionZeroIdeal_ideal_eq_span_coefficient L s V e,
    sectionCoefficient_eq_of_app_one L s V e w r
      (normalizedDualFrameOfGenerator_pairing L V w hgen) hr]

set_option backward.isDefEq.respectTransparency false in
/-- The ideal of a tensor section is the product of the ideals of its
two constituent sections. -/
theorem sectionZeroIdeal_tensor {X : Scheme} {L M : InvertibleSheaf X}
    (s : LineSection L) (t : LineSection M) :
    sectionZeroIdeal _ (tensorLineSection s t) = sectionZeroIdeal L s * sectionZeroIdeal M t := by
  have hcover (x : X) : ∃ (V : X.affineOpens) (u : Γ(L.obj, V)) (v : Γ(M.obj, V)),
      x ∈ V.val ∧ L.obj.nonvanishingLocus u = V.val ∧ M.obj.nonvanishingLocus v = V.val := by
    obtain ⟨U, e, hx⟩ := L.obj.exists_mem_trivialization x
    obtain ⟨W, f, hx'⟩ := M.obj.exists_mem_trivialization x
    obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ U ⊓ W from ⟨hx, hx'⟩)
    let i : V ⟶ U := homOfLE (hle.trans inf_le_left)
    let j : V ⟶ W := homOfLE (hle.trans inf_le_right)
    refine ⟨⟨V, hV⟩, L.obj.presheaf.map i.op (trivializationGenerator L.obj e),
      M.obj.presheaf.map j.op (trivializationGenerator M.obj f), hxV, ?_, ?_⟩
    · rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr i.le]
    · rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr j.le]
  choose V u v hx hu hv using hcover
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V (top_unique fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  intro x
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus (hu x).ge
    (s.app (V x) (1 : Γ(X, V x)))
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (hv x).ge
    (t.app (V x) (1 : Γ(X, V x)))
  let e := InvertibleSheaf.tensorProductObjIso L M
  let w := e.inv.app (V x).val (tmulRight L.obj (v x) (u x))
  have hw : (L.tensorProduct M).obj.nonvanishingLocus w = (V x).val :=
    (nonvanishingLocus_tensorSectionOn (L := L) (M := M) (u x) (v x)).trans
      (by rw [hu x, hv x, inf_idem])
  have hs : (tensorLineSection s t).app (V x) (1 : Γ(X, V x)) = (a * b) • w := by
    have h := tensorLineSection_app_one s t (V x).val
    apply (ConcreteCategory.isIso_iff_bijective (e.hom.app (V x).val)).mp inferInstance |>.1
    change e.hom.app (V x).val ((tensorLineSection s t).app (V x) (1 : Γ(X, V x))) = _
    rw [h, ← ha, ← hb, tmulRight_smul, LinearMap.map_smul, smul_smul, mul_comm b a,
      ← Scheme.Modules.Hom.app_smul]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  change _ = (sectionZeroIdeal L s).ideal (V x) * (sectionZeroIdeal M t).ideal (V x)
  rw [sectionZeroIdeal_ideal_eq_span_smul _ _ _ _ hw _ hs,
    sectionZeroIdeal_ideal_eq_span_smul L s _ _ (hu x) _ ha.symm,
    sectionZeroIdeal_ideal_eq_span_smul M t _ _ (hv x) _ hb.symm,
    Ideal.span_singleton_mul_span_singleton]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionZeroIdeal_prodSection (A B : AbelianVariety ℂ)
    {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    (s : LineSection L) (t : LineSection M) :
    sectionZeroIdeal _ (prodSection A B s t) =
      (sectionZeroIdeal L s).comap (prodSectionFst A B) *
        (sectionZeroIdeal M t).comap (prodSectionSnd A B) := by
  rw [prodSection, sectionZeroIdeal_tensor, sectionZeroIdeal_comap, sectionZeroIdeal_comap]

set_option backward.isDefEq.respectTransparency false in
/-- The ideal of each actual product entry is the product of the six
pulled-back elliptic ideals. -/
theorem sectionZeroIdeal_abelianProductSectionMatrix (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane)
    (i : Fin 2) (j : Fin 3) :
    sectionZeroIdeal _ (abelianProductSectionMatrix s i j) =
      ∏ p : Fin 2 × Fin 3, (sectionZeroIdeal _ (s i j)).comap (abelianProductFactor p) := by
  let t₂ := prodSection baseEllipticCurve baseEllipticCurve (s i j) (s i j)
  let t₃ := prodSection (baseEllipticCurve.prod baseEllipticCurve) baseEllipticCurve t₂ (s i j)
  change sectionZeroIdeal _ (prodSection threefoldAbelianBase threefoldAbelianBase t₃ t₃) = _
  simp only [t₃, t₂, sectionZeroIdeal_prodSection,
    Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, abelianProductFactor,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_mul]

/-- For a square product system with pairwise comaximal ideals in each row,
the ideal of the product equations is the intersection of the permutation
ideals. -/
theorem iSup_prod_ideal_eq_iInf_permutation {R ι : Type*} [CommRing R] [Fintype ι]
    (J : ι → ι → Ideal R) (hJ : ∀ i j k, j ≠ k → J i j ⊔ J i k = ⊤) :
    (⨆ j, ∏ i, J i j) = ⨅ e : ι ≃ ι, ⨆ j, J (e j) j := by
  classical
  let I := ⨆ j, ∏ i, J i j
  let K := ⨅ e : ι ≃ ι, ⨆ j, J (e j) j
  have hIK : I ≤ K := le_iInf fun e ↦ iSup_le fun j ↦
    (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (e j)))).trans
      (le_iSup (fun k ↦ J (e k) k) j)
  refine le_antisymm hIK (Ideal.le_of_localization_maximal fun P hP ↦ ?_)
  let S := Localization.AtPrime P
  let a := algebraMap R S
  have hp := hP.isPrime
  change K.map a ≤ I.map a
  by_cases hI : I ≤ P
  · have hcol (j : ι) : ∃ i, J i j ≤ P := by
      obtain ⟨i, _, hi⟩ := hp.prod_le.mp ((le_iSup (fun j ↦ ∏ i, J i j) j).trans hI)
      exact ⟨i, hi⟩
    choose g hg using hcol
    have hinj : Function.Injective g := by
      intro j k h
      by_contra hn
      have htop : (⊤ : Ideal R) ≤ P := hJ (g j) j k hn ▸ sup_le (hg j) (h ▸ hg k)
      exact hp.ne_top (top_unique htop)
    let e := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
    have he (j : ι) : (J (e j) j).map a = (∏ i, J i j).map a := by
      have hm : (∏ i, J i j).map a = ∏ i, (J i j).map a :=
        map_prod (Ideal.mapHom a) (fun i ↦ J i j) Finset.univ
      rw [hm]
      symm
      apply Finset.prod_eq_single_of_mem (e j) (Finset.mem_univ _)
      intro i _ hne
      rw [Ideal.one_eq_top]
      apply IsLocalization.AtPrime.map_eq_top_of_not_le S (p := P)
      intro hi
      have hs : J i (e.symm i) ≤ P := by
        have h := hg (e.symm i)
        change J (e (e.symm i)) (e.symm i) ≤ P at h
        rwa [e.apply_symm_apply] at h
      have hneq : e.symm i ≠ j := fun heq ↦ hne (e.symm_apply_eq.mp heq)
      have ht : (⊤ : Ideal R) ≤ P := hJ i (e.symm i) j hneq ▸ sup_le hs hi
      exact hp.ne_top (top_unique ht)
    refine (Ideal.map_mono (iInf_le (fun e : ι ≃ ι ↦ ⨆ j, J (e j) j) e)).trans ?_
    rw [Ideal.map_iSup]
    exact iSup_le fun j ↦ (he j).le.trans
      (Ideal.map_mono (le_iSup (fun j ↦ ∏ i, J i j) j))
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le S (p := P) hI]
    exact le_top

/-- The permutation ideal equality holds on the whole ambient scheme. -/
theorem iSup_prod_idealSheaf_eq_iInf_permutation {X : Scheme} {ι : Type*} [Fintype ι]
    (J : ι → ι → X.IdealSheafData) (hJ : ∀ i j k, j ≠ k → J i j ⊔ J i k = ⊤) :
    (⨆ j, ∏ i, J i j) = ⨅ e : ι ≃ ι, ⨆ j, J (e j) j := by
  apply Scheme.IdealSheafData.ext
  funext U
  let F : X.IdealSheafData →* Ideal Γ(X, U) :=
    { toFun := fun I ↦ I.ideal U
      map_one' := by simp [Scheme.IdealSheafData.one_eq_top]
      map_mul' := fun _ _ ↦ rfl }
  have hprod (j : ι) : (∏ i, J i j).ideal U = ∏ i, (J i j).ideal U :=
    map_prod F (fun i ↦ J i j) Finset.univ
  simp only [Scheme.IdealSheafData.ideal_iSup, Scheme.IdealSheafData.ideal_iInf, iSup_apply,
    iInf_apply, hprod]
  apply iSup_prod_ideal_eq_iInf_permutation
  intro i j k hjk
  exact congrArg (fun I : X.IdealSheafData ↦ I.ideal U) (hJ i j k hjk)

set_option backward.isDefEq.respectTransparency false in
/-- The actual vertex ideal is the intersection of the permutation
ideals whenever the elliptic zero loci are pairwise disjoint. -/
theorem vertexIdeal_abelianProductSectionMatrix_eq_iInf
    (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane)
    (hdisj : ∀ u v : Fin 2 × Fin 3, u ≠ v → Disjoint
      ((sectionZeroIdeal _ (s u.1 u.2)).support : Set baseEllipticCurve.toScheme)
      ((sectionZeroIdeal _ (s v.1 v.2)).support : Set baseEllipticCurve.toScheme)) :
    vertexIdeal (abelianProductSectionMatrix s) =
      ⨅ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3), ⨆ j,
        (sectionZeroIdeal _ (s j.1 j.2)).comap (abelianProductFactor (e j)) := by
  rw [vertexIdeal, iSup_prod']
  simp only [sectionZeroIdeal_abelianProductSectionMatrix]
  apply iSup_prod_idealSheaf_eq_iInf_permutation
  intro i j k hjk
  rw [← Scheme.IdealSheafData.comap_sup, ← Scheme.IdealSheafData.support_eq_bot_iff,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_sup]
  exact le_antisymm (fun x hx ↦ Set.disjoint_left.mp (hdisj j k hjk) hx.1 hx.2) bot_le

/-- The vertex ideal of the explicit horizontal product matrix is the
intersection of its permutation ideals. -/
theorem vertexIdeal_abelianHorizontalProductMatrix_eq_iInf :
    vertexIdeal abelianHorizontalProductMatrix =
      ⨅ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3), ⨆ j,
        (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).comap (abelianProductFactor (e j)) := by
  apply vertexIdeal_abelianProductSectionMatrix_eq_iInf
  intro u v huv
  apply ellipticHorizontalSection_disjoint
  intro h
  apply huv
  exact finProdFinEquiv.injective (Fin.ext (Nat.cast_injective h))

end DKInequality.ProjectiveFourfold
