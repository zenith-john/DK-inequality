module

public import DKInequality.AbelianPolarizations
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import Mathlib.CategoryTheory.Abelian.Basic

/-! Comparing line bundles by the coordinate ratios of generating families. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.VeryAmple

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Scheme.{0}} {ι : Type}

private theorem local_ext (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ i V, V ≤ U i → ∀ x : Γ(M, V), f.app V x = g.app V x) : f = g := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ U i ⊓ V) V (fun i ↦ homOfLE inf_le_right)
    ?_ (f.app V s) (g.app V s) fun i ↦ ?_
  · rw [← iSup_inf_eq, hU, top_inf_eq]
  · let l := (homOfLE (show U i ⊓ V ≤ V from inf_le_right)).op
    change (f.mapPresheaf.app _ ≫ N.presheaf.map l) s = (g.mapPresheaf.app _ ≫ N.presheaf.map l) s
    rw [← f.mapPresheaf.naturality, ← g.mapPresheaf.naturality]
    exact h i _ inf_le_left _

variable [Fintype ι]

private abbrev units (X : Scheme.{0}) (ι : Type) (_ : ι) : X.Modules := 𝟙_ X.Modules

private def present (M : X.Modules) (s : ι → Γ(M, ⊤)) : ⨁ (units X ι) ⟶ M :=
  biproduct.desc (fun i ↦ M.unitHomEquivTop.symm (s i))

private theorem generates (M : X.Modules) [SheafOfModules.isInvertible X M]
    (s : ι → Γ(M, ⊤)) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hs : ∀ i, U i ≤ M.nonvanishingLocus (s i)) : Epi (present M s) := by
  refine ⟨fun f g h ↦ local_ext U hU f g fun i V hV x ↦ ?_⟩
  have e := congrArg (biproduct.ι (units X ι) i ≫ ·) h
  simp only [← Category.assoc, present, biproduct.ι_desc] at e
  have hn : V ≤ M.nonvanishingLocus (M.presheaf.map V.leTop.op (s i)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (hV.trans (hs i))
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hn x
  change r • M.presheaf.map V.leTop.op (s i) = x at hr
  rw [← hr, ← M.unitHomEquivTop_symm_val_app]
  have he := congrArg (fun a : units X ι i ⟶ _ ↦ Scheme.Modules.Hom.app a V) e
  exact ConcreteCategory.congr_hom he (show Γ(units X ι i, V) from r)

private def coeff (V : X.Opens) (j : ι) (x : Γ(⨁ (units X ι), V)) : Γ(X,V) :=
  (biproduct.π (units X ι) j).app V x

private theorem present_app (M : X.Modules) (s : ι → Γ(M, ⊤)) (V : X.Opens)
    (i : ι) (r : ι → Γ(X,V)) (hr : ∀ j, M.presheaf.map V.leTop.op (s j) =
      r j • M.presheaf.map V.leTop.op (s i))
    (x : Γ(⨁ (units X ι), V)) :
    (present M s).app V x =
      (∑ j, coeff V j x * r j) •
        M.presheaf.map V.leTop.op (s i) := by
  classical
  let G := sectionsFunctor V
  have hp : present M s =
      ∑ j, biproduct.π (units X ι) j ≫ M.unitHomEquivTop.symm (s j) := by
    rw [← Category.id_comp (present M s), ← biproduct.total]
    simp only [Preadditive.sum_comp, Category.assoc, present, biproduct.ι_desc]
  change (G.map (present M s)).hom x = _
  rw [hp, Finset.sum_smul]
  simp only [Functor.map_sum, Functor.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  let b := coeff V j x
  refine (M.unitHomEquivTop_symm_val_app (s j) V b).trans ?_
  change b • M.presheaf.map V.leTop.op (s j) = (b * r j) • M.presheaf.map V.leTop.op (s i)
  rw [hr j, smul_smul]

private theorem relations (M N : X.Modules) [SheafOfModules.isInvertible X M]
    (s : ι → Γ(M, ⊤)) (t : ι → Γ(N, ⊤)) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hs : ∀ i, U i ≤ M.nonvanishingLocus (s i))
    (hr : ∀ i V, V ≤ U i → ∃ r : ι → Γ(X,V), ∀ j,
        M.presheaf.map V.leTop.op (s j) = r j • M.presheaf.map V.leTop.op (s i) ∧
        N.presheaf.map V.leTop.op (t j) = r j • N.presheaf.map V.leTop.op (t i)) :
    kernel.ι (present M s) ≫ present N t = 0 := by
  refine local_ext U hU _ _ fun i V hV x ↦ ?_
  obtain ⟨r,hr⟩ := hr i V hV
  let y := (kernel.ι (present M s)).app V x
  have hk : (present M s).app V y = 0 :=
    congrArg (fun a ↦ Scheme.Modules.Hom.app a V x) (kernel.condition (present M s))
  have hn : V ≤ M.nonvanishingLocus (M.presheaf.map V.leTop.op (s i)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (hV.trans (hs i))
  change (present N t).app V y = 0
  rw [present_app M s V i r (fun j ↦ (hr j).1)] at hk
  rw [present_app N t V i r (fun j ↦ (hr j).2)]
  have hzero := injective_smul_of_le_nonvanishingLocus hn (hk.trans (zero_smul _ _).symm)
  rw [hzero, zero_smul]

/-- Identical coordinate ratios give identical relations among the generators
of two line bundles, hence the bundles have the same class. -/
theorem class_eq_of_frames (L K : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) (t : ι → Γ(K.obj, ⊤)) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hs : ∀ i, U i ≤ L.obj.nonvanishingLocus (s i))
    (ht : ∀ i, U i ≤ K.obj.nonvanishingLocus (t i))
    (hr : ∀ i V, V ≤ U i → ∃ r : ι → Γ(X,V), ∀ j,
        L.obj.presheaf.map V.leTop.op (s j) = r j • L.obj.presheaf.map V.leTop.op (s i) ∧
        K.obj.presheaf.map V.leTop.op (t j) = r j • K.obj.presheaf.map V.leTop.op (t i)) :
    LineBundleClass.mk L = LineBundleClass.mk K := by
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  let _ : SheafOfModules.isInvertible X K.obj := K.property
  have hgenL := generates L.obj s U hU hs
  have hgenK := generates K.obj t U hU ht
  let f := present L.obj s
  let g := present K.obj t
  have hf : kernel.ι f ≫ g = 0 := relations L.obj K.obj s t U hU hs hr
  have hg : kernel.ι g ≫ f = 0 := relations K.obj L.obj t s U hU ht fun i V h ↦ by
    obtain ⟨r,hr⟩ := hr i V h
    exact ⟨r,fun j ↦ (hr j).symm⟩
  refine LineBundleClass.mk_eq_mk_iff.mpr ⟨⟨Abelian.epiDesc f g hf, Abelian.epiDesc g f hg,
    ?_, ?_⟩⟩
  · rw [← cancel_epi f, ← Category.assoc, Abelian.comp_epiDesc,
      Abelian.comp_epiDesc, Category.comp_id]
  · rw [← cancel_epi g, ← Category.assoc, Abelian.comp_epiDesc,
      Abelian.comp_epiDesc, Category.comp_id]


omit [Fintype ι] in
private theorem res_pullback (Y : Scheme.{0}) (f : X ⟶ Y) (L : Y.Modules)
    (s : Γ(L,⊤)) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback f).obj L).presheaf.map V.leTop.op (pullbackGlobal f s) =
      f.pullbackSectionsLE L U V h (L.presheaf.map U.leTop.op s) := by
  rw [f.pullbackSectionsLE_map L ⊤ V (by simp) U.leTop h, pullbackGlobal_eq_pullbackSectionsLE]
  erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
  rw [← ((Scheme.Modules.pullback f).obj L).presheaf.map_comp_apply]
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev grading (ι : Type) := MvPolynomial.homogeneousSubmodule ι ℂ

/-- The hyperplane line bundle on projective space in polynomial coordinates. -/
def hyper (ι : Type) : InvertibleSheaf (polynomialProjective ℂ ι) :=
  ⟨Proj.twistingSheaf (grading ι) 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top _ (projectiveCoordinate_mem_one ℂ)
      (polynomialProjectiveChart_cover ℂ) 1⟩

abbrev chart (i : ι) : (polynomialProjective ℂ ι).Opens :=
  Proj.basicOpen (grading ι) (MvPolynomial.X i)

def ratio (i j : ι) : Γ(polynomialProjective ℂ ι, chart i) :=
  Proj.awayToSection (grading ι) (MvPolynomial.X i) (polynomialProjectiveRatio ℂ i j)

def coord (i : ι) : Γ((hyper ι).obj, ⊤) :=
  Proj.toTwistingSheaf (grading ι) (rfl : (1 : ℤ) = 1) ⊤
    ⟨MvPolynomial.X i, projectiveCoordinate_mem_one ℂ i⟩

omit [Fintype ι] in
private theorem coord_eq (i j : ι) :
    (hyper ι).obj.presheaf.map (chart i).leTop.op (coord j) =
      ratio i j • Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        (projectiveCoordinate_mem_one ℂ i) (chart i) le_rfl := by
  change (Proj.twistingSheaf (grading ι) 1).presheaf.map (chart i).leTop.op (coord j) = _
  rw [coord, Proj.res_toTwistingSheaf]
  exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
    ⟨MvPolynomial.X j, projectiveCoordinate_mem_one ℂ j⟩ (projectiveCoordinate_mem_one ℂ i)

abbrev sectionOf (f : X ⟶ polynomialProjective ℂ ι) (i : ι) :
    Γ(((InvertibleSheaf.pullback f).obj (hyper ι)).obj, ⊤) :=
  pullbackGlobal f (coord i)

omit [Fintype ι] in
theorem sectionOf_locus (f : X ⟶ polynomialProjective ℂ ι) (i : ι) :
    ((InvertibleSheaf.pullback f).obj (hyper ι)).obj.nonvanishingLocus (sectionOf f i) =
      f ⁻¹ᵁ chart i := by
  have h : (hyper ι).obj.nonvanishingLocus (coord i) = chart i :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf _ (projectiveCoordinate_mem_one ℂ)
      (polynomialProjectiveChart_cover ℂ) 1 ⟨MvPolynomial.X i, projectiveCoordinate_mem_one ℂ i⟩
  exact (nonvanishingLocus_pullbackGlobal f (hyper ι) (coord i)).trans (congrArg (f ⁻¹ᵁ ·) h)

omit [Fintype ι] in
theorem sectionOf_ratio (f : X ⟶ polynomialProjective ℂ ι) (i j : ι)
    (V : X.Opens) (h : V ≤ f ⁻¹ᵁ chart i) :
    let L := ((InvertibleSheaf.pullback f).obj (hyper ι)).obj
    L.presheaf.map V.leTop.op (sectionOf f j) =
      f.appLE (chart i) V h (ratio i j) • L.presheaf.map V.leTop.op (sectionOf f i) := by
  let M := (hyper ι).obj
  have he : M.presheaf.map (chart i).leTop.op (coord j) =
      ratio i j • M.presheaf.map (chart i).leTop.op (coord i) := by
    dsimp only [M]
    have hi : ratio i i = 1 := by rw [ratio, polynomialProjectiveRatio_self, map_one]
    rw [coord_eq, coord_eq, hi, one_smul]
  change ((Scheme.Modules.pullback f).obj M).presheaf.map V.leTop.op
    (pullbackGlobal f (coord j)) = _ • ((Scheme.Modules.pullback f).obj M).presheaf.map
      V.leTop.op (pullbackGlobal f (coord i))
  rw [res_pullback _ f M _ _ _ h, res_pullback _ f M _ _ _ h, he, map_smulₛₗ]


omit [Fintype ι] in
private theorem chart_appLE (i : ι) (h : ⊤ ≤ polynomialProjectiveChartι ℂ i ⁻¹ᵁ chart i) :
    Proj.awayToSection (grading ι) (MvPolynomial.X i) ≫
      (polynomialProjectiveChartι ℂ i).appLE (chart i) ⊤ h = (Scheme.ΓSpecIso _).inv := by
  have := (Proj.basicOpenIsoAway (grading ι) _ (projectiveCoordinate_mem_one ℂ i) one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (chart i).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top,
    ← Proj.basicOpenIsoSpec_hom (grading ι) _ (projectiveCoordinate_mem_one ℂ i) one_pos,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ (polynomialProjectiveChartι ℂ i) _ ⊤ _ h le_rfl).trans ?_
  simp only [polynomialProjectiveChartι, Proj.awayι, Iso.hom_inv_id_assoc]
  rfl

omit [Fintype ι] in
/-- The normalized coordinates of a map factoring through an affine chart. -/
theorem chart_ratio {A : CommRingCat.{0}} (i j : ι)
    (g : CommRingCat.of (polynomialProjectiveChartRing ℂ i) ⟶ A)
    (f : Spec A ⟶ polynomialProjective ℂ ι)
    (hf : f = Spec.map g ≫ polynomialProjectiveChartι ℂ i)
    (h : ⊤ ≤ f ⁻¹ᵁ chart i) :
    f.appLE (chart i) ⊤ h (ratio i j) = (Scheme.ΓSpecIso A).inv (g (polynomialProjectiveRatio ℂ i j)) := by
  subst f
  have h₁ : ⊤ ≤ polynomialProjectiveChartι ℂ i ⁻¹ᵁ chart i := by
    rw [chart, polynomialProjectiveChartι, ← Proj.opensRange_awayι (grading ι) _
      (projectiveCoordinate_mem_one ℂ i) one_pos]
    simp
  have h₂ : ⊤ ≤ Spec.map g ⁻¹ᵁ ⊤ := by simp
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map g) _ _ ⊤ ⊤ h₁ h₂,
    ratio, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Proj.awayToSection _ _),
    chart_appLE]
  change (Spec.map g).appTop ((Scheme.ΓSpecIso _).inv _) = _
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g).symm
    (polynomialProjectiveRatio ℂ i j)

variable {L M : InvertibleSheaf X}

def exteriorSection (s : Γ(L.obj,⊤)) (t : Γ(M.obj,⊤)) :
    Γ((L.tensorProduct M).obj,⊤) :=
  (InvertibleSheaf.tensorProductObjIso L M).inv.app ⊤ (tmulRight L.obj t s)

theorem exteriorSection_ratio (s s' : Γ(L.obj,⊤)) (t t' : Γ(M.obj,⊤))
    (V : X.Opens) (a b : Γ(X,V))
    (hs : L.obj.presheaf.map V.leTop.op s' = a • L.obj.presheaf.map V.leTop.op s)
    (ht : M.obj.presheaf.map V.leTop.op t' = b • M.obj.presheaf.map V.leTop.op t) :
    (L.tensorProduct M).obj.presheaf.map V.leTop.op (exteriorSection s' t') =
      (a * b) • (L.tensorProduct M).obj.presheaf.map V.leTop.op (exteriorSection s t) := by
  let f := (InvertibleSheaf.tensorProductObjIso L M).inv
  have he (u : Γ(L.obj,⊤)) (v : Γ(M.obj,⊤)) :
      (L.tensorProduct M).obj.presheaf.map V.leTop.op (exteriorSection u v) =
        f.app V (tmulRight L.obj (M.obj.presheaf.map V.leTop.op v)
          (L.obj.presheaf.map V.leTop.op u)) := by
    refine (PresheafOfModulesOfCommRing.naturality_apply f.val V.leTop.op
      (tmulRight L.obj v u)).symm.trans ?_
    change f.app V ((L.obj ⊗ M.obj).presheaf.map V.leTop.op (tmulRight L.obj v u)) = _
    rw [map_tmulRight]
  rw [he, he, hs, ht, LinearMap.map_smul, tmulRight_smul, smul_smul]
  exact Scheme.Modules.Hom.app_smul f (a * b)
    (tmulRight L.obj (M.obj.presheaf.map V.leTop.op t) (L.obj.presheaf.map V.leTop.op s))

end DKInequality.VeryAmple
