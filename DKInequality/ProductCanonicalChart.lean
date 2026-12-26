module

public import DKInequality.ProductTopForms
public import DKInequality.ProductCanonicalMap
public import DKInequality.ThreefoldCanonicalRestriction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Checking surjectivity of the product map on affine rectangles. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Opposite MonoidalCategory Scheme.Modules KaehlerDifferential TensorProduct
open scoped TensorProduct

public section
noncomputable section
namespace DKInequality
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]

theorem canonicalPullbackMap_app_wedge (p : Z ⟶ X) [p.IsOver (Spec (.of k))]
    {n : ℕ} (U : X.Opens) (V : Z.Opens) (h : V ≤ p ⁻¹ᵁ U) (x : Fin n → Γ(X,U)) :
    (canonicalPullbackMap k p n).app V (p.pullbackSectionsLE (forms k X n) U V h
      (wedgeSection (X.relativeDifferentials k) U (fun l ↦ (X.universalDerivation k).d (x l)))) =
    wedgeSection (Z.relativeDifferentials k) V
      (fun l ↦ (Z.universalDerivation k).d (p.appLE U V h (x l))) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  let s := wedgeSection (X.relativeDifferentials k) U (fun l ↦ (X.universalDerivation k).d (x l))
  let u := ((pullbackPushforwardAdjunction p).unit.app (forms k X n)).app U s
  have ht := PresheafOfModulesOfCommRing.naturality_apply
    (canonicalPullbackMap k p n).val (homOfLE h).op u
  refine ht.trans ?_
  change (forms k Z n).val.map (homOfLE h).op
    ((((pullbackPushforwardAdjunction p).homEquiv _ _) (canonicalPullbackMap k p n)).app U
      (wedgeSection (X.relativeDifferentials k) U (fun l ↦ (X.universalDerivation k).d (x l)))) = _
  rw [canonicalPullbackMap_adjunct_app_wedge_d, wedgeSection_restrict]
  exact congrArg (wedgeSection (Z.relativeDifferentials k) V)
    (funext fun l ↦ ((Z.universalDerivation k).d_map (homOfLE h).op (p.app U (x l))).symm)

private theorem affine_epi_of_top_generator (R : CommRingCat.{u}) [Algebra k R]
    {n : ℕ} {M : (Spec R).Modules} (f : M ⟶ forms k (Spec R) n) (x : Fin n → R)
    (gen : ∀ w : ⋀[R]^n Ω[R⁄k], ∃ r : R, r • exteriorPower.ιMulti R n (D k R ∘ x) = w)
    (h : ∃ v, f.app ⊤ v =
      wedgeSection ((Spec R).relativeDifferentials k) ⊤
        (fun l ↦ ((Spec R).universalDerivation k).d ((Scheme.ΓSpecIso R).inv (x l)))) :
    Epi f := by
  obtain ⟨v, hv⟩ := h
  rw [← affineCanonicalSectionsIso_hom_wedge_d] at hv
  constructor
  intro N g h he
  rw [← cancel_epi (affineCanonicalSheafIso k R n).hom]
  apply tilde_hom_ext
  intro w
  change g.app ⊤ ((affineCanonicalSectionsIso k R n).hom w) =
    h.app ⊤ ((affineCanonicalSectionsIso k R n).hom w)
  obtain ⟨r, hr⟩ := gen w
  let z := exteriorPower.ιMulti R n (D k R ∘ x)
  change r • z = w at hr
  have hv' : f.app ⊤ v = (affineCanonicalSectionsIso k R n).hom z := hv
  have hvv : (moduleSpecΓFunctor.map g) ((affineCanonicalSectionsIso k R n).hom z) =
      (moduleSpecΓFunctor.map h) ((affineCanonicalSectionsIso k R n).hom z) := by
    rw [← hv']
    exact congrArg (fun t ↦ Scheme.Modules.Hom.app t ⊤ v) he
  change (moduleSpecΓFunctor.map g) ((affineCanonicalSectionsIso k R n).hom w) =
    (moduleSpecΓFunctor.map h) ((affineCanonicalSectionsIso k R n).hom w)
  rw [← hr, _root_.map_smul, _root_.map_smul, _root_.map_smul, hvv]

private theorem append_map {A B : Type*} {n m : ℕ} (f : A → B) (x : Fin n → A) (y : Fin m → A) :
    (fun i ↦ f (Fin.append x y i)) =
      Fin.append (fun i ↦ f (x i)) (fun j ↦ f (y j)) := by
  funext i
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i <;> simp

variable (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]

theorem productFormsMap_pullback_epi
    (U : X.Opens) (T : Y.Opens) [Algebra k Γ(X,U)] [Algebra k Γ(Y,T)]
    (n m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X,U)]
    [Algebra.IsStandardSmoothOfRelativeDimension m k Γ(Y,T)]
    (j : Spec (.of (Γ(X,U) ⊗[k] Γ(Y,T))) ⟶ Z)
    [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (V : Z.Opens) (hp : V ≤ p ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ T) (hj : ⊤ ≤ j ⁻¹ᵁ V)
    (hx : ∀ x, j.appLE V ⊤ hj (p.appLE U V hp x) =
      (Scheme.ΓSpecIso _).inv (x ⊗ₜ[k] (1 : Γ(Y,T))))
    (hy : ∀ y, j.appLE V ⊤ hj (q.appLE T V hq y) =
      (Scheme.ΓSpecIso _).inv ((1 : Γ(X,U)) ⊗ₜ[k] y)) :
    Epi ((Scheme.Modules.pullback j).map (productFormsMap k p q n m)) := by
  let R := CommRingCat.of (Γ(X,U) ⊗[k] Γ(Y,T))
  have := isIso_canonicalPullbackMap_of_isOpenImmersion k j (n+m)
  rw [← epi_comp_iff_of_isIso _ (canonicalPullbackMap k j (n+m))]
  obtain ⟨x, y, hgen⟩ := product_top_forms k Γ(X,U) Γ(Y,T) n m
  let a : Fin (n+m) → R := Fin.append (fun i ↦ x i ⊗ₜ[k] 1) (fun i ↦ 1 ⊗ₜ[k] y i)
  refine affine_epi_of_top_generator k R _ a ?_ ?_
  · simp only [Function.comp_def, a, append_map]
    exact hgen
  obtain ⟨v, hv⟩ := productFormsMap_wedge_mem_range k p q U T V hp hq x y
  let b := Fin.append (fun i ↦ p.appLE U V hp (x i)) (fun i ↦ q.appLE T V hq (y i))
  refine ⟨j.pullbackSectionsLE _ V ⊤ hj v, ?_⟩
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_naturality, hv]
  have hb : ∀ i, j.appLE V ⊤ hj (b i) = (Scheme.ΓSpecIso R).inv (a i) := by
    intro i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i <;> simp [a, b, hx, hy, R]
  have h := canonicalPullbackMap_app_wedge k j V ⊤ hj b
  simp_rw [hb] at h
  simp only [b, append_map] at h
  exact h

end DKInequality
