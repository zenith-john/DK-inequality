module

public import DKInequality.AbelianTopDefinitions
public import DKInequality.AbelianPolarizations
import DKInequality.FourfoldProductVertexNonempty
import DKInequality.FourfoldEllipticPencil
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The six projections for top cohomology induction on the actual abelian base. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.AbelianTop

open ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => Spec (CommRingCat.of ℂ)
private abbrev E₂ := (baseEllipticCurve.prod baseEllipticCurve)
private abbrev E₃ := threefoldAbelianBase

/-- Disjoint horizontal sections of the Weierstrass pencil produce arbitrary
finite sets of distinct complex points, including on the fixed cubic. -/
theorem elliptic_manySections : ManySections baseEllipticCurve.toOver.hom := by
  intro r
  let Z (j : Fin (r + 1)) := (sectionZeroIdeal _ (ellipticHorizontalSection (j.val : ℂ))).support
  have hn (j : Fin (r + 1)) : ((Z j : Set baseEllipticCurve.toScheme)).Nonempty := by
    unfold Z
    rw [← Scheme.IdealSheafData.range_subschemeι]
    have := ellipticHorizontalZeroScheme_nonempty (j.val : ℂ)
    exact Set.range_nonempty _
  choose i h hi using fun j ↦
    (Z j).isClosed.isLocallyClosed.exists_rationalPoint_mem baseEllipticCurve.toOver.hom (hn j)
  refine ⟨i, fun j ↦ isClosedImmersion_of_comp_eq_id _ _ (h j), h, ?_⟩
  intro a b hab
  have hne : (a.val : ℂ) ≠ (b.val : ℂ) :=
    fun he ↦ hab (Fin.ext (Nat.cast_injective he))
  have hd := ellipticHorizontalSection_disjoint hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ), Subsingleton.elim y (IsLocalRing.closedPoint ℂ)] at hy
  exact Set.disjoint_left.mp hd (hi a) (hy ▸ hi b)

variable {X Y S : Scheme}

/-- Disjoint sections remain disjoint after base change and an isomorphism
of the total space. -/
theorem ManySections.baseChangeIso {Z : Scheme} {q : Y ⟶ S} [IsSeparated q]
    (h : ManySections q) (p : X ⟶ S) (e : Z ≅ pullback p q) :
    ManySections (e.hom ≫ pullback.fst p q) := by
  intro r
  obtain ⟨i, _, hi, hd⟩ := h r
  let s (j : Fin (r+1)) := pullback.lift (𝟙 X) (p ≫ i j)
    (show 𝟙 X ≫ p = (p ≫ i j) ≫ q by rw [Category.assoc, hi j, Category.id_comp, Category.comp_id])
  let t := fun j ↦ s j ≫ e.inv
  have hf (j) : t j ≫ e.hom ≫ pullback.fst p q = 𝟙 X := by simp [t, s]
  have hs (j) : t j ≫ e.hom ≫ pullback.snd p q = p ≫ i j := by simp [t, s]
  refine ⟨t, fun j ↦ (t j).isClosedImmersion_of_comp_eq_id (hf j), hf, ?_⟩
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  apply Set.disjoint_left.mp (hd hab) (Set.mem_range_self (p x))
  refine ⟨p y, ?_⟩
  have he := congrArg (e.hom ≫ pullback.snd p q) hy
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hs, hs] at he
  exact he

/-- Adding a last elliptic factor gives a projection with disjoint sections. -/
theorem product_manySections (A : AbelianVariety ℂ) :
    ∃ p : (A.prod baseEllipticCurve).toScheme ⟶ A.toScheme, ManySections p :=
  ⟨_, elliptic_manySections.baseChangeIso A.toOver.hom (eqToIso (AbelianVariety.prod_toScheme A baseEllipticCurve))⟩

/-- Reassociate the factors to treat the particular parenthesization of the
product in the definition of the sixfold. -/
theorem nested_product_manySections (A B : AbelianVariety ℂ) :
    ∃ p : (A.prod (B.prod baseEllipticCurve)).toScheme ⟶ (A.prod B).toScheme, ManySections p := by
  let e : (A.prod (B.prod baseEllipticCurve)).toOver ≅ (A.prod B).toOver ⊗ baseEllipticCurve.toOver :=
    eqToIso (AbelianVariety.prod_toOver A (B.prod baseEllipticCurve)) ≪≫
      eqToIso (congrArg (fun T ↦ A.toOver ⊗ T) (AbelianVariety.prod_toOver B baseEllipticCurve)) ≪≫
      (α_ A.toOver B.toOver baseEllipticCurve.toOver).symm ≪≫
      eqToIso (congrArg (fun T ↦ T ⊗ baseEllipticCurve.toOver) (AbelianVariety.prod_toOver A B).symm)
  let f : (A.prod (B.prod baseEllipticCurve)).toScheme ≅ pullback (A.prod B).toOver.hom baseEllipticCurve.toOver.hom :=
    (Over.forget K).mapIso e
  exact ⟨_, elliptic_manySections.baseChangeIso (A.prod B).toOver.hom f⟩

/-- The cohomological induction step used only for the six named projections. -/
def ComplexStep : Prop :=
  ∀ {X Y : Scheme} [Y.Over K] [Y.IsProjectiveOver ℂ], 0 < topologicalKrullDim Y →
    ∀ p : Y ⟶ X, ManySections p → ∀ {n : ℕ}, Nonvanishing X n → Nonvanishing Y (n + 1)

private theorem add_factor (h : ComplexStep) {A B : AbelianVariety ℂ}
    (hb : @Scheme.IsProjectiveOver ℂ _ B.toScheme (abelianVarietyOver B))
    (hd : 0 < B.dim) (hp : ∃ p : B.toScheme ⟶ A.toScheme, ManySections p)
    {n : ℕ} (hn : Nonvanishing A.toScheme n) : Nonvanishing B.toScheme (n + 1) := by
  let _ : B.toScheme.Over K := abelianVarietyOver B
  obtain ⟨p, hp⟩ := hp
  exact h hd p hp hn

/-- The actual chain of increasing products, beginning at a single complex point. -/
theorem sixfold_nonvanishing_of_succ (h : ComplexStep)
    (h₀ : ∀ (X : Scheme) [Nonempty X], Nonvanishing X 0) :
    Nonvanishing fourfoldAbelianBase.toScheme 6 := by
  let _ : baseEllipticCurve.toScheme.Over K := abelianVarietyOver baseEllipticCurve
  have : baseEllipticCurve.toScheme.IsProjectiveOver ℂ := baseEllipticCurve_projective
  have hp₂ := abelianVariety_prod_projective baseEllipticCurve baseEllipticCurve baseEllipticCurve_projective baseEllipticCurve_projective
  have hp₄ := abelianVariety_prod_projective E₃ baseEllipticCurve threefoldAbelianBase_projective baseEllipticCurve_projective
  have hp₅ := abelianVariety_prod_projective E₃ E₂ threefoldAbelianBase_projective hp₂
  have h₁ : Nonvanishing baseEllipticCurve.toScheme 1 :=
    h (show 0 < baseEllipticCurve.dim by rw [baseEllipticCurve_dim]; norm_num)
      baseEllipticCurve.toOver.hom elliptic_manySections (h₀ K)
  have h₂ : Nonvanishing E₂.toScheme 2 :=
    add_factor h hp₂ (by rw [AbelianVariety.dim_prod, baseEllipticCurve_dim]; norm_num)
      (product_manySections baseEllipticCurve) h₁
  have h₃ : Nonvanishing E₃.toScheme 3 :=
    add_factor h threefoldAbelianBase_projective (by rw [threefoldAbelianBase_dim]; norm_num)
      (product_manySections E₂) h₂
  have h₄ : Nonvanishing (E₃.prod baseEllipticCurve).toScheme 4 :=
    add_factor h hp₄ (by rw [AbelianVariety.dim_prod, threefoldAbelianBase_dim, baseEllipticCurve_dim]
                         norm_num) (product_manySections E₃) h₃
  have h₅ : Nonvanishing (E₃.prod E₂).toScheme 5 :=
    add_factor h hp₅ (by rw [AbelianVariety.dim_prod, threefoldAbelianBase_dim,
                           AbelianVariety.dim_prod, baseEllipticCurve_dim]; norm_num)
      (nested_product_manySections E₃ baseEllipticCurve) h₄
  exact add_factor h fourfoldAbelianBase_projective (by rw [fourfoldAbelianBase_dim]; norm_num)
    (nested_product_manySections E₃ E₂) h₅

end DKInequality.AbelianTop
