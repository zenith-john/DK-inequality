module

public import DKInequality.ThreefoldBlowupPairingBase
public import DKInequality.ThreefoldElementaryEuler

/-! Euler pairing with a line supported on a Cartier divisor, in the first argument. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.CrossEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable (Y : SmoothProjectiveComplex 2) (D : SmoothProjectiveComplex 1)
    (i : D.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.toBase = D.toBase)
    (I : InvertibleSheaf Y.scheme) (hI : I.obj ≅ i.ker.sheaf)

local notation "P" => Scheme.Modules.pullback i
local notation "O" => 𝟙_ Y.scheme.Modules

private theorem add_right {A : ShortComplex Y.scheme.Modules}
    (hA : A.ShortExact) [A.X₁.IsFinitePresentation] [A.X₃.IsFinitePresentation]
    (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y M A.X₂ = sheafEuler Y M A.X₁ + sheafEuler Y M A.X₃ := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 2 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  exact (homEuler_triangle_right ℂ _ hA.singleTriangle_distinguished
    ((singleFunctor Y.scheme.Modules 0).obj M)
    (single_homFinite ℂ 2 (by decide) M A.X₁) (single_homFinite ℂ 2 (by decide) M A.X₃)).2

include hI in
private theorem restriction (M : FiniteLocallyFreeSheaf Y.scheme) :
    CartierRestriction.Extension (M.obj ⊗ I.obj) M.obj
      ((pushforward i).obj ((P).obj M.obj)) := by
  let A := (CoherentDerived.closedSequence i).map (tensorLeft M.obj)
  have hA : A.ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft M.obj (CoherentDerived.closedSequence_shortExact i)
  have h : CartierRestriction.Extension A.X₁ A.X₂ A.X₃ := ⟨A.f, A.g, A.zero, hA⟩
  exact h.transport ((tensorLeft M.obj).mapIso hI.symm)
    (ρ_ M.obj) (CoherentDerived.tensorClosedIso i M)

private theorem cancel_twist (L : InvertibleSheaf Y.scheme)
    (M : FiniteLocallyFreeSheaf Y.scheme) :
    sheafEuler Y (L.tensorProduct I).obj (M.obj ⊗ I.obj) = sheafEuler Y L.obj M.obj := by
  have : SheafOfModules.isInvertible Y.scheme I.obj := I.property
  have : (M.obj ⊗ I.obj).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := M.obj) (N := I.obj)
  let A := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj (L.tensorProduct I)
  let B := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have he : LineBundleClass.mk ((L.tensorProduct I).dual.tensorProduct I) =
      LineBundleClass.mk L.dual := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv, mul_assoc,
      inv_mul_cancel, mul_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  have hA : A.dual.obj = (L.tensorProduct I).dual.obj := by
    rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]
    rfl
  have hB : B.dual.obj = L.dual.obj := by
    rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]
    rfl
  refine (bundle_sheafEuler Y A _).trans (Eq.trans ?_ (bundle_sheafEuler Y B _).symm)
  rw [hA, hB]
  exact eulerCharBelow_congr ℂ
    ((tensorLeft _).mapIso (β_ M.obj I.obj) ≪≫ (α_ _ _ _).symm ≪≫
      (tensorRight M.obj).mapIso (((L.tensorProduct I).dual.tensorProductObjIso I).symm ≪≫ e)) 3

include hi hI in
/-- Restricting the first argument of the Euler pairing to a Cartier divisor
costs a minus sign and a twist by the conormal line. -/
theorem divisor_left (L : InvertibleSheaf Y.scheme) (M : FiniteLocallyFreeSheaf Y.scheme) :
    sheafEuler Y ((pushforward i).obj ((P).obj L.obj)) M.obj =
      -sheafEuler D ((P).obj (L.tensorProduct I).obj) ((P).obj M.obj) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have : SheafOfModules.isInvertible Y.scheme I.obj := I.property
  have : SheafOfModules.isInvertible Y.scheme (L.tensorProduct I).obj :=
    (L.tensorProduct I).property
  have : (M.obj ⊗ I.obj).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := M.obj) (N := I.obj)
  let A := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj (L.tensorProduct I)
  have hA : CartierRestriction.Extension (L.tensorProduct I).obj L.obj
      ((pushforward i).obj ((P).obj L.obj)) :=
    (restriction Y D i I hI ((InvertibleSheaf.toFiniteLocallyFree _).obj L)).transport
      (L.tensorProductObjIso I).symm (Iso.refl _) (Iso.refl _)
  obtain ⟨f,g,w,h⟩ := hA
  obtain ⟨f',g',w',h'⟩ := restriction Y D i I hI M
  have h₁ : sheafEuler Y L.obj M.obj =
      sheafEuler Y (L.tensorProduct I).obj M.obj +
      sheafEuler Y ((pushforward i).obj ((P).obj L.obj)) M.obj :=
    sheafEuler_add_left Y (by decide) h _
  have h₂ : sheafEuler Y (L.tensorProduct I).obj M.obj =
      sheafEuler Y (L.tensorProduct I).obj (M.obj ⊗ I.obj) +
      sheafEuler D ((P).obj (L.tensorProduct I).obj) ((P).obj M.obj) :=
    (add_right Y h' (L.tensorProduct I).obj).trans
      (congrArg (_ + ·) (sheafEuler_restrict Y D i hi A _))
  rw [cancel_twist Y I L M] at h₂
  omega

theorem free_pair (M : FiniteLocallyFreeSheaf Y.scheme) :
    sheafEuler Y ((O) ⊞ (O)) M.obj = 2 * sheafEuler Y (O) M.obj := by
  rw [two_mul]
  exact sheafEuler_add_left Y (by decide)
    (ShortComplex.Splitting.ofHasBinaryBiproduct (O) (O)).shortExact M.obj

end DKInequality.CrossEuler
