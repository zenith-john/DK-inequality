module

public import DKInequality.FourfoldRuling
public import TauCeti.CategoryTheory.GrothendieckGroup.Presentation
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-! The Grothendieck group of vector bundles and the parity calculation on a ruling. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti TauCeti.AlgebraicGeometry MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Relations of all short exact sequences of finite locally free sheaves,
with exactness checked in the ambient sheaf category. -/
def bundleRelations (T : Scheme.{0}) :
    Set (FreeAddCommGroup (ObjectCode.{1} (FiniteLocallyFreeSheaf T))) :=
  {r | ∃ (A B C : FiniteLocallyFreeSheaf T) (S : ShortComplex T.Modules),
    S.ShortExact ∧ Nonempty (S.X₁ ≅ A.obj) ∧ Nonempty (S.X₂ ≅ B.obj) ∧
    Nonempty (S.X₃ ≅ C.obj) ∧ r = freeOf.{1} B - freeOf.{1} A - freeOf.{1} C}

abbrev BundleK₀ (T : Scheme.{0}) := PresentedK0 (bundleRelations T)

variable {T : Scheme.{0}}

def bundleClass (E : FiniteLocallyFreeSheaf T) : BundleK₀ T := PresentedK0.of E

theorem bundleClass_exact (A B C : FiniteLocallyFreeSheaf T) (S : ShortComplex T.Modules)
    (h : S.ShortExact) (a : S.X₁ ≅ A.obj) (b : S.X₂ ≅ B.obj) (c : S.X₃ ≅ C.obj) :
    bundleClass B = bundleClass A + bundleClass C := by
  have hr : freeOf.{1} B - freeOf.{1} A - freeOf.{1} C ∈ bundleRelations T :=
    ⟨A, B, C, S, h, ⟨a⟩, ⟨b⟩, ⟨c⟩, rfl⟩
  have eq := PresentedK0.mk_eq_zero_of_mem hr
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at eq
  simp only [PresentedK0.mk_freeOf] at eq
  exact eq

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem bundleClass_biprod (A C : FiniteLocallyFreeSheaf T) :
    bundleClass (A ⊞ C) = bundleClass A + bundleClass C :=
  bundleClass_exact _ _ _ _ (ShortComplex.Splitting.ofHasBinaryBiproduct A.obj C.obj).shortExact
    (Iso.refl _) ((Scheme.Modules.isFiniteLocallyFree T).ι.mapBiprod A C).symm (Iso.refl _)

namespace ProjectiveFourfold
variable [IsIntegral T] (p : T ⟶ Proj (projectiveGrading ℂ 1)) [Surjective p]

abbrev rulingNegative := (InvertibleSheaf.toFiniteLocallyFree T).obj (rulingLine p).dual

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- The square-zero relation, tensored with an arbitrary vector bundle. -/
theorem ruling_square_zero (E : FiniteLocallyFreeSheaf T) :
    let H := rulingNegative p
    bundleClass E - 2 • bundleClass (E ⊗ H) + bundleClass (E ⊗ (H ⊗ H)) = 0 := by
  let H := rulingNegative p
  obtain ⟨S, hS, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := ruling_exact_sequence p
  let F := tensorLeft E.obj
  have : E.obj.IsLocallyFree := E.property.1
  have : E.obj.IsFiniteType := by
    let M : SheafOfModules T.ringCatSheaf := E.obj
    have : M.IsFinitePresentation := E.property.2
    exact inferInstanceAs M.IsFiniteType
  have hs := Scheme.Modules.shortExact_map_tensorLeft E.obj hS
  have e : (S.map F).X₂ ≅ ((E ⊗ H) ⊞ (E ⊗ H)).obj :=
    F.mapIso b ≪≫ F.mapBiprod _ _ ≪≫
      ((Scheme.Modules.isFiniteLocallyFree T).ι.mapBiprod (E ⊗ H) (E ⊗ H)).symm
  have h := bundleClass_exact (E ⊗ (H ⊗ H)) ((E ⊗ H) ⊞ (E ⊗ H)) E (S.map F) hs
    (F.mapIso a) e (F.mapIso c ≪≫ ρ_ E.obj)
  rw [bundleClass_biprod] at h
  dsimp only
  rw [two_nsmul, h]
  abel

/-- The alternating class for the two line factors of the vertex normal
sequence is even. Its evaluation under any additive functional is even too. -/
theorem ruling_normal_even (D : FiniteLocallyFreeSheaf T) :
    let H := rulingNegative p
    ∃ v : BundleK₀ T, bundleClass (𝟙_ (FiniteLocallyFreeSheaf T)) -
      bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H)) = 2 • v := by
  let O := 𝟙_ (FiniteLocallyFreeSheaf T)
  let H := rulingNegative p
  refine ⟨bundleClass O - bundleClass H - bundleClass D + bundleClass (D ⊗ H), ?_⟩
  have h := ruling_square_zero p O
  have k := ruling_square_zero p D
  have hu (A : FiniteLocallyFreeSheaf T) : bundleClass (O ⊗ A) = bundleClass A :=
    PresentedK0.of_congr (λ_ A)
  dsimp only at h k ⊢
  rw [hu, hu] at h
  rw [← sub_eq_zero]
  convert congrArg₂ (· - ·) k h using 1 <;> abel

/-- In the self-intersection formula the other factors, including the two
classes in the Euler pairing, can be absorbed into an additive functional. -/
theorem ruling_normal_divisible (D : FiniteLocallyFreeSheaf T) (χ : BundleK₀ T →+ ℤ) :
    let H := rulingNegative p
    (2 : ℤ) ∣ χ (bundleClass (𝟙_ (FiniteLocallyFreeSheaf T)) -
      bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H))) := by
  obtain ⟨v, hv⟩ := ruling_normal_even p D
  dsimp only
  exact ⟨χ v, by rw [hv, map_nsmul, two_nsmul, two_mul]⟩

end ProjectiveFourfold
end DKInequality
