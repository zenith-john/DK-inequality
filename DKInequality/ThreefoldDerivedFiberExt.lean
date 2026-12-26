module

public import DKInequality.ThreefoldDerivedKoszul
public import DKInequality.ThreefoldDerivedRanks

/-! Self-Ext dimensions of a complete intersection fiber from a two-term ideal resolution. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X : Scheme.{0}} [HasExt.{1} X.Modules] (k : Type) [Field k] [Linear k X.Modules]
  {S : ShortComplex X.Modules} (hS : S.ShortExact) (M : X.Modules)

omit [Linear k X.Modules] in
theorem ext_zero_precomp {A B : X.Modules} (f : A ⟶ B) (h : ∀ g : B ⟶ M, f ≫ g = 0)
    (z : Ext.{1} B M 0) : (Ext.mk₀ f).comp z (zero_add 0) = 0 := by
  rw [← Ext.mk₀_homEquiv₀_apply z, Ext.mk₀_comp_mk₀, h, Ext.mk₀_zero]

/-- When the first arrow is annihilated by every map into M, all maps
out of the middle term descend to the quotient. -/
def extZeroQuotient (h : ∀ g : S.X₂ ⟶ M, S.f ≫ g = 0) (hs : S.ShortExact) :
    Ext.{1} S.X₃ M 0 ≃ₗ[k] Ext.{1} S.X₂ M 0 := by
  have := hs.epi_g
  refine LinearEquiv.ofBijective ((Ext.mk₀ S.g).precompOfLinear k M (zero_add 0))
    ⟨Ext.precomp_mk₀_injective_of_epi M S.g, fun z ↦ ?_⟩
  exact Ext.contravariant_sequence_exact₂ hs M z (ext_zero_precomp M S.f h z)

/-- Dimension shifting when the middle term is acyclic in positive
degrees and the preceding map is zero in degree zero. -/
def extSuccQuotient (h : ∀ g : S.X₂ ⟶ M, S.f ≫ g = 0) (hs : S.ShortExact)
    (hM : ∀ n : ℕ, Subsingleton (Ext.{1} S.X₂ M (n + 1))) (n : ℕ) :
    Ext.{1} S.X₁ M n ≃ₗ[k] Ext.{1} S.X₃ M (n + 1) := by
  let l := hs.extClass.precompOfLinear k M (Nat.add_comm 1 n)
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hs M z (Nat.add_comm 1 n) hz
    cases n with
    | zero => exact ext_zero_precomp M S.f h v
    | succ n =>
      have := hM n
      rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro t
    have := hM n
    exact Ext.contravariant_sequence_exact₃ hs M t (Subsingleton.elim _ _) (Nat.add_comm 1 n)

omit [HasExt.{1} X.Modules] in
include hS in
/-- The restriction of every global map to the kernel is zero if the
quotient map spans the space of maps to the quotient. -/
theorem precomp_zero_of_one (h : Module.finrank k (S.X₂ ⟶ S.X₃) = 1)
    (g : S.X₂ ⟶ S.X₃) : S.f ≫ g = 0 := by
  have := hS.epi_g
  have hn : S.g ≠ 0 := by
    intro he
    obtain ⟨z, hz, _⟩ := finrank_eq_one_iff'.mp h
    exact hz ((IsZero.of_epi_eq_zero S.g he).eq_of_tgt z 0)
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hn g
  rw [Linear.comp_smul, S.zero, smul_zero]

def homBiprodEquiv (A : X.Modules) :
    (A ⊞ A ⟶ M) ≃ₗ[k] (A ⟶ M) × (A ⟶ M) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun z := biprod.desc z.1 z.2
  left_inv f := by apply biprod.hom_ext' <;> simp
  right_inv z := by simp
  map_add' f g := by simp
  map_smul' c f := by simp

include hS in
/-- The self-Ext dimensions are 1, 2 and 1 in degrees zero, one and
two, with no higher groups, when both differentials of the two-element
Koszul resolution vanish against the coefficient sheaf. -/
theorem positiveExtRanks_of_koszul {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (eA : S.X₁ ≅ T.X₂) (eB : S.X₂ ≅ S.X₁ ⊞ S.X₁) (eI : S.X₃ ≅ T.X₁)
    (h : ∀ g : S.X₂ ⟶ T.X₃, S.f ≫ g = 0)
    (h₀ : Module.finrank k (T.X₂ ⟶ T.X₃) = 1)
    (hM : ∀ n : ℕ, Subsingleton (Ext.{1} T.X₂ T.X₃ (n + 1))) :
    PositiveExtRanks k T.X₃ T.X₃ 2 1 0 := by
  have ha (n : ℕ) : Subsingleton (Ext.{1} S.X₁ T.X₃ (n + 1)) := by
    have := hM n
    exact (extFirstIso k eA.symm T.X₃ (n + 1)).injective.subsingleton
  have hb (n : ℕ) : Subsingleton (Ext.{1} S.X₂ T.X₃ (n + 1)) := by
    have := ha n
    have : Subsingleton (Ext.{1} (S.X₁ ⊞ S.X₁) T.X₃ (n + 1)) :=
      ⟨fun _ _ ↦ Ext.biprod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    exact (extFirstIso k eB.symm T.X₃ (n + 1)).injective.subsingleton
  let shift (n : ℕ) := (extSuccQuotient k T.X₃ (precomp_zero_of_one k hT h₀) hT hM n).symm.trans
    (extFirstIso k eI T.X₃ n)
  let shiftTwo (n : ℕ) := (shift (n + 1)).trans (extSuccQuotient k T.X₃ h hS hb n).symm
  have hf : Module.finrank k (S.X₁ ⟶ T.X₃) = 1 :=
    (Linear.homCongr k eA (Iso.refl T.X₃)).finrank_eq.trans h₀
  have : Module.Finite k (S.X₁ ⟶ T.X₃) := Module.finite_of_finrank_eq_succ hf
  have h₁ : Module.finrank k (Ext.{1} T.X₃ T.X₃ 1) = 2 := by
    let e := (((shift 0).trans (extZeroQuotient k T.X₃ h hS)).trans
      (Ext.linearEquiv₀ (R := k))).trans ((Linear.homCongr k eB (Iso.refl T.X₃)).trans
      (homBiprodEquiv k T.X₃ S.X₁))
    exact e.finrank_eq.trans (by rw [Module.finrank_prod, hf])
  have h₂ : Module.finrank k (Ext.{1} T.X₃ T.X₃ 2) = 1 :=
    ((shiftTwo 0).trans (Ext.linearEquiv₀ (R := k))).finrank_eq.trans hf
  have hv (n : ℕ) : Subsingleton (Ext.{1} T.X₃ T.X₃ (n + 3)) := by
    have := ha n
    exact (shiftTwo (n + 1)).injective.subsingleton
  refine ⟨?_, h₁, h₂, ?_, ?_⟩
  · intro n hn
    match n with
    | 0 => omega
    | 1 => exact Module.finite_of_finrank_eq_succ h₁
    | 2 => exact Module.finite_of_finrank_eq_succ h₂
    | n + 3 =>
      have := hv n
      infer_instance
  · have := hv 0
    exact Module.finrank_zero_of_subsingleton
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [Nat.add_comm]
    exact hv m

end DKInequality.CoherentDerived