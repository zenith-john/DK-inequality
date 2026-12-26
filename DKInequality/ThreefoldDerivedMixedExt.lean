module

public import DKInequality.ThreefoldDerivedFiber

/-! Ext from a fiber to a sheaf with the same local cohomology as the structure sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X : Scheme.{0}} {A B I F M : X.Modules}

/-- The signed transpose for the two differentials of a length-two Koszul complex. -/
structure KoszulBasisPair (f : A ⟶ B) (d : B ⟶ A) where
  turn : (A ⟶ B) → (B ⟶ A)
  surj : Function.Surjective turn
  dot : ∀ u, f ≫ turn u = u ≫ d
  mul : ∀ r : A ⟶ A, turn (r ≫ f) = -(d ≫ r)

/-- A two-term basis and the two signed row identities give the transpose. -/
def KoszulBasisPair.ofBasis (f : A ⟶ B) (d : B ⟶ A)
    (p q : B ⟶ A) (i j : A ⟶ B)
    (hip : i ≫ p = 𝟙 A) (hiq : i ≫ q = 0)
    (hjp : j ≫ p = 0) (hjq : j ≫ q = 𝟙 A)
    (hs : p ≫ i + q ≫ j = 𝟙 B)
    (hd : d = q ≫ f ≫ p - p ≫ f ≫ q)
    (hc : ∀ u v : A ⟶ A, u ≫ v = v ≫ u) :
    KoszulBasisPair f d where
  turn u := p ≫ u ≫ q - q ≫ u ≫ p
  surj v := by
    refine ⟨i ≫ v ≫ j - j ≫ v ≫ i, ?_⟩
    simp only [Preadditive.sub_comp, Category.assoc, hip, hiq, hjp, hjq, Category.comp_id,
      comp_zero, sub_zero, zero_sub, Preadditive.comp_neg, sub_neg_eq_add]
    rw [← Category.assoc, ← Category.assoc q, ← Preadditive.add_comp, hs, Category.id_comp]
  dot u := by
    rw [hd, Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, ← Category.assoc f,
      hc (f ≫ p), hc (f ≫ q), Category.assoc, Category.assoc]
  mul r := by
    rw [hd, Preadditive.sub_comp, neg_sub, Category.assoc q, Category.assoc p,
      Category.assoc r, Category.assoc r, hc r (f ≫ q), hc r (f ≫ p)]

/-- Endomorphisms of the unit commute, by restriction to sections. -/
theorem unit_end_comm (X : Scheme.{0}) :
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ u v : O ⟶ O, u ≫ v = v ≫ u := by
  intro O u v
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  let r : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U) := (u.val.app (.op U)).hom
  let s : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U) := (v.val.app (.op U)).hom
  change s (r t) = r (s t)
  have hm (w : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U)) (a : Γ(X, U)) : w a = a * w 1 := by
    simpa only [smul_eq_mul, mul_one] using w.map_smul a (1 : Γ(X, U))
  rw [hm s (r t), hm r (s t), hm s t, hm r t]
  ring

theorem end_comm_of_unit_iso (e : A ≅ (show X.Modules from SheafOfModules.unit X.ringCatSheaf))
    (u v : A ⟶ A) : u ≫ v = v ≫ u := by
  have h := unit_end_comm X (e.inv ≫ u ≫ e.hom) (e.inv ≫ v ≫ e.hom)
  apply (cancel_mono e.hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] using h

variable {f : A ⟶ B} {g : B ⟶ I} {i : I ⟶ A} {q : A ⟶ F}
    {hfg : f ≫ g = 0} {hiq : i ≫ q = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hT : (ShortComplex.mk i q hiq).ShortExact)
    (D : KoszulBasisPair f (g ≫ i))
    (c : A ⟶ M) (hc : Function.Bijective (fun r : A ⟶ A ↦ r ≫ c))
    (e : B ≅ A ⊞ A)

include e in
/-- A map from a rank-two free module lifts through a map surjective on sections. -/
theorem lift_biprod (h : Function.Surjective (fun r : A ⟶ A ↦ r ≫ c))
    (v : B ⟶ M) : ∃ u : B ⟶ A, u ≫ c = v := by
  obtain ⟨x, hx⟩ := h (biprod.inl ≫ e.inv ≫ v)
  obtain ⟨y, hy⟩ := h (biprod.inr ≫ e.inv ≫ v)
  refine ⟨e.hom ≫ biprod.desc x y, ?_⟩
  rw [Category.assoc, ← cancel_epi e.inv, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · simpa only [biprod.inl_desc_assoc] using hx
  · simpa only [biprod.inr_desc_assoc] using hy

include hS hT D hc e in
/-- Exactness of the dual Koszul complex in the middle. -/
theorem koszul_hom_lift (z : I ⟶ M) : ∃ w : A ⟶ M, i ≫ w = z := by
  have : Mono f := hS.mono_f
  have : Epi g := hS.epi_g
  have : Mono i := hT.mono_f
  obtain ⟨v, hv⟩ := lift_biprod c e hc.surjective (g ≫ z)
  obtain ⟨u, rfl⟩ := D.surj v
  have hu : u ≫ g = 0 := by
    apply (cancel_mono i).mp
    rw [Category.assoc, ← D.dot, zero_comp]
    apply hc.injective
    change (f ≫ D.turn u) ≫ c = 0 ≫ c
    rw [Category.assoc, hv, ← Category.assoc, hfg, zero_comp, zero_comp]
  obtain ⟨r, hr⟩ := hS.exact.lift' u hu
  change r ≫ f = u at hr
  rw [← hr, D.mul, Preadditive.neg_comp, Category.assoc, Category.assoc] at hv
  refine ⟨-(r ≫ c), (cancel_epi g).mp ?_⟩
  rw [Preadditive.comp_neg, Preadditive.comp_neg]
  exact hv

variable [HasExt.{1} X.Modules] (k : Type) [Field k] [Linear k X.Modules]

include hS in
/-- An acyclic rank-one term makes the sections of the quotient lift. -/
theorem koszul_sections_lift (h : Subsingleton (Ext.{1} A A 1)) (v : A ⟶ I) :
    ∃ u : A ⟶ B, u ≫ g = v := by
  obtain ⟨r, hr⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ v) (zero_add 1)
    (Subsingleton.elim _ _)
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective A B).surjective r
  rw [Ext.mk₀_comp_mk₀] at hr
  exact ⟨u, (Ext.mk₀_bijective A I).injective hr⟩

include hS hT D hc e in
/-- The boundary of a section vanishes exactly when the section vanishes
on the fiber. This identifies the top cohomology of the dual complex. -/
theorem koszul_boundary_zero_iff (h : Subsingleton (Ext.{1} A A 1)) (r : A ⟶ A) :
    hS.extClass.comp (Ext.mk₀ (r ≫ c)) (add_zero 1) = 0 ↔ r ≫ q = 0 := by
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ (r ≫ c)) (add_zero 1) hz
    obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective B M).surjective w
    rw [Ext.mk₀_comp_mk₀] at hw
    have hv : f ≫ v = r ≫ c := (Ext.mk₀_bijective A M).injective hw
    obtain ⟨w, rfl⟩ := lift_biprod c e hc.surjective v
    obtain ⟨u, rfl⟩ := D.surj w
    rw [← Category.assoc, D.dot] at hv
    have he : u ≫ g ≫ i = r := hc.injective hv
    rw [← he, Category.assoc, Category.assoc, hiq, comp_zero, comp_zero]
  · intro hz
    have : Mono i := hT.mono_f
    obtain ⟨w, hw⟩ := hT.exact.lift' r hz
    obtain ⟨u, rfl⟩ := koszul_sections_lift hS h w
    change (u ≫ g) ≫ i = r at hw
    rw [← hw, Category.assoc u g i, ← D.dot, Category.assoc,
      ← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _

include hS hT D hc e in
theorem koszul_boundary_rank (h : Subsingleton (Ext.{1} A A 1))
    (hb : Subsingleton (Ext.{1} B M 1)) (h₀ : Module.finrank k (A ⟶ F) = 1) :
    Module.finrank k (Ext.{1} I M 1) = 1 := by
  have : Epi q := hT.epi_g
  have hq : q ≠ 0 := by
    intro he
    obtain ⟨z, hz, _⟩ := finrank_eq_one_iff'.mp h₀
    exact hz ((IsZero.of_epi_eq_zero q he).eq_of_tgt z 0)
  let δ := fun r : A ⟶ A ↦ hS.extClass.comp (Ext.mk₀ (r ≫ c)) (add_zero 1)
  have hd (r : A ⟶ A) : δ r = 0 ↔ r ≫ q = 0 :=
    koszul_boundary_zero_iff hS hT D c hc e h r
  refine finrank_eq_one_iff'.mpr ⟨δ (𝟙 A), fun h ↦ hq (by simpa using (hd _).mp h), ?_⟩
  intro z
  obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ hS M z (Subsingleton.elim _ _) (add_zero 1)
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective A M).surjective t
  obtain ⟨r, rfl⟩ := hc.surjective v
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h₀ hq (r ≫ q)
  have hz : δ (a • 𝟙 A - r) = 0 :=
    (hd _).mpr (by rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, ha, sub_self])
  refine ⟨a, ?_⟩
  change δ r = z at ht
  rw [← ht]
  unfold δ at *
  rw [Preadditive.sub_comp, Linear.smul_comp, Ext.mk₀_sub, Ext.mk₀_smul, sub_eq_add_neg,
    Ext.comp_add, Ext.comp_neg, Ext.comp_smul, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

/-- Dimension shifting in strictly positive degrees. -/
def extShiftPositive {S : ShortComplex X.Modules} (hs : S.ShortExact)
    (M : X.Modules) (h : ∀ n : ℕ, Subsingleton (Ext.{1} S.X₂ M (n + 1))) (n : ℕ) :
    Ext.{1} S.X₁ M (n + 1) ≃ₗ[k] Ext.{1} S.X₃ M (n + 2) := by
  let l := hs.extClass.precompOfLinear k M (Nat.add_comm 1 (n + 1))
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero l).mpr fun t ht ↦ ?_
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hs M t (Nat.add_comm 1 (n + 1)) ht
    have := h n
    rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro t
    have := h (n + 1)
    exact Ext.contravariant_sequence_exact₃ hs M t (Subsingleton.elim _ _) (Nat.add_comm 1 (n + 1))

include hS hT D hc e in
/-- With coefficients acyclic and generated on sections by one copy
of the structure sheaf, only degree two survives, of dimension one. -/
theorem koszul_mixed_ranks (h : Subsingleton (Ext.{1} A A 1))
    (ha : ∀ n : ℕ, Subsingleton (Ext.{1} A M (n + 1)))
    (h₀ : Module.finrank k (A ⟶ F) = 1) :
    PositiveExtRanks k F M 0 1 0 := by
  have hb (n : ℕ) : Subsingleton (Ext.{1} B M (n + 1)) := by
    have := ha n
    have : Subsingleton (Ext.{1} (A ⊞ A) M (n + 1)) :=
      ⟨fun _ _ ↦ Ext.biprod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    exact (extFirstIso k e.symm M (n + 1)).injective.subsingleton
  have h₁ : Subsingleton (Ext.{1} F M 1) := by
    have := ha 0
    suffices ∀ z : Ext.{1} F M 1, z = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
    intro z
    obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ hT M z (Subsingleton.elim _ _) (add_zero 1)
    obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective I M).surjective t
    obtain ⟨w, rfl⟩ := koszul_hom_lift hS hT D c hc e v
    rw [← ht, ← Ext.mk₀_comp_mk₀]
    exact hT.extClass_comp_assoc _
  let shift := extShiftPositive k hT M ha
  have h₂ : Module.finrank k (Ext.{1} F M 2) = 1 :=
    (shift 0).symm.finrank_eq.trans (koszul_boundary_rank hS hT D c hc e k h (hb 0) h₀)
  have hv (n : ℕ) : Subsingleton (Ext.{1} F M (n + 3)) := by
    have := ha n
    exact ((shift (n + 1)).symm.trans (extShiftPositive k hS M hb n).symm).injective.subsingleton
  refine ⟨?_, Module.finrank_zero_of_subsingleton, h₂, ?_, ?_⟩
  · intro n hn
    match n with
    | 0 => omega
    | 1 => infer_instance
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

namespace DKInequality.ThreefoldKoszul
open Polynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type) [Field k]

local notation "A" => k[X][X]
local notation "J" => elementaryCenter (X : k[X])
local notation "Rone" => ModuleCat.of (A) (A)
local notation "P" => ModuleCat.of (A) ((A) × (A))

def inclusion : ModuleCat.of (A) J ⟶ Rone :=
  ModuleCat.ofHom (Submodule.subtype J)

variable {Y : Scheme.{0}} (K : ModuleCat.{0} k[X][X] ⥤ Y.Modules) [K.Additive]

/-- The signed transpose commutes with additive transport of the polynomial
presentation to a scheme when the rank-one term becomes the unit. -/
def mappedPair (e : K.obj Rone ≅
    (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf)) :
    CoherentDerived.KoszulBasisPair (K.map (relation k))
      (K.map (equation k) ≫ K.map (inclusion k)) := by
  let p : P ⟶ Rone := ModuleCat.ofHom (LinearMap.fst (A) (A) (A))
  let q : P ⟶ Rone := ModuleCat.ofHom (LinearMap.snd (A) (A) (A))
  let i : Rone ⟶ P := ModuleCat.ofHom (LinearMap.inl (A) (A) (A))
  let j : Rone ⟶ P := ModuleCat.ofHom (LinearMap.inr (A) (A) (A))
  have hip : i ≫ p = 𝟙 Rone := rfl
  have hiq : i ≫ q = 0 := rfl
  have hjp : j ≫ p = 0 := rfl
  have hjq : j ≫ q = 𝟙 Rone := rfl
  have hs : p ≫ i + q ≫ j = 𝟙 P := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change (u, (0 : A)) + (0, v) = (u,v)
    simp
  have hd : equation k ≫ inclusion k =
      q ≫ relation k ≫ p - p ≫ relation k ≫ q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change u * X + v * C X = v * C X - -(u * X)
    ring
  refine CoherentDerived.KoszulBasisPair.ofBasis _ _ (K.map p) (K.map q) (K.map i) (K.map j)
    ?_ ?_ ?_ ?_ ?_ ?_ (CoherentDerived.end_comm_of_unit_iso e)
  · rw [← K.map_comp, hip, K.map_id]
  · rw [← K.map_comp, hiq, K.map_zero]
  · rw [← K.map_comp, hjp, K.map_zero]
  · rw [← K.map_comp, hjq, K.map_id]
  · rw [← K.map_comp, ← K.map_comp, ← K.map_add, hs, K.map_id]
  · rw [← K.map_comp, hd, K.map_sub]
    simp only [K.map_comp]

end DKInequality.ThreefoldKoszul