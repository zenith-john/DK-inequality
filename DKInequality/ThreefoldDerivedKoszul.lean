module

public import DKInequality.ThreefoldDerivedExcision
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! The Koszul presentation of the ideal of the origin and its flat pullbacks. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry Polynomial

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldKoszul

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- On an affine scheme the module associated to an ideal is the
corresponding ideal sheaf. -/
def idealIso {R : CommRingCat.{0}} (J : Ideal R) (I : (Spec R).IdealSheafData)
    (h : I = Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) :
    (tilde.functor R).obj (ModuleCat.of R J) ≅ I.sheaf := by
  let e := Scheme.ΓSpecIso R
  have he : I.sections ⊤ = J.map e.inv.hom := by
    rw [I.sections_eq_ideal ⟨⊤, isAffineOpen_top _⟩, h]
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    rfl
  let g : J →ₗ[R] Γ(I.sheaf, ⊤) :=
    { toFun := fun t ↦ I.sectionMk (e.inv t.val) (by rw [he]; exact Ideal.mem_map_of_mem _ t.property)
      map_add' := fun t u ↦ by
        apply I.sheafι_app_injective ⊤
        rw [map_add, I.sheafι_app_sectionMk, I.sheafι_app_sectionMk, I.sheafι_app_sectionMk]
        exact map_add e.inv.hom _ _
      map_smul' := fun r t ↦ by
        rw [RingHom.id_apply, Scheme.Modules.smul_Spec_def]
        have htop : (⊤ : (Spec R).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
        rw [htop, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
        apply I.sheafι_app_injective ⊤
        rw [Scheme.Modules.Hom.app_smul, I.sheafι_app_sectionMk, I.sheafι_app_sectionMk]
        exact map_mul e.inv.hom r t.val }
  have hg₀ (r : J) : Scheme.Modules.Hom.app I.sheafι ⊤ (g r) = e.inv r.val :=
    I.sheafι_app_sectionMk _ _
  have hg : Function.Bijective g := by
    constructor
    · intro u v hu
      exact Subtype.ext ((ConcreteCategory.bijective_of_isIso e.inv).injective
        (by rw [← hg₀, ← hg₀, hu]))
    · intro t
      have ht := I.sheafι_app_mem ⊤ t
      rw [he, Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).surjective] at ht
      obtain ⟨r, hr, hrt⟩ := ht
      exact ⟨⟨r, hr⟩, I.sheafι_app_injective ⊤ ((hg₀ ⟨r, hr⟩).trans hrt)⟩
  exact (tilde.functor R).mapIso (LinearEquiv.ofBijective g hg).toModuleIso ≪≫ asIso I.sheaf.fromTildeΓ

variable (k : Type) [Field k]

local notation "A" => k[X][X]
local notation "Acat" => CommRingCat.of (A)
local notation "J" => elementaryCenter (X : k[X])
local notation "Rone" => ModuleCat.of (A) (A)
local notation "P" => ModuleCat.of (A) ((A) × (A))

/-- The unique Koszul relation between the two plane coordinates. -/
def relation : Rone ⟶ P :=
  ModuleCat.ofHom
    { toFun := fun r ↦ (r * C X, -(r * X))
      map_add' := fun r s ↦ by apply Prod.ext <;> simp [add_mul, add_comm]
      map_smul' := fun r s ↦ by apply Prod.ext <;> simp [mul_assoc]; ring }

def equation : P ⟶ ModuleCat.of (A) J :=
  ModuleCat.ofHom
    { toFun := fun r ↦ ⟨r.1 * X + r.2 * C X, Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩⟩
      map_add' := fun r s ↦ by apply Subtype.ext; simp [add_mul]; ring
      map_smul' := fun r s ↦ by apply Subtype.ext; simp [mul_add, mul_assoc] }

theorem relation_equation : relation k ≫ equation k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  change r * C X * X + -(r * X) * C X = (0 : A)
  ring

def sequence : ShortComplex (ModuleCat.{0} (A)) := ShortComplex.mk _ _ (relation_equation k)

theorem sequence_shortExact : (sequence k).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨u, v⟩ h
    have huv : u * X + v * C X = (0 : A) := congrArg Subtype.val h
    have hv : (X : A) ∣ v := by
      rw [Polynomial.X_dvd_iff]
      have h₀ := congrArg (fun p : A ↦ p.coeff 0) huv
      simpa [coeff_mul_C, coeff_mul_X_zero, Polynomial.X_ne_zero] using h₀
    obtain ⟨r, rfl⟩ := hv
    refine ⟨-r, ?_⟩
    change ((-r) * C X, -(-r * X)) = (u, X * r)
    apply Prod.ext
    · apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := k[X]))
      change -r * C X * X = u * X
      rw [eq_neg_of_add_eq_zero_left huv]
      ring
    · simp [mul_comm]; ring
  · change Mono (relation k)
    rw [ModuleCat.mono_iff_injective]
    intro u v h
    change (A) at u v
    have h' : -(u * X) = -(v * X) := congrArg Prod.snd h
    exact mul_right_cancel₀ Polynomial.X_ne_zero (neg_injective h')
  · rw [ModuleCat.epi_iff_surjective]
    rintro ⟨r, hr⟩
    obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.mp hr
    exact ⟨(u, v), Subtype.ext h⟩

/-- With coefficients killed by both equations, precomposition with the
Koszul relation vanishes. -/
theorem relation_comp_zero {M : ModuleCat.{0} (A)} (h : ∀ a ∈ J, ∀ z : M, a • z = 0)
    (f : P ⟶ M) : relation k ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (A) at r
  change f.hom (r * C X, -(r * X)) = 0
  rw [show (r * C X, -(r * X)) = (C X : A) • (r, (0 : A)) + (X : A) • ((0 : A), -r) by
    apply Prod.ext <;> simp [mul_comm]; ring]
  rw [map_add, map_smul, map_smul, h _ (Ideal.subset_span (by simp)) _,
    h _ (Ideal.subset_span (by simp)) _, add_zero]

def sheafify {B : CommRingCat.{0}} (S : ShortComplex (ModuleCat.{0} B)) :
    ShortComplex (Spec B).Modules := S.map (tilde.functor B)

theorem sheafify_exact {B : CommRingCat.{0}} (S : ShortComplex (ModuleCat.{0} B))
    (hS : S.ShortExact) : (sheafify S).ShortExact := hS.map_of_exact (tilde.functor B)

def sheafSequence : ShortComplex (Spec Acat).Modules :=
  sheafify (B := Acat) (sequence k)

theorem sequence_tilde_shortExact :
    (sheafSequence k).ShortExact :=
  sheafify_exact (B := Acat) _ (sequence_shortExact k)

def sequence_tilde_first :
    (sheafSequence k).X₁ ≅
      (show (Spec Acat).Modules from SheafOfModules.unit (Spec Acat).ringCatSheaf) :=
  tildeSelf

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

def tildeBiprod (B : CommRingCat.{0}) (T : ModuleCat.{0} B) :
    (tilde.functor B).obj (ModuleCat.of B (T × T)) ≅
      (tilde.functor B).obj T ⊞ (tilde.functor B).obj T :=
  (tilde.functor B).mapIso (ModuleCat.biprodIsoProd T T).symm ≪≫ (tilde.functor B).mapBiprod T T

def sequence_tilde_middle :
    (sheafSequence k).X₂ ≅
      (sheafSequence k).X₁ ⊞ (sheafSequence k).X₁ :=
  tildeBiprod Acat (ModuleCat.of (Acat) (Acat))

def sequence_tilde_last :
    (sheafSequence k).X₃ ≅ (planeOrigin k).ker.sheaf :=
  idealIso (R := Acat) J _ (planeOrigin_ker k)

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k[X][X]))

def pulledSequence : ShortComplex Y.Modules := (sheafSequence k).map (Scheme.Modules.pullback g)

theorem pulledSequence_shortExact [Flat g] : (pulledSequence k g).ShortExact := by
  have hqc (N : ModuleCat.{0} (Acat)) : ((tilde.functor Acat).obj N).IsQuasicoherent :=
    inferInstance
  have : (sheafSequence k).X₁.IsQuasicoherent := hqc Rone
  have : (sheafSequence k).X₂.IsQuasicoherent := hqc P
  exact g.shortExact_map_pullback_of_flat _ (sequence_tilde_shortExact k)

def pulled_first : (pulledSequence k g).X₁ ≅
    (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) :=
  (Scheme.Modules.pullback g).mapIso (sequence_tilde_first k) ≪≫ Scheme.Modules.pullbackObjUnitIso g

def pulled_middle : (pulledSequence k g).X₂ ≅
    (pulledSequence k g).X₁ ⊞ (pulledSequence k g).X₁ :=
  (Scheme.Modules.pullback g).mapIso (sequence_tilde_middle k) ≪≫
    (Scheme.Modules.pullback g).mapBiprod _ _

def pulled_last [Flat g] : (pulledSequence k g).X₃ ≅ ((planeOrigin k).ker.comap g).sheaf :=
  (Scheme.Modules.pullback g).mapIso (sequence_tilde_last k) ≪≫
    asIso ((planeOrigin k).ker.pullbackSheafHom g)

open AlgebraicGeometry.Scheme.Modules

/-- Precomposition with the first Koszul arrow vanishes on maps to a
sheaf whose space of sections is killed by the ideal of the origin. -/
theorem sequence_comp_zero (N : (Spec Acat).Modules)
    (h : ∀ a ∈ J, ∀ z : (moduleSpecΓFunctor (R := Acat)).obj N, a • z = 0)
    (f : (sheafSequence k).X₂ ⟶ N) : (sheafSequence k).f ≫ f = 0 := by
  let adj := tilde.adjunction (R := Acat)
  have : (moduleSpecΓFunctor (R := Acat)).IsRightAdjoint := adj.isRightAdjoint
  have : (moduleSpecΓFunctor (R := Acat)).Additive :=
    (moduleSpecΓFunctor (R := Acat)).additive_of_preserves_binary_products
  apply (adj.homEquiv Rone N).injective
  change adj.homEquiv Rone N ((tilde.functor Acat).map (relation k) ≫ f) = adj.homEquiv Rone N 0
  rw [adj.homEquiv_naturality_left, relation_comp_zero k h, Adjunction.homEquiv_unit,
    Functor.map_zero, Limits.comp_zero]

/-- Applying Hom to the pulled-back Koszul sequence, with coefficients
in the structure sheaf of the inverse image of the point. -/
theorem pulled_comp_zero {Z : Scheme.{0}} (i : Z ⟶ Y) (p : Z ⟶ Spec (.of k))
    (hi : i ≫ g = p ≫ planeOrigin k)
    (f : (pulledSequence k g).X₂ ⟶ (pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) :
    (pulledSequence k g).f ≫ f = 0 := by
  let N := (pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  let M := (pushforward g).obj N
  have h (a : A) (ha : a ∈ J) (z : (moduleSpecΓFunctor (R := Acat)).obj M) : a • z = 0 := by
    have he : (planeOrigin k).appTop ((Scheme.ΓSpecIso Acat).inv a) = 0 := by
      apply ((planeOrigin k).mem_ker_sections_iff (U := ⊤)).mp
      rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤, isAffineOpen_top _⟩, planeOrigin_ker]
      simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
        CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
      exact Ideal.mem_map_of_mem _ ha
    rw [Scheme.Modules.smul_Spec_def (M := M) (U := ⊤) (R := Acat) a z]
    have htop : (⊤ : (Spec Acat).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
    rw [htop, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    change i.appTop (g.appTop ((Scheme.ΓSpecIso Acat).inv a)) * (show Γ(Z, ⊤) from z) = 0
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hi, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, he, map_zero, zero_mul]
  let adj := pullbackPushforwardAdjunction g
  apply (adj.homEquiv (sheafSequence k).X₁ N).injective
  change adj.homEquiv _ _ ((Scheme.Modules.pullback g).map (sheafSequence k).f ≫ f) = _
  rw [adj.homEquiv_naturality_left, sequence_comp_zero k M h, Adjunction.homEquiv_unit,
    Functor.map_zero, Limits.comp_zero]

end DKInequality.ThreefoldKoszul