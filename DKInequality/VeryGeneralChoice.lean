module

public import DKInequality.FourfoldGeneralCoefficients
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! Choosing general coefficients while avoiding countably many exceptional
loci. Only the intersections with affine coordinate lines will be needed. -/

open KaehlerDifferential Module
open scoped TensorProduct

public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A proper exceptional set cuts out at most countably many parameters
on any coordinate line through a point of its complement. -/
@[expose] def Avoidable (P : (ι → ℂ) → Prop) : Prop :=
  (∃ v, P v) ∧ ∀ v, P v → ∀ i : ι, {z : ℂ | ¬ P (Function.update v i z)}.Countable

theorem avoidance (P : ℕ → (ι → ℂ) → Prop) (hp : ∀ n, Avoidable (P n))
    (s : Set ℂ) (hs : ¬ s.Countable) :
    ∃ v : ι → ℂ, (∀ i, v i ∈ s) ∧ Function.Injective v ∧ ∀ n, P n v := by
  classical
  have H (F : Finset ι) :
      ∃ v : ι → ℂ, (∀ i ∈ F, v i ∈ s) ∧ Set.InjOn v (F : Set ι) ∧
        ∀ n, ∃ w, P n w ∧ ∀ i ∈ F, w i = v i := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, by simp, fun n ↦ ?_⟩
      obtain ⟨w, hw⟩ := (hp n).1
      exact ⟨w,hw,by simp⟩
    | @insert i F hi ih =>
      obtain ⟨v,hv,hinj,hw⟩ := ih
      choose w hgood heq using hw
      let B (n : ℕ) := {z : ℂ | ¬ P n (Function.update (w n) i z)}
      have hc : ((v '' (F : Set ι)) ∪ ⋃ n, B n).Countable :=
        (F.finite_toSet.image v).countable.union
          (Set.countable_iUnion fun n ↦ (hp n).2 _ (hgood n) i)
      obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (fun h ↦ hs (hc.mono h))
      have hn (j : ι) (hj : j ∈ F) : v j ≠ z := fun he ↦ hz' (.inl ⟨j,hj,he⟩)
      have hne (j : ι) (hj : j ∈ F) : j ≠ i := fun h ↦ hi (h ▸ hj)
      refine ⟨Function.update v i z, ?_, ?_, fun n ↦ ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · simpa using hz
        · rw [Function.update_of_ne (hne _ h)]
          exact hv j h
      · intro a h₁ b h₂ hab
        rcases Finset.mem_insert.mp h₁ with h | ha <;>
          rcases Finset.mem_insert.mp h₂ with h' | hb
        all_goals try subst a
        all_goals try subst b
        · rfl
        · rw [Function.update_self, Function.update_of_ne (hne _ hb)] at hab
          exact (hn _ hb hab.symm).elim
        · rw [Function.update_self, Function.update_of_ne (hne _ ha)] at hab
          exact (hn _ ha hab).elim
        · rw [Function.update_of_ne (hne _ ha), Function.update_of_ne (hne _ hb)] at hab
          exact hinj ha hb hab
      · refine ⟨Function.update (w n) i z, ?_, fun j hj ↦ ?_⟩
        · exact not_not.mp fun h ↦ hz' (.inr (Set.mem_iUnion.mpr ⟨n,h⟩))
        · rcases Finset.mem_insert.mp hj with rfl | h
          · simp
          · rw [Function.update_of_ne (hne _ h), Function.update_of_ne (hne _ h), heq n j h]
  obtain ⟨v,hv,hi,hw⟩ := H Finset.univ
  refine ⟨v,fun i ↦ hv i (Finset.mem_univ _),fun i j ↦ hi (Finset.mem_univ _) (Finset.mem_univ _),?_⟩
  intro n
  obtain ⟨w,h,e⟩ := hw n
  rwa [← show w = v from funext (fun i ↦ e i (Finset.mem_univ _))]

open Cardinal in
theorem differential_basis :
    ∃ (s : Set ℂ) (b : Basis s ℂ Ω[ℂ⁄ℚ]), ¬ s.Countable ∧ ∀ i, b i = D ℚ ℂ i.val := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨b, hb⟩ := ProjectiveFourfold.exists_differential_basis_of_transcendence_basis hs
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hs mk_le_aleph0 hC
  exact ⟨s,b,fun h ↦ hC.not_ge (he.symm ▸ le_aleph0_iff_set_countable.mpr h),hb⟩

/-- A common family of scalar derivations acts on all the smooth affine
charts. Each chart can prescribe finitely many functions to be held fixed. -/
theorem common_parameters
    {J : Type} [Fintype J]
    (P : ℕ → (ι → ℂ) → Prop) (hp : ∀ n, Avoidable (P n))
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra ℚ (R j)]
    [∀ j, Algebra ℂ (R j)] [∀ j, IsScalarTower ℚ ℂ (R j)]
    [∀ j, Algebra.FormallySmooth ℂ (R j)] (r : ∀ j, Finset (R j)) :
    ∃ c : ι → ℂ, (∀ n, P n c) ∧ ∃ δ : ι → Derivation ℚ ℂ ℂ,
      (∀ i m, δ i (c m) = if m = i then 1 else 0) ∧
      ∀ j, ∃ d : ι → Derivation ℚ (R j) (R j),
      (∀ i, ∀ t ∈ r j, d i t = 0) ∧
      (∀ i z, d i (algebraMap ℂ (R j) z) = algebraMap ℂ (R j) (δ i z)) := by
  classical
  obtain ⟨s, b, hs, hb⟩ := differential_basis
  choose l hl using fun j ↦ ProjectiveFourfold.exists_absolute_differential_retraction (R j)
  let u (j : J) (t : R j) := (b.baseChange (R j)).repr (l j (D ℚ (R j) t))
  let F : Finset s := Finset.univ.biUnion fun j ↦ (r j).biUnion fun t ↦ (u j t).support
  let Z := Subtype.val '' (F : Set s)
  have hz : ¬ (s \ Z).Countable := fun h ↦ hs
    ((h.union (F.finite_toSet.image Subtype.val).countable).mono
      (fun x hx ↦ by by_cases h : x ∈ Z; exact .inr h; exact .inl ⟨hx,h⟩))
  obtain ⟨c,hc,hi,hp'⟩ := avoidance P hp (s \ Z) hz
  let a (i : ι) : s := ⟨c i, (hc i).1⟩
  have ha : Function.Injective a := fun _ _ h ↦ hi (congrArg Subtype.val h)
  let δ (i : ι) := (b.coord (a i)).compDer (D ℚ ℂ)
  refine ⟨c,hp',δ,?_,fun j ↦ ?_⟩
  · intro i m
    change b.coord (a i) (D ℚ ℂ (a m).val) = _
    rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [ha.eq_iff]
  let B := b.baseChange (R j)
  let d (i : ι) := ((B.coord (a i)).comp (l j)).compDer (D ℚ (R j))
  refine ⟨d, fun i t ht ↦ ?_, fun i z ↦ ?_⟩
  · change u j t (a i) = 0
    by_contra h
    have hmem : a i ∈ F := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨t, ht, Finsupp.mem_support_iff.mpr h⟩⟩
    exact (hc i).2 ⟨a i,hmem,rfl⟩
  · have hD : D ℚ (R j) (algebraMap ℂ (R j) z) =
        mapBaseChange ℚ ℂ (R j) (1 ⊗ₜ[ℂ] D ℚ ℂ z) := by
      rw [mapBaseChange_tmul, one_smul, map_D]
    change B.coord (a i) (l j (D ℚ (R j) (algebraMap ℂ (R j) z))) =
      algebraMap ℂ (R j) (b.coord (a i) (D ℚ ℂ z))
    have hb' (x) : l j (mapBaseChange ℚ ℂ (R j) x) = x :=
      LinearMap.congr_fun (hl j) _
    unfold B
    rw [hD, hb', Basis.coord_apply, Basis.baseChange_repr_tmul, Basis.coord_apply,
      Algebra.smul_def, mul_one]

end DKInequality.VeryGeneral
