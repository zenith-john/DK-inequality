module

public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Polynomial.Basic

/-! A two-term resolution on the affine line by pullbacks from its base.
First use the possibly infinite underlying module, then exhaust it by
the finite coefficient modules generated up to each degree. -/

open Polynomial TensorProduct LinearMap

@[expose] public section
noncomputable section
namespace DKInequality.AffineLine

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
  [Module R[X] M] [IsScalarTower R R[X] M]

local notation "T" => R[X] ⊗[R] M

def xAction : M →ₗ[R] M := X (R := R) • LinearMap.id (R := R) (M := M)

def relation : T →ₗ[R[X]] T :=
  X (R := R) • LinearMap.id - (xAction R M).baseChange R[X]

def evaluate : T →ₗ[R[X]] M := (LinearMap.id (R := R) (M := M)).liftBaseChange R[X]

@[simp] theorem evaluate_tmul (p : R[X]) (m : M) :
    evaluate R M (p ⊗ₜ[R] m) = p • m := rfl

theorem relation_tmul (p : R[X]) (m : M) :
    relation R M (p ⊗ₜ[R] m) = (X * p) ⊗ₜ[R] m - p ⊗ₜ[R] (X (R := R) • m) := by
  simp [relation, xAction, smul_tmul']

theorem injective_relation : Function.Injective (relation R M) := by
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M
  have h (z : T) : e (((xAction R M).baseChange R[X]) z) =
      PolynomialModule.map R (xAction R M) (e z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | tmul p m =>
      change e _ = PolynomialModule.map R (xAction R M) (p • PolynomialModule.single R 0 m)
      rw [PolynomialModule.map_smul, PolynomialModule.map_single, Algebra.algebraMap_self, Polynomial.map_id]
      rfl
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  change ∀ ⦃z⦄, relation R M z = 0 → z = 0
  intro z hz
  have he := congrArg e (sub_eq_zero.mp (show X (R := R) • z -
    ((xAction R M).baseChange R[X]) z = 0 from hz))
  rw [map_smul, h] at he
  let p := e z
  have hh (n : ℕ) : p.coeff n = xAction R M (p.coeff (n+1)) := by
    have hc := congrArg (fun u : PolynomialModule R M ↦ u.coeff (n+1)) he
    change (X (R := R) • p).coeff (n+1) = xAction R M (p.coeff (n+1)) at hc
    rwa [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply,
      ite_eq_left (by omega), Nat.add_sub_cancel, one_smul] at hc
  apply e.injective
  rw [map_zero, ← PolynomialModule.coeff_eq_zero]
  by_contra hn
  obtain ⟨m,hm⟩ := Finsupp.support_nonempty_iff.mpr hn
  let s := p.coeff.support
  let d := s.max' ⟨m,hm⟩
  have h0 : p.coeff (d+1) = 0 := by
    by_contra hne
    exact (Nat.not_succ_le_self d) (s.le_max' _ (Finsupp.mem_support_iff.mpr hne))
  exact (Finsupp.mem_support_iff.mp (s.max'_mem ⟨m,hm⟩))
    ((hh d).trans (by rw [h0, map_zero]))

theorem exact_relation : Function.Exact (relation R M) (evaluate R M) := by
  have he : evaluate R M ∘ₗ relation R M = 0 := by
    ext m
    simp [relation_tmul]
  let L := LinearMap.range (relation R M)
  have ht (p : R[X]) (m : M) : p ⊗ₜ[R] m - 1 ⊗ₜ[R] (p • m) ∈ L := by
    induction p using Polynomial.induction_on' generalizing m with
    | add p q hp hq =>
      rw [add_tmul, add_smul, tmul_add, add_sub_add_comm]
      exact L.add_mem (hp m) (hq m)
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial]
      induction n generalizing m with
      | zero =>
        rw [pow_zero, mul_one, ← algebraMap_eq, IsScalarTower.algebraMap_smul,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, sub_self]
        exact L.zero_mem
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, mul_smul]
        have hr : ((C r * X ^ n) * X) ⊗ₜ[R] m -
            (C r * X ^ n) ⊗ₜ[R] (X (R := R) • m) ∈ L :=
          ⟨(C r * X ^ n) ⊗ₜ[R] m, by rw [relation_tmul, mul_comm X]⟩
        simpa only [sub_add_sub_cancel] using L.add_mem hr (ih (X (R := R) • m))
  intro z
  constructor
  · intro hz
    have hd : z - 1 ⊗ₜ[R] evaluate R M z ∈ L := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul p m => exact ht p m
      | add x y hx hy =>
        rw [map_add, tmul_add, add_sub_add_comm]
        exact L.add_mem hx hy
    simpa [hz, L, LinearMap.mem_range] using hd
  · rintro ⟨x,rfl⟩
    exact LinearMap.congr_fun he x


variable {R M} (N : Submodule R M)

/-- Coefficients of degree at most n in the chosen generators. -/
def stage : ℕ → Submodule R M
  | 0 => N
  | n+1 => stage n ⊔ (stage n).map (xAction R M)

theorem stage_mono : Monotone (stage N) :=
  monotone_nat_of_le_succ fun n ↦ by rw [stage]; exact le_sup_left

theorem stage_fg (h : N.FG) (n : ℕ) : (stage N n).FG := by
  induction n with
  | zero => exact h
  | succ n ih => rw [stage]; exact ih.sup (ih.map _)

theorem stage_exhausts (h : Submodule.span R[X] (N : Set M) = ⊤) :
    ⨆ n, stage N n = ⊤ := by
  let W := ⨆ n, stage N n
  have hx (m : M) (hm : m ∈ W) : X (R := R) • m ∈ W := by
    obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ (stage_mono N).directed_le).mp hm
    apply (le_iSup (stage N) (n+1))
    rw [stage]
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hn)
  apply top_unique
  intro m ht
  clear ht
  have hm : m ∈ Submodule.span R[X] (N : Set M) := h.symm ▸ Submodule.mem_top
  change m ∈ W
  induction hm using Submodule.span_induction with
  | mem m hm => exact (le_iSup (stage N) 0) hm
  | zero => exact W.zero_mem
  | add _ _ _ _ h₁ h₂ => exact W.add_mem h₁ h₂
  | smul p m _ hm =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul]; exact W.add_mem hp hq
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, mul_smul, ← algebraMap_eq, IsScalarTower.algebraMap_smul]
      apply W.smul_mem
      induction n with
      | zero => simpa using hm
      | succ n ih => rw [pow_succ', mul_smul]; exact hx _ ih

def relations (n : ℕ) := ((stage N n).baseChange R[X]).map (relation R M)

theorem relations_mono : Monotone (relations N) :=
  fun _ _ h ↦ Submodule.map_mono (Submodule.baseChange_mono _ (stage_mono N h))

theorem relations_le (n : ℕ) :
    relations N n ≤ (stage N (n+1)).baseChange R[X] := by
  rw [relations, Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap]
  intro m hm
  change relation R M (1 ⊗ₜ[R] m) ∈ (stage N (n+1)).baseChange R[X]
  rw [relation_tmul,stage]
  exact Submodule.sub_mem _
    (Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_sup_left hm))
    (Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_sup_right
      (Submodule.mem_map_of_mem (f := xAction R M) hm)))

theorem reduce_stage (n : ℕ) :
    (stage N (n+1)).baseChange R[X] ≤ N.baseChange R[X] ⊔ relations N n := by
  have h (n : ℕ) : (stage N (n+1)).baseChange R[X] ≤
      (stage N n).baseChange R[X] ⊔ relations N n := by
    rw [stage, Submodule.baseChange_sup]
    refine sup_le le_sup_left (Submodule.baseChange_le_iff_le_comap.mpr ?_)
    rintro _ ⟨m,hm,rfl⟩
    change (1 : R[X]) ⊗ₜ[R] (X (R := R) • m) ∈
      (stage N n).baseChange R[X] ⊔ relations N n
    refine Submodule.mem_sup.mpr ⟨X ⊗ₜ[R] m, Submodule.tmul_mem_baseChange_of_mem _ hm,
      -(relation R M (1 ⊗ₜ[R] m)), (relations N n).neg_mem
        ⟨_,Submodule.tmul_mem_baseChange_of_mem _ hm,rfl⟩, ?_⟩
    simp [relation_tmul]
  induction n with
  | zero => exact h 0
  | succ n ih =>
    apply (h (n+1)).trans
    exact sup_le (ih.trans (sup_le_sup le_rfl (relations_mono N (Nat.le_succ n)))) le_sup_right

theorem relations_stabilize [IsNoetherianRing R] (hfg : N.FG)
    (h : Submodule.span R[X] (N : Set M) = ⊤) :
    ∃ n, N.baseChange R[X] ⊓ ker (evaluate R M) ≤ relations N n := by
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  have hf : (N.baseChange R[X]).FG := by
    obtain ⟨s,hs⟩ := hfg
    rw [← hs, Submodule.baseChange_span]
    exact Submodule.fg_def.mpr ⟨_, s.finite_toSet.image _,rfl⟩
  have hc := (Submodule.fg_iff_compact _).mp
    (Submodule.FG.of_le hf (inf_le_left (b := ker (evaluate R M))))
  have hsup : ⨆ n, relations N n = ker (evaluate R M) := by
    rw [Function.Exact.linearMap_ker_eq (exact_relation R M)]
    unfold relations
    rw [← Submodule.map_iSup, ← Submodule.baseChange_iSup, stage_exhausts N h,
      Submodule.baseChange_top, Submodule.map_top]
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    (Set.range (relations N)) (Set.range_nonempty _)
    (relations_mono N).directed_le.directedOn_range (by rw [← iSup, hsup]; exact inf_le_right)
  exact ⟨n,hn⟩

theorem stage_exact (n : ℕ)
    (h : N.baseChange R[X] ⊓ ker (evaluate R M) ≤ relations N n) :
    (stage N (n+1)).baseChange R[X] ⊓ ker (evaluate R M) = relations N n := by
  have hk : relations N n ≤ ker (evaluate R M) := by
    rintro _ ⟨x,_,rfl⟩
    exact (exact_relation R M _).mpr ⟨x,rfl⟩
  refine le_antisymm ?_ (le_inf (relations_le N n) hk)
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (reduce_stage N n hz)
  exact (relations N n).add_mem (h ⟨ha,by simpa using (ker (evaluate R M)).sub_mem hz' (hk hb)⟩) hb

theorem eval_surjective (h : Submodule.span R[X] (N : Set M) = ⊤) (n : ℕ) :
    Function.Surjective ((evaluate R M).domRestrict ((stage N n).baseChange R[X])) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← h, Submodule.span_le]
  intro m hm
  have hm' : m ∈ stage N n := stage_mono N (Nat.zero_le n) hm
  exact ⟨⟨1 ⊗ₜ[R] m, Submodule.tmul_mem_baseChange_of_mem _ hm'⟩, one_smul R[X] m⟩

variable (R M)

/-- Every finite module on the affine line over a Noetherian ring has
a length-one resolution by scalar extensions of finite base modules. -/
theorem induced_resolution [IsNoetherianRing R] [Module.Finite R[X] M] :
    ∃ (A B : Submodule R M), A.FG ∧ B.FG ∧
      ∃ (f : R[X] ⊗[R] A →ₗ[R[X]] R[X] ⊗[R] B) (g : R[X] ⊗[R] B →ₗ[R[X]] M),
        Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  obtain ⟨s,hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite R[X] M)
  let N := Submodule.span R (s : Set M)
  have hn : N.FG := ⟨s,rfl⟩
  have h : Submodule.span R[X] (N : Set M) = ⊤ :=
    top_unique (hs ▸ Submodule.span_mono (show (s : Set M) ⊆ N from Submodule.subset_span))
  obtain ⟨n,he⟩ := relations_stabilize N hn h
  have : Module.Free R R[X] := .of_basis (Polynomial.basisMonomials R)
  let A := stage N n
  let B := stage N (n+1)
  let e := Submodule.toBaseChange.toLinearEquiv R[X] A
  let d := Submodule.toBaseChange.toLinearEquiv R[X] B
  let u := (relation R M).domRestrict (A.baseChange R[X])
  let v := (evaluate R M).domRestrict (B.baseChange R[X])
  let l := u.codRestrict (B.baseChange R[X]) fun x ↦
    relations_le N n ⟨x.val,x.property,rfl⟩
  have hl : Function.Injective l := by
    intro x y hxy
    exact Subtype.ext (injective_relation R M (congrArg Subtype.val hxy))
  refine ⟨A,B,stage_fg N hn _,stage_fg N hn _,
    d.symm.toLinearMap ∘ₗ l ∘ₗ e.toLinearMap, v ∘ₗ d.toLinearMap,
    d.symm.injective.comp (hl.comp e.injective), ?_,
    (eval_surjective N h (n+1)).comp d.surjective⟩
  intro z
  change v (d z) = 0 ↔ ∃ x, d.symm (l (e x)) = z
  constructor
  · intro hz
    have hp : (d z).val ∈ relations N n := by
      rw [← stage_exact N n he]
      exact ⟨(d z).property,hz⟩
    obtain ⟨x,hx,hxz⟩ := hp
    refine ⟨e.symm ⟨x,hx⟩, ?_⟩
    rw [e.apply_symm_apply, LinearEquiv.symm_apply_eq]
    exact Subtype.ext hxz
  · rintro ⟨x,rfl⟩
    rw [d.apply_symm_apply]
    exact (exact_relation R M _).mpr ⟨(e x).val,rfl⟩

end DKInequality.AffineLine
