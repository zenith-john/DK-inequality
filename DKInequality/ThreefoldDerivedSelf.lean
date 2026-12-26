module

public import DKInequality.ThreefoldDerivedSection
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! Cancellation in the self-pairing of a Cartier divisor with trivial normal bundle. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open MonoidalCategory MonoidalClosed

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y : Scheme.{0}} (k : Type) [Field k] [Linear k X.Modules]

/-- For a subobject of the unit, left tensor carries scalar
endomorphisms of the unit to scalar endomorphisms. -/
theorem tensorLeft_map_scalar {E : X.Modules} (f : E ⟶ 𝟙_ X.Modules) [Mono f] (c : k) :
    (tensorLeft E).map (c • 𝟙 (𝟙_ X.Modules)) = c • 𝟙 _ := by
  let T := 𝟙_ X.Modules
  have : Mono (f ▷ T ≫ (ρ_ T).hom) := by
    rw [rightUnitor_naturality]
    infer_instance
  have : Mono (f ▷ T) := mono_of_mono _ (ρ_ T).hom
  change E ◁ (c • 𝟙 T) = c • 𝟙 (E ⊗ T)
  apply (cancel_mono (f ▷ T)).mp
  apply (cancel_mono (λ_ T).hom).mp
  rw [whisker_exchange, Category.assoc, leftUnitor_naturality]
  simp

variable [HasExt.{1} X.Modules]

/-- Adjunction on Ext at the unit is linear by naturality in the
first slot and compatibility of the left tensor with scalars there. -/
def extTensorEquiv (E : FiniteLocallyFreeSheaf X)
    (f : E.obj ⟶ 𝟙_ X.Modules) [Mono f] (M : X.Modules) (n : ℕ) :
    Ext.{1} E.obj M n ≃ₗ[k] Ext.{1} (𝟙_ X.Modules)
      ((FiniteLocallyFreeSheaf.dual E).obj ⊗ M) n := by
  let D := (FiniteLocallyFreeSheaf.dual E).obj
  letI := FiniteLocallyFreeSheaf.exactPairingDualObj E
  letI := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let adj : tensorLeft E.obj ⊣ tensorLeft D := tensorLeftAdjunction D E.obj
  let adj' : tensorLeft D ⊣ tensorLeft E.obj := tensorLeftAdjunction E.obj D
  have : PreservesLimits (tensorLeft D) := adj.rightAdjoint_preservesLimits
  have : PreservesLimits (tensorLeft E.obj) := adj'.rightAdjoint_preservesLimits
  have : (tensorLeft D).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorLeft E.obj).Additive := Functor.additive_of_preserves_binary_products _
  refine (extFirstIso k (ρ_ E.obj) M n).trans
    { toAddEquiv := adj.extEquiv
      map_smul' := ?_ }
  intro c z
  have h := adj.extEquiv_naturality_left₀ (c • 𝟙 (𝟙_ X.Modules)) z
  rw [tensorLeft_map_scalar k f, Ext.mk₀_smul, Ext.mk₀_smul, Ext.smul_comp,
    Ext.smul_comp, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at h
  exact h

/-- The scalar-valued Ext groups of the ideal and the structure sheaf
have equal dimensions against the closed sheaf. -/
theorem extIdealEquiv (i : Y ⟶ X) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (hn : LineBundleClass.pullback i (LineBundleClass.mk hi.toInvertibleSheaf) = 1)
    (n : ℕ) :
    Nonempty (Ext.{1} (closedSequence i).X₁ (closedSequence i).X₃ n ≃ₗ[k]
      Ext.{1} (closedSequence i).X₂ (closedSequence i).X₃ n) := by
  let L := hi.toInvertibleSheaf
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let D := FiniteLocallyFreeSheaf.dual E
  have hD : LineBundleClass.pullback i (LineBundleClass.mk L.dual) = 1 := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hn, inv_one]
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.dual_obj] at hD
  obtain ⟨e⟩ := hD
  let eD : D.obj ⊗ (closedSequence i).X₃ ≅ (closedSequence i).X₃ :=
    tensorClosedIso i D ≪≫ (Scheme.Modules.pushforward i).mapIso e
  let ei : E.obj ≅ (closedSequence i).X₁ := eqToIso hi.toInvertibleSheaf_obj
  let f : E.obj ⟶ 𝟙_ X.Modules := ei.hom ≫ i.ker.sheafι
  have : Mono f := by unfold f; infer_instance
  exact ⟨(extFirstIso k ei (closedSequence i).X₃ n).trans
    ((extTensorEquiv k E f (closedSequence i).X₃ n).trans
      ((linearExtFunctorObj k (closedSequence i).X₂ n).mapIso eD).toLinearEquiv)⟩

section Exact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact) (M : X.Modules)

def precompFirst (S : ShortComplex X.Modules) (n : ℕ) :=
  (Ext.mk₀ S.f).precompOfLinear k M (zero_add n)

def precompLast (S : ShortComplex X.Modules) (n : ℕ) :=
  (Ext.mk₀ S.g).precompOfLinear k M (zero_add n)

def connecting (n : ℕ) := hS.extClass.precompOfLinear k M (Nat.add_comm 1 n)

include hS in
theorem exact_last_first (n : ℕ) :
    Function.Exact (precompLast k M S n) (precompFirst k M S n) := by
  have h := Ext.contravariant_sequence_exact₂' hS M n
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

theorem exact_first_connecting (n : ℕ) :
    Function.Exact (precompFirst k M S n) (connecting k hS M n) := by
  have h := Ext.contravariant_sequence_exact₁' hS M n (n + 1) (Nat.add_comm 1 n)
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

theorem exact_connecting_last (n : ℕ) :
    Function.Exact (connecting k hS M n) (precompLast k M S (n + 1)) := by
  have h := Ext.contravariant_sequence_exact₃' hS M n (n + 1) (Nat.add_comm 1 n)
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

variable (e : ∀ n, Nonempty (Ext.{1} S.X₁ M n ≃ₗ[k] Ext.{1} S.X₂ M n))
    (hfin : ∀ n, Module.Finite k (Ext.{1} S.X₂ M n))

include hS e hfin in
theorem finite_last (n : ℕ) : Module.Finite k (Ext.{1} S.X₃ M (n + 1)) := by
  have := hfin n
  have := hfin (n + 1)
  have : Module.Finite k (Ext.{1} S.X₁ M n) := Module.Finite.equiv (e n).some.symm
  let g := precompLast k M S (n + 1)
  refine Module.Finite.of_exact (f := connecting k hS M n) (g := g.rangeRestrict)
    ?_ (by rintro ⟨_, v, rfl⟩; exact ⟨v, rfl⟩)
  intro z
  rw [← (exact_connecting_last k hS M n z)]
  exact Subtype.ext_iff

include hS e hfin in
/-- Two consecutive image dimensions give the dimension in the middle
of the long exact sequence. The two adjacent Ext groups cancel. -/
theorem finrank_last (n : ℕ) :
    Module.finrank k (Ext.{1} S.X₃ M (n + 1)) =
      Module.finrank k (LinearMap.range (precompLast k M S n)) +
      Module.finrank k (LinearMap.range (precompLast k M S (n + 1))) := by
  have := hfin n
  have := finite_last k hS M e hfin n
  have : Module.Finite k (Ext.{1} S.X₁ M n) := Module.Finite.equiv (e n).some.symm
  have h₁ := (precompFirst k M S n).finrank_range_add_finrank_ker
  have h₂ := (connecting k hS M n).finrank_range_add_finrank_ker
  have h₃ := (precompLast k M S (n + 1)).finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp (exact_last_first k hS M n)] at h₁
  rw [LinearMap.exact_iff.mp (exact_first_connecting k hS M n), (e n).some.finrank_eq] at h₂
  rw [LinearMap.exact_iff.mp (exact_connecting_last k hS M n)] at h₃
  omega

include hS in
theorem finrank_range_precompLast_zero :
    Module.finrank k (LinearMap.range (precompLast k M S 0)) =
      Module.finrank k (S.X₃ ⟶ M) := by
  have := hS.epi_g
  have hinj : Function.Injective (precompLast k M S 0) :=
    Ext.precomp_mk₀_injective_of_epi M S.g
  exact (LinearMap.finrank_range_of_inj hinj).trans (Ext.linearEquiv₀ (R := k)).finrank_eq

include hS e in
theorem subsingleton_last_above
    (hvan : ∀ n : ℕ, 2 < n → Subsingleton (Ext.{1} S.X₂ M n))
    (n : ℕ) (hn : 3 < n) : Subsingleton (Ext.{1} S.X₃ M n) := by
  cases n with
  | zero => omega
  | succ n =>
    have := hvan (n + 1) (by omega)
    have := hvan n (by omega)
    have : Subsingleton (Ext.{1} S.X₁ M n) := (e n).some.injective.subsingleton
    refine subsingleton_of_forall_eq 0 fun t ↦ ?_
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M t
      (Subsingleton.elim _ _) (Nat.add_comm 1 n)
    rw [Subsingleton.elim z 0, Ext.comp_zero]

end Exact

end DKInequality.CoherentDerived