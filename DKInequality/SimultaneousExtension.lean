module

public import DKInequality.CurveDeformation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Simultaneous presentation of finitely many self-extensions.
The quotient has one distinguished summand per extension. -/

open CategoryTheory CategoryTheory.Limits

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {O : C} {d : ℕ}

structure SelfExt (O : C) where
  V : C
  a : O ⟶ V
  b : V ⟶ O
  zero : a ≫ b = 0
  exact : (ShortComplex.mk a b zero).ShortExact

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev copies (O : C) (d : ℕ) := ⨁ fun _ : Fin d ↦ O

abbrev basisMap (O : C) (j : Fin d) : O ⟶ copies O d :=
  biproduct.ι (fun _ : Fin d ↦ O) j

/-- On the jth summand this realizes the original extension by a map
inducing the identity on the kernel and the jth inclusion on the quotient. -/
structure Presentation (T : Fin d → SelfExt O) where
  V : C
  a : O ⟶ V
  b : V ⟶ copies O d
  zero : a ≫ b = 0
  exact : (ShortComplex.mk a b zero).ShortExact
  j : ∀ i, (T i).V ⟶ V
  left : ∀ i, (T i).a ≫ j i = a
  right : ∀ i, j i ≫ b = (T i).b ≫ basisMap O i

theorem exists_presentation [EnoughInjectives C] (T : Fin d → SelfExt O) :
    Nonempty (Presentation T) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι O))
  have hs : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hm (i) : Mono (T i).a := (T i).exact.mono_f
  let g (i) := Injective.factorThru (Injective.ι O) (T i).a
  have hg (i) : (T i).a ≫ g i = S.f := Injective.comp_factorThru _ _
  have hd (i) : ∃ p : O ⟶ S.X₃, (T i).b ≫ p = g i ≫ S.g := by
    have : Epi (T i).b := (T i).exact.epi_g
    exact (T i).exact.exact.desc' (g i ≫ S.g) (by
      change (T i).a ≫ _ = _
      rw [← Category.assoc, hg, S.zero])
  choose p hp using hd
  let u : copies O d ⟶ S.X₃ := biproduct.desc p
  have hu (i) : basisMap O i ≫ u = p i := biproduct.ι_desc _ _
  have h (i) : ((T i).b ≫ basisMap O i) ≫ u = g i ≫ S.g := by
    rw [Category.assoc, hu, hp]
  let j (i) := pullback.lift _ _ (h i)
  refine ⟨⟨_, (S.pull u).f, (S.pull u).g, (S.pull u).zero, hs.pull u, j, ?_, ?_⟩⟩
  · intro i
    apply pullback.hom_ext
    · simp only [j, ShortComplex.pull_f, Category.assoc, pullback.lift_fst,
        ← Category.assoc (T i).a (T i).b, (T i).zero, zero_comp]
    · simp only [j, ShortComplex.pull_f, Category.assoc, pullback.lift_snd, hg]
  · intro i
    exact pullback.lift_fst _ _ _

section Detection

variable {T : Fin d → SelfExt O} (P : Presentation T)
    (F : C ⥤ D) [F.Additive]

omit [Abelian D] [F.Additive] in
theorem Presentation.lift_basis (i : Fin d) (h : IsSplitEpi (F.map (T i).b)) :
    Lifts (F.map (basisMap O i)) (F.map P.b) := by
  refine ⟨section_ (F.map (T i).b) ≫ F.map (P.j i), ?_⟩
  rw [Category.assoc, ← F.map_comp, P.right, F.map_comp, IsSplitEpi.id_assoc]

theorem Presentation.reflect_lift (i : Fin d)
    (hs : ((ShortComplex.mk P.a P.b P.zero).map F).ShortExact)
    (hl : Lifts (F.map (basisMap O i)) (F.map P.b)) :
    IsSplitMono (F.map (T i).a) := by
  obtain ⟨l,hl⟩ := hl
  let r := F.map (P.j i) - F.map (T i).b ≫ l
  have hr : r ≫ F.map P.b = 0 := by
    unfold r
    rw [Preadditive.sub_comp, Category.assoc, ← hl, ← F.map_comp, P.right, F.map_comp, sub_self]
  obtain ⟨p,hp⟩ := KernelFork.IsLimit.lift' hs.fIsKernel r hr
  have : Mono (F.map P.a) := hs.mono_f
  refine IsSplitMono.mk' ⟨p, (cancel_mono (F.map P.a)).mp ?_⟩
  change p ≫ F.map P.a = r at hp
  rw [Category.assoc, hp, Category.id_comp]
  unfold r
  rw [Preadditive.comp_sub, ← Category.assoc, ← F.map_comp, ← F.map_comp,
    (T i).zero, F.map_zero, zero_comp, sub_zero, P.left]

variable [Linear ℂ C]

def coordinate (O : C) (d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] (O ⟶ copies O d) :=
  Fintype.linearCombination ℂ (basisMap O)

theorem Presentation.detect_coordinate (i : Fin d)
    (hs : ((ShortComplex.mk P.a P.b P.zero).map F).ShortExact)
    (hn : ¬ IsSplitMono (F.map (T i).a))
    (ho : ∀ j, j ≠ i → IsSplitEpi (F.map (T j).b))
    (x : Fin d → ℂ) (hl : Lifts (F.map (coordinate O d x)) (F.map P.b)) :
    x i = 0 := by
  classical
  by_contra hx
  apply hn
  apply P.reflect_lift F i hs
  let s := Finset.univ.erase i
  let r (j : Fin d) := F.map (x j • 𝟙 O)
  have he : F.map (coordinate O d x) = ∑ j, r j ≫ F.map (basisMap O j) := by
    rw [coordinate, Fintype.linearCombination_apply, F.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold r
    rw [← F.map_comp, Linear.smul_comp, Category.id_comp]
  have ho' (j : Fin d) (hj : j ∈ s) :
      ∃ g, r j ≫ F.map (basisMap O j) = g ≫ F.map P.b := by
    obtain ⟨l,h⟩ := P.lift_basis F j (ho j (Finset.mem_erase.mp hj).1)
    exact ⟨r j ≫ l, by rw [h, Category.assoc]⟩
  choose! l h using ho'
  obtain ⟨g,hg⟩ := hl
  have hsum : (g - ∑ j ∈ s, l j) ≫ F.map P.b = r i ≫ F.map (basisMap O i) := by
    rw [Preadditive.sub_comp, Preadditive.sum_comp, ← hg, he,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact (sub_eq_of_eq_add (congrArg (_ + ·) (Finset.sum_congr rfl h)))
  have : IsIso (x i • 𝟙 O) :=
    Linear.isIso_of_smul_eq_id (c := (x i)⁻¹) (by rw [smul_smul, inv_mul_cancel₀ hx, one_smul])
  have : IsIso (r i) := by unfold r; infer_instance
  exact ⟨inv (r i) ≫ (g - ∑ j ∈ s, l j), by
    rw [Category.assoc, hsum, IsIso.inv_hom_id_assoc]⟩

end Detection
end DKInequality.InfinitesimalTwist
