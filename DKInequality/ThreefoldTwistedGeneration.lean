module

public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-! Extending finite families of sections by a common tensor power. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Scheme.{u}}

private theorem sectionsMap_apply {A B : X.Modules} (f : A ⟶ B) (U : X.Opens)
    (a : Γ(A, U)) : (sectionsFunctor U).map f a = f.app U a := rfl

private theorem assoc_tmulRight {A B C : X.Modules} {U : X.Opens}
    (a : Γ(A, U)) (b : Γ(B, U)) (c : Γ(C, U)) :
    (α_ A B C).hom.app U (tmulRight (A ⊗ B) c (tmulRight A b a)) =
      tmulRight A (tmulRight B c b) a := by

  have h := congrArg (fun f ↦ f ((a ⊗ₜ[Γ(X, U)] b) ⊗ₜ[Γ(X, U)] c))
    (Functor.LaxMonoidal.associativity (sectionsFunctor U) A B C)
  simp only [ConcreteCategory.comp_apply] at h
  rw [ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  simpa only [tmulRight_apply, sectionsMap_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] using h

private theorem braid_tmulRight {A B : X.Modules} {U : X.Opens}
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (β_ A B).hom.app U (tmulRight A b a) = tmulRight B a b := by

  have h := congrArg (fun f ↦ f (a ⊗ₜ[Γ(X, U)] b))
    (Functor.LaxBraided.braided (F := sectionsFunctor U) A B)
  simp only [ConcreteCategory.comp_apply] at h
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply] at h
  simpa only [tmulRight_apply, sectionsMap_apply] using h

private theorem whiskerRight_tmulRight {A B C : X.Modules} (f : A ⟶ B) {U : X.Opens}
    (a : Γ(A, U)) (c : Γ(C, U)) :
    (f ▷ C).app U (tmulRight A c a) = tmulRight B c (f.app U a) := by

  have h := congrArg (fun g ↦ g (a ⊗ₜ[Γ(X, U)] c))
    (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) f C).symm
  simp only [ConcreteCategory.comp_apply] at h
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  simpa only [tmulRight_apply, sectionsMap_apply] using h

variable (F : X.Modules) {L : X.Modules}

private def twistStep (n : ℕ) :
    L ⊗ (F ⊗ tensorPow L n) ⟶ F ⊗ (L ⊗ tensorPow L n) :=
  (α_ L F (tensorPow L n)).inv ≫ (β_ L F).hom ▷ (tensorPow L n) ≫
    (α_ F L (tensorPow L n)).hom

private theorem twistStep_tmulRight {U : X.Opens} (s : Γ(L, U)) (t : Γ(F, U)) (n : ℕ) :
    (twistStep F (L := L) n).app U
        (tmulRight L (tmulRight F (tensorPowSection s n) t) s) =
      tmulRight F (tensorPowSection s (n + 1)) t := by
  rw [← assoc_tmulRight s t (tensorPowSection s n), twistStep]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hi := congrArg (fun f : (L ⊗ F) ⊗ tensorPow L n ⟶ _ ↦
    f.app U (tmulRight (L ⊗ F) (tensorPowSection s n) (tmulRight L t s)))
    (α_ L F (tensorPow L n)).hom_inv_id
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hi
  rw [hi, whiskerRight_tmulRight, braid_tmulRight, assoc_tmulRight, tensorPowSection_succ]

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- If a section extends after twisting by some power of a line bundle section, it
extends after twisting by every larger power of that section. -/
theorem exists_twistedExtension_of_le {U : X.Opens} (s : Γ(L, U))
    (t : Γ(F, L.nonvanishingLocus s)) {m n : ℕ} (hmn : m ≤ n)
    (h : ∃ t' : Γ(F ⊗ tensorPow L m, U),
      (F ⊗ tensorPow L m).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t' =
        tmulRight F (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) m) t) :
    ∃ t' : Γ(F ⊗ tensorPow L n, U),
      (F ⊗ tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op t' =
        tmulRight F (tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n) t := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨t', ht'⟩ := ih
    let i := homOfLE (L.nonvanishingLocus_le s)
    refine ⟨(twistStep F n).app U (tmulRight L t' s), ?_⟩
    change (F ⊗ (L ⊗ tensorPow L n)).presheaf.map i.op
      ((twistStep F n).app U (tmulRight L t' s)) = _
    have hn := PresheafOfModulesOfCommRing.naturality_apply (twistStep F n).val i.op (tmulRight L t' s)
    refine hn.symm.trans ?_
    change (twistStep F n).app _ ((L ⊗ (F ⊗ tensorPow L n)).presheaf.map i.op
      (tmulRight L t' s)) = _
    rw [map_tmulRight]
    rw [ht', twistStep_tmulRight]

variable [F.IsQuasicoherent]

/-- Finitely many sections over nonvanishing loci extend using one common power. -/
theorem exists_common_twistedExtensions [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type*} [Fintype J] (s : J → Γ(L, ⊤))
    (t : ∀ j, Γ(F, L.nonvanishingLocus (s j))) :
    ∃ (N : ℕ) (τ : J → Γ(F ⊗ tensorPow L N, ⊤)), ∀ j,
      (F ⊗ tensorPow L N).presheaf.map (L.nonvanishingLocus (s j)).leTop.op (τ j) =
        tmulRight F (tensorPowSection
          (L.presheaf.map (L.nonvanishingLocus (s j)).leTop.op (s j)) N) (t j) := by
  classical
  have hc : IsCompact ((⊤ : X.Opens) : Set X) := isCompact_univ
  have hs : IsQuasiSeparated ((⊤ : X.Opens) : Set X) := isQuasiSeparated_univ
  choose n τ hτ using fun j ↦
    exists_map_eq_tmulRight_tensorPowSection F hc hs (s j) (t j)
  let N := Finset.univ.sup n
  have hn (j : J) : n j ≤ N := Finset.le_sup (Finset.mem_univ j)
  choose τ' hτ' using fun j ↦ exists_twistedExtension_of_le F (s j) (t j) (hn j) ⟨τ j, hτ j⟩
  exact ⟨N, τ', hτ'⟩

private theorem epi_of_surjective_on_affineCover {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) {I : Type*} (V : I → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (hf : ∀ i, Function.Surjective (f.app (V i))) : Epi f := by
  let e := image.ι f
  have he (i : I) : Function.Surjective (e.app (V i)) := by
    intro y
    obtain ⟨x, hx⟩ := hf i y
    exact ⟨(factorThruImage f).app (V i) x, by
      simpa only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        e, image.fac] using hx⟩
  have hopen (i : I) : IsOpenImmersion (hV i).fromSpec := (hV i).isOpenImmersion_fromSpec
  have hcov' : TopologicalSpace.IsOpenCover (fun i ↦ (hV i).fromSpec.opensRange) := by
    change iSup _ = ⊤
    simpa only [IsAffineOpen.opensRange_fromSpec] using hcov
  have he' : IsIso e := (isIso_iff_of_isOpenCover_opensRange (fun i ↦ (hV i).fromSpec) hcov' e).mpr
    fun i ↦ by
      apply (NatIso.isIso_map_iff (restrictFunctorIsoPullback (hV i).fromSpec) e).mp
      have : Mono ((restrictFunctor (hV i).fromSpec).map e) :=
        (restrictFunctor (hV i).fromSpec).map_mono e
      apply isIso_of_mono_of_surjective_sectionsFunctor_map_top
      intro y
      obtain ⟨x, hx⟩ := he i ((N.fromSpecSectionsEquiv (hV i)).symm y)
      refine ⟨(image f).fromSpecSectionsEquiv (hV i) x, ?_⟩
      change ((restrictFunctor (hV i).fromSpec).map e).app ⊤ _ = _
      rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hx, LinearEquiv.apply_symm_apply]
  rw [← image.fac f]
  infer_instance

/-- A finite-type quasicoherent sheaf becomes a quotient of a finite free sheaf
after twisting by a line bundle whose sections have a finite affine nonvanishing cover. -/
theorem exists_epi_free_twist_of_affine_nonvanishing_cover
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsFiniteType]
    {I : Type*} [Fintype I] (s : I → Γ(L, ⊤))
    (hV : ∀ i, IsAffineOpen (L.nonvanishingLocus (s i)))
    (hcov : ⨆ i, L.nonvanishingLocus (s i) = ⊤) :
    ∃ (N : ℕ) (J : Type u) (_ : Finite J)
      (q : (SheafOfModules.free J : X.Modules) ⟶ F ⊗ tensorPow L N), Epi q := by
  classical
  let V := fun i ↦ L.nonvanishingLocus (s i)
  have hfinite (i : I) : Module.Finite Γ(X, V i) Γ(F, V i) :=
    F.finite_sections_of_isAffineOpen _ (hV i)
  choose T hT using fun i ↦ (hfinite i).fg_top
  -- The universe of the finite chart index can be replaced by that of sections.
  let J := (i : I) × T i
  obtain ⟨N, τ, hτ⟩ := exists_common_twistedExtensions F
    (fun j : J ↦ s j.1) (fun j : J ↦ j.2.val)
  let K := F ⊗ tensorPow L N
  let J₀ := Set.range τ
  let P : X.Modules := SheafOfModules.free J₀
  let q : P ⟶ K :=
    K.freeHomEquiv.symm fun t ↦ K.sectionsEquivTop.symm t.val
  have hq (j : J) : ∃ a : Γ(P, ⊤), q.app ⊤ a = τ j := by
    let j₀ : J₀ := ⟨τ j, ⟨j, rfl⟩⟩
    refine ⟨P.sectionsEquivTop
      (SheafOfModules.freeSection j₀), ?_⟩
    rw [← sectionsEquivTop_sectionsMap]
    have hj : SheafOfModules.sectionsMap q (SheafOfModules.freeSection j₀) =
        K.freeHomEquiv q j₀ := (SheafOfModules.freeHomEquiv_apply (M := K) q j₀).symm
    rw [hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hq' (i : I) : Function.Surjective (q.app (V i)) := by
    let μ := tmulRight F (tensorPowSection (L.presheaf.map (V i).leTop.op (s i)) N)
    have hμ : Function.Surjective μ :=
      (bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F _ (by
        rw [nonvanishingLocus_map]
        exact le_inf le_rfl le_rfl) _).2
    let f := (sectionsFunctor (V i)).map q
    suffices h : LinearMap.range f.hom = ⊤ by
      intro y
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp h y
      exact ⟨x, (sectionsMap_apply q (V i) x).symm.trans hx⟩
    apply top_unique
    have hle : Submodule.span Γ(X, V i) (T i : Set Γ(F, V i)) ≤
        (LinearMap.range f.hom).comap μ := by
      apply Submodule.span_le.mpr
      intro t ht
      obtain ⟨a, ha⟩ := hq (⟨i, ⟨t, ht⟩⟩ : J)
      refine ⟨P.presheaf.map (V i).leTop.op a, ?_⟩
      change q.app (V i) _ = μ t
      have hn := PresheafOfModulesOfCommRing.naturality_apply q.val (V i).leTop.op a
      exact hn.trans (by
        change K.presheaf.map (V i).leTop.op (q.app ⊤ a) = μ t
        rw [ha]
        exact hτ (⟨i, ⟨t, ht⟩⟩ : J))
    rw [hT i] at hle
    intro y _
    obtain ⟨x, rfl⟩ := hμ y
    exact hle (Submodule.mem_top : x ∈ ⊤)
  have : Finite J₀ := (Set.finite_range τ).to_subtype
  have hP : P.IsQuasicoherent := (QuasicoherentSheaf.free X J₀).property
  have hL : L.IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (⟨L, inferInstance⟩ : InvertibleSheaf X)
  have hpow (d : ℕ) : (tensorPow L d).IsQuasicoherent := by
    induction d with
    | zero =>
      rw [tensorPow_zero]
      infer_instance
    | succ d ih =>
      rw [tensorPow_succ]
      infer_instance
  have hK : K.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj X F (tensorPow L N)
  exact ⟨N, J₀, inferInstance, q,
    @epi_of_surjective_on_affineCover X P K hP hK q I V hV hcov hq'⟩

end DKInequality