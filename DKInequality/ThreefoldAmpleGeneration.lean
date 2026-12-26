module

public import DKInequality.ThreefoldTwistedGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! Synchronizing the powers used by a finite affine cover of an ample line bundle. -/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Scheme.{u}}

theorem isInvertible_tensorPow (L : InvertibleSheaf X) (n : ℕ) :
    SheafOfModules.isInvertible X (tensorPow L.obj n) := by
  induction n with
  | zero => rw [tensorPow_zero]; exact SheafOfModules.isInvertible_tensorUnit X
  | succ n ih =>
    rw [tensorPow_succ]
    exact (SheafOfModules.isInvertible X).prop_of_iso
      (InvertibleSheaf.tensorProductObjIso L ⟨_, ih⟩)
      (InvertibleSheaf.tensorProduct L ⟨_, ih⟩).property

@[expose] def rightPow (L : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  ⟨tensorPow L.obj n, isInvertible_tensorPow L n⟩

private theorem mk_rightPow (L : InvertibleSheaf X) (n : ℕ) :
    LineBundleClass.mk (rightPow L n) = LineBundleClass.mk L ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  | succ n ih =>
    have h : LineBundleClass.mk (InvertibleSheaf.tensorProduct L (rightPow L n)) =
        LineBundleClass.mk (rightPow L (n + 1)) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨InvertibleSheaf.tensorProductObjIso L (rightPow L n)⟩
    rw [← h, LineBundleClass.mk_tensorProduct, ih, pow_succ']

private theorem sectionsMap_apply {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (e : Γ(M, U)) : (sectionsFunctor U).map f e = f.app U e := rfl

private theorem unitor_tmulRight_one {M : X.Modules} {U : X.Opens} (e : Γ(M, U)) :
    (λ_ M).hom.app U (tmulRight (𝟙_ X.Modules) e (1 : Γ(X, U))) = e := by
  have h := congrArg (fun f ↦ f ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] e))
    (Functor.LaxMonoidal.left_unitality (sectionsFunctor U) M)
  simp only [ConcreteCategory.comp_apply, sectionsFunctor_ε, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    one_smul] at h
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  rw [sectionsMap_apply] at h
  change e = (λ_ M).hom.app U
    (Functor.LaxMonoidal.μ (sectionsFunctor U) (𝟙_ X.Modules) M
      ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] e)) at h
  rw [tmulRight_apply]
  exact h.symm

private theorem nonvanishingLocus_tensorPowSection_of_basis (L : InvertibleSheaf X)
    {U : X.Opens} (s : Γ(L.obj, U)) (hs : U ≤ L.obj.nonvanishingLocus s) (n : ℕ) :
    (rightPow L n).obj.nonvanishingLocus (tensorPowSection s n) = U := by
  have : SheafOfModules.isInvertible X (tensorPow L.obj n) := isInvertible_tensorPow L n
  change (tensorPow L.obj n).nonvanishingLocus (tensorPowSection s n) = U
  refine le_antisymm (nonvanishingLocus_le _) ((le_nonvanishingLocus_iff _ (𝟙 U)).mpr ?_)
  intro W j
  rw [Category.comp_id, map_tensorPowSection]
  let e := L.obj.presheaf.map j.op s
  have hW : W ≤ L.obj.nonvanishingLocus e := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (j.le.trans hs)
  let μ := tmulRight (𝟙_ X.Modules) (tensorPowSection e n)
  have hμ : Function.Bijective μ :=
    bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus (𝟙_ X.Modules) e hW n
  have hunit : Function.Bijective ((λ_ (tensorPow L.obj n)).hom.app W) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hb : Function.Bijective (fun r : Γ(X, W) ↦
      (λ_ (tensorPow L.obj n)).hom.app W (μ r)) := hunit.comp hμ
  convert hb using 1
  ext r
  change r • tensorPowSection e n =
    (λ_ (tensorPow L.obj n)).hom.app W (μ r)
  calc
    _ = r • (λ_ (tensorPow L.obj n)).hom.app W (μ (1 : Γ(X, W))) := by
      rw [unitor_tmulRight_one]
    _ = (λ_ (tensorPow L.obj n)).hom.app W (μ r) := by
      rw [← Scheme.Modules.Hom.app_smul, ← LinearMap.map_smul]
      apply congrArg ((λ_ (tensorPow L.obj n)).hom.app W)
      exact congrArg μ ((smul_eq_mul r (1 : Γ(X, W))).trans (mul_one r))

/-- A positive tensor power of a line bundle section has the same nonvanishing locus. -/
theorem nonvanishingLocus_positive_tensorPowSection (L : InvertibleSheaf X)
    {U : X.Opens} (s : Γ(L.obj, U)) {n : ℕ} (hn : 0 < n) :
    (rightPow L n).obj.nonvanishingLocus (tensorPowSection s n) =
      L.obj.nonvanishingLocus s := by
  have : SheafOfModules.isInvertible X (tensorPow L.obj n) := isInvertible_tensorPow L n
  change (tensorPow L.obj n).nonvanishingLocus (tensorPowSection s n) =
    L.obj.nonvanishingLocus s
  let A := (tensorPow L.obj n).nonvanishingLocus (tensorPowSection s n)
  let B := L.obj.nonvanishingLocus s
  have hlocal (x : X) (hx : x ∈ U) : x ∈ A ↔ x ∈ B := by
    obtain ⟨V, e, hxV⟩ := L.obj.exists_mem_trivialization x
    let W := V ⊓ U
    let i : W ⟶ U := homOfLE inf_le_right
    let j : W ⟶ V := homOfLE inf_le_left
    let b := L.obj.presheaf.map j.op (trivializationGenerator L.obj e)
    have hW : W ≤ L.obj.nonvanishingLocus b := by
      rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl inf_le_left
    obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hW (L.obj.presheaf.map i.op s)
    have hpow := nonvanishingLocus_tensorPowSection_of_basis L b hW n
    change (tensorPow L.obj n).nonvanishingLocus (tensorPowSection b n) = W at hpow
    have eqA : W ⊓ A = X.basicOpen r := by
      rw [← nonvanishingLocus_map (M := tensorPow L.obj n), map_tensorPowSection,
        ← hr, tensorPowSection_smul, nonvanishingLocus_smul,
        hpow, inf_eq_left.mpr (X.basicOpen_le _),
        X.basicOpen_pow r hn]
    have eqB : W ⊓ B = X.basicOpen r := by
      rw [← nonvanishingLocus_map (M := L.obj), ← hr, nonvanishingLocus_smul]
      exact inf_eq_left.mpr ((X.basicOpen_le r).trans hW)
    have hxW : x ∈ W := ⟨hxV, hx⟩
    exact ⟨fun h ↦ ((show x ∈ W ⊓ B from eqB ▸ (eqA ▸ ⟨hxW, h⟩))).2,
      fun h ↦ ((show x ∈ W ⊓ A from eqA ▸ (eqB ▸ ⟨hxW, h⟩))).2⟩
  ext x
  exact ⟨fun h ↦ (hlocal x (nonvanishingLocus_le _ h)).mp h,
    fun h ↦ (hlocal x (nonvanishingLocus_le _ h)).mpr h⟩

/-- One positive power of an ample line bundle admits a finite cover by affine
nonvanishing loci of global sections. -/
theorem exists_affine_nonvanishing_cover_of_ample
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (m : ℕ) (_ : 0 < m) (I : Type u) (_ : Fintype I)
      (s : I → Γ((rightPow L m).obj, ⊤)),
      (∀ i, IsAffineOpen ((rightPow L m).obj.nonvanishingLocus (s i))) ∧
        ⨆ i, (rightPow L m).obj.nonvanishingLocus (s i) = ⊤ := by
  classical
  obtain ⟨S, hcov, hS⟩ := hL.exists_finset_isAffineOpen_nonvanishingLocus
  have hh (i : S) := hS i.val i.property
  choose hV n hn K hK t ht using hh
  let m := ∏ i : S, n i
  have hm : 0 < m := Finset.prod_pos fun i _ ↦ hn i
  have hd (i : S) : n i ∣ m := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose d hd using hd
  have hpos (i : S) : 0 < d i := by
    have := hm
    rw [hd i] at this
    exact Nat.pos_of_mul_pos_left this
  have he (i : S) : Nonempty ((rightPow (K i) (d i)).obj ≅ (rightPow L m).obj) := by
    apply LineBundleClass.mk_eq_mk_iff.mp
    rw [mk_rightPow, mk_rightPow, hK, ← pow_mul, ← hd]
  let e (i : S) := (he i).some
  let s (i : S) : Γ((rightPow L m).obj, ⊤) :=
    (e i).hom.app ⊤ (tensorPowSection (t i) (d i))
  have hs (i : S) : (rightPow L m).obj.nonvanishingLocus (s i) = i.val := by
    have h₁ : SheafOfModules.isInvertible X (rightPow L m).obj := (rightPow L m).property
    have h₂ : SheafOfModules.isInvertible X (rightPow (K i) (d i)).obj :=
      (rightPow (K i) (d i)).property
    exact (nonvanishingLocus_hom_app (e i) (tensorPowSection (t i) (d i))).trans
      ((nonvanishingLocus_positive_tensorPowSection (K i) (t i) (hpos i)).trans (ht i))
  refine ⟨m, hm, S, inferInstance, s, fun i ↦ hs i ▸ hV i, ?_⟩
  simp_rw [hs]
  apply top_unique
  intro x hx
  have hx' : x ∈ sSup (S : Set X.Opens) := hcov.symm ▸ hx
  obtain ⟨U, hU, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp hx'
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩

/-- On a quasi-separated scheme carrying an ample class, every finite-type
quasicoherent sheaf is generated by finitely many global sections after twisting
by a suitable power of an ample line bundle. -/
theorem exists_epi_free_twist_of_ample [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (n : ℕ) (J : Type u) (_ : Finite J)
      (q : (SheafOfModules.free J : X.Modules) ⟶ F ⊗ (rightPow L n).obj), Epi q := by
  have := hL.compactSpace
  obtain ⟨m, _, I, hI, s, hV, hcov⟩ := exists_affine_nonvanishing_cover_of_ample L hL
  have : SheafOfModules.isInvertible X (rightPow L m).obj := (rightPow L m).property
  obtain ⟨N, J, hJ, q, hq⟩ := exists_epi_free_twist_of_affine_nonvanishing_cover F s hV hcov
  have hi : Nonempty ((rightPow (rightPow L m) N).obj ≅ (rightPow L (m * N)).obj) := by
    apply LineBundleClass.mk_eq_mk_iff.mp
    simp only [mk_rightPow, pow_mul]
  let e := (tensorLeft F).mapIso hi.some
  exact ⟨m * N, J, hJ, q ≫ e.hom, inferInstance⟩

end DKInequality