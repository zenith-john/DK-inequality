module

public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import DKInequality.Category
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! The affine module-support step in (lem:affine-support). -/

@[expose] public section

namespace DKInequality

open CategoryTheory

/-- On an exceptional object the scalar endomorphisms are the entire endomorphism algebra. -/
noncomputable def exceptionalEndAlgEquiv {k C : Type*} [Field k] [Category* C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] {Q : C} (hQ : IsExceptional k Q) :
    End Q ≃ₐ[k] k :=
  have h := (End.linearEquiv (R := k) (X := Q)).finrank_eq.trans hQ.1
  (AlgEquiv.ofBijective (Algebra.ofId k (End Q))
    (Module.Free.bijective_algebraMap_of_finrank_eq_one h)).symm

/-- For a finite module on an affine chart over `Spec R`, annihilation by the kernel of an
evaluation implies support in the inverse image of the corresponding closed point. -/
theorem affine_support_in_fiber {k R S M : Type*} [Field k]
    [CommRing R] [CommRing S] [Algebra k R]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    (g : R →+* S) (eval : R →ₐ[k] k)
    (h : ∀ r ∈ RingHom.ker eval.toRingHom, ∀ m : M, g r • m = 0) :
    ∃ p : PrimeSpectrum R, p.asIdeal.IsMaximal ∧
      Module.support S M ⊆ PrimeSpectrum.comap g ⁻¹' ({p} : Set (PrimeSpectrum R)) := by
  have hsurj : Function.Surjective eval.toRingHom := fun c ↦
    ⟨algebraMap k R c, eval.commutes c⟩
  let p : PrimeSpectrum R := ⟨RingHom.ker eval.toRingHom, RingHom.ker_isPrime _⟩
  have hp : p.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective eval.toRingHom hsurj
  refine ⟨p, hp, ?_⟩
  intro q hq
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hq
  have hincl : p.asIdeal ≤ (PrimeSpectrum.comap g q).asIdeal := by
    intro r hr
    exact hq (Module.mem_annihilator.mpr (h r hr))
  have heq : p.asIdeal = (PrimeSpectrum.comap g q).asIdeal :=
    hp.eq_of_le (PrimeSpectrum.comap g q).isPrime.ne_top hincl
  exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext heq.symm)

/-- The function action on an exceptional object determines one closed point for every
affine chart and every cohomological degree. The functors evaluate the cohomology sheaves
on the charts, and the compatibility hypothesis identifies the induced action there. -/
theorem exceptional_affine_support_in_fiber
    {k R C : Type*} [Field k] [CommRing R] [Algebra k R]
    [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    {Q : C} (hQ : IsExceptional k Q) (act : R →ₐ[k] End Q)
    {Chart : Type*} (S : Chart → Type*) [∀ a, CommRing (S a)]
    (g : ∀ a, R →+* S a) (H : ∀ a, ℤ → C ⥤ ModuleCat (S a))
    [∀ a n, (H a n).PreservesZeroMorphisms]
    [∀ a n, Module.Finite (S a) ((H a n).obj Q)]
    (hact : ∀ a n r (m : (H a n).obj Q),
      (H a n).map (act r).asHom m = g a r • m) :
    ∃ p : PrimeSpectrum R, p.asIdeal.IsMaximal ∧
      ∀ a n, Module.support (S a) ((H a n).obj Q) ⊆
        PrimeSpectrum.comap (g a) ⁻¹' ({p} : Set (PrimeSpectrum R)) := by
  let e := exceptionalEndAlgEquiv hQ
  let eval := e.toAlgHom.comp act
  have hsurj : Function.Surjective eval.toRingHom := fun c ↦
    ⟨algebraMap k R c, eval.commutes c⟩
  let p : PrimeSpectrum R := ⟨RingHom.ker eval.toRingHom, RingHom.ker_isPrime _⟩
  have hp : p.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective eval.toRingHom hsurj
  refine ⟨p, hp, fun a n q hq ↦ ?_⟩
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hq
  have hincl : p.asIdeal ≤ (PrimeSpectrum.comap (g a) q).asIdeal := by
    intro r hr
    change e (act r) = 0 at hr
    have hzero : act r = 0 := e.injective (hr.trans (map_zero e).symm)
    apply hq
    refine Module.mem_annihilator.mpr fun m ↦ ?_
    rw [← hact a n r m, hzero, End.zero_asHom, (H a n).map_zero]
    rfl
  exact Set.mem_singleton_iff.mpr
    (PrimeSpectrum.ext (hp.eq_of_le (PrimeSpectrum.comap (g a) q).isPrime.ne_top hincl).symm)

open AlgebraicGeometry TopologicalSpace Opposite

/-- A function on the base acts on a sheaf by multiplying by its restriction to each open. -/
noncomputable def schemeFunctionCenter {X Y : Scheme} (f : X ⟶ Y) :
    Γ(Y, ⊤) →+* CatCenter X.Modules where
  toFun r := End.of
    { app := fun M ↦
        ⟨{
          app := fun U ↦ ModuleCat.ofHom
            { toFun := fun m ↦ f.appLE ⊤ U.unop (by simp) r • m
              map_add' := smul_add _
              map_smul' := fun a m ↦ by
                have h (s t : Γ(X, U.unop)) (v : Γ(M, U.unop)) :
                    s • (t • v) = t • (s • v) := by rw [← mul_smul, mul_comm, mul_smul]
                exact h _ a m }
          naturality := fun {U V} i ↦ by
            ext m
            change f.appLE ⊤ V.unop (by simp) r • M.val.map i m =
              M.val.map i (f.appLE ⊤ U.unop (by simp) r • m)
            rw [M.val.map_smul]
            congr 1
            exact congr($(f.appLE_map (U := ⊤) (by simp) i) r).symm }⟩
      naturality := fun {M N} φ ↦ by
        apply Scheme.Modules.hom_ext
        intro U
        ext m
        change f.appLE ⊤ U (by simp) r • φ.app U m =
          φ.app U (f.appLE ⊤ U (by simp) r • m)
        rw [Scheme.Modules.Hom.app_smul] }
  map_one' := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    change f.appLE ⊤ U (by simp) 1 • m = m
    simp
  map_mul' r s := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    change f.appLE ⊤ U (by simp) (r * s) • m =
      f.appLE ⊤ U (by simp) r • f.appLE ⊤ U (by simp) s • m
    simp [mul_smul]
  map_zero' := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    change f.appLE ⊤ U (by simp) 0 • m = 0
    simp
  map_add' r s := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    change f.appLE ⊤ U (by simp) (r + s) • m =
      f.appLE ⊤ U (by simp) r • m + f.appLE ⊤ U (by simp) s • m
    simp [add_smul]

/-- For a morphism to an affine scheme, the cohomology sheaves of an exceptional object
have their stalk support in a single closed fiber. The endomorphism action must agree
with multiplication by pullbacks of functions on the affine opens. -/
theorem exceptional_scheme_affine_support
    {k : Type*} [Field k] {X Y : Scheme} [IsAffine Y] (f : X ⟶ Y)
    (hY : IsAffineOpen (⊤ : Y.Opens)) [Algebra k Γ(Y, ⊤)]
    [HasDerivedCategory X.Modules] [Linear k (DerivedCategory X.Modules)]
    {Q : DerivedCategory X.Modules} (hQ : IsExceptional k Q)
    (act : Γ(Y, ⊤) →ₐ[k] End Q)
    (hqc : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj Q).IsQuasicoherent)
    (hfinite : ∀ (U : X.affineOpens) (n : ℤ),
      Module.Finite Γ(X, U) Γ((DerivedCategory.homologyFunctor X.Modules n).obj Q, U))
    (hact : ∀ (U : X.affineOpens) (n : ℤ) (r : Γ(Y, ⊤))
      (m : Γ((DerivedCategory.homologyFunctor X.Modules n).obj Q, U)),
      ((DerivedCategory.homologyFunctor X.Modules n).map (act r).asHom).app U m =
        f.appLE ⊤ U (by simp) r • m) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧
      ∀ (n : ℤ) (x : X), Nontrivial
        (((DerivedCategory.homologyFunctor X.Modules n).obj Q).presheaf.stalk x) → f x = y := by
  let g (U : X.affineOpens) : Γ(Y, ⊤) →+* Γ(X, U) := (f.appLE ⊤ U (by simp)).hom
  let H (U : X.affineOpens) (n : ℤ) :
      DerivedCategory X.Modules ⥤ ModuleCat Γ(X, U) :=
    DerivedCategory.homologyFunctor X.Modules n ⋙ Scheme.Modules.toPresheafOfModules X ⋙
      PresheafOfModules.evaluation _ (.op U.1)
  let (U : X.affineOpens) (n : ℤ) : Module.Finite Γ(X, U) ((H U n).obj Q) := hfinite U n
  let (U : X.affineOpens) (n : ℤ) : (H U n).PreservesZeroMorphisms :=
    ⟨fun _ _ ↦ by
      simp [H, Functor.comp_map]
      rfl⟩
  obtain ⟨p, hp, hs⟩ :=
    exceptional_affine_support_in_fiber hQ act (fun U : X.affineOpens ↦ Γ(X, U)) g H hact
  refine ⟨hY.fromSpec p, ?_, ?_⟩
  · have hc : IsClosed ({p} : Set (Spec Γ(Y, ⊤))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hp
    rw [show hY = isAffineOpen_top Y from Subsingleton.elim _ _, IsAffineOpen.fromSpec_top]
    change IsClosed ({Y.isoSpec.inv.homeomorph p} : Set Y)
    rw [← Set.image_singleton (f := Y.isoSpec.inv.homeomorph) (a := p)]
    exact Y.isoSpec.inv.homeomorph.isClosedMap _ hc
  · intro n x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    let M := (DerivedCategory.homologyFunctor X.Modules n).obj Q
    let : M.IsQuasicoherent := hqc n
    have := M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
    let := M.moduleSectionStalk (U := U) ⟨x, hxU⟩
    have hx' : hU.primeIdealOf ⟨x, hxU⟩ ∈ Module.support Γ(X, U) Γ(M, U) :=
      Module.mem_support_iff.mpr
        ((IsLocalizedModule.iso (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
          (M.germₗ ⟨x, hxU⟩)).toEquiv.nontrivial_congr.mpr hx)
    have hfx : hY.primeIdealOf ⟨f x, by simp⟩ = p := by
      rw [← IsAffineOpen.comap_primeIdealOf_appLE ⊤ hY U hU (by simp) hxU]
      exact Set.mem_singleton_iff.mp (hs ⟨U, hU⟩ n hx')
    exact (hY.fromSpec_primeIdealOf ⟨f x, by simp⟩).symm.trans (congrArg hY.fromSpec hfx)

end DKInequality
