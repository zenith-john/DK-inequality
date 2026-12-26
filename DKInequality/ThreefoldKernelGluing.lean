module

public import DKInequality.ThreefoldKernel
public import DKInequality.ThreefoldTarget
public import DKInequality.LineBundleProducts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.LinearAlgebra.Basis.Fin

/-! Applying the affine elementary-transform calculation to the actual kernel sheaf. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

public section

noncomputable section

namespace DKInequality

universe u

variable {X : Scheme.{u}} {M N : X.Modules}

/-- On an open with the indicated quotient coordinates, the sections of the sheaf
kernel are the free rank-two module from the elementary-transform calculation. -/
def elementaryKernelSectionsEquiv (f : M ⟶ N) (U : X.Opens)
    (t a : Γ(X, U)) (ht : t ∈ Γ(X, U)⁰)
    (eM : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
    (eN : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U)))
    (h : eN.toLinearMap.comp ((Scheme.Modules.sectionsFunctor U).map f).hom =
      (elementaryQuotient t a).comp eM.toLinearMap) :
    Γ(kernel f, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)) := by
  let F := Scheme.Modules.sectionsFunctor U
  letI : PreservesFiniteLimits F := by
    change PreservesFiniteLimits ((_root_.SheafOfModules.forget X.ringCatSheaf) ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj (Opposite.op U))
    infer_instance
  let g := ModuleCat.ofHom (elementaryQuotient t a)
  have hg : F.map f ≫ eN.toModuleIso.hom = eM.toModuleIso.hom ≫ g := by
    ext v
    exact LinearMap.congr_fun h v
  let e := PreservesKernel.iso F f ≪≫ kernel.mapIso _ _ eM.toModuleIso eN.toModuleIso hg ≪≫
    ModuleCat.kernelIsoKer g
  exact e.toLinearEquiv.trans (elementaryKernelEquiv t a ht).symm

set_option backward.isDefEq.respectTransparency false in
/-- The two vectors in the elementary-transform basis map into the actual ambient
sheaf as the columns `(1,-a)` and `(0,t)`. -/
theorem elementaryKernelSectionsEquiv_inclusion (f : M ⟶ N) (U : X.Opens)
    (t a : Γ(X, U)) (ht : t ∈ Γ(X, U)⁰)
    (eM : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
    (eN : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U)))
    (h : eN.toLinearMap.comp ((Scheme.Modules.sectionsFunctor U).map f).hom =
      (elementaryQuotient t a).comp eM.toLinearMap)
    (x y : Γ(X, U)) :
    eM (((Scheme.Modules.sectionsFunctor U).map (kernel.ι f)).hom
      ((elementaryKernelSectionsEquiv f U t a ht eM eN h).symm (x, y))) =
        (x, -(a * x) + t * y) := by
  let F := Scheme.Modules.sectionsFunctor U
  let : PreservesFiniteLimits F := by
    change PreservesFiniteLimits ((_root_.SheafOfModules.forget X.ringCatSheaf) ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj (Opposite.op U))
    infer_instance
  let g := ModuleCat.ofHom (elementaryQuotient t a)
  have hg : F.map f ≫ eN.toModuleIso.hom = eM.toModuleIso.hom ≫ g := by
    ext z
    exact LinearMap.congr_fun h z
  let E := PreservesKernel.iso F f ≪≫ kernel.mapIso _ _ eM.toModuleIso eN.toModuleIso hg ≪≫
    ModuleCat.kernelIsoKer g
  let z := (elementaryKernelSectionsEquiv f U t a ht eM eN h).symm (x, y)
  have hz : E.hom z = elementaryKernelEquiv t a ht (x, y) := by
    change E.toLinearEquiv ((E.toLinearEquiv.trans (elementaryKernelEquiv t a ht).symm).symm
      (x, y)) = _
    simp only [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm]
    rfl
  have hι : E.hom ≫ ModuleCat.ofHom (LinearMap.ker g.hom).subtype =
      F.map (kernel.ι f) ≫ eM.toModuleIso.hom := by
    let m := (kernel.mapIso (F.map f) g eM.toModuleIso eN.toModuleIso hg).hom
    let q := (PreservesKernel.iso F f).hom
    have hm : m ≫ kernel.ι g = kernel.ι (F.map f) ≫ eM.toModuleIso.hom :=
      kernel.lift_ι _ _ _
    have hq : q ≫ kernel.ι (F.map f) = F.map (kernel.ι f) :=
      (congrArg (· ≫ kernel.ι (F.map f)) (PreservesKernel.iso_hom F f)).trans
        (kernelComparison_comp_ι f F)
    change (q ≫ m ≫ (ModuleCat.kernelIsoKer g).hom) ≫ _ = _
    simp only [Category.assoc]
    exact (congrArg (q ≫ m ≫ ·) (ModuleCat.kernelIsoKer_hom_ker_subtype g)).trans
      ((congrArg (q ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ eM.toModuleIso.hom) hq)))
  have hval := congrArg (fun m ↦ m z) hι
  change ((E.hom z : LinearMap.ker (elementaryQuotient t a)) : Γ(X, U) × Γ(X, U)) =
    eM ((F.map (kernel.ι f)).hom z) at hval
  rw [hz, elementaryKernelEquiv_apply] at hval
  exact hval.symm

/-- Local coordinates for the elementary-transform basis. -/
structure ElementaryKernelChart (f : M ⟶ N) (U : X.Opens) where
  t : Γ(X, U)
  a : Γ(X, U)
  regular : t ∈ Γ(X, U)⁰
  domainEquiv : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U))
  quotientEquiv : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U))
  row : quotientEquiv.toLinearMap.comp ((Scheme.Modules.sectionsFunctor U).map f).hom =
    (elementaryQuotient t a).comp domainEquiv.toLinearMap

/-- In the ambient frame adapted to the normalized quotient row, the actual kernel
inclusion has diagonal entries `1` and the local divisor equation `t`. -/
theorem ElementaryKernelChart.normalized_inclusion {f : M ⟶ N} {U : X.Opens}
    (c : ElementaryKernelChart f U) (x y : Γ(X, U)) :
    let z := (elementaryKernelSectionsEquiv f U c.t c.a c.regular c.domainEquiv
      c.quotientEquiv c.row).symm (x, y)
    let v := c.domainEquiv (((Scheme.Modules.sectionsFunctor U).map (kernel.ι f)).hom z)
    (v.1, c.a * v.1 + v.2) = (x, c.t * y) := by
  dsimp only
  rw [elementaryKernelSectionsEquiv_inclusion]
  simp

/-- A unit value of the second basis section on the Cartier subscheme suffices to
normalize the row. The first coefficient in the quotient ring lifts to a coefficient
in the base ring. -/
def elementaryKernelChartOfUnit (f : M ⟶ N) (U : X.Opens)
    (t : Γ(X, U)) (ht : t ∈ Γ(X, U)⁰)
    (eM : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
    (eN : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U)))
    (hu : IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (0, 1))))) :
    ElementaryKernelChart f U := by
  let R := Γ(X, U)
  let Q := R ⧸ Ideal.span ({t} : Set R)
  let φ : Γ(M, U) →ₗ[R] Γ(N, U) := ((Scheme.Modules.sectionsFunctor U).map f).hom
  let e := eN.trans (hu.unit⁻¹.mulLeftLinearEquiv R Q)
  let g : R × R →ₗ[R] Q := e.toLinearMap.comp (φ.comp eM.symm.toLinearMap)
  have hg₂ : g (0, 1) = 1 := by
    change (↑(hu.unit⁻¹) : Q) * eN (φ (eM.symm (0, 1))) = 1
    exact (congrArg (fun z : Q => (↑(hu.unit⁻¹) : Q) * z) hu.unit_spec).symm.trans
      (Units.inv_mul hu.unit)
  let a := Classical.choose (Ideal.Quotient.mk_surjective (g (1, 0)))
  have ha := Classical.choose_spec (Ideal.Quotient.mk_surjective (g (1, 0)))
  have hg : g = elementaryQuotient t a := by
    have h₁ : g (1, 0) = elementaryQuotient t a (1, 0) := by
      simpa [elementaryQuotient] using ha.symm
    have h₂ : g (0, 1) = elementaryQuotient t a (0, 1) := by
      simpa [elementaryQuotient] using hg₂
    apply LinearMap.ext
    intro v
    have hv : v.1 • ((1, 0) : R × R) + v.2 • ((0, 1) : R × R) = v := by
      apply Prod.ext <;> simp
    conv_lhs => rw [← hv, map_add, map_smul, map_smul, h₁, h₂]
    rw [← map_smul, ← map_smul, ← map_add, hv]
  refine ⟨t, a, ht, eM, e, ?_⟩
  apply LinearMap.ext
  intro v
  have hv := LinearMap.congr_fun hg (eM v)
  change e (φ (eM.symm (eM v))) = elementaryQuotient t a (eM v) at hv
  exact (congrArg (fun w : Γ(M, U) => e (φ w)) (eM.symm_apply_apply v)).symm.trans hv

/-- The two source factors can be swapped where the first section is a unit. -/
def elementaryKernelChartOfEitherUnit (f : M ⟶ N) (U : X.Opens)
    (t : Γ(X, U)) (ht : t ∈ Γ(X, U)⁰)
    (eM : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
    (eN : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U)))
    (hu : IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (1, 0)))) ∨
      IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (0, 1))))) :
    ElementaryKernelChart f U := by
  classical
  by_cases h : IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (0, 1))))
  · exact elementaryKernelChartOfUnit f U t ht eM eN h
  · refine elementaryKernelChartOfUnit f U t ht (eM.trans (LinearEquiv.prodComm _ _ _)) eN ?_
    exact hu.resolve_right h

@[simp]
theorem elementaryKernelChartOfEitherUnit_t (f : M ⟶ N) (U : X.Opens)
    (t : Γ(X, U)) (ht : t ∈ Γ(X, U)⁰)
    (eM : Γ(M, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
    (eN : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ Ideal.span ({t} : Set Γ(X, U)))
    (hu : IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (1, 0)))) ∨
      IsUnit (eN (((Scheme.Modules.sectionsFunctor U).map f).hom (eM.symm (0, 1))))) :
    (elementaryKernelChartOfEitherUnit f U t ht eM eN hu).t = t := by
  unfold elementaryKernelChartOfEitherUnit
  split <;> rfl

/-- If the section row has its elementary-transform coordinates on an affine
open cover, its actual kernel sheaf is finite locally free of rank two. -/
def elementaryKernelRankTwoOfCover (f : M ⟶ N) [(kernel f).IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hcover : ⨆ i, U i = ⊤)
    (hU : ∀ i, IsAffineOpen (U i)) (c : ∀ i, ElementaryKernelChart f (U i)) :
    { E : FiniteLocallyFreeSheaf.FixedRank X 2 // E.obj.obj = kernel f } := by
  let C := (Scheme.AffineOpenCover.ofIsOpenCover U hcover hU).openCover
  let e (i : ι) := elementaryKernelSectionsEquiv f (U i) (c i).t (c i).a
    (c i).regular (c i).domainEquiv (c i).quotientEquiv (c i).row
  have hflf : Scheme.Modules.isFiniteLocallyFree X (kernel f) := by
    apply (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback C (kernel f)).mpr
    intro i
    apply (Scheme.Modules.isFiniteLocallyFree_pullback_fromSpec_iff (kernel f) (hU i)).mpr
    exact ⟨Module.Finite.equiv (e i).symm, Module.Projective.of_equiv (e i).symm⟩
  let E : FiniteLocallyFreeSheaf X := ⟨kernel f, hflf⟩
  refine ⟨⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E 2).mpr fun x => ?_⟩, rfl⟩
  obtain ⟨y, hy⟩ := C.covers x
  let i : ι := C.idx x
  let fᵢ := (hU i).fromSpec
  let Eᵢ := (FiniteLocallyFreeSheaf.pullback fᵢ).obj E
  have hy' : fᵢ y = x := hy
  let e₁ := (kernel f).fromSpecSectionsEquiv (hU i)
  let e₂ := (moduleSpecΓFunctor.mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback fᵢ).app (kernel f) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fᵢ E).symm)).toLinearEquiv
  let b : Module.Basis (Fin 2) Γ(X, U i) (moduleSpecΓFunctor.obj Eᵢ.obj) :=
    (Module.Basis.finTwoProd _).map ((e i).symm.trans (e₁.trans e₂))
  let b' := b.reindex (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm
  have hr := congrArg (fun r : LocallyConstant (Spec Γ(X, U i)) ℕ => r y)
    (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso (Eᵢ.isoFreeOfBasis b')))
  calc
    E.rank x = Eᵢ.rank y := hy' ▸ (FiniteLocallyFreeSheaf.rank_pullback_apply fᵢ E y).symm
    _ = _ := by
      exact hr.trans ((FiniteLocallyFreeSheaf.rank_free_apply (ULift.{u} (Fin 2))
        (show Spec Γ(X, U i) from y)).trans (by simp))

/-- The standard positive twists on the projective line. -/
def threefoldProjectiveLineTwist (k : Type u) [Field k] (m : ℕ) :
    InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) m,
    inferInstance⟩

/-- The powers of the two projective coordinates give a pair of generating sections. -/
theorem threefoldProjectiveLineTwist_sections (k : Type u) [Field k] {m : ℕ} (hm : 0 < m) :
    let L := threefoldProjectiveLineTwist k m
    let _ : SheafOfModules.isInvertible (projectiveLine k) L.obj := L.property
    ∃ s₁ s₂ : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤ := by
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
  let L := threefoldProjectiveLineTwist k m
  let _ : SheafOfModules.isInvertible (projectiveLine k) L.obj := L.property
  let c (i : Fin 2) : A m := ⟨projectiveLine.coord k i ^ m, by
    simpa using SetLike.pow_mem_graded m (projectiveLine.coord_mem k i)⟩
  let s (i : Fin 2) : Γ(L.obj, ⊤) := Proj.toTwistingSheaf A (rfl : (m : ℤ) = m) ⊤ (c i)
  let v (i : ULift.{u} (Fin 2)) := projectiveLine.coord k i.down
  have hcover : ⨆ i, Proj.basicOpen A (v i) = ⊤ :=
    ((Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).iSup_comp (g := fun j ↦
      Proj.basicOpen A (projectiveLine.coord k j))).trans (projectiveLine.iSup_basicOpen_coord_eq_top k)
  have hs (i : Fin 2) : L.obj.nonvanishingLocus (s i) = Proj.basicOpen A (projectiveLine.coord k i) := by
    calc
      _ = Proj.basicOpen A (projectiveLine.coord k i ^ m) :=
        Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf v
          (fun j ↦ projectiveLine.coord_mem k j.down) hcover m (c i)
      _ = _ := Proj.basicOpen_pow A _ m hm
  exact ⟨s 0, s 1, (congrArg₂ (· ⊔ ·) (hs 0) (hs 1)).trans
    (projectiveLine.basicOpen_coord_sup_eq_top k)⟩

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s) (L : InvertibleSheaf (threefoldExceptional o))
  (σ₁ σ₂ : Γ(L.obj, ⊤))

/-- Once the exceptional curve and its twist are identified with the standard
projective line and twist, the actual exceptional quotient admits the section pair
required by the elementary transformation. -/
theorem threefoldExceptionalTwist_sections_of_iso {m : ℕ} (hm : 0 < m)
    (e : threefoldExceptional o ≅ projectiveLine k)
    (hL : ((InvertibleSheaf.pullback e.hom).obj (threefoldProjectiveLineTwist k m)).obj ≅
      (threefoldExceptionalTwist o m).obj) :
    let L := threefoldExceptionalTwist o m
    let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
    ∃ s₁ s₂ : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤ := by
  let L := threefoldExceptionalTwist o m
  let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
  let N := threefoldProjectiveLineTwist k m
  let P := (InvertibleSheaf.pullback e.hom).obj N
  let _ : SheafOfModules.isInvertible (projectiveLine k) N.obj := N.property
  let _ : SheafOfModules.isInvertible (threefoldExceptional o) P.obj := P.property
  obtain ⟨s₁, s₂, hs⟩ := threefoldProjectiveLineTwist_sections k hm
  have h (r : Γ(N.obj, ⊤)) :
      L.obj.nonvanishingLocus (hL.hom.app ⊤ (pullbackGlobal e.hom r)) =
        e.hom ⁻¹ᵁ N.obj.nonvanishingLocus r := by
    erw [Scheme.Modules.nonvanishingLocus_hom_app hL]
    exact nonvanishingLocus_pullbackGlobal e.hom N r
  refine ⟨hL.hom.app ⊤ (pullbackGlobal e.hom s₁), hL.hom.app ⊤ (pullbackGlobal e.hom s₂), ?_⟩
  rw [h, h, ← Scheme.Hom.preimage_sup, hs, Scheme.Hom.preimage_top]

/-- On an affine open where the divisor has local equation `t` and the line bundle
on its inverse image is trivialized, the sections of the actual pushforward form
the quotient module by `(t)`. -/
def threefoldExceptionalQuotientSectionsEquiv (U : (threefoldBlownUpBase o).affineOpens)
    (t : Γ(threefoldBlownUpBase o, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U =
      Ideal.span ({t} : Set Γ(threefoldBlownUpBase o, U.val)))
    (τ : Γ(L.obj, threefoldExceptionalι o ⁻¹ᵁ U.val)
      ≃ₗ[Γ(threefoldExceptional o, threefoldExceptionalι o ⁻¹ᵁ U.val)]
      Γ(threefoldExceptional o, threefoldExceptionalι o ⁻¹ᵁ U.val)) :
    Γ(threefoldExceptionalQuotient o L, U.val) ≃ₗ[Γ(threefoldBlownUpBase o, U.val)]
      Γ(threefoldBlownUpBase o, U.val) ⧸ Ideal.span ({t} : Set Γ(threefoldBlownUpBase o, U.val)) := by
  let R := Γ(threefoldBlownUpBase o, U.val)
  let V := threefoldExceptionalι o ⁻¹ᵁ U.val
  let φ : R →+* Γ(threefoldExceptional o, V) := ((threefoldExceptionalι o).app U.val).hom
  have hφ : RingHom.ker φ = Ideal.span ({t} : Set R) :=
    ((threefoldExceptionalIdeal o).ker_subschemeι_app U).trans ht
  let q := Ideal.Quotient.mk (Ideal.span ({t} : Set R))
  let e := (Ideal.quotEquivOfEq hφ.symm).trans
    (φ.quotientKerEquivOfSurjective ((threefoldExceptionalIdeal o).subschemeι_app_surjective U))
  have he (r : R) : e.symm (φ r) = q r := by
    apply e.injective
    simp [e, q]
  refine { (τ.toEquiv.trans e.symm.toEquiv) with
    map_add' := fun x y => (congrArg e.symm (τ.map_add x y)).trans (e.symm.map_add _ _)
    map_smul' := fun r x => ?_ }
  change e.symm (τ (r • x)) = r • e.symm (τ x)
  rw [pushforward_obj_smul, map_smul]
  change e.symm (φ r * τ x) = q r * e.symm (τ x)
  rw [map_mul, he]

/-- On a Cartier chart, a generating restriction of either section supplies the
elementary-transform coordinates for the actual row. -/
def threefoldKernelChartOfNonvanishing (U : (threefoldBlownUpBase o).affineOpens)
    (t : Γ(threefoldBlownUpBase o, U.val)) (ht : t ∈ Γ(threefoldBlownUpBase o, U.val)⁰)
    (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span ({t} : Set Γ(threefoldBlownUpBase o, U.val)))
    (hσ :
      let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
      threefoldExceptionalι o ⁻¹ᵁ U.val ≤ L.obj.nonvanishingLocus σ₁ ∨
        threefoldExceptionalι o ⁻¹ᵁ U.val ≤ L.obj.nonvanishingLocus σ₂) :
    ElementaryKernelChart (threefoldExceptionalSectionRow o L σ₁ σ₂) U.val := by
  classical
  let B := threefoldBlownUpBase o
  let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
  let F := Scheme.Modules.sectionsFunctor U.val
  have : PreservesBinaryBiproduct O O F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  let e := (Functor.mapBiprod F O O) ≪≫ ModuleCat.biprodIsoProd (F.obj O) (F.obj O)
  let eM : Γ(O ⊞ O, U.val) ≃ₗ[Γ(B, U.val)] (Γ(B, U.val) × Γ(B, U.val)) := e.toLinearEquiv
  have h₁ : e.hom ≫ ModuleCat.ofHom (LinearMap.fst _ (F.obj O) (F.obj O)) = F.map biprod.fst := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_fst]
  have h₂ : e.hom ≫ ModuleCat.ofHom (LinearMap.snd _ (F.obj O) (F.obj O)) = F.map biprod.snd := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_snd]
  have heM (v : Γ(O ⊞ O, U.val)) : eM v = (F.map biprod.fst v, F.map biprod.snd v) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom h₁ v
    · exact ConcreteCategory.congr_hom h₂ v
  have hl : eM.symm (1, 0) = (F.map (biprod.inl : O ⟶ O ⊞ O)) (1 : Γ(B, U.val)) := by
    apply eM.injective
    erw [LinearEquiv.apply_symm_apply, heM, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp, biprod.inl_fst, biprod.inl_snd, F.map_id O, F.map_zero O O]
    rfl
  have hr : eM.symm (0, 1) = (F.map (biprod.inr : O ⟶ O ⊞ O)) (1 : Γ(B, U.val)) := by
    apply eM.injective
    erw [LinearEquiv.apply_symm_apply, heM, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp, biprod.inr_fst, biprod.inr_snd, F.map_id O, F.map_zero O O]
    rfl
  let V := threefoldExceptionalι o ⁻¹ᵁ U.val
  let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
  have getUnit (σ : Γ(L.obj, ⊤)) (hs : V ≤ L.obj.nonvanishingLocus σ) :
      ∃ eN : Γ(threefoldExceptionalQuotient o L, U.val) ≃ₗ[Γ(B, U.val)]
          Γ(B, U.val) ⧸ Ideal.span ({t} : Set Γ(B, U.val)),
        eN (Scheme.Modules.Hom.app (threefoldExceptionalSectionMap o L σ) U.val
          (1 : Γ(B, U.val))) = 1 := by
    let a := L.obj.presheaf.map V.leTop.op σ
    let μ : Γ(threefoldExceptional o, V) →ₗ[Γ(threefoldExceptional o, V)] Γ(L.obj, V) :=
      { toFun := fun r ↦ r • a
        map_add' := fun r s ↦ add_smul r s a
        map_smul' := fun r s ↦ (smul_smul r s a).symm }
    have ha : V ≤ L.obj.nonvanishingLocus a := by
      dsimp only [a]
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl hs
    let τ := (LinearEquiv.ofBijective μ
      ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus ha,
        Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ha⟩).symm
    refine ⟨threefoldExceptionalQuotientSectionsEquiv o L U t hI τ, ?_⟩
    rw [threefoldExceptionalSectionMap_app_one]
    have hτ : τ a = 1 := τ.symm.injective ((τ.symm_apply_apply a).trans (one_smul _ a).symm)
    let φ := ((threefoldExceptionalι o).app U.val).hom
    have hφ : RingHom.ker φ = Ideal.span ({t} : Set Γ(B, U.val)) :=
      ((threefoldExceptionalIdeal o).ker_subschemeι_app U).trans hI
    let e := (Ideal.quotEquivOfEq hφ.symm).trans
      (φ.quotientKerEquivOfSurjective ((threefoldExceptionalIdeal o).subschemeι_app_surjective U))
    change e.symm (τ a) = 1
    rw [hτ, map_one]
  by_cases hs : V ≤ L.obj.nonvanishingLocus σ₁
  · let eN := Classical.choose (getUnit σ₁ hs)
    have heN := Classical.choose_spec (getUnit σ₁ hs)
    refine elementaryKernelChartOfEitherUnit _ _ t ht eM eN (Or.inl ?_)
    erw [hl, ← ModuleCat.comp_apply, ← F.map_comp, threefoldExceptionalSectionRow, biprod.inl_desc]
    exact heN ▸ isUnit_one
  · let eN := Classical.choose (getUnit σ₂ (hσ.resolve_left hs))
    have heN := Classical.choose_spec (getUnit σ₂ (hσ.resolve_left hs))
    refine elementaryKernelChartOfEitherUnit _ _ t ht eM eN (Or.inr ?_)
    erw [hr, ← ModuleCat.comp_apply, ← F.map_comp, threefoldExceptionalSectionRow, biprod.inr_desc]
    exact heN ▸ isUnit_one

@[simp]
theorem threefoldKernelChartOfNonvanishing_t (U : (threefoldBlownUpBase o).affineOpens)
    (t : Γ(threefoldBlownUpBase o, U.val)) (ht : t ∈ Γ(threefoldBlownUpBase o, U.val)⁰)
    (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span ({t} : Set Γ(threefoldBlownUpBase o, U.val)))
    (hσ : threefoldExceptionalι o ⁻¹ᵁ U.val ≤ L.obj.nonvanishingLocus σ₁ ∨
        threefoldExceptionalι o ⁻¹ᵁ U.val ≤ L.obj.nonvanishingLocus σ₂) :
    (threefoldKernelChartOfNonvanishing o L σ₁ σ₂ U t ht hI hσ).t = t := by
  by_cases hs : threefoldExceptionalι o ⁻¹ᵁ U.val ≤ L.obj.nonvanishingLocus σ₁
  · simp only [threefoldKernelChartOfNonvanishing, dite_eq_left hs]
    exact elementaryKernelChartOfEitherUnit_t _ _ _ _ _ _ _
  · simp only [threefoldKernelChartOfNonvanishing, dite_eq_right hs]
    exact elementaryKernelChartOfEitherUnit_t _ _ _ _ _ _ _

/-- The kernel defining the threefold target is quasi-coherent. -/
instance threefoldElementaryKernel_isQuasicoherent :
    (threefoldElementaryKernel o L σ₁ σ₂).IsQuasicoherent := by
  rw [threefoldElementaryKernel_eq_kernel]
  let B := threefoldBlownUpBase o
  let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
  have : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent B.ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have hD : (O ⊞ O).IsQuasicoherent := Scheme.Modules.isQuasicoherent_biprod O O
  have hQ : (threefoldExceptionalQuotient o L).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward L.obj (threefoldExceptionalι o)
  exact @Scheme.Modules.isQuasicoherent_kernel B (O ⊞ O) (threefoldExceptionalQuotient o L)
    (threefoldExceptionalSectionRow o L σ₁ σ₂) hD hQ

/-- On a locally Noetherian point blowup the kernel defining the target is finitely
presented, independently of whether the two sections generate their quotient. -/
instance threefoldElementaryKernel_isFinitePresentation
    [IsLocallyNoetherian (threefoldBlownUpBase o)] :
    (threefoldElementaryKernel o L σ₁ σ₂).IsFinitePresentation := by
  rw [threefoldElementaryKernel_eq_kernel]
  let B := threefoldBlownUpBase o
  let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
  have : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent B.ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have : O.IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso.{u, u, u}
      (TauCeti.SheafOfModules.freePUnitIsoUnit B.ringCatSheaf)
  have hD : (O ⊞ O).IsQuasicoherent := Scheme.Modules.isQuasicoherent_biprod O O
  have hF : (O ⊞ O).IsFiniteType := Scheme.Modules.isFiniteType_biprod O O
  have hQ : (threefoldExceptionalQuotient o L).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward L.obj (threefoldExceptionalι o)
  exact @Scheme.Modules.isFinitePresentation_kernel B (O ⊞ O) (threefoldExceptionalQuotient o L)
    inferInstance (threefoldExceptionalSectionRow o L σ₁ σ₂) hD hF hQ

/-- The normalized affine rows supply a rank-two witness for the exact kernel that
defines the threefold target. -/
def threefoldElementaryKernelRankTwoOfCover {ι : Type u}
    (U : ι → (threefoldBlownUpBase o).Opens) (hcover : ⨆ i, U i = ⊤)
    (hU : ∀ i, IsAffineOpen (U i))
    (c : ∀ i, ElementaryKernelChart (threefoldExceptionalSectionRow o L σ₁ σ₂) (U i)) :
    { E : FiniteLocallyFreeSheaf.FixedRank (threefoldBlownUpBase o) 2 //
      E.obj.obj = threefoldElementaryKernel o L σ₁ σ₂ } := by
  rw [threefoldElementaryKernel_eq_kernel]
  have hQC : (kernel (threefoldExceptionalSectionRow o L σ₁ σ₂)).IsQuasicoherent := by
    simpa only [threefoldElementaryKernel_eq_kernel] using
      (threefoldElementaryKernel_isQuasicoherent o L σ₁ σ₂)
  exact @elementaryKernelRankTwoOfCover _ _ _ _ hQC _ U hcover hU c

/-- The kernel chart at a point uses a parameter generating the actual
exceptional ideal in its affine base ring. -/
theorem threefoldElementaryKernel_exists_CartierChart
    (hσ :
      let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
      L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)
    (x : threefoldBlownUpBase o) :
    ∃ U : (threefoldBlownUpBase o).affineOpens, x ∈ U.val ∧
      ∃ c : ElementaryKernelChart (threefoldExceptionalSectionRow o L σ₁ σ₂) U.val,
        (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t} := by
  classical
  let B := threefoldBlownUpBase o
  let E := threefoldExceptional o
  let i := threefoldExceptionalι o
  let I := threefoldExceptionalIdeal o
  let _ : SheafOfModules.isInvertible E L.obj := L.property
  let V₁ := L.obj.nonvanishingLocus σ₁
  let V₂ := L.obj.nonvanishingLocus σ₂
  have liftOpen (V : E.Opens) : ∃ W : B.Opens, i ⁻¹ᵁ W = V := by
    obtain ⟨T, hT, hVT⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    exact ⟨⟨T, hT⟩, TopologicalSpace.Opens.ext hVT⟩
  obtain ⟨W₁, hW₁⟩ := liftOpen V₁
  obtain ⟨W₂, hW₂⟩ := liftOpen V₂
  have hRange : Set.range i = (I.support : Set B) := I.range_subschemeι
  have hcompl : i ⁻¹ᵁ I.support.compl = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    exact False.elim (hy (hRange ▸ Set.mem_range_self y))
  have neighborhood (x : B) : ∃ W : B.Opens, x ∈ W ∧
      (i ⁻¹ᵁ W ≤ V₁ ∨ i ⁻¹ᵁ W ≤ V₂) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨y, rfl⟩ := hx
      have hy : y ∈ V₁ ⊔ V₂ := hσ.ge (Set.mem_univ y)
      rcases TopologicalSpace.Opens.mem_sup.mp hy with hy₁ | hy₂
      · exact ⟨W₁, (show y ∈ i ⁻¹ᵁ W₁ from hW₁.symm ▸ hy₁), Or.inl hW₁.le⟩
      · exact ⟨W₂, (show y ∈ i ⁻¹ᵁ W₂ from hW₂.symm ▸ hy₂), Or.inr hW₂.le⟩
    · refine ⟨I.support.compl, ?_, Or.inl (hcompl.trans_le bot_le)⟩
      change x ∉ (I.support : Set B)
      rwa [← hRange]
  obtain ⟨W, hx, hW⟩ := neighborhood x
  obtain ⟨U, hU, hxU, t, ht, hI⟩ :=
    (threefoldExceptionalIdeal_isEffectiveCartier o).exists_eq_span_singleton_le W hx
  have ht' : t ∈ Γ(B, U.val)⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp ht)
  have hgen : i ⁻¹ᵁ U.val ≤ V₁ ∨ i ⁻¹ᵁ U.val ≤ V₂ :=
    hW.imp ((Set.preimage_mono hU).trans ·) ((Set.preimage_mono hU).trans ·)
  exact ⟨U, hxU, threefoldKernelChartOfNonvanishing o L σ₁ σ₂ U t ht' hI hgen,
    by simpa only [threefoldKernelChartOfNonvanishing_t] using hI⟩

/-- Two sections with no common zero on the exceptional divisor make the actual
elementary-transform kernel finite locally free of rank two. -/
theorem threefoldElementaryKernel_rankTwo_of_noCommonZero
    (hσ :
      let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
      L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤) :
    Nonempty { E : FiniteLocallyFreeSheaf.FixedRank (threefoldBlownUpBase o) 2 //
      E.obj.obj = threefoldElementaryKernel o L σ₁ σ₂ } := by
  classical
  let B := threefoldBlownUpBase o
  choose U hx c _ using threefoldElementaryKernel_exists_CartierChart o L σ₁ σ₂ hσ
  have hcover : ⨆ x, (U x).val = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact ⟨threefoldElementaryKernelRankTwoOfCover o L σ₁ σ₂ (fun x ↦ (U x).val)
    hcover (fun x ↦ (U x).property) c⟩

/-- The local freeness input of the relative Proj follows from the condition
that the two exceptional sections have no common zero. -/
theorem threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero
    (hσ :
      let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
      L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤) :
    Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L σ₁ σ₂) := by
  obtain ⟨⟨F, hF⟩⟩ := threefoldElementaryKernel_rankTwo_of_noCommonZero o L σ₁ σ₂ hσ
  exact hF ▸ F.obj.property

theorem threefoldElementaryKernel_rank_of_noCommonZero
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L σ₁ σ₂))
    (hσ :
      let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property
      L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)
    (x : threefoldBlownUpBase o) :
    FiniteLocallyFreeSheaf.rank ⟨threefoldElementaryKernel o L σ₁ σ₂, hV⟩ x = 2 := by
  obtain ⟨⟨F, hF⟩⟩ := threefoldElementaryKernel_rankTwo_of_noCommonZero o L σ₁ σ₂ hσ
  have heq : (⟨threefoldElementaryKernel o L σ₁ σ₂, hV⟩ :
      FiniteLocallyFreeSheaf (threefoldBlownUpBase o)) = F.obj :=
    ObjectProperty.FullSubcategory.ext hF.symm
  rw [heq]
  exact FiniteLocallyFreeSheaf.FixedRank.rank_apply F x

end DKInequality
