module

public import DKInequality.PicardAlgebraizationVanishing
public import DKInequality.PicardAlgebraizationFiltration
public import DKInequality.CartierRestrictionAux

/-! The ideal of one infinitesimal neighborhood in the next is the direct
image of the corresponding power of the conormal line. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData DKInequality.ThreefoldNegativePowers
open DKInequality.CoherentDerived DKInequality.CartierRestriction

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

section
variable {C : Type*} [Category* C] [Abelian C] {A B T U V : C}

theorem first_kernel_ι {S : ShortComplex C} (h : S.ShortExact) :
    (kernelIsoFirst h).inv ≫ kernel.ι S.g = S.f :=
  IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel _) h.fIsKernel
    WalkingParallelPair.zero

/-- The snake sequence of a composite with epic first arrow, with specified
models for its first two kernels and the actual inclusion between them. -/
def layerCokernel (f : A ⟶ B) (g : B ⟶ T) [Epi f] (u : U ⟶ V)
    (a : U ≅ kernel f) (b : V ≅ kernel (f ≫ g))
    (h : u ≫ b.hom ≫ kernel.ι (f ≫ g) = a.hom ≫ kernel.ι f) :
    cokernel u ≅ kernel g := by
  let S := kernelCokernelCompSequence f g
  have hs := kernelCokernelCompSequence_exact f g
  have he : Epi (S.map' 1 2) := (hs.exact' 1 2 3).epi_f
    ((isZero_cokernel_of_epi f).eq_of_tgt _ _)
  have hm : Mono (S.map' 0 1) := inferInstanceAs (Mono ((kernelCokernelCompSequence f g).map' 0 1))
  have ht : (kernelCokernelCompSequence.snakeInput f g).L₀.ShortExact :=
    ShortComplex.ShortExact.mk' (hs.exact' 0 1 2) hm he
  let v := kernel.map f (f ≫ g) (𝟙 _) g (by simp)
  have hw : u ≫ b.hom = a.hom ≫ v := by
    rw [← cancel_mono (kernel.ι (f ≫ g)), Category.assoc, h, Category.assoc]
    simp [v]
  exact cokernel.mapIso u v a b hw ≪≫
    (cokernelIsCokernel v).coconePointUniqueUpToIso ht.gIsCokernel

end

section
variable {X D E : Scheme.{0}}

/-- A specified presentation of the ideal as the kernel of restriction. -/
def idealKernelIso (i : D ⟶ X) [IsClosedImmersion i] (J : X.IdealSheafData) (h : i.ker = J) :
    J.sheaf ≅ kernel (restrictClosed i) :=
  eqToIso (congrArg sheaf h.symm) ≪≫ (kernelIsoFirst (closedSequence_shortExact i)).symm

theorem idealKernelIso_ι (i : D ⟶ X) [IsClosedImmersion i] (J : X.IdealSheafData) (h : i.ker = J) :
    (idealKernelIso i J h).hom ≫ kernel.ι (restrictClosed i) = J.sheafι := by
  subst J
  simp only [idealKernelIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
    Category.id_comp]
  exact first_kernel_ι (closedSequence_shortExact i)

/-- The actual quotient of the ideal powers, pushed forward to the ambient scheme. -/
def pieceIsoKernel (i : E ⟶ X) (j : D ⟶ E) [IsClosedImmersion i] [IsClosedImmersion j]
    (I : X.IdealSheafData) (m : ℕ) (hi : i.ker = I^(m+1)) (hj : (j ≫ i).ker = I^m) :
    piece I m ≅ (pushforward i).obj j.ker.sheaf := by
  have : (closedSequence j).X₂.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent (𝟙_ E.Modules))
  have : (closedSequence j).X₃.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent ((pushforward j).obj (𝟙_ D.Modules)))
  have hs := i.shortExact_pushforward_of_isAffineHom (closedSequence_shortExact j)
  let f := restrictClosed i
  let g := (pushforward i).map (restrictClosed j)
  let e := (pushforwardComp j i).app (𝟙_ D.Modules)
  have h : f ≫ g ≫ e.hom = restrictClosed (j ≫ i) := by
    rw [← Category.assoc]
    apply Scheme.Modules.hom_ext
    intro W
    apply ConcreteCategory.hom_ext
    intro x
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_app j i W) x).symm
  let a := idealKernelIso i _ hi
  let b := idealKernelIso (j ≫ i) _ hj ≪≫ (kernelIsoOfEq h).symm
  have ha : a.hom ≫ kernel.ι f = (I^(m+1)).sheafι := idealKernelIso_ι i _ hi
  have hb : b.hom ≫ kernel.ι (f ≫ g ≫ e.hom) = (I^m).sheafι := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, kernelIsoOfEq_inv_comp_ι,
      idealKernelIso_ι]
  have : Epi f := (closedSequence_shortExact i).epi_g
  exact layerCokernel f (g ≫ e.hom) (inclusion I m) a b (by rw [hb,ha,inclusion_sheafι]) ≪≫
    kernelCompMono g e.hom ≪≫ kernelIsoFirst hs

/-- The same quotient from the ideal sequence of the original divisor. -/
def pieceIsoRestriction (i : D ⟶ X) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (m : ℕ) : piece i.ker m ≅ (pushforward i).obj
      ((Scheme.Modules.pullback i).obj (i.ker^m).sheaf) := by
  let M := (i.ker^m).sheaf
  let L := (TauCeti.isEffectiveCartier_pow hi m).toInvertibleSheaf
  have hm : L.obj = M := (TauCeti.isEffectiveCartier_pow hi m).toInvertibleSheaf_obj
  have : M.IsLocallyFree := by rw [← hm]; infer_instance
  have : M.IsFiniteType := by rw [← hm]; infer_instance
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let S := (closedSequence i).map (tensorLeft M)
  have hs : S.ShortExact := shortExact_map_tensorLeft M (closedSequence_shortExact i)
  let a := (productIso hi m).symm ≪≫ β_ i.ker.sheaf M
  have hw : inclusion i.ker m ≫ (ρ_ M).inv = a.hom ≫ S.f := by
    change inclusion i.ker m ≫ (ρ_ M).inv =
      ((productIso hi m).inv ≫ (β_ _ M).hom) ≫ M ◁ i.ker.sheafι
    rw [← multiply_inclusion hi m, ← cancel_epi (productIso hi m).hom,
      productIso_multiply_assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← BraidedCategory.braiding_naturality_left, ← braiding_rightUnitor, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  let t : S.X₃ ≅ (pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (tensorRight _).mapIso (eqToIso hm.symm) ≪≫ tensorClosedIso i E ≪≫
      (pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso (eqToIso hm))
  exact cokernel.mapIso (inclusion i.ker m) S.f a (ρ_ M).symm hw ≪≫
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso hs.gIsCokernel ≪≫ t

/-- Descent of the comparison from the ambient scheme to the larger thickening. -/
def layerRestrictionIso (p : D ⟶ X) [IsClosedImmersion p] (hp : p.ker.IsEffectiveCartier)
    (m : ℕ) (i : E ⟶ X) [IsClosedImmersion i] (hi : i.ker = p.ker^(m+1))
    {Z : Scheme.{0}} (j : Z ⟶ E) [IsClosedImmersion j] (hj : (j ≫ i).ker = p.ker^m)
    (q : D ⟶ E) [IsClosedImmersion q] (hq : q ≫ i = p) :
    j.ker.sheaf ≅ (pushforward q).obj ((Scheme.Modules.pullback p).obj (p.ker^m).sheaf) := by
  let M := (Scheme.Modules.pullback p).obj (p.ker^m).sheaf
  let e : (pushforward i).obj j.ker.sheaf ≅ (pushforward i).obj ((pushforward q).obj M) :=
    (pieceIsoKernel i j p.ker m hi hj).symm ≪≫ pieceIsoRestriction p hp m ≪≫
      eqToIso (congrArg (fun f ↦ (pushforward f).obj M) hq.symm) ≪≫
      ((pushforwardComp q i).app M).symm
  exact (counitIso i j.ker.sheaf).symm ≪≫ (Scheme.Modules.pullback i).mapIso e ≪≫
    counitIso i ((pushforward q).obj M)

end

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
local notation "p" => threefoldSurfaceInclusion σ
local notation "I" => (threefoldSurfaceInclusion σ).ker

/-- The class of the restriction of the m-th ambient ideal power. -/
theorem restricted_ideal_class (m : ℕ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (p)).obj
      (TauCeti.isEffectiveCartier_pow (surfaceCartier σ hσ) m).toInvertibleSheaf) =
      (LineBundleClass.mk (surfaceHyperplane σ) ^ (3*m))⁻¹ := by
  rw [surfaceHyperplane, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.mk_toInvertibleSheaf_pow (surfaceCartier σ hσ),
    surfaceCartier_class σ hσ, inv_pow, ← pow_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_pow]

include hσ in
/-- The kernel on the larger thickening is supported on the surface and
comes from a line bundle there of class −3mH. -/
theorem layer_iso (m : ℕ) (hm : 0 < m)
    (j : ((I)^m).subscheme ⟶ ((I)^(m+1)).subscheme) [IsClosedImmersion j]
    (hj : j ≫ ((I)^(m+1)).subschemeι = ((I)^m).subschemeι) :
    ∃ P : InvertibleSheaf (threefoldSurface σ),
      LineBundleClass.mk P = (LineBundleClass.mk (surfaceHyperplane σ) ^ (3*m))⁻¹ ∧
        Nonempty (j.ker.sheaf ≅
          (pushforward (threefoldIntoThickening σ (m+1) (by omega))).obj P.obj) := by
  have hpos : 0 < m+1 := Nat.lt_succ_of_lt hm
  let L := (TauCeti.isEffectiveCartier_pow (surfaceCartier σ hσ) m).toInvertibleSheaf
  refine ⟨(InvertibleSheaf.pullback (p)).obj L, restricted_ideal_class σ hσ m, ?_⟩
  rw [InvertibleSheaf.pullback_obj_obj,
    (TauCeti.isEffectiveCartier_pow (surfaceCartier σ hσ) m).toInvertibleSheaf_obj]
  exact ⟨layerRestrictionIso (p) (surfaceCartier σ hσ) m ((I)^(m+1)).subschemeι
    (ker_subschemeι _) j (by rw [hj,ker_subschemeι])
    (threefoldIntoThickening σ (m+1) hpos) (threefoldIntoThickening_comp _ _ _)⟩

end DKInequality.PicardAlgebraization
