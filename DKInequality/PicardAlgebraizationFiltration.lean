module

public import DKInequality.PicardAlgebraizationThickening
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic

/-! The kernel of restriction through a tower of closed immersions,
and its first cohomology after tensoring by a line bundle. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.CartierRestriction
open DKInequality.CoherentDerived

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Kernels

variable {C : Type*} [Category* C] [Abelian C] {A B T : C}

theorem extension_kernel_comp (f : A ⟶ B) (g : B ⟶ T) [Epi f] :
    Extension (kernel f) (kernel (f ≫ g)) (kernel g) := by
  let S := kernelCokernelCompSequence f g
  have hs := kernelCokernelCompSequence_exact f g
  have he : Epi (S.map' 1 2) := (hs.exact' 1 2 3).epi_f
    ((isZero_cokernel_of_epi f).eq_of_tgt _ _)
  have hm : Mono (S.map' 0 1) := inferInstanceAs (Mono ((kernelCokernelCompSequence f g).map' 0 1))
  exact ⟨S.map' 0 1,S.map' 1 2,(kernelCokernelCompSequence.snakeInput f g).L₀.zero,
    ShortComplex.ShortExact.mk' (hs.exact' 0 1 2) hm he⟩

def kernelIsoFirst {S : ShortComplex C} (h : S.ShortExact) :
    kernel S.g ≅ S.X₁ :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel _) h.fIsKernel

end Kernels

variable {X D E : Scheme.{0}} (j : E ⟶ X) (r : D ⟶ E) [IsClosedImmersion j] [IsClosedImmersion r]

theorem kernel_filtration :
    Extension j.ker.sheaf (r ≫ j).ker.sheaf ((pushforward j).obj r.ker.sheaf) := by
  have : (closedSequence r).X₂.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent (𝟙_ E.Modules))
  have : (closedSequence r).X₃.IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent ((pushforward r).obj (𝟙_ D.Modules)))
  have hs := j.shortExact_pushforward_of_isAffineHom (closedSequence_shortExact r)
  let f := restrictClosed j
  let g := (pushforward j).map (restrictClosed r)
  let e := (pushforwardComp r j).app (𝟙_ D.Modules)
  have h : (f ≫ g) ≫ e.hom = restrictClosed (r ≫ j) := by
    apply Scheme.Modules.hom_ext
    intro W
    apply ConcreteCategory.hom_ext
    intro x
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_app r j W) x).symm
  have : Epi f := (closedSequence_shortExact j).epi_g
  exact (extension_kernel_comp f g).transport (kernelIsoFirst (closedSequence_shortExact j))
    ((kernelCompMono (f ≫ g) e.hom).symm ≪≫ kernelIsoOfEq h ≪≫
      kernelIsoFirst (closedSequence_shortExact (r ≫ j))) (kernelIsoFirst hs)

omit [IsClosedImmersion j] in
def tensorPush (Q : InvertibleSheaf X) (P : E.Modules) :
    Q.obj ⊗ (pushforward j).obj P ≅
      (pushforward j).obj (((InvertibleSheaf.pullback j).obj Q).obj ⊗ P) := by
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj Q
  refine (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j F).app P ≪≫
    (pushforward j).mapIso ?_
  change ((FiniteLocallyFreeSheaf.pullback j).obj F).obj ⊗ P ≅ _
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj,InvertibleSheaf.pullback_obj_obj]
  exact Iso.refl _

theorem tensor_filtration (Q : InvertibleSheaf X) :
    Extension (Q.obj ⊗ j.ker.sheaf) (Q.obj ⊗ (r ≫ j).ker.sheaf)
      ((pushforward j).obj (((InvertibleSheaf.pullback j).obj Q).obj ⊗ r.ker.sheaf)) := by
  obtain ⟨f,g,w,hs⟩ := kernel_filtration j r
  let S := (ShortComplex.mk f g w).map (tensorLeft Q.obj)
  have h : Extension S.X₁ S.X₂ S.X₃ :=
    ⟨S.f,S.g,S.zero,shortExact_map_tensorLeft Q.obj hs⟩
  exact h.transport (Iso.refl _) (Iso.refl _)
    (tensorPush j Q r.ker.sheaf)

end DKInequality.PicardAlgebraization
