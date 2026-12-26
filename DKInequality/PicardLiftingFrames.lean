module

public import DKInequality.PicardLiftingGluing
public import DKInequality.LineBundleProducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-! A change of basis gives an actual invertible sheaf. Any two
invertible sheaves with the same changes of basis are isomorphic. -/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {W V : X.Opens}

namespace ChangeOfBasis
variable (c : ChangeOfBasis U)

def unitIso (i : J) :
    _root_.SheafOfModules.unit (X.ringCatSheaf.over (U i)) ≅ c.sheaf.over (U i) :=
  have : IsIso ((c.sheaf.over (U i)).unitHomEquiv.symm
      ((c.sheaf.overSectionsEquiv (U i)).symm (c.basis i))) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm _ fun W ↦ by
      induction W using Opposite.rec with | op W => ?_
      erw [_root_.SheafOfModules.overSectionsEquiv_symm_apply_eval]
      exact c.frame_bijective i W.hom.le
  asIso ((c.sheaf.over (U i)).unitHomEquiv.symm
    ((c.sheaf.overSectionsEquiv (U i)).symm (c.basis i)))

def line (hc : ⨆ i, U i = ⊤) : InvertibleSheaf X :=
  ⟨c.sheaf,(TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofIsOpenCover X
    U (IsOpenCover.mk hc) c.unitIso).isInvertible⟩

end ChangeOfBasis

structure Frames (L : InvertibleSheaf X) (U : J → X.Opens) where
  basis : ∀ i, Γ(L.obj,U i)
  gen : ∀ i, L.obj.nonvanishingLocus (basis i) = U i

variable {L : InvertibleSheaf X}

namespace Frames
variable (b : Frames L U)

def frame (i : J) (h : W ≤ U i) : Γ(L.obj,W) :=
  L.obj.presheaf.map (homOfLE h).op (b.basis i)

theorem frame_bijective (i : J) (h : W ≤ U i) :
    Function.Bijective fun r : Γ(X,W) ↦ r • b.frame i h := by
  have hh : W ≤ L.obj.nonvanishingLocus (b.frame i h) := by
    rw [frame,nonvanishingLocus_map,b.gen,inf_eq_left.mpr h]
  exact ⟨injective_smul_of_le_nonvanishingLocus hh,surjective_smul_of_le_nonvanishingLocus hh⟩

def scalar (i : J) (h : W ≤ U i) : Γ(L.obj,W) ≃ₗ[Γ(X,W)] Γ(X,W) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X,W) _ (b.frame i h))
    (b.frame_bijective i h)).symm

theorem scalar_spec (i : J) (h : W ≤ U i) (s : Γ(L.obj,W)) :
    b.scalar i h s • b.frame i h = s := (b.scalar i h).symm_apply_apply s

theorem frame_res (i : J) (h : W ≤ U i) (k : V ≤ W) :
    L.obj.presheaf.map (homOfLE k).op (b.frame i h) = b.frame i (k.trans h) := by
  rw [frame,frame,← L.obj.presheaf.map_comp_apply]
  rfl

theorem scalar_res (i : J) (h : W ≤ U i) (k : V ≤ W) (s : Γ(L.obj,W)) :
    restrict k (b.scalar i h s) =
      b.scalar i (k.trans h) (L.obj.presheaf.map (homOfLE k).op s) := by
  apply (b.frame_bijective i (k.trans h)).injective
  beta_reduce
  rw [scalar_spec]
  have he := congrArg (L.obj.presheaf.map (homOfLE k).op) (b.scalar_spec i h s)
  rw [L.obj.map_smul,frame_res] at he
  exact he

def changes : ChangeOfBasis U where
  g i j _ hi hj := b.scalar i hi (b.frame j hj)
  res i j _ _ hi hj k := by rw [scalar_res,frame_res]
  diag i _ hi := by
    apply (b.frame_bijective i hi).injective
    beta_reduce
    rw [scalar_spec,one_smul]
  comp i j l _ hi hj hl := by
    apply (b.frame_bijective i hi).injective
    beta_reduce
    rw [mul_comm,mul_smul,scalar_spec,scalar_spec,scalar_spec]

theorem relation (i j : J) (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(L.obj,W)) :
    b.scalar i hi s = b.changes.g i j W hi hj * b.scalar j hj s := by
  apply (b.frame_bijective i hi).injective
  beta_reduce
  change b.scalar i hi s • _ = (b.scalar i hi (b.frame j hj) * _) • _
  rw [mul_comm,mul_smul,scalar_spec,scalar_spec,scalar_spec]

def tuple (s : Γ(L.obj,W)) : Γ(b.changes.sheaf,W) := by
  refine (show b.changes.Sections W from
    ⟨fun i ↦ b.scalar i inf_le_right (L.obj.presheaf.map (homOfLE inf_le_left).op s),?_⟩)
  intro i j V h hi hj
  rw [scalar_res,scalar_res,← L.obj.presheaf.map_comp_apply,← L.obj.presheaf.map_comp_apply]
  exact b.relation i j hi hj (L.obj.presheaf.map (homOfLE h).op s)

theorem coord_tuple (s : Γ(L.obj,W)) (i : J) :
    b.changes.coord (b.tuple s) i =
      b.scalar i inf_le_right (L.obj.presheaf.map (homOfLE inf_le_left).op s) := rfl

theorem tuple_res (k : V ≤ W) (s : Γ(L.obj,W)) :
    b.tuple (L.obj.presheaf.map (homOfLE k).op s) =
      b.changes.sheaf.presheaf.map (homOfLE k).op (b.tuple s) := by
  apply b.changes.coord_ext
  intro i
  rw [coord_tuple,ChangeOfBasis.coord_map,coord_tuple,scalar_res,
    ← L.obj.presheaf.map_comp_apply,← L.obj.presheaf.map_comp_apply]
  rfl

theorem tuple_add (s t : Γ(L.obj,W)) : b.tuple (s+t) = b.tuple s + b.tuple t := by
  apply b.changes.coord_ext
  intro i
  change _ = b.changes.coord (b.tuple s) i + b.changes.coord (b.tuple t) i
  rw [coord_tuple,coord_tuple,coord_tuple,map_add,map_add]

theorem tuple_smul (r : Γ(X,W)) (s : Γ(L.obj,W)) : b.tuple (r • s) = r • b.tuple s := by
  apply b.changes.coord_ext
  intro i
  rw [coord_tuple,ChangeOfBasis.coord_smul,coord_tuple,L.obj.map_smul,LinearEquiv.map_smul]
  rfl

def tuplePresheaf : L.obj.presheaf ⟶ b.changes.sheaf.presheaf where
  app W := AddCommGrpCat.ofHom (AddMonoidHom.mk' b.tuple b.tuple_add)
  naturality _ _ k := by
    ext s
    exact b.tuple_res k.unop.le s

def tupleHom : L.obj ⟶ b.changes.sheaf :=
  ⟨PresheafOfModules.homMk b.tuplePresheaf (fun _ r s ↦ b.tuple_smul r s)⟩

theorem tupleHom_basis (i : J) : b.tupleHom.app _ (b.basis i) = b.changes.basis i := by
  change b.tuple (b.basis i) = _
  apply b.changes.coord_ext
  intro j
  rw [coord_tuple,ChangeOfBasis.coord_basis]
  rfl

def tupleIso (hc : ⨆ i, U i = ⊤) : L.obj ≅ b.changes.sheaf := by
  have : IsIso b.tupleHom := by
    apply isIso_of_forall_exists_bijective_smul
    intro x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i from hc.symm ▸ trivial)
    refine ⟨U i,hi,b.basis i,fun W k ↦ ?_⟩
    rw [tupleHom_basis]
    exact b.changes.frame_bijective i k.le
  exact asIso b.tupleHom

theorem class_eq {N : InvertibleSheaf X} (a : Frames N U)
    (hc : ⨆ i, U i = ⊤) (h : b.changes = a.changes) :
    LineBundleClass.mk L = LineBundleClass.mk N := by
  apply LineBundleClass.mk_eq_mk_iff.mpr
  exact ⟨b.tupleIso hc ≪≫ eqToIso (congrArg ChangeOfBasis.sheaf h) ≪≫ (a.tupleIso hc).symm⟩

end Frames
end DKInequality.PicardLifting
