module

public import DKInequality.PicardLiftingCharts
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The sheaf of regular functions with a prescribed change of basis.
The convention is that gᵢⱼ expresses the j-th basis in the i-th basis. -/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens}

@[simp] theorem restrict_self {W : X.Opens} (h : W ≤ W) (x : Γ(X,W)) : restrict h x = x := by
  change X.presheaf.map (𝟙 _) x = _
  rw [X.presheaf.map_id]
  rfl

structure ChangeOfBasis (U : J → X.Opens) where
  g : ∀ (i j : J) (W : X.Opens), W ≤ U i → W ≤ U j → Γ(X,W)
  res : ∀ i j W V hi hj (k : V ≤ W), restrict k (g i j W hi hj) =
    g i j V (k.trans hi) (k.trans hj)
  diag : ∀ i W hi, g i i W hi hi = 1
  comp : ∀ i j l W hi hj hl, g i j W hi hj * g j l W hj hl = g i l W hi hl

namespace ChangeOfBasis
variable (c : ChangeOfBasis U) {W V : X.Opens}

abbrev Tuples (U : J → X.Opens) (W : X.Opens) := ∀ i, Γ(X,W ⊓ U i)

def scalars (U : J → X.Opens) (W : X.Opens) : Γ(X,W) →+* Tuples U W :=
  RingHom.pi fun _ ↦ restrict inf_le_left

def compatibleSections (W : X.Opens) : AddSubgroup (Tuples U W) where
  carrier := {s | ∀ i j (V : X.Opens) (h : V ≤ W) (hi : V ≤ U i) (hj : V ≤ U j),
    restrict (le_inf h hi) (s i) = c.g i j V hi hj * restrict (le_inf h hj) (s j)}
  zero_mem' := by
    intro i j V h hi hj
    simp
  add_mem' := by
    intro s t hs ht i j V h hi hj
    simp only [Pi.add_apply,map_add,mul_add,hs i j V h hi hj,ht i j V h hi hj]
  neg_mem' := by
    intro s hs i j V h hi hj
    simp only [Pi.neg_apply,map_neg,mul_neg,hs i j V h hi hj]

abbrev Sections (W : X.Opens) := ↥(c.compatibleSections W)

abbrev familyModule (U : J → X.Opens) (W : X.Opens) := Module.compHom (Tuples U W) (scalars U W)

def sectionModule (W : X.Opens) :
    letI := familyModule U W
    Submodule Γ(X,W) (Tuples U W) := by
  letI := familyModule U W
  refine { (c.compatibleSections W) with smul_mem' := ?_ }
  intro r s hs i j V h hi hj
  change restrict (le_inf h hi) (restrict inf_le_left r * s i) =
    _ * restrict (le_inf h hj) (restrict inf_le_left r * s j)
  rw [map_mul,map_mul,restrict_twice,restrict_twice,hs i j V h hi hj,mul_left_comm]

abbrev obj (W : X.Opens) : ModuleCat.{0} (X.ringCatSheaf.obj.obj (op W)) :=
  letI := familyModule U W
  ModuleCat.of Γ(X,W) ↥(c.sectionModule W)

def resTuple (k : V ≤ W) (s : c.Sections W) : c.Sections V := by
  refine ⟨fun i ↦ restrict (inf_le_inf_right (U i) k) (s.val i),?_⟩
  intro i j Z h hi hj
  rw [restrict_twice,restrict_twice]
  exact s.property i j Z (h.trans k) hi hj

def presheaf : PresheafOfModules X.ringCatSheaf.obj where
  obj W := c.obj W.unop
  map {W V} i := ModuleCat.semilinearMapAddEquiv (X.ringCatSheaf.obj.map i).hom
    (c.obj W.unop) (c.obj V.unop)
    { toFun := c.resTuple i.unop.le
      map_add' := by
        intro s t
        apply Subtype.ext
        funext j
        exact map_add (restrict (inf_le_inf_right (U j) i.unop.le)) (s.val j) (t.val j)
      map_smul' := by
        intro r s
        apply Subtype.ext
        funext j
        change restrict (inf_le_inf_right (U j) i.unop.le) (restrict inf_le_left r * s.val j) =
          restrict inf_le_left (restrict i.unop.le r) *
            restrict (inf_le_inf_right (U j) i.unop.le) (s.val j)
        rw [map_mul,restrict_twice,restrict_twice] }
  map_id W := by
    ext s
    apply Subtype.ext
    funext j
    exact restrict_self _ (s.val j)
  map_comp i j := by
    ext s
    apply Subtype.ext
    funext l
    exact (restrict_twice (inf_le_inf_right (U l) j.unop.le)
      (inf_le_inf_right (U l) i.unop.le) (s.val l)).symm

private theorem glue {ι : Type} (B : ι → X.Opens) (s : ∀ i, c.Sections (B i))
    (h : ∀ i j, c.resTuple (inf_le_left (a := B i) (b := B j)) (s i) =
      c.resTuple inf_le_right (s j)) (l : J) :
    ∃! v : Γ(X,(⨆ i, B i) ⊓ U l), ∀ i, restrict (inf_le_inf_right (U l) (le_iSup B i)) v =
      (s i).val l := by
  refine X.sheaf.existsUnique_gluing' (fun i ↦ B i ⊓ U l) _ (fun i ↦
    homOfLE (inf_le_inf_right (U l) (le_iSup B i))) (by rw [iSup_inf_eq]) (fun i ↦ (s i).val l) ?_
  intro i j
  let V := B i ⊓ U l ⊓ (B j ⊓ U l)
  have e : V ≤ (B i ⊓ B j) ⊓ U l :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have he := congrArg (fun x ↦ restrict e (x.val l)) (h i j)
  change restrict e (restrict _ ((s i).val l)) = restrict e (restrict _ ((s j).val l)) at he
  rw [restrict_twice,restrict_twice] at he
  exact he

theorem isSheaf : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
    c.presheaf.presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι B s hs ↦ ?_
  let f : ∀ i, c.Sections (B i) := s
  have hg := c.glue B f hs
  unfold ExistsUnique at hg
  choose v hv hv' using hg
  have hm : v ∈ c.compatibleSections (⨆ i, B i) := by
    intro i j V h hi hj
    refine X.sheaf.eq_of_locally_eq' (fun k ↦ V ⊓ B k) V
      (fun _ ↦ homOfLE inf_le_left) (by rw [← inf_iSup_eq,inf_eq_left.mpr h]) _ _ ?_
    intro k
    have he (l : J) (hl : V ≤ U l) :
        restrict (inf_le_left (a := V) (b := B k)) (restrict (le_inf h hl) (v l)) =
          restrict (le_inf inf_le_right (inf_le_left.trans hl)) ((f k).val l) := by
      rw [← hv l k,restrict_twice,restrict_twice]
    change restrict inf_le_left _ = restrict inf_le_left _
    rw [map_mul,he i hi,he j hj,c.res]
    exact (f k).property i j _ inf_le_right _ _
  let x : c.Sections (⨆ i, B i) := ⟨v,hm⟩
  refine ⟨x,fun i ↦ Subtype.ext (funext fun l ↦ hv l i),?_⟩
  intro y hy
  apply Subtype.ext
  funext l
  apply hv' l
  intro i
  exact congrArg (fun z : c.Sections (B i) ↦ z.val l) (hy i)

def sheaf : X.Modules := ⟨c.presheaf,c.isSheaf⟩

/-- The j-th column is the j-th local basis vector. -/
def basis (j : J) : Γ(c.sheaf,U j) := by
  refine (show c.Sections (U j) from ⟨fun i ↦ c.g i j _ inf_le_right inf_le_left,?_⟩)
  intro i l V h hi hl
  rw [c.res,c.res,c.comp]

def coord (s : Γ(c.sheaf,W)) (i : J) : Γ(X,W ⊓ U i) := (show c.Sections W from s).val i

theorem coord_map (k : V ≤ W) (s : Γ(c.sheaf,W)) (i : J) :
    c.coord (c.sheaf.presheaf.map (homOfLE k).op s) i =
      restrict (inf_le_inf_right (U i) k) (c.coord s i) := rfl

theorem coord_smul (r : Γ(X,W)) (s : Γ(c.sheaf,W)) (i : J) :
    c.coord (r • s) i = restrict inf_le_left r * c.coord s i := rfl

theorem coord_basis (i j : J) : c.coord (c.basis j) i = c.g i j _ inf_le_right inf_le_left :=
  rfl

theorem coord_ext {s t : Γ(c.sheaf,W)} (h : ∀ i, c.coord s i = c.coord t i) :
    s = t := Subtype.ext (funext h)

def frame (i : J) (h : W ≤ U i) : Γ(c.sheaf,W) :=
  c.sheaf.presheaf.map (homOfLE h).op (c.basis i)

theorem coord_frame (i j : J) (h : W ≤ U j) :
    c.coord (c.frame j h) i = c.g i j _ inf_le_right (inf_le_left.trans h) := by
  rw [frame,coord_map,coord_basis,c.res]

theorem frame_change (i j : J) (hi : W ≤ U i) (hj : W ≤ U j) :
    c.frame j hj = c.g i j W hi hj • c.frame i hi := by
  apply c.coord_ext
  intro l
  rw [coord_smul,coord_frame,coord_frame,c.res,mul_comm,c.comp]

def coefficient (i : J) (h : W ≤ U i) (s : Γ(c.sheaf,W)) : Γ(X,W) :=
  restrict (le_inf le_rfl h) (c.coord s i)

theorem coefficient_smul_frame (i : J) (h : W ≤ U i) (r : Γ(X,W)) :
    c.coefficient i h (r • c.frame i h) = r := by
  rw [coefficient,coord_smul,coord_frame,c.diag,mul_one,restrict_twice,restrict_self]

theorem coefficient_spec (i : J) (h : W ≤ U i) (s : Γ(c.sheaf,W)) :
    c.coefficient i h s • c.frame i h = s := by
  apply c.coord_ext
  intro j
  rw [coord_smul,coefficient,restrict_twice,coord_frame,mul_comm]
  have he := (show c.Sections W from s).property j i (W ⊓ U j) inf_le_left
    inf_le_right (inf_le_left.trans h)
  rw [restrict_self] at he
  exact he.symm

theorem frame_bijective (i : J) (h : W ≤ U i) :
    Function.Bijective fun r : Γ(X,W) ↦ r • c.frame i h :=
  ⟨Function.LeftInverse.injective (c.coefficient_smul_frame i h),
   Function.RightInverse.surjective (c.coefficient_spec i h)⟩

end ChangeOfBasis
end DKInequality.PicardLifting
