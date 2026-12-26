module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic.FinCases

/-! Detecting an additive Čech coboundary on ordered affine charts by
maps out of sheaf cohomology. We use TauCeti's comparison, including its
naturality for maps of quasi-coherent sheaves. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Z := AddCommGrpCat.of ℤ

private theorem primitive_of_zero (C : CochainComplex AddCommGrpCat.{0} ℕ)
    (x : Z ⟶ C.X 2) (hx : x ≫ C.d 2 3 = 0)
    (h : C.liftCycles x 3 (by simp) hx ≫ C.homologyπ 2 = 0) :
    ∃ y : Z ⟶ C.X 1, y ≫ C.d 1 2 = x := by
  let S := ShortComplex.mk (C.toCycles 1 2) (C.homologyπ 2) (C.toCycles_comp_homologyπ 1 2)
  have he := S.exact_of_g_is_cokernel (C.homologyIsCokernel 1 2 (by simp))
  obtain ⟨y,hy⟩ := S.ab_exact_iff.mp he (C.liftCycles x 3 (by simp) hx (1 : ℤ))
    (ConcreteCategory.congr_hom h (1 : ℤ))
  have hy' : AddCommGrpCat.asHom y ≫ C.toCycles 1 2 = C.liftCycles x 3 (by simp) hx := by
    apply AddCommGrpCat.int_hom_ext
    change C.toCycles 1 2 (AddCommGrpCat.asHom y (1 : ℤ)) = _
    simpa using hy
  exact ⟨AddCommGrpCat.asHom y, by rw [← C.toCycles_i 1 2,← Category.assoc,hy',
    C.liftCycles_i]⟩

variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)

abbrev meet {n : ℕ} (a : Fin n → J) : X.Opens := ∏ᶜ fun j ↦ U (a j)

theorem meet_le {n : ℕ} (a : Fin n → J) (i : Fin n) : meet U a ≤ U (a i) :=
  (Pi.π (fun j ↦ U (a j)) i).le

theorem le_meet {n : ℕ} (a : Fin n → J) {W : X.Opens} (h : ∀ i, W ≤ U (a i)) :
    W ≤ meet U a :=
  (Pi.lift (f := fun i ↦ U (a i)) (fun i ↦ homOfLE (h i))).le

abbrev presh (M : X.Modules) := ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
abbrev complex (M : X.Modules) := (cechComplexFunctor U).obj (presh M)
abbrev Cochain (M : X.Modules) (n : ℕ) := ∀ a : Fin (n+1) → J, Γ(M, meet U a)

variable {U} {M N : X.Modules} {n : ℕ}

def pack (x : Cochain U M n) : Z ⟶ (complex U M).X n :=
  Pi.lift (fun a : Fin (n+1) → J ↦ AddCommGrpCat.asHom (G := (presh M).obj (.op (meet U a))) (x a))

def unpack (x : Z ⟶ (complex U M).X n) : Cochain U M n :=
  fun a ↦ (x ≫ Pi.π (fun b : Fin (n+1) → J ↦ (presh M).obj (.op (meet U b))) a) (1 : ℤ)

private theorem unpack_pack (x : Cochain U M n) : unpack (pack x) = x := by
  funext a
  unfold unpack pack
  erw [Pi.lift_comp_π]
  simp

private theorem pack_unpack (x : Z ⟶ (complex U M).X n) : pack (unpack x) = x := by
  apply Pi.hom_ext
  intro a
  erw [pack,Pi.lift_comp_π]
  apply AddCommGrpCat.int_hom_ext
  simp [unpack]
  rfl

def mapCochain (f : M ⟶ N) (x : Cochain U M n) : Cochain U N n :=
  fun a ↦ f.app _ (x a)

private theorem pack_map (f : M ⟶ N) (x : Cochain U M n) :
    pack (mapCochain f x) =
      pack x ≫ ((cechComplexFunctor U).map ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom).f n := by
  apply Pi.hom_ext
  intro a
  erw [Category.assoc, cechComplexFunctor_map_f_π, ← Category.assoc,
    pack, pack, Pi.lift_comp_π, Pi.lift_comp_π]
  apply AddCommGrpCat.int_hom_ext
  simp [mapCochain]
  rfl

def delta (x : Cochain U M n) : Cochain U M (n+1) :=
  unpack (pack x ≫ (complex U M).d n (n+1))

private def value (G : AddCommGrpCat.{0}) : (Z ⟶ G) →+ G where
  toFun f := f (1 : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem delta_apply (x : Cochain U M n) (a : Fin (n+2) → J) :
    delta x a = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      M.presheaf.map (homOfLE (show meet U a ≤ meet U (a ∘ i.succAbove) from
        le_meet U _ (fun j ↦ meet_le U a (i.succAbove j)))).op (x (a ∘ i.succAbove)) := by
  unfold delta unpack complex
  erw [Category.assoc,cechComplexFunctor_obj_d_comp_π,Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, ← Category.assoc, pack, Pi.lift_comp_π]
  change value ((presh M).obj (.op (meet U a))) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  simp [value]
  rfl

theorem delta_map (f : M ⟶ N) (x : Cochain U M n) :
    delta (mapCochain f x) = mapCochain f (delta x) := by
  apply Function.LeftInverse.injective (fun x ↦ unpack_pack (U := U) (n := n+1) (M := N) x)
  unfold delta
  rw [pack_unpack,pack_map,pack_map,pack_unpack,Category.assoc,HomologicalComplex.Hom.comm,
    Category.assoc]

section
variable [Finite J] (ha : ∀ s : Finset J, s.Nonempty → IsAffineOpen (s.inf U))
  (hc : ⨆ i, U i = ⊤) [M.IsQuasicoherent] [N.IsQuasicoherent]

include ha hc in
/-- A family detecting zero in H² detects Čech coboundaries on the
chosen cover. No restriction on the size of the family is needed. -/
theorem primitive_of_detected {T : Type} (f : T → (M ⟶ N))
    (hdetect : ∀ z : Cohomology M 2, (∀ t, cohomologyMap (f t) 2 z = 0) → z = 0)
    (x : Cochain U M 2) (hx : delta x = 0)
    (h : ∀ t, ∃ y : Cochain U N 1, delta y = mapCochain (f t) x) :
    ∃ y : Cochain U M 1, delta y = x := by
  have hzero : pack x ≫ (complex U M).d 2 3 = 0 := by
    rw [← pack_unpack (pack x ≫ _)]
    change pack (delta x) = _
    rw [hx]
    apply Pi.hom_ext
    intro a
    erw [pack, Pi.lift_comp_π, zero_comp]
    apply AddCommGrpCat.int_hom_ext
    simp
  let c := (complex U M).liftCycles (pack x) 3 (by simp) hzero
  let e := homologyCechComplexIsoCohomology U ha hc M 2
  suffices hh : c ≫ (complex U M).homologyπ 2 ≫ e.hom = 0 by
    have hz : c ≫ (complex U M).homologyπ 2 = 0 := by
      rw [← cancel_mono e.hom, Category.assoc,zero_comp]
      exact hh
    obtain ⟨y,hy⟩ := primitive_of_zero _ _ hzero hz
    exact ⟨unpack y,by rw [delta,pack_unpack,hy,unpack_pack]⟩
  apply AddCommGrpCat.int_hom_ext
  apply hdetect
  intro t
  obtain ⟨y,hy⟩ := h t
  let F := (cechComplexFunctor U).map ((SheafOfModules.toSheaf X.ringCatSheaf).map (f t)).hom
  have hh : c ≫ HomologicalComplex.cyclesMap F 2 = pack y ≫ (complex U N).toCycles 1 2 := by
    rw [← cancel_mono ((complex U N).iCycles 2), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i,HomologicalComplex.toCycles_i,← Category.assoc,
      show c ≫ (complex U M).iCycles 2 = pack x from HomologicalComplex.liftCycles_i ..]
    have h' := congrArg pack hy
    rw [delta, pack_unpack, pack_map] at h'
    exact h'.symm
  have ht : (c ≫ (complex U M).homologyπ 2 ≫ e.hom) ≫ (cohomologyFunctor X 2).map (f t) = 0 := by
    unfold e
    rw [Category.assoc,Category.assoc,← homologyMap_comp_homologyCechComplexIsoCohomology_hom U ha hc (f t) 2,
      HomologicalComplex.homologyπ_naturality_assoc,← Category.assoc,hh,Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ_assoc,zero_comp,comp_zero]
  rw [cohomologyFunctor_map] at ht
  exact ConcreteCategory.congr_hom ht (1 : ℤ)

end

abbrev face (x : Cochain U M n) (a : Fin (n+2) → J) (i : Fin (n+2)) : Γ(M,meet U a) :=
  M.presheaf.map (homOfLE (show meet U a ≤ meet U (a ∘ i.succAbove) from
    le_meet U _ (fun j ↦ meet_le U a (i.succAbove j)))).op (x (a ∘ i.succAbove))

theorem delta_one (x : Cochain U M 1) (a : Fin 3 → J) :
    delta x a = face x a 0 - face x a 1 + face x a 2 := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ, face, sub_eq_add_neg, add_assoc]

theorem delta_two (x : Cochain U M 2) (a : Fin 4 → J) :
    delta x a = face x a 0 - face x a 1 + face x a 2 - face x a 3 := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ, face, sub_eq_add_neg, add_assoc]

end DKInequality.PicardLifting
