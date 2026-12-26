module

public import DKInequality.ThreefoldNegativePowersStep
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import all TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import all TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct

/-! A linear functional on an invertible ideal lowers the ideal filtration
by one step. The maps commute with the actual ideal inclusions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X : Scheme.{0}} (I : X.IdealSheafData)

/-- Inclusion of two successive powers. -/
def inclusion (m : ℕ) : (I ^ (m+1)).sheaf ⟶ (I ^ m).sheaf :=
  (I ^ m).sheafLift (I ^ (m+1)).sheafι fun U x ↦ by
    apply (I ^ m).mem_sections_of_forall_exists
    intro y hy
    obtain ⟨V,hV,hyV,hVU⟩ := exists_isAffineOpen_mem_and_subset hy
    refine ⟨V, homOfLE hVU, hyV, ?_⟩
    have h := (I ^ (m+1)).map_mem_sections (homOfLE hVU)
      ((I ^ (m+1)).sheafι_app_mem U x)
    rw [(I ^ m).sections_eq_ideal ⟨V,hV⟩]
    rw [(I ^ (m+1)).sections_eq_ideal ⟨V,hV⟩] at h
    have hle : (I ^ (m+1)).ideal ⟨V,hV⟩ ≤ (I ^ m).ideal ⟨V,hV⟩ := by
      rw [pow_succ, ideal_mul, Pi.mul_apply]
      exact Ideal.mul_le_left
    exact hle h

@[reassoc (attr := simp)]
theorem inclusion_sheafι (m : ℕ) :
    inclusion I m ≫ (I ^ m).sheafι = (I ^ (m+1)).sheafι := sheafLift_ι _ _ _

instance inclusion_mono (m : ℕ) : Mono (inclusion I m) := by
  have : Mono (inclusion I m ≫ (I ^ m).sheafι) := by rw [inclusion_sheafι]; infer_instance
  exact mono_of_mono _ (I ^ m).sheafι

variable {I} (hI : I.IsEffectiveCartier)

/-- The ordinary multiplication of ideals is the tensor isomorphism when
the second factor is an invertible ideal. -/
theorem mul_iso (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier) :
    IsIso (I.sheafMul J) := by
  have h := isIso_sheafification_map_tensorPresheafHom I hJ
  unfold sheafMul
  rw [Adjunction.homEquiv_counit, TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
  infer_instance

theorem cast_ι {J K : X.IdealSheafData} (h : J = K) :
    eqToHom (congrArg sheaf h) ≫ K.sheafι = J.sheafι := by
  subst h
  exact Category.id_comp _

/-- Multiplication, with the exponent in the target written as a successor. -/
def productIso (m : ℕ) : I.sheaf ⊗ (I ^ m).sheaf ≅ (I ^ (m+1)).sheaf :=
  have := mul_iso (I := I) (I ^ m) (TauCeti.isEffectiveCartier_pow hI m)
  asIso (I.sheafMul (I ^ m)) ≪≫ eqToIso (congrArg sheaf (pow_succ' I m).symm)

theorem productIso_ι (m : ℕ) :
    (productIso hI m).hom ≫ (I ^ (m+1)).sheafι =
      (I.sheafι ⊗ₘ (I ^ m).sheafι) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  rw [productIso, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc, cast_ι,
    sheafMul_sheafι]
  exact (pow_succ' I m).symm

/-- Contraction of one ideal factor by a functional. -/
def multiply (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) :
    (I ^ (m+1)).sheaf ⟶ (I ^ m).sheaf :=
  (productIso hI m).inv ≫ (tensorRight (I ^ m).sheaf).map φ ≫ (λ_ _).hom

@[reassoc]
theorem productIso_multiply (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) :
    (productIso hI m).hom ≫ multiply hI m φ = φ ▷ (I ^ m).sheaf ≫ (λ_ _).hom := by
  rw [multiply, Iso.hom_inv_id_assoc]
  rfl

theorem multiply_inclusion (m : ℕ) :
    multiply hI m I.sheafι = inclusion I m := by
  rw [← cancel_epi (productIso hI m).hom, ← cancel_mono (I ^ m).sheafι,
    productIso_multiply, Category.assoc, Category.assoc, inclusion_sheafι, productIso_ι,
    tensorHom_def, Category.assoc]
  exact congrArg (_ ≫ ·) (leftUnitor_naturality _).symm

theorem productIso_inclusion (m : ℕ) :
    (productIso hI (m+1)).hom ≫ inclusion I (m+1) =
      I.sheaf ◁ inclusion I m ≫ (productIso hI m).hom := by
  rw [← cancel_mono (I ^ (m+1)).sheafι, Category.assoc, inclusion_sheafι, productIso_ι,
    Category.assoc, productIso_ι, tensorHom_def', tensorHom_def', Category.assoc, Category.assoc,
    ← whiskerLeft_comp_assoc, inclusion_sheafι]

/-- Contraction produces a commutative square of successive ideal powers. -/
theorem multiply_compatibility (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) :
    inclusion I (m+1) ≫ multiply hI m φ = multiply hI (m+1) φ ≫ inclusion I m := by
  rw [← cancel_epi (productIso hI (m+1)).hom, ← Category.assoc, productIso_inclusion,
    Category.assoc, productIso_multiply, productIso_multiply_assoc, ← leftUnitor_naturality,
    whisker_exchange_assoc]

/-- Tensoring by an invertible ideal is fully faithful, hence every map
between adjacent powers comes from contraction of a single factor. -/
theorem multiply_surjective (m : ℕ) : Function.Surjective (multiply hI m) := by
  let L := (TauCeti.isEffectiveCartier_pow hI m).toInvertibleSheaf
  let d : (I ^ m).sheaf ⊗ L.dual.obj ≅ 𝟙_ X.Modules := by
    rw [← (TauCeti.isEffectiveCartier_pow hI m).toInvertibleSheaf_obj,
      show (TauCeti.isEffectiveCartier_pow hI m).toInvertibleSheaf = L from rfl,
      InvertibleSheaf.dual_obj]
    exact L.evaluationDualIsoSheaf
  let e := tensorRightEquivalenceOfIso d (β_ _ _ ≪≫ d)
  intro f
  let g : I.sheaf ⊗ (I ^ m).sheaf ⟶ (𝟙_ X.Modules) ⊗ (I ^ m).sheaf :=
    (productIso hI m).hom ≫ f ≫ (λ_ _).inv
  obtain ⟨φ,hφ⟩ := e.fullyFaithfulFunctor.homEquiv (X := I.sheaf)
    (Y := 𝟙_ X.Modules) |>.surjective g
  change (tensorRight (I ^ m).sheaf).map φ = g at hφ
  refine ⟨φ, ?_⟩
  rw [multiply, hφ]
  simp [g]

variable (I)

/-- The m-th associated graded piece of the ideal filtration. -/
abbrev piece (m : ℕ) := cokernel (inclusion I m)

def pieceSequence (m : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk _ _ (cokernel.condition (inclusion I m))

theorem pieceSequence_exact (m : ℕ) : (pieceSequence I m).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (inclusion I m))
    mono_f := inclusion_mono I m
    epi_g := inferInstanceAs (Epi (cokernel.π (inclusion I m))) }

variable {I}

/-- The induced contraction on the graded pieces. -/
def onPiece (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) :
    piece I (m+1) ⟶ piece I m :=
  cokernel.map (inclusion I (m+1)) (inclusion I m)
    (multiply hI (m+1) φ) (multiply hI m φ) (multiply_compatibility hI m φ).symm

/-- The morphism of the two short exact sequences of successive powers. -/
def pieceMap (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules) :
    pieceSequence I (m+1) ⟶ pieceSequence I m :=
  ShortComplex.homMk (multiply hI (m+1) φ) (multiply hI m φ) (onPiece hI m φ)
    (multiply_compatibility hI m φ).symm (by simp [pieceSequence, onPiece, cokernel.map])

end DKInequality.ThreefoldNegativePowers
