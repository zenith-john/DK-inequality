module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Extensions by the structure sheaf

A section lifting the unit on a neighborhood gives a splitting of a short
exact sequence ending in the structure sheaf. This works for arbitrary
module sheaves. In particular a self-extension of the structure sheaf is
a vector bundle and remains short exact under arbitrary pullback.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{0}} {A V : X.Modules}

private theorem unit_epi_locally_surjective (p : V ⟶ 𝟙_ X.Modules) [Epi p] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Function.Surjective (p.app U) := by
  have h : TopCat.Presheaf.IsLocallySurjective ((toSheaf X).map p).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi ((toSheaf X).map p)).mpr
      ((toSheaf X).map_epi p)
  obtain ⟨U, j, ⟨s, hs⟩, hx⟩ := h.imageSieve_mem (1 : Γ(X, ⊤)) x (by trivial)
  have he : p.app U s = (1 : Γ(X, U)) := by
    exact hs.trans (map_one (X.presheaf.map j.op).hom)
  refine ⟨U, hx, ?_⟩
  intro y
  let r : Γ(X, U) := y
  let t : Γ(V, U) := s
  refine ⟨r • t, ?_⟩
  rw [Scheme.Modules.Hom.app_smul]
  exact (congrArg (fun z : Γ(𝟙_ X.Modules, U) ↦ r • z) he).trans (mul_one r)

private theorem section_of_surjective {M N : X.Modules} (q : M ⟶ N)
    (e : N ≅ 𝟙_ X.Modules) (hq : Function.Surjective (q.app ⊤)) :
    ∃ s : N ⟶ M, s ≫ q = 𝟙 N := by
  obtain ⟨t, ht⟩ := hq (N.unitHomEquivTop e.inv)
  refine ⟨e.hom ≫ M.unitHomEquivTop.symm t, ?_⟩
  have hl : M.unitHomEquivTop.symm t ≫ q = e.inv := by
    apply N.unitHomEquivTop.injective
    rw [unitHomEquivTop_comp, Equiv.apply_symm_apply, ht]
  rw [Category.assoc, hl, e.hom_inv_id]

/-- A short exact sequence ending in the structure sheaf splits locally.
The kernel and middle sheaf need not be quasicoherent. -/
theorem unitExtension_splits_locally
    {i : A ⟶ V} {p : V ⟶ 𝟙_ X.Modules} {w : i ≫ p = 0}
    (hs : (ShortComplex.mk i p w).ShortExact) :
    ∃ U : X → X.Opens, iSup U = ⊤ ∧ ∀ x,
      Nonempty (((ShortComplex.mk i p w).map (restrictFunctor (U x).ι)).Splitting) := by
  have : Epi p := hs.epi_g
  choose U hx hU using unit_epi_locally_surjective p
  refine ⟨U, top_unique (fun x _ ↦ (TopologicalSpace.Opens.mem_iSup).mpr ⟨x, hx x⟩), fun x ↦ ?_⟩
  let F := restrictFunctor (U x).ι
  have hq : Function.Surjective ((F.map p).app ⊤) := by
    change Function.Surjective (p.app ((U x).ι ''ᵁ ⊤))
    rw [Scheme.Opens.ι_image_top]
    exact hU x
  obtain ⟨s, h⟩ := section_of_surjective (F.map p) (restrictUnitIso (U x).ι) hq
  have he := hs.map_of_exact F
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ he.exact s h he.mono_f⟩

variable {i : 𝟙_ X.Modules ⟶ V} {p : V ⟶ 𝟙_ X.Modules} {w : i ≫ p = 0}

/-- The middle term of a self-extension of the structure sheaf is finite
locally free. No finiteness assumption on the middle term is required. -/
theorem selfExtension_isFiniteLocallyFree (hs : (ShortComplex.mk i p w).ShortExact) :
    isFiniteLocallyFree X V := by
  obtain ⟨U, hU, h⟩ := unitExtension_splits_locally hs
  apply (isFiniteLocallyFree_iff_forall_pullback (X.openCoverOfIsOpenCover U hU) V).mpr
  intro x
  obtain ⟨s⟩ := h x
  let Z := (U x).toScheme
  let e : (Scheme.Modules.pullback (U x).ι).obj V ≅ (𝟙_ Z.Modules ⊞ 𝟙_ Z.Modules) :=
    ((restrictFunctorIsoPullback (U x).ι).app V).symm ≪≫ s.isoBinaryBiproduct ≪≫
      biprod.mapIso (restrictUnitIso (U x).ι) (restrictUnitIso (U x).ι)
  obtain ⟨hl, hp⟩ := (isMonoidal_isFiniteLocallyFree Z).prop_unit
  exact (isFiniteLocallyFree Z).prop_of_iso e.symm
    ⟨isLocallyFree_biprod _ _, isFinitePresentation_biprod _ _⟩

/-- Pullback preserves a locally split short exact sequence. -/
theorem locallySplit_shortExact_pullback
    {B : X.Modules} {a : A ⟶ V} {q : V ⟶ B} {z : a ≫ q = 0}
    (hs : (ShortComplex.mk a q z).ShortExact) (U : X → X.Opens)
    (hU : iSup U = ⊤)
    (h : ∀ x, Nonempty (((ShortComplex.mk a q z).map (restrictFunctor (U x).ι)).Splitting))
    (f : Y ⟶ X) :
    ((ShortComplex.mk a q z).map (Scheme.Modules.pullback f)).ShortExact := by
  let F := Scheme.Modules.pullback f
  have hr := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
    inferInstance _ hs
  refine ShortComplex.ShortExact.mk' hr.1 ?_ hr.2
  change Mono (F.map a)
  let W : X → Y.Opens := fun x ↦ f ⁻¹ᵁ U x
  have hW : iSup W = ⊤ := by rw [← f.preimage_iSup U, hU]; rfl
  rw [Preadditive.mono_iff_isZero_kernel, isZero_iff_of_iSup_eq_top W hW]
  intro x
  let G := restrictFunctor (W x).ι
  let H := Scheme.Modules.pullback (f ∣_ U x)
  let e : F ⋙ G ≅ restrictFunctor (U x).ι ⋙ H :=
    Functor.isoWhiskerLeft F (restrictFunctorIsoPullback (W x).ι) ≪≫
      pullbackComp (W x).ι f ≪≫ pullbackCongr (morphismRestrict_ι f (U x)).symm ≪≫
      (pullbackComp (f ∣_ U x) (U x).ι).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback (U x).ι).symm H
  obtain ⟨s⟩ := h x
  have : Mono ((restrictFunctor (U x).ι ⋙ H).map a) := (s.map H).mono_f
  have hm : Mono (G.map (F.map a)) := mono_of_mono_fac (e.hom.naturality a)
  exact ((Preadditive.mono_iff_isZero_kernel _).mp hm).of_iso (PreservesKernel.iso G _)

/-- A short exact sequence ending in the structure sheaf stays short exact
after arbitrary base change, as the local splittings pull back. -/
theorem unitExtension_shortExact_pullback
    {a : A ⟶ V} {q : V ⟶ 𝟙_ X.Modules} {z : a ≫ q = 0}
    (hs : (ShortComplex.mk a q z).ShortExact) (f : Y ⟶ X) :
    ((ShortComplex.mk a q z).map (Scheme.Modules.pullback f)).ShortExact := by
  obtain ⟨U, hU, h⟩ := unitExtension_splits_locally hs
  exact locallySplit_shortExact_pullback hs U hU h f

/-- Specialization to self-extensions. -/
theorem selfExtension_shortExact_pullback (hs : (ShortComplex.mk i p w).ShortExact)
    (f : Y ⟶ X) :
    ((ShortComplex.mk i p w).map (Scheme.Modules.pullback f)).ShortExact :=
  unitExtension_shortExact_pullback hs f

/-- The pulled-back extension with both endpoints identified with the
structure sheaf on the source. -/
theorem selfExtension_pullback (hs : (ShortComplex.mk i p w).ShortExact) (f : Y ⟶ X) :
    let F := Scheme.Modules.pullback f
    let e := pullbackObjUnitIso f
    ∃ h : (e.inv ≫ F.map i) ≫ (F.map p ≫ e.hom) = 0,
      (ShortComplex.mk (e.inv ≫ F.map i) (F.map p ≫ e.hom) h).ShortExact := by
  intro F e
  have he : F.map i ≫ F.map p = 0 := by rw [← F.map_comp, w, F.map_zero]
  have h : (e.inv ≫ F.map i) ≫ (F.map p ≫ e.hom) = 0 := by
    rw [Category.assoc, ← Category.assoc (F.map i), he, zero_comp, comp_zero]
  refine ⟨h, ShortComplex.shortExact_of_iso ?_ (selfExtension_shortExact_pullback hs f)⟩
  exact ShortComplex.isoMk e (Iso.refl _) e
    (by change e.hom ≫ e.inv ≫ F.map i = F.map i ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ F.map p ≫ e.hom = F.map p ≫ e.hom; simp)

end DKInequality
