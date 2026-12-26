module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Affine nonvanishing charts for exterior products of line bundles. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section

namespace DKInequality

noncomputable section

universe u

variable {X Y S : Scheme.{u}}

private instance tensorInvertible (F G : X.Modules)
    [hF : SheafOfModules.isInvertible X F] [hG : SheafOfModules.isInvertible X G] :
    SheafOfModules.isInvertible X (F ⊗ G) :=
  let L : InvertibleSheaf X := ⟨F, hF⟩
  let M : InvertibleSheaf X := ⟨G, hG⟩
  (SheafOfModules.isInvertible X).prop_of_iso (InvertibleSheaf.tensorProductObjIso L M)
    (L.tensorProduct M).property

private theorem nonvanishingLocus_tmulRight {L M : InvertibleSheaf X}
    {U : X.Opens} (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    let _ : SheafOfModules.isInvertible X L.obj := L.property
    let _ : SheafOfModules.isInvertible X M.obj := M.property
    (L.obj ⊗ M.obj : X.Modules).nonvanishingLocus (tmulRight L.obj t s) =
      L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t := by
  dsimp only
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  let _ : SheafOfModules.isInvertible X M.obj := M.property
  ext x
  by_cases hx : x ∈ U
  · obtain ⟨V, e, hxV⟩ := exists_mem_trivialization L.obj x
    obtain ⟨W, d, hxW⟩ := exists_mem_trivialization M.obj x
    let T := U ⊓ (V ⊓ W)
    have hxT : x ∈ T := ⟨hx, hxV, hxW⟩
    let j : T ⟶ U := homOfLE inf_le_left
    let iV : T ⟶ V := homOfLE (inf_le_right.trans inf_le_left)
    let iW : T ⟶ W := homOfLE (inf_le_right.trans inf_le_right)
    let s₀ := L.obj.presheaf.map iV.op (trivializationGenerator L.obj e)
    let t₀ := M.obj.presheaf.map iW.op (trivializationGenerator M.obj d)
    have hs₀ : L.obj.nonvanishingLocus s₀ = T := by
      simp [s₀, inf_eq_left.mpr iV.le]
    have ht₀ : M.obj.nonvanishingLocus t₀ = T := by
      simp [t₀, inf_eq_left.mpr iW.le]
    obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus hs₀.ge
      (L.obj.presheaf.map j.op s)
    obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus ht₀.ge
      (M.obj.presheaf.map j.op t)
    have hst₀ : (L.obj ⊗ M.obj : X.Modules).nonvanishingLocus
        (tmulRight L.obj t₀ s₀) = T := by
      apply le_antisymm (nonvanishingLocus_le _)
      refine (le_nonvanishingLocus_iff _ (𝟙 T)).mpr fun T' i ↦ ?_
      have h := (bijective_tmulRight L.obj (M.obj.presheaf.map i.op t₀)
        ((le_nonvanishingLocus_iff _ (𝟙 T')).mp (by simp [ht₀, inf_eq_left.mpr i.le])))
      have h' := (le_nonvanishingLocus_iff s₀ (𝟙 T)).mp hs₀.ge T' i
      rw [Category.comp_id, map_tmulRight]
      convert h.comp h' using 1
      funext r
      simp
    have restrict_mem (N : X.Modules) [SheafOfModules.isInvertible X N] (v : Γ(N, U)) :
        x ∈ N.nonvanishingLocus v ↔ x ∈ N.nonvanishingLocus (N.presheaf.map j.op v) := by
      simp [hxT]
    change x ∈ (L.obj ⊗ M.obj : X.Modules).nonvanishingLocus (tmulRight L.obj t s) ↔
      x ∈ L.obj.nonvanishingLocus s ∧ x ∈ M.obj.nonvanishingLocus t
    rw [restrict_mem _ s, restrict_mem _ t,
      restrict_mem _ (tmulRight L.obj t s), map_tmulRight, ← ha, ← hb,
      LinearMap.map_smul, tmulRight_smul, smul_smul, nonvanishingLocus_smul, hst₀,
      nonvanishingLocus_smul, nonvanishingLocus_smul, hs₀, ht₀, Scheme.basicOpen_mul]
    simp [hxT]
  · have hs : x ∉ L.obj.nonvanishingLocus s := fun h ↦ hx (nonvanishingLocus_le s h)
    have hst : x ∉ (L.obj ⊗ M.obj : X.Modules).nonvanishingLocus (tmulRight L.obj t s) :=
      fun h ↦ hx (nonvanishingLocus_le _ h)
    simp [hs, hst]

private theorem span_singleton_of_baseChange {R A M N : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module A N]
    [IsScalarTower R A N] {f : M →ₗ[R] N} (h : IsBaseChange A f) (s : M)
    (hs : Submodule.span R {s} = ⊤) : Submodule.span A {f s} = ⊤ := by
  apply top_unique
  rw [← h.span_range_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hs.ge (Submodule.mem_top (x := m)))
  rw [LinearMap.map_smul, ← algebraMap_smul A]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private theorem nonvanishingLocus_eq_of_affine_generator (N : X.Modules)
    [N.IsQuasicoherent] [SheafOfModules.isInvertible X N] {U : X.Opens} (hU : IsAffineOpen U)
    (s : Γ(N, U)) (hs : Submodule.span Γ(X, U) {s} = ⊤) :
    N.nonvanishingLocus s = U := by
  refine le_antisymm (nonvanishingLocus_le _) fun x hx ↦ ?_
  exact (mem_nonvanishingLocus_iff_of_mem hx).mpr <| by
    let y : U := ⟨x, hx⟩
    let : Algebra Γ(X, U) (X.presheaf.stalk y) := X.presheaf.algebra_section_stalk y
    let : Module Γ(X, U) (N.presheaf.stalk y) := N.moduleSectionStalk y
    have : IsScalarTower Γ(X, U) (X.presheaf.stalk y) (N.presheaf.stalk y) :=
      N.isScalarTower_sectionStalk y
    have h := span_singleton_of_baseChange (N.isBaseChange_germₗ y hU) s hs
    simpa only [germₗ_apply] using h

/-- Pulling a frame back between affine charts gives a frame on the source
chart. The source chart can be any affine open contained in the inverse image. -/
theorem nonvanishingLocus_pullback_affine_frame (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (U : Y.affineOpens) (V : X.affineOpens) (hV : V.val ≤ f ⁻¹ᵁ U.val)
    (s : Γ(L.obj, U)) (hs : L.obj.nonvanishingLocus s = U.val) :
    let M := (InvertibleSheaf.pullback f).obj L
    let _ : SheafOfModules.isInvertible X M.obj := M.property
    M.obj.nonvanishingLocus (f.pullbackSectionsLE L.obj U.val V.val hV s) = V.val := by
  dsimp only
  let M := (Scheme.Modules.pullback f).obj L.obj
  let _ : SheafOfModules.isInvertible X M := ((InvertibleSheaf.pullback f).obj L).property
  have : M.IsQuasicoherent := inferInstance
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U.val V.val hV).hom.toAlgebra
  let : Module Γ(Y, U) Γ(M, V) := Module.compHom _ (f.appLE U.val V.val hV).hom
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ(M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(L.obj, U) →ₗ[Γ(Y, U)] Γ(M, V) :=
    { toFun := f.pullbackSectionsLE L.obj U.val V.val hV
      map_add' := map_add _
      map_smul' := fun r m ↦ (f.pullbackSectionsLE L.obj U.val V.val hV).map_smulₛₗ r m }
  apply nonvanishingLocus_eq_of_affine_generator _ V.property
  apply span_singleton_of_baseChange (f.isBaseChange_pullbackSectionsLE L.obj U.property V.property hV
    (fun _ ↦ rfl) φ (fun _ ↦ rfl)) s
  exact (Submodule.span_singleton_eq_top_iff _ _).mpr
    (surjective_smul_of_le_nonvanishingLocus hs.ge)

/-- Pull back a global section along a scheme morphism. -/
def pullbackGlobal (f : X ⟶ Y) {M : Y.Modules} (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  f.pullbackSectionsLE M ⊤ ⊤ (by simp) s

theorem pullbackGlobal_eq_pullbackSectionsLE (f : X ⟶ Y) {M : Y.Modules} (s : Γ(M, ⊤)) :
    pullbackGlobal f s = f.pullbackSectionsLE M ⊤ ⊤ (by simp) s := by
  unfold pullbackGlobal
  rfl

/-- A pulled-back section generates the line bundle exactly over the inverse image
of its original nonvanishing locus. -/
theorem nonvanishingLocus_pullbackGlobal (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (s : Γ(L.obj, ⊤)) :
    let M := (InvertibleSheaf.pullback f).obj L
    let _ : SheafOfModules.isInvertible X M.obj := M.property
    let _ : SheafOfModules.isInvertible Y L.obj := L.property
    M.obj.nonvanishingLocus (pullbackGlobal f s) = f ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  dsimp only
  let M := (Scheme.Modules.pullback f).obj L.obj
  let _ : SheafOfModules.isInvertible X M := ((InvertibleSheaf.pullback f).obj L).property
  let _ : SheafOfModules.isInvertible Y L.obj := L.property
  have : L.obj.IsQuasicoherent := inferInstance
  have : M.IsQuasicoherent := inferInstance
  apply SetLike.coe_injective
  ext x
  obtain ⟨W, e, hxW⟩ := exists_mem_trivialization L.obj (f x)
  obtain ⟨U, hU, hxU, hUW'⟩ := exists_isAffineOpen_mem_and_subset hxW
  have hUW : U ≤ W := hUW'
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hxU)
  let a := L.obj.presheaf.map (homOfLE hUW).op (trivializationGenerator L.obj e)
  have ha : L.obj.nonvanishingLocus a = U := by
    dsimp only [a]
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hUW]
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus ha.ge
    (L.obj.presheaf.map U.leTop.op s)
  change r • a = _ at hr
  let b := f.pullbackSectionsLE L.obj U V hVU a
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  let : Module Γ(Y, U) Γ(M, V) := Module.compHom _ (f.appLE U V hVU).hom
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ(M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(L.obj, U) →ₗ[Γ(Y, U)] Γ(M, V) :=
    { toFun := f.pullbackSectionsLE L.obj U V hVU
      map_add' := map_add _
      map_smul' := fun r m ↦ (f.pullbackSectionsLE L.obj U V hVU).map_smulₛₗ r m }
  have hb : M.nonvanishingLocus b = V := by
    apply nonvanishingLocus_eq_of_affine_generator _ hV
    apply span_singleton_of_baseChange (f.isBaseChange_pullbackSectionsLE L.obj hU hV hVU
      (fun _ ↦ rfl) φ (fun _ ↦ rfl)) a
    exact (Submodule.span_singleton_eq_top_iff _ _).mpr
      (surjective_smul_of_le_nonvanishingLocus ha.ge)
  have hres : M.presheaf.map V.leTop.op (pullbackGlobal f s) =
      f.pullbackSectionsLE L.obj U V hVU (L.obj.presheaf.map U.leTop.op s) := by
    rw [f.pullbackSectionsLE_map L.obj ⊤ V (by simp) U.leTop hVU, pullbackGlobal]
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    rw [← M.presheaf.map_comp_apply]
    rfl
  have hσ : M.presheaf.map V.leTop.op (pullbackGlobal f s) = f.appLE U V hVU r • b := by
    rw [hres, ← hr, map_smulₛₗ]
  have hbasic : Y.basicOpen r = U ⊓ L.obj.nonvanishingLocus s := by
    calc
      Y.basicOpen r = L.obj.nonvanishingLocus (r • a) := by
        rw [nonvanishingLocus_smul, ha, inf_eq_left.mpr (Y.basicOpen_le r)]
      _ = _ := by rw [hr, nonvanishingLocus_map]
  change x ∈ M.nonvanishingLocus (pullbackGlobal f s) ↔ f x ∈ L.obj.nonvanishingLocus s
  have hl : x ∈ M.nonvanishingLocus (M.presheaf.map V.leTop.op (pullbackGlobal f s)) ↔
      x ∈ M.nonvanishingLocus (pullbackGlobal f s) := by simp [hxV]
  rw [← hl, hσ, nonvanishingLocus_smul, hb]
  erw [Scheme.basicOpen_appLE f V U hVU r]
  rw [hbasic]
  simp [hxV, hxU]

private theorem affineOpen_pullback_rectangle [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (Limits.pullback.fst f g ⁻¹ᵁ U ⊓ Limits.pullback.snd f g ⁻¹ᵁ V) := by
  let f' := U.ι ≫ f
  let g' := V.ι ≫ g
  let i : Limits.pullback f' g ⟶ Limits.pullback f g := Limits.pullback.lift
    (Limits.pullback.fst f' g ≫ U.ι) (Limits.pullback.snd f' g) (by
      rw [Category.assoc, Limits.pullback.condition (f := f') (g := g)])
  have hi : IsPullback i (Limits.pullback.fst f' g) (Limits.pullback.fst f g) U.ι := by
    refine IsPullback.of_right ?_ (by simp [i]) (IsPullback.of_hasPullback f g).flip
    simpa only [i, Limits.pullback.lift_snd] using (IsPullback.of_hasPullback f' g).flip
  let j : Limits.pullback f' g' ⟶ Limits.pullback f' g := Limits.pullback.lift
    (Limits.pullback.fst f' g') (Limits.pullback.snd f' g' ≫ V.ι) (by
      rw [Category.assoc, Limits.pullback.condition (f := f') (g := g')])
  have hj : IsPullback j (Limits.pullback.snd f' g') (Limits.pullback.snd f' g) V.ι := by
    refine IsPullback.of_right ?_ (by simp [j]) (IsPullback.of_hasPullback f' g)
    simpa only [j, Limits.pullback.lift_fst] using IsPullback.of_hasPullback f' g'
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hi.flip inferInstance
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have hiRange : i.opensRange = Limits.pullback.fst f g ⁻¹ᵁ U := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, ← hi.isoPullback_hom_fst, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
  have hjRange : j.opensRange = Limits.pullback.snd f' g ⁻¹ᵁ V := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, ← hj.isoPullback_hom_fst, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
  have hRange : (j ≫ i).opensRange = _ :=
    (Scheme.Hom.opensRange_comp j i).trans <| by
      rw [hjRange, ← show i ≫ Limits.pullback.snd f g = Limits.pullback.snd f' g from
        Limits.pullback.lift_snd _ _ _, Scheme.Hom.comp_preimage,
        Scheme.Hom.image_preimage_eq_opensRange_inf, hiRange]
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  exact hRange ▸ isAffineOpen_opensRange (j ≫ i)

private def tensorSection {L M : InvertibleSheaf X} (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, ⊤)) :
    Γ((L.tensorProduct M).obj, ⊤) :=
  (InvertibleSheaf.tensorProductObjIso L M).inv.app ⊤ (tmulRight L.obj t s)

theorem nonvanishingLocus_tensorSectionOn {L M : InvertibleSheaf X} {U : X.Opens}
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    let _ : SheafOfModules.isInvertible X L.obj := L.property
    let _ : SheafOfModules.isInvertible X M.obj := M.property
    let _ : SheafOfModules.isInvertible X (L.tensorProduct M).obj := (L.tensorProduct M).property
    (L.tensorProduct M).obj.nonvanishingLocus
      ((InvertibleSheaf.tensorProductObjIso L M).inv.app U (tmulRight L.obj t s)) =
      L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t := by
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  let _ : SheafOfModules.isInvertible X M.obj := M.property
  let _ : SheafOfModules.isInvertible X (L.tensorProduct M).obj := (L.tensorProduct M).property
  dsimp only
  erw [nonvanishingLocus_hom_app (InvertibleSheaf.tensorProductObjIso L M).symm]
  exact nonvanishingLocus_tmulRight s t

private theorem nonvanishingLocus_tensorSection {L M : InvertibleSheaf X}
    (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, ⊤)) :
    let _ : SheafOfModules.isInvertible X L.obj := L.property
    let _ : SheafOfModules.isInvertible X M.obj := M.property
    let _ : SheafOfModules.isInvertible X (L.tensorProduct M).obj := (L.tensorProduct M).property
    (L.tensorProduct M).obj.nonvanishingLocus (tensorSection s t) =
      L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t :=
  nonvanishingLocus_tensorSectionOn s t

/-- Every positive tensor power of a section has the same nonvanishing locus. -/
theorem exists_tensorPow_succ_section {L : InvertibleSheaf X}
    (s : Γ(L.obj, ⊤)) (n : ℕ) :
    ∃ t : Γ((L.tensorPow (n + 1)).obj, ⊤),
      (let _ := L.property; let _ := (L.tensorPow (n + 1)).property;
        (L.tensorPow (n + 1)).obj.nonvanishingLocus t = L.obj.nonvanishingLocus s) := by
  let _ := L.property
  induction n with
  | zero =>
    rw [InvertibleSheaf.tensorPow_succ, InvertibleSheaf.tensorPow_zero]
    let e := (InvertibleSheaf.tensorTrivialLeftIsoSheaf L).symm
    let _ := ((InvertibleSheaf.trivial X).tensorProduct L).property
    exact ⟨Scheme.Modules.Hom.app e.hom ⊤ s, nonvanishingLocus_hom_app e s⟩
  | succ n ih =>
    rw [InvertibleSheaf.tensorPow_succ]
    obtain ⟨t, ht⟩ := ih
    refine ⟨tensorSection t s, ?_⟩
    dsimp only at ht ⊢
    rw [nonvanishingLocus_tensorSection (L := L.tensorPow (n + 1)) (M := L), ht, inf_idem]

/-- The affine nonvanishing loci of global sections of `L` cover its scheme. -/
@[expose] def HasAffineNonvanishingCover (L : InvertibleSheaf X) : Prop :=
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
    IsAffineOpen (L.obj.nonvanishingLocus s)

theorem HasAffineNonvanishingCover.isAmple [CompactSpace X] {L : InvertibleSheaf X}
    (h : HasAffineNonvanishingCover L) : (LineBundleClass.mk L).IsAmple := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨s, hx, hs⟩ := h x
  exact ⟨1, Nat.one_pos, L, (pow_one _).symm, s, hx, hs⟩

theorem HasAffineNonvanishingCover.pullback (f : X ⟶ Y) [IsAffineHom f]
    {L : InvertibleSheaf Y} (h : HasAffineNonvanishingCover L) :
    HasAffineNonvanishingCover ((InvertibleSheaf.pullback f).obj L) := by
  let K := (InvertibleSheaf.pullback f).obj L
  let _ : SheafOfModules.isInvertible X K.obj := K.property
  let _ : SheafOfModules.isInvertible Y L.obj := L.property
  intro x
  obtain ⟨s, hs, hsAff⟩ := h (f x)
  refine ⟨pullbackGlobal f s, ?_, ?_⟩
  · erw [nonvanishingLocus_pullbackGlobal f L s]
    exact hs
  · erw [nonvanishingLocus_pullbackGlobal f L s]
    exact hsAff.preimage f

theorem HasAffineNonvanishingCover.ofIso {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj)
    (h : HasAffineNonvanishingCover L) : HasAffineNonvanishingCover M := by
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  let _ : SheafOfModules.isInvertible X M.obj := M.property
  intro x
  obtain ⟨s, hx, hsAff⟩ := h x
  exact ⟨e.hom.app ⊤ s, by rwa [nonvanishingLocus_hom_app], by rwa [nonvanishingLocus_hom_app]⟩

theorem HasAffineNonvanishingCover.tensorProduct [X.IsSeparated] {L M : InvertibleSheaf X}
    (hL : HasAffineNonvanishingCover L) (hM : HasAffineNonvanishingCover M) :
    HasAffineNonvanishingCover (L.tensorProduct M) := by
  intro x
  obtain ⟨s, hs, hsAff⟩ := hL x
  obtain ⟨t, ht, htAff⟩ := hM x
  refine ⟨tensorSection s t, ?_, ?_⟩
  · rw [nonvanishingLocus_tensorSection]
    exact ⟨hs, ht⟩
  · rw [nonvanishingLocus_tensorSection]
    exact hsAff.inf htAff

theorem HasAffineNonvanishingCover.tensorPow_succ [X.IsSeparated] {L : InvertibleSheaf X}
    (hL : HasAffineNonvanishingCover L) (n : ℕ) :
    HasAffineNonvanishingCover (L.tensorPow (n + 1)) := by
  induction n with
  | zero =>
    rw [InvertibleSheaf.tensorPow_succ, InvertibleSheaf.tensorPow_zero]
    exact hL.ofIso (InvertibleSheaf.tensorTrivialLeftIsoSheaf L).symm
  | succ n ih =>
    rw [InvertibleSheaf.tensorPow_succ]
    exact ih.tensorProduct hL

/-- In a fiber product over an affine base, the nonvanishing locus of a tensor of
pulled-back sections is the affine product chart when both original opens are affine. -/
theorem exteriorProduct_hasAffineNonvanishing [IsAffine S] {Z : Scheme.{u}}
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    {L : InvertibleSheaf X} {M : InvertibleSheaf Y}
    (hL : HasAffineNonvanishingCover L) (hM : HasAffineNonvanishingCover M) :
    HasAffineNonvanishingCover (((InvertibleSheaf.pullback p).obj L).tensorProduct
      ((InvertibleSheaf.pullback q).obj M)) := by
  let L' := (InvertibleSheaf.pullback p).obj L
  let M' := (InvertibleSheaf.pullback q).obj M
  let K := L'.tensorProduct M'
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  let _ : SheafOfModules.isInvertible Y M.obj := M.property
  let _ : SheafOfModules.isInvertible Z L'.obj := L'.property
  let _ : SheafOfModules.isInvertible Z M'.obj := M'.property
  let _ : SheafOfModules.isInvertible Z K.obj := K.property
  intro z
  obtain ⟨s, hs, hsAff⟩ := hL (p z)
  obtain ⟨t, ht, htAff⟩ := hM (q z)
  let U := L.obj.nonvanishingLocus s
  let V := M.obj.nonvanishingLocus t
  let r : Γ(K.obj, ⊤) := tensorSection (L := L') (M := M')
    (pullbackGlobal p s) (pullbackGlobal q t)
  have hsExpr : K.obj.nonvanishingLocus r = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V := by
    erw [nonvanishingLocus_tensorSection (L := L') (M := M')]
    exact congrArg₂ (· ⊓ ·) (nonvanishingLocus_pullbackGlobal p L s)
      (nonvanishingLocus_pullbackGlobal q M t)
  refine ⟨r, ?_, ?_⟩
  · rw [hsExpr]
    exact ⟨hs, ht⟩
  · let e := h.isoPullback
    have hp : e.hom ≫ Limits.pullback.fst f g = p := h.isoPullback_hom_fst
    have hq : e.hom ≫ Limits.pullback.snd f g = q := h.isoPullback_hom_snd
    rw [hsExpr, ← hp, ← hq,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, ← Scheme.Hom.preimage_inf]
    exact (affineOpen_pullback_rectangle f g hsAff htAff).preimage_of_isIso e.hom

end
end DKInequality
