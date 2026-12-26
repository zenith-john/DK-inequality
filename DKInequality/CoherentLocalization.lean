module

public import DKInequality.AffineLineSheaf
public import DKInequality.SupportedDevissage
public import DKInequality.CartierRestrictionAux
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! Localization for triangulated properties of coherent pushforwards.
An isomorphism on an open set is compared by extending its graph.
An exact presentation on the open then suffices if all sheaves supported
on the boundary already satisfy the property. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.CoherentLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {X Y U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [HasDerivedCategory Y.Modules]
    (i : X ⟶ Y) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (P : ObjectProperty (DerivedCategory Y.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "Φ" => pushforward i ⋙ singleFunctor Y.Modules 0
local notation "F" => restrictFunctor j


omit [CompactSpace X] [QuasiCompact j] in
theorem of_open_mono (boundary : ∀ (N : X.Modules), N.IsFinitePresentation →
  IsZero (N.restrict j) → P ((Φ).obj N))
    {A B : X.Modules} [A.IsFinitePresentation] [B.IsFinitePresentation]
    (f : A ⟶ B) (hf : Mono ((F).map f)) :
    (P ((Φ).obj A) → P ((Φ).obj B) → P ((Φ).obj (cokernel f))) ∧
    (P ((Φ).obj A) → P ((Φ).obj (cokernel f)) → P ((Φ).obj B)) ∧
    (IsIso ((F).map f) → (P ((Φ).obj A) ↔ P ((Φ).obj B))) := by
  let I := Abelian.image f
  let q := Abelian.factorThruImage f
  let u := Abelian.image.ι f
  have hI : I.IsFinitePresentation := isFinitePresentation_kernel (cokernel.π f)
  have hK : (kernel q).IsFinitePresentation := isFinitePresentation_kernel q
  have hQ : (cokernel f).IsFinitePresentation := inferInstance
  have hqu : (F).map q ≫ (F).map u = (F).map f := by rw [← Functor.map_comp, Abelian.image.fac]
  have : Mono ((F).map q) := mono_of_mono_fac hqu
  have hk : P ((Φ).obj (kernel q)) := by
    apply boundary _ hK
    exact (isZero_kernel_of_mono ((F).map q)).of_iso (PreservesKernel.iso (F) q)
  have hq : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have hu : (ShortComplex.mk u (cokernel.π f) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hq' := i.shortExact_pushforward_of_isAffineHom hq
  have hu' := i.shortExact_pushforward_of_isAffineHom hu
  have eq : P ((Φ).obj A) ↔ P ((Φ).obj I) :=
    ⟨fun ha ↦ P.ext_of_isTriangulatedClosed₃ _ hq'.singleTriangle_distinguished hk ha,
      fun hi ↦ P.ext_of_isTriangulatedClosed₂ _ hq'.singleTriangle_distinguished hk hi⟩
  refine ⟨fun ha hb ↦ P.ext_of_isTriangulatedClosed₃ _ hu'.singleTriangle_distinguished
    (eq.mp ha) hb, fun ha hc ↦ P.ext_of_isTriangulatedClosed₂ _ hu'.singleTriangle_distinguished
    (eq.mp ha) hc, ?_⟩
  intro he
  have hz : IsZero ((F).obj (cokernel f)) := by
    exact (isZero_cokernel_of_epi ((F).map f)).of_iso (PreservesCokernel.iso (F) f)
  have hc : P ((Φ).obj (cokernel f)) := boundary (cokernel f) hQ hz
  exact eq.trans ⟨fun hi ↦ P.ext_of_isTriangulatedClosed₂ _ hu'.singleTriangle_distinguished hi hc,
    fun hb ↦ P.ext_of_isTriangulatedClosed₁ _ hu'.singleTriangle_distinguished hb hc⟩

theorem of_open_iso (boundary : ∀ (N : X.Modules), N.IsFinitePresentation →
  IsZero (N.restrict j) → P ((Φ).obj N))
    {A B : X.Modules} [A.IsFinitePresentation] [B.IsFinitePresentation]
    (e : A.restrict j ≅ B.restrict j) :
    P ((Φ).obj A) ↔ P ((Φ).obj B) := by
  let f : A ⟶ A ⊞ B := biprod.inl
  let g : B ⟶ A ⊞ B := biprod.inr
  let φ : A.restrict j ⟶ (A ⊞ B).restrict j := (F).map f + e.hom ≫ (F).map g
  obtain ⟨G,hG,ψ,d,hψ⟩ := exists_isFinitePresentation_restrictFunctor_map_eq j φ
  have h₁ : (F).map (ψ ≫ biprod.fst) = d.hom := by
    rw [Functor.map_comp,hψ]
    simp [φ, f, g, Preadditive.add_comp, ← Functor.map_comp]
  have h₂ : (F).map (ψ ≫ biprod.snd) = d.hom ≫ e.hom := by
    rw [Functor.map_comp,hψ]
    simp [φ, f, g, Preadditive.add_comp, ← Functor.map_comp]
  have hf : IsIso ((F).map (ψ ≫ biprod.fst)) := by rw [h₁]; infer_instance
  have hg : IsIso ((F).map (ψ ≫ biprod.snd)) := by rw [h₂]; infer_instance
  exact ((of_open_mono i j P boundary (ψ ≫ biprod.fst) inferInstance).2.2 hf).symm.trans
    ((of_open_mono i j P boundary (ψ ≫ biprod.snd) inferInstance).2.2 hg)

theorem of_open_presentation (boundary : ∀ (N : X.Modules), N.IsFinitePresentation →
  IsZero (N.restrict j) → P ((Φ).obj N))
    {A B M : X.Modules}
    [A.IsFinitePresentation] [B.IsFinitePresentation] [M.IsFinitePresentation]
    (h : CartierRestriction.Extension (A.restrict j) (B.restrict j) (M.restrict j))
    (ha : P ((Φ).obj A)) : P ((Φ).obj B) ↔ P ((Φ).obj M) := by
  obtain ⟨f,g,w,hs⟩ := h
  obtain ⟨G,hG,ψ,e,hψ⟩ := exists_isFinitePresentation_restrictFunctor_map_eq j f
  have hmono : Mono ((F).map ψ) := by
    rw [hψ]
    have : Mono f := hs.mono_f
    infer_instance
  have hG' := (of_open_iso i j P boundary e).mpr ha
  have hc := of_open_mono i j P boundary ψ hmono
  let d : (cokernel ψ).restrict j ≅ M.restrict j :=
    PreservesCokernel.iso (F) ψ ≪≫ cokernel.mapIso _ f e (Iso.refl _) (by simpa using hψ) ≪≫
      CartierRestriction.cokernelIsoLast hs
  exact Iff.trans ⟨hc.1 hG', hc.2.1 hG'⟩ (of_open_iso i j P boundary d)

/-- Sheaves on the open which admit a coherent extension satisfying P. -/
@[expose] def extendsTo (A : U.Modules) : Prop :=
  ∃ M : X.Modules, M.IsFinitePresentation ∧ Nonempty (M.restrict j ≅ A) ∧ P ((Φ).obj M)

theorem boundary_devissage {D : Scheme.{0}} (s : D ⟶ U) [IsClosedImmersion s]
    (boundary : ∀ (N : X.Modules), N.IsFinitePresentation →
      IsZero (N.restrict j) → P ((Φ).obj N))
    (hs : ∀ A : D.Modules, A.IsFinitePresentation →
      extendsTo i j P ((pushforward s).obj A))
    (M : X.Modules) [M.IsFinitePresentation]
    (h : ∀ u, Nontrivial ((M.restrict j).presheaf.stalk u) → u ∈ Set.range s) :
    P ((Φ).obj M) := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  suffices extendsTo i j P (M.restrict j) by
    obtain ⟨L,hL,⟨e⟩,hl⟩ := this
    exact (of_open_iso i j P boundary e).mp hl
  apply of_supported_factors_property (Z := fun _ : Unit ↦ D) (fun _ ↦ s)
    (extendsTo i j P) ?_ ?_ (fun _ ↦ hs) s.ker
    (Submonoid.subset_closure (Set.mem_range_self (f := fun _ : Unit ↦ s.ker) ()))
  · intro u hu
    change u ∈ (s.ker.support : Set U)
    rw [s.support_ker]
    exact subset_closure (h u hu)
  · intro A hA
    have : A.IsFinitePresentation := CoherentDerived.finitePresentation_of_isZero _ hA
    obtain ⟨L,hL,⟨e⟩⟩ := exists_isFinitePresentation_restrict_iso j A
    exact ⟨L,hL,⟨e⟩,boundary _ hL (hA.of_iso e)⟩
  · intro S hS h₁ h₂ h₃ hA hC
    obtain ⟨A,ha,⟨ea⟩,hA⟩ := hA
    obtain ⟨C,hc,⟨ec⟩,hC⟩ := hC
    obtain ⟨B,hb,⟨eb⟩⟩ := exists_isFinitePresentation_restrict_iso j S.X₂
    have he : CartierRestriction.Extension S.X₁ S.X₂ S.X₃ := ⟨S.f,S.g,S.zero,hS⟩
    exact ⟨B,hb,⟨eb⟩,(of_open_presentation i j P boundary
      (he.transport ea.symm eb.symm ec.symm) hA).mpr hC⟩

open Polynomial

variable {B : Scheme.{0}} [IsLocallyNoetherian B] [CompactSpace B]

omit [IsLocallyNoetherian X] [CompactSpace X] [QuasiCompact j] in
theorem lift_pullback {V : Scheme.{0}} (p : X ⟶ B) (q : U ⟶ V) (k : V ⟶ B) [IsOpenImmersion k]
    [QuasiCompact k] (h : j ≫ p = q ≫ k) (A : V.Modules) [A.IsFinitePresentation] :
    ∃ N : B.Modules, N.IsFinitePresentation ∧
      Nonempty (((Scheme.Modules.pullback p).obj N).restrict j ≅
        (Scheme.Modules.pullback q).obj A) := by
  obtain ⟨N,hN,⟨e⟩⟩ := exists_isFinitePresentation_restrict_iso k A
  exact ⟨N,hN,⟨(restrictFunctorIsoPullback j).app _ ≪≫
    (pullbackComp j p).app N ≪≫ (pullbackCongr h).app N ≪≫
    ((pullbackComp q k).app N).symm ≪≫ (Scheme.Modules.pullback q).mapIso
      (((restrictFunctorIsoPullback k).app N).symm ≪≫ e)⟩⟩

/-- It suffices to handle pullbacks and the complement of an affine-line chart. -/
theorem of_affine_line (R : CommRingCat.{0}) [IsNoetherianRing R]
    (p : X ⟶ B) (k : Spec R ⟶ B) [IsOpenImmersion k] [QuasiCompact k]
    (a : Spec (.of R[X]) ⟶ X) [IsOpenImmersion a] [QuasiCompact a]
    (h : a ≫ p = AffineLine.projection R ≫ k)
    (boundary : ∀ N : X.Modules, N.IsFinitePresentation →
      IsZero (N.restrict a) → P ((Φ).obj N))
    (hp : ∀ A : B.Modules, A.IsFinitePresentation →
      P ((Φ).obj ((Scheme.Modules.pullback p).obj A)))
    (M : X.Modules) [M.IsFinitePresentation] : P ((Φ).obj M) := by
  obtain ⟨L,H,hL,hH,S,hS,⟨e₁⟩,⟨e₂⟩,⟨e₃⟩⟩ := AffineLine.sheaf_resolution R (M.restrict a)
  obtain ⟨A,hA,⟨d₁⟩⟩ := lift_pullback a p _ k h L
  obtain ⟨C,hC,⟨d₂⟩⟩ := lift_pullback a p _ k h H
  have hs : CartierRestriction.Extension S.X₁ S.X₂ S.X₃ := ⟨S.f,S.g,S.zero,hS⟩
  exact (of_open_presentation i a P boundary
    (hs.transport (e₁ ≪≫ d₁.symm) (e₂ ≪≫ d₂.symm) e₃) (hp A hA)).mp (hp C hC)

end DKInequality.CoherentLocalization
