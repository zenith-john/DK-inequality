module

public import DKInequality.BundlePushforwardEuler
public import TauCeti.AlgebraicGeometry.VectorBundle.EulerCharacteristic
public import DKInequality.ThreefoldDerivedExcision
import all TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! Euler pairings on the ambient variety, computed by vector bundles.
This also gives a comparison between two embeddings of a finite scheme. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n : ℕ} (Y : SmoothProjectiveComplex n)
local notation "S" => singleFunctor Y.scheme.Modules 0

def sheafEuler (M N : Y.scheme.Modules) : ℤ := homEuler ℂ ((S).obj M) ((S).obj N)

private theorem negative_single (M N : Y.scheme.Modules) (i : ℤ) (hi : i < 0) :
    Subsingleton ((S).obj M ⟶ ((S).obj N)⟦i⟧) := by
  have : (((S).obj N)⟦i⟧).IsGE (-i) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 i (-i) (by omega)
  exact subsingleton_of_forall_eq 0 fun f ↦ DerivedCategory.TStructure.t.zero f 0 (-i) (by omega)

/-- The derived Euler pairing out of a vector bundle is the cohomological
Euler characteristic of its dual tensored with the coefficient sheaf. -/
theorem bundle_sheafEuler (E : FiniteLocallyFreeSheaf Y.scheme) (M : Y.scheme.Modules)
    [M.IsFinitePresentation] :
    sheafEuler Y E.obj M = eulerCharBelow ℂ Y.scheme (E.dual.obj ⊗ M) (n+1) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.toBase
  have : AlgebraicGeometry.IsNoetherian Y.scheme := ⟨⟩
  have : Y.scheme.IsSeparated := ⟨by rw [← terminal.comp_from Y.toBase]; infer_instance⟩
  have : SmoothOfRelativeDimension n Y.toBase := Y.smoothDimension
  have : E.dual.obj.IsFinitePresentation := E.dual.property.2
  have : (E.dual.obj ⊗ M).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := E.dual.obj) (N := M)
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.toBase (n := n)
  unfold sheafEuler homEuler
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finset.range (n+1)).image (fun i : ℕ ↦ (i : ℤ))) ?_]
  · rw [Finset.sum_image (by intro i _ j _ h; exact Int.ofNat_injective h)]
    unfold eulerCharBelow
    apply Finset.sum_congr rfl
    intro i _
    rw [(bundle_single_cohomology ℂ E M i).some.finrank_eq, Int.natAbs_natCast]
  · intro i hi
    by_contra h
    have : Subsingleton ((S).obj E.obj ⟶ ((S).obj M)⟦i⟧) := by
      by_cases hi' : i < 0
      · exact negative_single Y _ _ i hi'
      lift i to ℕ using le_of_not_gt hi'
      have hin : n < i := by
        by_contra! hn
        exact h (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),rfl⟩)
      have := projective_cohomology_vanish ℂ (E.dual.obj ⊗ M) i (by rw [hd]; exact_mod_cast hin)
      exact (bundle_single_cohomology ℂ E M i).some.injective.subsingleton
    exact hi (by simp [Module.finrank_zero_of_subsingleton])

theorem sheafEuler_add_left (hn : 0 < n) {A : ShortComplex Y.scheme.Modules}
    (hA : A.ShortExact) [A.X₁.IsFinitePresentation] [A.X₃.IsFinitePresentation]
    (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y A.X₂ M = sheafEuler Y A.X₁ M + sheafEuler Y A.X₃ M := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  exact (homEuler_triangle_left ℂ _ hA.singleTriangle_distinguished ((S).obj M)
    (single_homFinite ℂ n hn A.X₁ M) (single_homFinite ℂ n hn A.X₃ M)).2

/-- Equality for all vector bundle tests implies numerical equality on all
coherent sheaves. -/
theorem sheafEuler_eq_of_bundles (hn : 0 < n) (N N' : Y.scheme.Modules)
    [N.IsFinitePresentation] [N'.IsFinitePresentation]
    (he : ∀ E : FiniteLocallyFreeSheaf Y.scheme, sheafEuler Y E.obj N = sheafEuler Y E.obj N')
    (M : Y.scheme.Modules) [M.IsFinitePresentation] : sheafEuler Y M N = sheafEuler Y M N' := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  refine bundle_resolution_induction ℂ (fun A ↦ sheafEuler Y A N = sheafEuler Y A N')
    he ?_ n M (smooth_localProjectiveBound ℂ n M)
  intro A hA E p hp ih
  have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) p
  have h : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have h₁ : sheafEuler Y E.obj N = sheafEuler Y (kernel p) N + sheafEuler Y A N :=
    sheafEuler_add_left Y hn h N
  have h₂ : sheafEuler Y E.obj N' = sheafEuler Y (kernel p) N' + sheafEuler Y A N' :=
    sheafEuler_add_left Y hn h N'
  rw [he E, h₂, ih] at h₁
  exact (add_left_cancel h₁).symm

variable {T : Scheme.{0}}

/-- The Euler test against a sheaf on a finite scheme is unchanged when
we move the closed embedding, keeping its structure morphism fixed. -/
theorem sheafEuler_move_finite (hn : 0 < n) [IsAffine T] [Finite (MaximalSpectrum Γ(T, ⊤))]
    (i j : T ⟶ Y.scheme) [IsClosedImmersion i] [IsClosedImmersion j]
    (hij : i ≫ Y.toBase = j ≫ Y.toBase)
    (F : T.Modules) [F.IsFinitePresentation] (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y M ((pushforward i).obj F) = sheafEuler Y M ((pushforward j).obj F) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  let _ : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : j.IsOver (Spec (.of ℂ)) := ⟨hij.symm⟩
  apply sheafEuler_eq_of_bundles Y hn
  intro E
  let r := E.dual.rank (genericPoint Y.scheme)
  let D : FiniteLocallyFreeSheaf.FixedRank Y.scheme r :=
    ⟨E.dual, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x ↦
      E.dual.rank.apply_eq_of_preconnectedSpace x _⟩
  rw [bundle_sheafEuler, bundle_sheafEuler]
  exact (i.eulerCharBelow_tensor_pushforward ℂ D F _).trans
    ((congrArg (fun a : ℤ ↦ (r : ℤ) * a)
      ((i.eulerCharBelow_pushforward ℂ F _).trans (j.eulerCharBelow_pushforward ℂ F _).symm)).trans
      (j.eulerCharBelow_tensor_pushforward ℂ D F _).symm)


/-- Excision gives orthogonality in every degree for arbitrary sheaves
on disjoint closed subschemes. -/
theorem sheafEuler_disjoint {Z : Scheme.{0}} (i : T ⟶ Y.scheme) (j : Z ⟶ Y.scheme)
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Disjoint (Set.range i) (Set.range j))
    (E : T.Modules) (F : Z.Modules) :
    sheafEuler Y ((pushforward i).obj E) ((pushforward j).obj F) = 0 := by
  let U : Y.scheme.Opens := ⟨(Set.range j)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V : Y.scheme.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : U.ι.opensRange ⊔ V = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : y ∈ Set.range i
    · exact Or.inl ⟨⟨y,Set.disjoint_left.mp h hy⟩,rfl⟩
    · exact Or.inr hy
  let M := (pushforward i).obj E
  let N := (pushforward j).obj F
  have hM (W : Y.scheme.Opens) (hw : W ≤ V) : Subsingleton Γ(M, W) := by
    have he : i ⁻¹ᵁ W = ⊥ := le_bot_iff.mp fun z hz ↦
      False.elim ((hw hz : i z ∉ Set.range i) ⟨z, rfl⟩)
    change Subsingleton Γ(E, i ⁻¹ᵁ W)
    rw [he]
    exact Module.subsingleton Γ(T, ⊥) _
  have hN : IsZero (N.restrict U.ι) := by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
    have he : j ⁻¹ᵁ (U.ι ''ᵁ W) = ⊥ := by
      apply le_bot_iff.mp
      rintro z ⟨y, _, hy⟩
      exact (y.property (show U.ι y ∈ Set.range j from ⟨z,hy.symm⟩)).elim
    have : Subsingleton Γ(N.restrict U.ι, W) := by
      change Subsingleton Γ(F, j ⁻¹ᵁ (U.ι ''ᵁ W))
      rw [he]
      exact Module.subsingleton Γ(Z, ⊥) _
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  unfold sheafEuler homEuler
  apply finsum_eq_zero_of_forall_eq_zero
  intro l
  have : Subsingleton ((S).obj M ⟶ ((S).obj N)⟦l⟧) := by
    by_cases hl : l < 0
    · exact negative_single Y M N l hl
    lift l to ℕ using le_of_not_gt hl
    obtain ⟨e⟩ := CoherentDerived.nonempty_ext_restrict_linearEquiv U.ι V M hM
      Y.toBase hV N l
    have : Subsingleton (Ext.{1} (M.restrict U.ι) (N.restrict U.ι) l) := by
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      simpa [hN.eq_of_src (𝟙 _) 0] using (Ext.comp_mk₀_id z).symm
    have : Subsingleton (Ext.{1} M N l) := e.injective.subsingleton
    exact (Ext.homLinearEquiv (R := ℂ) (X := M) (Y := N) (n := l)).symm.injective.subsingleton
  change (-1 : ℤ) ^ l.natAbs * (Module.finrank ℂ ((S).obj M ⟶ ((S).obj N)⟦l⟧) : ℤ) = 0
  simp [Module.finrank_zero_of_subsingleton]

end DKInequality
