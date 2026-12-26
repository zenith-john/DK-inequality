module

public import DKInequality.ThreefoldPointRank
public import DKInequality.CartierRestrictionAux
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Biprod
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Category.ModuleCat.Free

/-! Generic rank and dévissage on integral closed subschemes. A finite family
of negative twists generates a coherent sheaf, so a positive rank sheaf admits
a map from a line bundle which is nonzero over the function field. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Scheme.{0}} [IsIntegral X]

/-- The generic fiber as a vector space over the residue field of the generic point. -/
abbrev fiber (X : Scheme.{0}) [IsIntegral X] :=
  Scheme.Modules.pullback (X.fromSpecResidueField (genericPoint X)) ⋙ moduleSpecΓFunctor

/-- The dimension of the generic fiber. -/
def rank (M : X.Modules) : ℕ :=
  Module.finrank (X.residueField (genericPoint X)) ((fiber X).obj M)

theorem rank_eq_stalk (M : X.Modules) [M.IsQuasicoherent] :
    rank M = Module.finrank (X.presheaf.stalk (genericPoint X)) (M.presheaf.stalk (genericPoint X)) := by
  let x := genericPoint X
  let : Field (X.presheaf.stalk x) := inferInstanceAs (Field X.functionField)
  exact (residueFieldPullbackSectionsEquiv x M).symm.finrank_eq.trans (Module.finrank_baseChange ..)

theorem rank_line (L : InvertibleSheaf X) : rank L.obj = 1 := by
  have : SheafOfModules.isInvertible X L.obj := L.property
  rw [rank_eq_stalk, finrank_stalk_of_isInvertible]

theorem rank_bundle (E : FiniteLocallyFreeSheaf X) : rank E.obj = E.rank (genericPoint X) := by
  let x := genericPoint X
  let f := X.fromSpecResidueField x
  let y := IsLocalRing.closedPoint (X.residueField x)
  have : E.obj.IsFinitePresentation := E.property.2
  unfold rank fiber
  rw [Functor.comp_obj, ← FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (FiniteLocallyFreeSheaf.finrank_moduleSpecΓ
    ((FiniteLocallyFreeSheaf.pullback f).obj E) y).trans
    ((FiniteLocallyFreeSheaf.rank_pullback_apply f E y).trans
      (E.rank.apply_eq_of_preconnectedSpace _ _))

theorem finite_fiber (M : X.Modules) [M.IsFinitePresentation] :
    Module.Finite (X.residueField (genericPoint X)) ((fiber X).obj M) :=
  ((Scheme.Modules.pullback (X.fromSpecResidueField (genericPoint X))).obj M).finite_moduleSpecΓ

theorem rank_pos (M : X.Modules) [M.IsFinitePresentation] :
    0 < rank M ↔ Nontrivial ((fiber X).obj M) := by
  have := finite_fiber M
  exact Module.finrank_pos_iff_of_free ..

theorem rank_pos_of_generic (M : X.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint X))) : 0 < rank M := by
  let x := genericPoint X
  let K := X.residueField x
  let : Field (X.presheaf.stalk x) := inferInstanceAs (Field X.functionField)
  have h := TensorProduct.nontrivial_of_linearMap_injective_of_flat_right
    (X.presheaf.stalk x) K (M.presheaf.stalk x)
    (Algebra.linearMap (X.presheaf.stalk x) K) (algebraMap (X.presheaf.stalk x) K).injective
  exact (rank_pos M).mpr ((residueFieldPullbackSectionsEquiv x M).toEquiv.nontrivial_congr.mp h)

theorem rank_add {A : ShortComplex X.Modules} (hA : A.ShortExact)
    [A.X₁.IsFinitePresentation] [A.X₂.IsFinitePresentation] [A.X₃.IsFinitePresentation] :
    rank A.X₂ = rank A.X₁ + rank A.X₃ := by
  let x := genericPoint X
  let f := X.fromSpecResidueField x
  have : Flat f := by
    rw [Flat.iff_flat_stalkMap]
    intro y
    apply RingHom.Flat.of_isField
    unfold f
    rw [Scheme.fromSpecResidueField_apply]
    exact Field.toIsField X.functionField
  let F := Scheme.Modules.pullback f
  let B := A.map F
  have hb : B.ShortExact := f.shortExact_map_pullback_of_flat A hA
  have : B.X₂.IsQuasicoherent := inferInstanceAs (F.obj A.X₂).IsQuasicoherent
  have : B.X₃.IsQuasicoherent := inferInstanceAs (F.obj A.X₃).IsQuasicoherent
  have hc := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hb
  let K := X.residueField x
  let C := B.map moduleSpecΓFunctor
  have : Module.Finite K C.X₁ := finite_fiber A.X₁
  have : Module.Finite K C.X₃ := finite_fiber A.X₃
  exact ModuleCat.free_shortExact_finrank_add hc rfl rfl

variable {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))] [Y.IsProjectiveOver ℂ]

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem line_cover (M : Y.Modules) [M.IsFinitePresentation] :
    ∃ (L : InvertibleSheaf Y) (J : Type) (_ : Fintype J)
      (q : (⨁ fun _ : J ↦ L.obj) ⟶ M), Epi q := by
  classical
  have : IsProper (Y ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from (Y ↘ Spec (.of ℂ))]; infer_instance⟩
  obtain ⟨L, hL⟩ := exists_ample_lineBundle_of_projective (k := ℂ) (X := Y)
  obtain ⟨m, J, hJ, q, hq⟩ := exists_epi_free_twist_of_ample M L hL
  obtain ⟨p, hp⟩ := ProjectiveFiniteness.untwist (rightPow L m) q
  let _ := Fintype.ofFinite J
  let D := (rightPow L m).dual
  have : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  let A := fun _ : J ↦ 𝟙_ Y.Modules
  let e : (⨁ A) ≅ (SheafOfModules.free J : Y.Modules) :=
    TauCeti.SheafOfModules.biproductIsoFree (R := Y.sheaf) J
  let a : (SheafOfModules.free J : Y.Modules) ⊗ D.obj ≅ ⨁ (fun _ : J ↦ D.obj) :=
    whiskerRightIso e.symm D.obj ≪≫ rightDistributor _ D.obj ≪≫
      biproduct.mapIso (fun _ ↦ λ_ D.obj)
  exact ⟨D, J, inferInstance, a.inv ≫ p, inferInstance⟩

variable (i : X ⟶ Y) [IsClosedImmersion i]

omit [Y.Over (Spec (.of ℂ))] [Y.IsProjectiveOver ℂ] in
private theorem line_map_of_cover (M : X.Modules) [M.IsFinitePresentation] (hm : 0 < rank M)
    (L : InvertibleSheaf Y) {J : Type} [Fintype J]
    (q : (⨁ fun _ : J ↦ L.obj) ⟶ (pushforward i).obj M) [Epi q] :
    ∃ f : (Scheme.Modules.pullback i).obj L.obj ⟶ M, (fiber X).map f ≠ 0 := by
  classical
  let G := Scheme.Modules.pullback i
  let t := G.map q ≫ (CartierRestriction.counitIso i M).hom
  let H := Scheme.Modules.pullback (X.fromSpecResidueField (genericPoint X))
  have : Epi t := by unfold t; infer_instance
  have : SheafOfModules.isInvertible Y L.obj := L.property
  let A := fun _ : J ↦ L.obj
  have hA (j : J) : (A j).IsQuasicoherent := inferInstanceAs L.obj.IsQuasicoherent
  have : (⨁ A).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (biproduct.isoCoproduct A).symm
      (isQuasicoherent_sigma A)
  have ht : Epi ((fiber X).map t) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent (H.map t))
  have hne : (fiber X).map t ≠ 0 := by
    intro hz
    have he : IsZero ((fiber X).obj M) := (IsZero.iff_id_eq_zero _).mpr (by
      rw [← cancel_epi ((fiber X).map t), hz, zero_comp, zero_comp])
    exact (not_subsingleton_iff_nontrivial.mpr ((rank_pos M).mp hm))
      (ModuleCat.subsingleton_of_isZero he)
  by_contra! h
  apply hne
  let F := G ⋙ fiber X
  have : (moduleSpecΓFunctor (R := X.residueField (genericPoint X))).Additive :=
    (moduleSpecΓFunctor (R := X.residueField (genericPoint X))).additive_of_preserves_binary_products
  have : G.Additive := inferInstanceAs (Scheme.Modules.pullback i).Additive
  have : H.Additive := inferInstanceAs (Scheme.Modules.pullback (X.fromSpecResidueField (genericPoint X))).Additive
  have : F.Additive := inferInstanceAs (G ⋙ H ⋙ moduleSpecΓFunctor).Additive
  have hsum : ∑ j, F.map (biproduct.π A j) ≫ F.map (biproduct.ι A j) = 𝟙 _ := by
    simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
  rw [← Category.id_comp ((fiber X).map t)]
  change 𝟙 (F.obj (⨁ A)) ≫ (fiber X).map t = 0
  rw [← hsum, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro j _
  rw [Category.assoc]
  have hh : F.map (biproduct.ι A j) ≫ (fiber X).map t = 0 :=
    ((fiber X).map_comp (G.map (biproduct.ι A j)) t).symm.trans (h _)
  rw [hh, comp_zero]


/-- A positive rank coherent sheaf on the closed subscheme admits a generically
nonzero map from the restriction of a line bundle on the ambient scheme. -/
theorem exists_line_map (M : X.Modules) [M.IsFinitePresentation] (hm : 0 < rank M) :
    ∃ (L : InvertibleSheaf Y) (f : (Scheme.Modules.pullback i).obj L.obj ⟶ M),
      (fiber X).map f ≠ 0 := by
  classical
  have : IsProper (Y ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  obtain ⟨L, J, hJ, q, hq⟩ := line_cover ((pushforward i).obj M)
  obtain ⟨f,hf⟩ := line_map_of_cover i M hm L q
  exact ⟨L,f,hf⟩

/-- Two positive-rank sheaves admit generically nonzero maps from a
common line, by choosing one twist that generates their direct sum. -/
theorem exists_common_line_map (M N : X.Modules) [M.IsFinitePresentation]
    [N.IsFinitePresentation] (hm : 0 < rank M) (hn : 0 < rank N) :
    ∃ L : InvertibleSheaf Y,
      (∃ f : (Scheme.Modules.pullback i).obj L.obj ⟶ M, (fiber X).map f ≠ 0) ∧
      (∃ g : (Scheme.Modules.pullback i).obj L.obj ⟶ N, (fiber X).map g ≠ 0) := by
  have : IsProper (Y ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  obtain ⟨L,J,hJ,q,hq⟩ := line_cover ((pushforward i).obj M ⊞ (pushforward i).obj N)
  exact ⟨L, line_map_of_cover i M hm L (q ≫ biprod.fst),
    line_map_of_cover i N hn L (q ≫ biprod.snd)⟩

omit [Y.Over (Spec (.of ℂ))] [Y.IsProjectiveOver ℂ] in
private theorem rank_push {A B C : X.Modules}
    [hA : A.IsFinitePresentation] [hB : B.IsFinitePresentation] [hC : C.IsFinitePresentation]
    {a : A ⟶ B} {b : B ⟶ C} {w : a ≫ b = 0}
    (h : (ShortComplex.mk a b w).ShortExact) :
    rank B = rank A + rank C ∧ ((ShortComplex.mk a b w).map (pushforward i)).ShortExact :=
  ⟨@rank_add X _ (ShortComplex.mk a b w) h hA hB hC,
    @Scheme.Hom.shortExact_pushforward_of_isAffineHom X Y i inferInstance
      (ShortComplex.mk a b w) h (inferInstanceAs B.IsQuasicoherent)
        (inferInstanceAs C.IsQuasicoherent)⟩

omit [Y.Over (Spec (.of ℂ))] [Y.IsProjectiveOver ℂ] in
theorem rank_push_cut [IsLocallyNoetherian X] {A N : X.Modules}
    [A.IsFinitePresentation] [N.IsFinitePresentation] (f : A ⟶ N)
    (hf : (fiber X).map f ≠ 0) (ha : rank A = 1) :
    ∃ (K I Q : X.Modules), K.IsFinitePresentation ∧ I.IsFinitePresentation ∧ Q.IsFinitePresentation ∧
      rank K = 0 ∧ rank Q < rank N ∧
      CartierRestriction.Extension ((pushforward i).obj K) ((pushforward i).obj A)
        ((pushforward i).obj I) ∧
      CartierRestriction.Extension ((pushforward i).obj I) ((pushforward i).obj N)
        ((pushforward i).obj Q) := by
  let I := Abelian.image f
  let q := Abelian.factorThruImage f
  let u := Abelian.image.ι f
  have hI : I.IsFinitePresentation := isFinitePresentation_kernel (cokernel.π f)
  have hK : (kernel q).IsFinitePresentation := isFinitePresentation_kernel q
  have hQ : (cokernel u).IsFinitePresentation := inferInstance
  have hi : 0 < rank I := by
    apply (rank_pos I).mpr
    by_contra! h
    have hz : IsZero ((fiber X).obj I) := ModuleCat.isZero_iff_subsingleton.mpr h
    apply hf
    have he : q ≫ u = f := Abelian.image.fac f
    rw [← he, Functor.map_comp, hz.eq_of_tgt ((fiber X).map q) 0, zero_comp]
  have hq : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have hu : (ShortComplex.mk _ _ (cokernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_cokernel u }
  obtain ⟨hk, hK'⟩ := rank_push i (A := kernel q) (B := A) (C := I) hq
  obtain ⟨hc, hQ'⟩ := rank_push i (A := I) (B := N) (C := cokernel u) hu
  exact ⟨kernel q, I, cokernel u, hK, hI, hQ, by omega, by omega,
    ⟨_, _, ((ShortComplex.mk _ _ (kernel.condition q)).map (pushforward i)).zero, hK'⟩,
    ⟨_, _, ((ShortComplex.mk _ _ (cokernel.condition u)).map (pushforward i)).zero, hQ'⟩⟩

/-- Prove a triangulated property on pushforwards from an integral subscheme by testing
restricted line bundles and coherent sheaves whose support misses the generic point. -/
theorem of_generic_and_line [HasDerivedCategory Y.Modules]
    (P : ObjectProperty (DerivedCategory Y.Modules)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated]
    (hL : ∀ L : InvertibleSheaf Y,
      P ((DerivedCategory.singleFunctor Y.Modules 0).obj
        ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))))
    (ht : ∀ (M : X.Modules), M.IsFinitePresentation →
      Subsingleton (M.presheaf.stalk (genericPoint X)) →
        P ((DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward i).obj M)))
    (M : X.Modules) [M.IsFinitePresentation] :
    P ((DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward i).obj M)) := by
  have : IsProper (Y ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ (Y ↘ Spec (.of ℂ)))
  let Φ := pushforward i ⋙ DerivedCategory.singleFunctor Y.Modules 0
  have hzero (N : X.Modules) [N.IsFinitePresentation] (hz : rank N = 0) :
      P (Φ.obj N) := by
    apply ht N inferInstance
    exact not_nontrivial_iff_subsingleton.mp fun hn ↦ (rank_pos_of_generic N hn).ne' hz
  suffices aux : ∀ d : ℕ, ∀ (N : X.Modules) [N.IsFinitePresentation],
      rank N ≤ d → P (Φ.obj N) from aux _ M le_rfl
  intro d
  induction d with
  | zero => exact fun N _ h ↦ hzero N (Nat.eq_zero_of_le_zero h)
  | succ d ih =>
    intro N hN hr
    rcases Nat.eq_zero_or_pos (rank N) with hz | hn
    · exact hzero N hz
    obtain ⟨L, f, hf⟩ := exists_line_map i N hn
    let A := (Scheme.Modules.pullback i).obj L.obj
    have ha : rank A = 1 := by
      rw [show A = ((InvertibleSheaf.pullback i).obj L).obj from
        (InvertibleSheaf.pullback_obj_obj i L).symm, rank_line]
    have : SheafOfModules.isInvertible Y L.obj := L.property
    have : A.IsFinitePresentation := isFinitePresentation_pullback i _
    obtain ⟨K, I, Q, hK, _, hQ, hk, hc, ⟨_, _, _, hq⟩, ⟨_, _, _, hu⟩⟩ :=
      rank_push_cut i (A := A) f hf ha
    have hPi : P (Φ.obj I) := P.ext_of_isTriangulatedClosed₃ _ hq.singleTriangle_distinguished
      (hzero K hk) (hL L)
    exact P.ext_of_isTriangulatedClosed₂ _ hu.singleTriangle_distinguished hPi
      (ih Q (by omega))

end DKInequality.SurfaceEuler