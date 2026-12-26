module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-! Recognizing the scheme-theoretic graph closure from a closed model of the graph.
This applies to a candidate common blowup once its map into the fiber product is shown
to be a closed immersion and the original graph is schematically dense in it. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

public section

namespace DKInequality

universe u

section ChartAmbient

variable {X X' B B' P P' : Scheme.{u}} {f : X ⟶ B} {q : P ⟶ B}
  {f' : X' ⟶ B'} {q' : P' ⟶ B'} {a : X' ⟶ X} {b : P' ⟶ P} {c : B' ⟶ B}

/-- Restricting a pullback to a source chart can also be computed over the
restricted base, with the second factor pulled back to that base. -/
theorem isPullback_graphAmbientMap (hf : a ≫ f = f' ≫ c) (hq : IsPullback b q' q c) :
    IsPullback (pullback.map f' q' f q a b c hf.symm hq.w.symm)
      (pullback.fst f' q') (pullback.fst f q) a := by
  let g := pullback.map f' q' f q a b c hf.symm hq.w.symm
  have ho := (IsPullback.of_hasPullback f' q').flip.paste_horiz hq
  have h₁ : g ≫ pullback.fst f q = pullback.fst f' q' ≫ a := pullback.lift_fst _ _ _
  have h₂ : g ≫ pullback.snd f q = pullback.snd f' q' ≫ b := pullback.lift_snd _ _ _
  rw [← h₂, ← hf] at ho
  exact ho.of_right h₁ (IsPullback.of_hasPullback f q).flip

end ChartAmbient

variable {X S P W : Scheme.{u}} (f : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (g : U.toScheme ⟶ P) (hg : g ≫ q = U.ι ≫ f)
  (j : W ⟶ pullback f q) [IsClosedImmersion j]
  (i : U.toScheme ⟶ W) [IsSchemeTheoreticallyDominant i]

/-- A scheme-theoretically dense factorization of the open graph through a closed
immersion identifies the proposed model with TauCeti's graph closure. The
identification preserves both projections. -/
theorem graphClosure_of_dense_closed_factorization
    (h : i ≫ j = opensGraph f q U g hg) :
    ∃ e : W ≅ graphClosure f q U g hg,
      e.hom ≫ graphClosureFst f q U g hg = j ≫ pullback.fst f q ∧
      e.hom ≫ graphClosureSnd f q U g hg = j ≫ pullback.snd f q := by
  let graph := opensGraph f q U g hg
  have hker : graph.imageι.ker = j.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact congrArg Scheme.Hom.ker h.symm |>.trans (i.ker_comp_of_isSchemeTheoreticallyDominant j)
  have : IsIso (IsClosedImmersion.lift graph.imageι j hker.le) :=
    IsClosedImmersion.isIso_lift graph.imageι j hker
  refine ⟨asIso (IsClosedImmersion.lift graph.imageι j hker.le), ?_, ?_⟩
  · rw [graphClosureFst_def]
    exact IsClosedImmersion.lift_fac_assoc _ _ _ _
  · rw [graphClosureSnd_def]
    exact IsClosedImmersion.lift_fac_assoc _ _ _ _

omit W j i in
/-- When a morphism on a schematically dense open extends everywhere, the closure
of its graph is the graph of that extension. -/
theorem graphClosure_of_global_extension [IsSeparated q] [IsSchemeTheoreticallyDominant U.ι]
    (a : X ⟶ P) (ha : a ≫ q = f) (h : U.ι ≫ a = g) :
    ∃ e : X ≅ graphClosure f q U g hg,
      e.hom ≫ graphClosureFst f q U g hg = 𝟙 X ∧
      e.hom ≫ graphClosureSnd f q U g hg = a := by
  let j' := pullback.lift (𝟙 X) a ((Category.id_comp f).trans ha.symm)
  have : IsClosedImmersion j' := by
    have hsection : j' ≫ pullback.fst f q = 𝟙 X := pullback.lift_fst _ _ _
    exact j'.isClosedImmersion_of_comp_eq_id hsection
  have hj : U.ι ≫ j' = opensGraph f q U g hg := by
    apply pullback.hom_ext <;> simp [j', h]
  obtain ⟨e, e₁, e₂⟩ := graphClosure_of_dense_closed_factorization f q U g hg j' U.ι hj
  exact ⟨e, e₁.trans (pullback.lift_fst _ _ _), e₂.trans (pullback.lift_snd _ _ _)⟩

omit W j i in
/-- Over a chart of the source, the schematic graph closure is computed by the
restricted open graph whenever the two graph ambients form the indicated pullback. -/
theorem exists_isPullback_graphClosureFst_of_openImmersion
    {X' S' P' : Scheme.{u}} (f' : X' ⟶ S') (q' : P' ⟶ S')
    (U' : X'.Opens) (g' : U'.toScheme ⟶ P') (hg' : g' ≫ q' = U'.ι ≫ f')
    (a : X' ⟶ X) (b : pullback f' q' ⟶ pullback f q) [IsOpenImmersion b]
    (v : U'.toScheme ⟶ U.toScheme) [QuasiCompact (opensGraph f q U g hg)]
    (hambient : IsPullback b (pullback.fst f' q') (pullback.fst f q) a)
    {j' : P' ⟶ P} (hsnd : b ≫ pullback.snd f q = pullback.snd f' q' ≫ j')
    (hopen : IsPullback U'.ι v a U.ι)
    (hcomm : opensGraph f' q' U' g' hg' ≫ b = v ≫ opensGraph f q U g hg) :
    ∃ c : graphClosure f' q' U' g' hg' ⟶ graphClosure f q U g hg,
      IsPullback c (graphClosureFst f' q' U' g' hg') (graphClosureFst f q U g hg) a ∧
      c ≫ graphClosureSnd f q U g hg = graphClosureSnd f' q' U' g' hg' ≫ j' := by
  have houter : IsPullback (opensGraph f' q' U' g' hg' ≫ pullback.fst f' q') v a
      (opensGraph f q U g hg ≫ pullback.fst f q) := by
    simpa only [opensGraph_fst] using hopen
  have hgraph := houter.of_right hcomm hambient.flip
  have hker := Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion b hgraph
  refine ⟨Scheme.IdealSheafData.subschemeMap _ _ b (hker ▸
    (Scheme.Hom.ker (opensGraph f q U g hg)).le_map_comap b), ?_, ?_⟩
  · simp only [graphClosureFst_def]
    exact Scheme.IdealSheafData.isPullback_subschemeMap_of_eq hker hambient
  · rw [graphClosureSnd_def, graphClosureSnd_def, Scheme.IdealSheafData.subschemeMap_subschemeι_assoc,
      hsnd, Category.assoc]

omit W j i in
set_option backward.isDefEq.respectTransparency false in
/-- A source chart of a graph may use a different affine model of its domain.
It computes the restriction of the global closure when its morphism to the
other factor agrees on that model. -/
theorem exists_isPullback_graphClosureFst_of_chartIso
    {X' S' P' D' : Scheme.{u}} (f' : X' ⟶ S') (q' : P' ⟶ S')
    (U' : X'.Opens) (g' : U'.toScheme ⟶ P') (hg' : g' ≫ q' = U'.ι ≫ f')
    (a : X' ⟶ X) [IsOpenImmersion a] (b : P' ⟶ P) (c : S' ⟶ S)
    (ha : a ≫ f = f' ≫ c) (hb : IsPullback b q' q c)
    (d : D' ⟶ U.toScheme) (e : D' ≅ U'.toScheme)
    (hd : IsPullback d (e.hom ≫ U'.ι) U.ι a)
    (hmap : d ≫ g = e.hom ≫ g' ≫ b)
    [QuasiCompact (opensGraph f q U g hg)] :
    ∃ ℓ : graphClosure f' q' U' g' hg' ⟶ graphClosure f q U g hg,
      IsPullback ℓ (graphClosureFst f' q' U' g' hg') (graphClosureFst f q U g hg) a ∧
      ℓ ≫ graphClosureSnd f q U g hg = graphClosureSnd f' q' U' g' hg' ≫ b := by
  let w := pullback.map f' q' f q a b c ha.symm hb.w.symm
  have hw := isPullback_graphAmbientMap ha hb
  have : IsOpenImmersion w := MorphismProperty.of_isPullback hw.flip (show IsOpenImmersion a from inferInstance)
  let v := e.inv ≫ d
  have hU : IsPullback U'.ι v a U.ι := by
    refine hd.flip.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp [Iso.inv_hom_id_assoc]
    · exact (Category.comp_id _).symm
  have H : opensGraph f' q' U' g' hg' ≫ w = v ≫ opensGraph f q U g hg := by
    have hfst : w ≫ pullback.fst f q = pullback.fst f' q' ≫ a := pullback.lift_fst _ _ _
    have hsnd : w ≫ pullback.snd f q = pullback.snd f' q' ≫ b := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · simp only [Category.assoc, hfst, opensGraph_fst_assoc, opensGraph_fst]
      exact hU.w
    · simp only [Category.assoc, hsnd, opensGraph_snd_assoc, opensGraph_snd]
      change g' ≫ b = (e.inv ≫ d) ≫ g
      rw [Category.assoc, hmap, Iso.inv_hom_id_assoc]
  exact exists_isPullback_graphClosureFst_of_openImmersion f q U g hg f' q' U' g' hg' a w v hw
    (pullback.lift_snd _ _ _) hU H

omit f q U g hg j i in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the open graph identifies the full restrictions of both factors to a base open,
the graph closure also maps isomorphically to the second factor over that open. -/
theorem isModification_graphClosureSnd_of_cartesian_open
    {X' S' Y' : Scheme.{u}} (p : X' ⟶ S') (q' : Y' ⟶ S') (V : S'.Opens)
    (a : (p ⁻¹ᵁ V).toScheme ⟶ Y') (ha : a ≫ q' = (p ⁻¹ᵁ V).ι ≫ p)
    (hcart : IsPullback (p ∣_ V) a V.ι q') [IsProper p] [IsProper q']
    [QuasiCompact (p ⁻¹ᵁ V).ι] (hdense : Dense ((q' ⁻¹ᵁ V) : Set Y')) :
    IsModification (graphClosureSnd p q' (p ⁻¹ᵁ V) a ha) := by
  let l := graphClosureFst p q' (p ⁻¹ᵁ V) a ha
  let r := graphClosureSnd p q' (p ⁻¹ᵁ V) a ha
  let U := p ⁻¹ᵁ V
  let T := q' ⁻¹ᵁ V
  have hop : l ⁻¹ᵁ U = r ⁻¹ᵁ T := by
    dsimp only [U, T]
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, graphClosureFst_comp]
  let e := hcart.isoPullback ≪≫ (isPullback_morphismRestrict q' V).isoPullback.symm
  have he : e.hom ≫ T.ι = a := by
    change (hcart.isoPullback.hom ≫ (isPullback_morphismRestrict q' V).isoPullback.inv) ≫ T.ι = a
    let c := isPullback_morphismRestrict q' V
    have h : c.isoPullback.inv ≫ T.ι = pullback.snd V.ι q' :=
      (congrArg (c.isoPullback.inv ≫ ·) c.isoPullback_hom_snd).symm.trans (Iso.inv_hom_id_assoc _ _)
    exact (Category.assoc _ _ _).trans ((congrArg (hcart.isoPullback.hom ≫ ·) h).trans
      hcart.isoPullback_hom_snd)
  let d := (graphClosure p q' U a ha).isoOfEq hop
  have hcomp : d.hom ≫ (r ∣_ T) = (l ∣_ U) ≫ e.hom := by
    apply (cancel_mono T.ι).mp
    calc
      _ = (l ⁻¹ᵁ U).ι ≫ r := by
        rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
        exact congrArg (· ≫ r) ((graphClosure p q' U a ha).isoOfEq_hom_ι hop)
      _ = (l ∣_ U) ≫ a := (graphClosureFst_restrict_comp (hg := ha)).symm
      _ = _ := by rw [Category.assoc, he]
  have : IsIso (l ∣_ U) := isIso_graphClosureFst_restrict
  have : IsIso (d.hom ≫ (r ∣_ T)) := by rw [hcomp]; infer_instance
  refine { exists_isIso_morphismRestrict := ⟨T, hdense, ?_, IsIso.of_isIso_comp_left d.hom _⟩ }
  rw [← hop]
  exact (toGraphClosure p q' U a ha).denseRange.mono (range_toGraphClosure_subset_preimage le_rfl)

end DKInequality
