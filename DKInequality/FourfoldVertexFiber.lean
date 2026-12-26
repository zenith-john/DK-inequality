module

public import DKInequality.FourfoldProjective
public import DKInequality.SectionZeroLocusBaseChange

/-! Scheme-theoretic fibers of the projective incidence schemes over the zero matrix. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

universe u
variable {k : Type u} [Field k]
variable {A B : Scheme.{u}} {L : InvertibleSheaf A}
variable (a : A ⟶ Spec (.of k)) (b : B ⟶ A) (f : SectionMatrix L)

theorem entry_pullback_zero (h : vertexIdeal f ≤ b.ker) (i : Fin 2) (j : Fin 3) :
    (Scheme.Modules.pullback b).map (f i j) = 0 := by
  apply (sectionZeroIdeal_comap_eq_bot_iff b (f i j)).mp
  apply le_bot_iff.mp
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  have hj : sectionZeroIdeal L (f i j) ≤ ⨆ j : Fin 3, sectionZeroIdeal L (f i j) :=
    le_iSup (fun j : Fin 3 ↦ sectionZeroIdeal L (f i j)) j
  exact (le_iSup_of_le i hj).trans h

set_option backward.isDefEq.respectTransparency false in
theorem incidenceMonomial_pullback_zero (h : vertexIdeal f ≤ b.ker)
    (m : ℕ) (i : Fin 2) (j : Fin 3) (l : Fin (m + 1)) :
    (Scheme.Modules.pullback (projectiveSpaceProductMap a b m)).map
      (incidenceMonomial a m (f i j) l) = 0 := by
  let p := projectiveSpaceProductMap a b m
  let q := incidenceBaseProjection a m
  have hcomm : p ≫ q = incidenceBaseProjection (b ≫ a) m ≫ b :=
    (projectiveSpaceProductMap_cartesian a b m).w
  have hz : (Scheme.Modules.pullback (p ≫ q)).map (f i j) = 0 := by
    rw [hcomm]
    let e := (Scheme.Modules.pullbackComp (incidenceBaseProjection (b ≫ a) m) b).symm
    apply (cancel_mono (e.hom.app L.obj)).mp
    have hn := e.hom.naturality (f i j)
    change (Scheme.Modules.pullback
      (incidenceBaseProjection (b ≫ a) m ≫ b)).map (f i j) ≫ e.hom.app L.obj =
      e.hom.app _ ≫ (Scheme.Modules.pullback (incidenceBaseProjection (b ≫ a) m)).map
        ((Scheme.Modules.pullback b).map (f i j)) at hn
    rw [entry_pullback_zero b f h i j, Functor.map_zero, comp_zero] at hn
    exact hn.trans zero_comp.symm
  have hz' := pullback_map_comp_eq_zero_of_map_eq_zero p q hz
  unfold incidenceMonomial
  apply pullback_map_tensorLineSection_eq_zero_left
  rw [pullbackLineSection, Functor.map_comp, hz', comp_zero]

theorem imageIncidenceIdeal_le_ker_of_vertex (h : vertexIdeal f ≤ b.ker) :
    imageIncidenceIdeal a f ≤ (projectiveSpaceProductMap a b 1).ker := by
  apply iSup_le
  intro j
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le]
  apply le_of_eq
  apply (sectionZeroIdeal_comap_eq_bot_iff _ _).mpr
  rw [Functor.map_sub, incidenceMonomial_pullback_zero a b f h,
    incidenceMonomial_pullback_zero a b f h, sub_zero]

theorem rowIncidenceIdeal_le_ker_of_vertex (h : vertexIdeal f ≤ b.ker) :
    rowIncidenceIdeal a f ≤ (projectiveSpaceProductMap a b 2).ker := by
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  apply iSup_le
  intro l
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le]
  apply le_of_eq
  apply (sectionZeroIdeal_comap_eq_bot_iff _ _).mpr
  rw [Functor.map_sub, incidenceMonomial_pullback_zero a b f h,
    incidenceMonomial_pullback_zero a b f h, sub_zero]

/-- The projective product is unchanged by the incidence equations after any
base change that annihilates all matrix entries. -/
def imageIncidenceVertexLift (h : vertexIdeal f ≤ b.ker) :
    projectiveSpaceProduct (b ≫ a) 1 ⟶ imageIncidence a f :=
  IsClosedImmersion.lift (imageIncidenceIdeal a f).subschemeι (projectiveSpaceProductMap a b 1)
    (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using imageIncidenceIdeal_le_ker_of_vertex a b f h)

def rowIncidenceVertexLift (h : vertexIdeal f ≤ b.ker) :
    projectiveSpaceProduct (b ≫ a) 2 ⟶ rowIncidence a f :=
  IsClosedImmersion.lift (rowIncidenceIdeal a f).subschemeι (projectiveSpaceProductMap a b 2)
    (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using rowIncidenceIdeal_le_ker_of_vertex a b f h)

theorem imageIncidenceVertex_cartesian (h : vertexIdeal f ≤ b.ker) :
    IsPullback (imageIncidenceVertexLift a b f h) (incidenceBaseProjection (b ≫ a) 1)
      (imageIncidenceToBase a f) b := by
  have htop : IsPullback (imageIncidenceVertexLift a b f h) (𝟙 _)
      (imageIncidenceIdeal a f).subschemeι (projectiveSpaceProductMap a b 1) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [imageIncidenceVertexLift]⟩
  simpa only [Category.id_comp, imageIncidenceToBase] using
    htop.paste_vert (projectiveSpaceProductMap_cartesian a b 1)

theorem rowIncidenceVertex_cartesian (h : vertexIdeal f ≤ b.ker) :
    IsPullback (rowIncidenceVertexLift a b f h) (incidenceBaseProjection (b ≫ a) 2)
      (rowIncidenceToBase a f) b := by
  have htop : IsPullback (rowIncidenceVertexLift a b f h) (𝟙 _)
      (rowIncidenceIdeal a f).subschemeι (projectiveSpaceProductMap a b 2) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [rowIncidenceVertexLift]⟩
  simpa only [Category.id_comp, rowIncidenceToBase] using
    htop.paste_vert (projectiveSpaceProductMap_cartesian a b 2)

/-- Over the entire matrix-zero subscheme, the image-line incidence scheme is
the trivial projective-line product. -/
def imageIncidence_over_vertex :
    projectiveSpaceProduct ((vertexIdeal f).subschemeι ≫ a) 1 ≅
      pullback (imageIncidenceToBase a f) (vertexIdeal f).subschemeι :=
  (imageIncidenceVertex_cartesian a (vertexIdeal f).subschemeι f (by simp)).isoPullback

/-- Over the entire matrix-zero subscheme, the row-line incidence scheme is
the trivial projective-plane product. -/
def rowIncidence_over_vertex :
    projectiveSpaceProduct ((vertexIdeal f).subschemeι ≫ a) 2 ≅
      pullback (rowIncidenceToBase a f) (vertexIdeal f).subschemeι :=
  (rowIncidenceVertex_cartesian a (vertexIdeal f).subschemeι f (by simp)).isoPullback

/-- Over a scheme on which the matrix vanishes, the simultaneous incidence is the
fiber product of the projective-line and projective-plane bundles over that scheme. -/
def simultaneousIncidenceVertexIso (h : vertexIdeal f ≤ b.ker) :
    pullback (incidenceBaseProjection (b ≫ a) 1) (incidenceBaseProjection (b ≫ a) 2) ≅
      pullback (simultaneousToRow a f ≫ rowIncidenceToBase a f) b := by
  let g := imageIncidenceToBase a f
  let q := rowIncidenceToBase a f
  let p₁ := incidenceBaseProjection (b ≫ a) 1
  let p₂ := incidenceBaseProjection (b ≫ a) 2
  have h₁ := imageIncidenceVertex_cartesian a b f h
  have h₂ := rowIncidenceVertex_cartesian a b f h
  have h₃ : IsPullback (pullback.fst p₁ p₂ ≫ imageIncidenceVertexLift a b f h)
      (pullback.snd p₁ p₂) g (p₂ ≫ b) :=
    (IsPullback.of_hasPullback p₁ p₂).paste_horiz h₁
  have h₃' : IsPullback (pullback.fst p₁ p₂ ≫ imageIncidenceVertexLift a b f h)
      (pullback.snd p₁ p₂) g (rowIncidenceVertexLift a b f h ≫ q) := h₂.w.symm ▸ h₃
  exact ((h₃'.of_right' (IsPullback.of_hasPullback g q)).paste_vert h₂).isoPullback

/-- The simultaneous incidence over the full vertex subscheme is
`B × ℙ¹ × ℙ²`, including its scheme structure over `B`. -/
def simultaneousIncidence_over_vertex :
    pullback (incidenceBaseProjection ((vertexIdeal f).subschemeι ≫ a) 1)
      (incidenceBaseProjection ((vertexIdeal f).subschemeι ≫ a) 2) ≅
      pullback (simultaneousToRow a f ≫ rowIncidenceToBase a f) (vertexIdeal f).subschemeι :=
  simultaneousIncidenceVertexIso a (vertexIdeal f).subschemeι f (by simp)

theorem centerBaseIdeal_comap_eq_bot_of_vertex (h : vertexIdeal f ≤ b.ker) :
    (centerBaseIdeal f).comap b = ⊥ := by
  have h0 := entry_pullback_zero b f h 0 2
  have h1 := entry_pullback_zero b f h 1 2
  have hsum : (Scheme.Modules.pullback b).map (f 0 0 + f 1 1) = 0 := by
    rw [Functor.map_add, entry_pullback_zero b f h, entry_pullback_zero b f h, add_zero]
  rw [centerBaseIdeal, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_sup,
    (sectionZeroIdeal_comap_eq_bot_iff _ _).mpr h0,
    (sectionZeroIdeal_comap_eq_bot_iff _ _).mpr h1,
    (sectionZeroIdeal_comap_eq_bot_iff _ _).mpr hsum, sup_bot_eq, sup_bot_eq]

theorem centerIdeal_le_ker_of_vertex (h : vertexIdeal f ≤ b.ker) :
    centerIdeal a f ≤ (imageIncidenceVertexLift a b f h).ker := by
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
    centerIdeal, ← Scheme.IdealSheafData.comap_comp, (imageIncidenceVertex_cartesian a b f h).w,
    Scheme.IdealSheafData.comap_comp, centerBaseIdeal_comap_eq_bot_of_vertex b f h,
    Scheme.IdealSheafData.comap_bot]

/-- Every image line above a zero matrix also lies in the prescribed center. -/
def centerVertexLift (h : vertexIdeal f ≤ b.ker) :
    projectiveSpaceProduct (b ≫ a) 1 ⟶ center a f :=
  IsClosedImmersion.lift (centerIdeal a f).subschemeι (imageIncidenceVertexLift a b f h)
    (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using centerIdeal_le_ker_of_vertex a b f h)

theorem centerVertex_cartesian (h : vertexIdeal f ≤ b.ker) :
    IsPullback (centerVertexLift a b f h) (incidenceBaseProjection (b ≫ a) 1)
      ((centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f) b := by
  have htop : IsPullback (centerVertexLift a b f h) (𝟙 _)
      (centerIdeal a f).subschemeι (imageIncidenceVertexLift a b f h) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [centerVertexLift]⟩
  simpa only [Category.id_comp] using htop.paste_vert (imageIncidenceVertex_cartesian a b f h)

/-- The prescribed center has the same projective-line product over the vertex subscheme. -/
def center_over_vertex :
    projectiveSpaceProduct ((vertexIdeal f).subschemeι ≫ a) 1 ≅
      pullback ((centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f) (vertexIdeal f).subschemeι :=
  (centerVertex_cartesian a (vertexIdeal f).subschemeι f (by simp)).isoPullback

/-- If the base change is a rational point over the ground field, its projective
product is the projective space itself. -/
def rationalProjectiveSpaceProductIso {a : A ⟶ Spec (.of k)} (b : Spec (.of k) ⟶ A)
    (hab : b ≫ a = 𝟙 _) (m : ℕ) :
    projectiveSpaceProduct (b ≫ a) m ≅ Proj (projectiveGrading k m) := by
  have : IsIso (b ≫ a) := hab ▸ inferInstanceAs (IsIso (𝟙 _))
  exact asIso (incidenceProjectiveProjection (b ≫ a) m)

/-- The fiber of the image-line incidence over a rational zero matrix is ℙ¹. -/
def imageIncidence_rationalVertex (b : Spec (.of k) ⟶ A) (hab : b ≫ a = 𝟙 _)
    (h : vertexIdeal f ≤ b.ker) :
    pullback (imageIncidenceToBase a f) b ≅ Proj (projectiveGrading k 1) :=
  (imageIncidenceVertex_cartesian a b f h).isoPullback.symm ≪≫
    rationalProjectiveSpaceProductIso b hab 1

/-- The fiber of the row-line incidence over a rational zero matrix is ℙ². -/
def rowIncidence_rationalVertex (b : Spec (.of k) ⟶ A) (hab : b ≫ a = 𝟙 _)
    (h : vertexIdeal f ≤ b.ker) :
    pullback (rowIncidenceToBase a f) b ≅ Proj (projectiveGrading k 2) :=
  (rowIncidenceVertex_cartesian a b f h).isoPullback.symm ≪≫
    rationalProjectiveSpaceProductIso b hab 2

/-- The same projective line is the fiber of the center at a rational zero matrix. -/
def center_rationalVertex (b : Spec (.of k) ⟶ A) (hab : b ≫ a = 𝟙 _)
    (h : vertexIdeal f ≤ b.ker) :
    pullback ((centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f) b ≅
      Proj (projectiveGrading k 1) :=
  (centerVertex_cartesian a b f h).isoPullback.symm ≪≫
    rationalProjectiveSpaceProductIso b hab 1

end DKInequality.ProjectiveFourfold
