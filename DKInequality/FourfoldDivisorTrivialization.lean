module

public import DKInequality.FourfoldNonvertexFiber
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! Trivializing the exceptional divisor on a neighborhood of a point in the
center. The trivialization is normalized along the whole prescribed fiber. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "I₀" => Scheme.Hom.ker (planeOrigin ℂ)
local notation "s₀" => Spec.algebraMap ℂ ℂ[X][X]

variable {A T : Scheme}

/-- A plane chart pulls the exceptional divisor back from the fixed
exceptional curve of the origin in the affine plane. -/
private theorem plane_chart_exceptional (g : T ⟶ Spec (.of ℂ[X][X])) [Smooth g]
    (J : T.IdealSheafData) (he : J = (I₀).comap g) :
    ∃ r, IsPullback r (exceptionalProjection J)
      (exceptionalProjection I₀ ≫ (I₀).subschemeι ≫ s₀) (J.subschemeι ≫ g ≫ s₀) := by
  subst J
  obtain ⟨m, hm⟩ := exceptionalProjection_cartesian I₀ g
  have hs := plane_origin_center_iso
  have hp : IsPullback (𝟙 _) (exceptionalProjection I₀)
      (exceptionalProjection I₀ ≫ (I₀).subschemeι ≫ s₀) ((I₀).subschemeι ≫ s₀) :=
    IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  have h := hm.paste_horiz hp
  have hb_w := (flag_subscheme_pullback I₀ g).w
  change ((I₀).comap g).subschemeι ≫ g = centerMap I₀ g ≫ (I₀).subschemeι at hb_w
  rw [Category.comp_id, ← Category.assoc (centerMap I₀ g), ← hb_w, Category.assoc] at h
  exact ⟨m, h⟩

/-- Over an open neighborhood of a center point, the exceptional divisor
and the constant family of plane exceptional curves have a common chart. -/
theorem PlaneModelAt.exceptional_chart {s : A ⟶ K} {I : A.IdealSheafData}
    (x : I.subscheme) (h : PlaneModelAt s I (I.subschemeι x)) :
    ∃ U : I.subscheme.Opens, x ∈ U ∧
      ∃ (P : Scheme) (m : P ⟶ (I.comap I.blowupToBase).subscheme) (v : P ⟶ U.toScheme)
        (r : P ⟶ ((I₀).comap (I₀).blowupToBase).subscheme),
        IsPullback m v (exceptionalProjection I) U.ι ∧
        IsPullback r v (exceptionalProjection I₀ ≫ (I₀).subschemeι ≫ s₀)
          (U.ι ≫ I.subschemeι ≫ s) := by
  obtain ⟨T, j, g, hj, hx, hg, hs, he⟩ := h
  let u := centerMap I j
  let v := exceptionalProjection (I.comap j)
  have hb := flag_subscheme_pullback I j
  have hu : IsOpenImmersion u := MorphismProperty.of_isPullback hb hj
  have hux : x ∈ Set.range u := by
    dsimp only [u, centerMap]
    rw [Scheme.Pullback.range_snd_of_isPullback hb]
    exact hx
  have hw : (I.comap j).subschemeι ≫ g ≫ s₀ = u ≫ I.subschemeι ≫ s := by
    rw [← hs, ← Category.assoc, hb.w, Category.assoc]
  obtain ⟨m, hm⟩ := exceptionalProjection_cartesian I j
  obtain ⟨r, hr⟩ := plane_chart_exceptional g (I.comap j) he
  rw [hw] at hr
  refine ⟨u.opensRange, hux, _, m, v ≫ u.isoOpensRange.hom, r, ?_, ?_⟩
  · exact hm.of_iso (Iso.refl _) (Iso.refl _) u.isoOpensRange (Iso.refl _)
      (by simp) (by simp [v]) (by simp) (by simp [u])
  · exact hr.of_iso (Iso.refl _) (Iso.refl _) u.isoOpensRange (Iso.refl _)
      (by simp) (by simp [v]) (by simp) (by simp)

/-- Replace a fixed model fiber by the actual fiber over c. This choice
makes the embedding of that fiber the identity on the first projection. -/
theorem normalize_fiber_chart {S D C L P : Scheme} {s : S ⟶ K} {f : D ⟶ S}
    {c : K ⟶ S} {d : C ⟶ D} {q : C ⟶ K}
    (hc : c ≫ s = 𝟙 _) (hf : IsPullback d q f c)
    {U : S.Opens} {u : K ⟶ U.toScheme} (hu : u ≫ U.ι = c)
    {m : P ⟶ D} {v : P ⟶ U.toScheme} (hm : IsPullback m v f U.ι)
    {l : L ⟶ K} {r : P ⟶ L} (hr : IsPullback r v l (U.ι ≫ s)) :
    ∃ (j : pullback q (U.ι ≫ s) ⟶ D) (b : C ⟶ pullback q (U.ι ≫ s)),
      IsOpenImmersion j ∧ IsPullback j (pullback.snd _ _) f U.ι ∧
      b ≫ j = d ∧ b ≫ pullback.fst _ _ = 𝟙 _ ∧ b ≫ pullback.snd _ _ = q ≫ u := by
  obtain ⟨a, ha, hav⟩ := hm.exists_lift d (q ≫ u) (by rw [Category.assoc, hu, hf.w])
  have hp : IsPullback a q v u := IsPullback.of_right (by rw [ha, hu]; exact hf) hav hm
  have he := hp.paste_horiz hr
  rw [← Category.assoc u, hu, hc] at he
  let e := a ≫ r
  have : IsIso e := he.isIso_fst_of_isIso
  have h' : IsPullback (r ≫ inv e) v q (U.ι ≫ s) := by
    refine hr.of_iso (Iso.refl _) (asIso e).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
    exact he.w.trans (Category.comp_id q)
  let j := h'.isoPullback.inv ≫ m
  let b := a ≫ h'.isoPullback.hom
  have hj : IsPullback j (pullback.snd _ _) f U.ι :=
    hm.of_iso h'.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [j]) (by simp) (by simp) (by simp)
  refine ⟨j, b, MorphismProperty.of_isPullback hj.flip inferInstance, hj, ?_, ?_, ?_⟩
  · simp [b, j, ha]
  · dsimp only [b]
    rw [Category.assoc, h'.isoPullback_hom_fst, ← Category.assoc]
    exact IsIso.hom_inv_id e
  · dsimp only [b]
    rw [Category.assoc, h'.isoPullback_hom_snd, hav]

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel)

/-- A neighborhood of an exceptional curve in the divisor is a product of
the curve with a neighborhood of its base point. The map b is the inclusion
of the given fiber under this identification. -/
theorem exceptionalCurve_trivialization (c : K ⟶ B.I.subscheme)
    (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _) :
    ∃ (U : B.I.subscheme.Opens) (u : K ⟶ U.toScheme), u ≫ U.ι = c ∧
      ∃ (j : pullback (B.exceptionalCurveToPoint c) (U.ι ≫ B.I.subschemeι ≫ B.Z.toBase) ⟶ B.D.subscheme)
        (b : B.exceptionalCurve c ⟶ pullback (B.exceptionalCurveToPoint c)
          (U.ι ≫ B.I.subschemeι ≫ B.Z.toBase)),
        IsOpenImmersion j ∧ IsPullback j (pullback.snd _ _) (exceptionalProjection B.I) U.ι ∧
        b ≫ j = B.curveInDivisor c ∧ b ≫ pullback.fst _ _ = 𝟙 _ ∧
        b ≫ pullback.snd _ _ = B.exceptionalCurveToPoint c ≫ u := by
  let x := c (IsLocalRing.closedPoint ℂ)
  have hx : B.I.subschemeι x ∈ B.I.support := by
    change B.I.subschemeι x ∈ (B.I.support : Set B.Z.scheme)
    rw [← B.I.range_subschemeι]
    exact Set.mem_range_self x
  have h : PlaneModelAt B.Z.toBase B.I (B.I.subschemeι x) :=
    B.general.component_image_planeModel fourfoldAbelianBase.toOver.hom B.V _ hx
  obtain ⟨U, hxU, P, m, v, r, hm, hr⟩ := h.exceptional_chart x
  have hsub : Set.range c ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint ℂ)]
    exact hxU
  let u := IsOpenImmersion.lift U.ι c hsub
  have hu : u ≫ U.ι = c := IsOpenImmersion.lift_fac ..
  exact ⟨U, u, hu, normalize_fiber_chart hc (B.curveInDivisor_cartesian c) hu hm hr⟩

/-- The same chart as a retraction of the open neighborhood onto the curve,
with the immersion marked by a Cartesian square over the point u. -/
theorem exceptionalCurve_excision_chart (c : K ⟶ B.I.subscheme)
    (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _) :
    ∃ (U : B.I.subscheme.Opens) (u : K ⟶ U.toScheme), u ≫ U.ι = c ∧
      ∃ (P : Scheme) (j : P ⟶ B.D.subscheme) (b : B.exceptionalCurve c ⟶ P)
        (v : P ⟶ U.toScheme) (r : P ⟶ B.exceptionalCurve c),
        IsOpenImmersion j ∧ IsClosedImmersion b ∧ b ≫ j = B.curveInDivisor c ∧
        b ≫ r = 𝟙 _ ∧ IsPullback b (B.exceptionalCurveToPoint c) v u ∧
        IsPullback r v (B.exceptionalCurveToPoint c) (U.ι ≫ B.I.subschemeι ≫ B.Z.toBase) ∧
        j ≫ B.D.subschemeι ≫ B.Y.toBase = r ≫ B.exceptionalCurveToPoint c := by
  obtain ⟨U, u, hu, j, b, hj, hp, hb, hr, hv⟩ := B.exceptionalCurve_trivialization c hc
  have hbu : IsPullback b (B.exceptionalCurveToPoint c) (pullback.snd _ _) u :=
    IsPullback.of_right (by rw [hb, hu]; exact B.curveInDivisor_cartesian c) hv hp
  have : IsClosedImmersion u := isClosedImmersion_of_comp_eq_id
    (U.ι ≫ B.I.subschemeι ≫ B.Z.toBase) u (by rw [← Category.assoc, hu, hc])
  refine ⟨U, u, hu, _, j, b, _, _, hj, MorphismProperty.of_isPullback hbu.flip inferInstance,
    hb, hr, hbu, IsPullback.of_hasPullback _ _, ?_⟩
  change j ≫ B.D.subschemeι ≫ B.π ≫ B.Z.toBase = _
  rw [← Category.assoc B.D.subschemeι, (flag_subscheme_pullback B.I B.π).w,
    Category.assoc, ← Category.assoc j, hp.w, Category.assoc, pullback.condition]

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
