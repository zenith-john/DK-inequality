module

public import DKInequality.PicardLiftingRealization

/-! Pulling the glued line back along a map of closed subschemes. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X D E : Scheme.{0}} {J : Type} {U : J → X.Opens}
    (p : D ⟶ X) (q : E ⟶ D)

theorem Represents.congr [IsClosedImmersion p] {g g' : Functions U 1} {L : InvertibleSheaf D}
    (h : Represents p g L) (he : ∀ a, g a - g' a ∈ p.ker.sections (meet U a)) :
    Represents p g' L := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun i j W hi hj ↦ (hb _ _ _ _ _).trans (appLE_eq p (le_pair p hi hj) (he _))⟩

theorem Represents.pullback [IsClosedImmersion p] [IsClosedImmersion q]
    {g : Functions U 1} {L : InvertibleSheaf D}
    (hu : ∀ i, IsAffineOpen (U i)) (h : Represents p g L) :
    Represents (q ≫ p) g ((InvertibleSheaf.pullback q).obj L) := by
  obtain ⟨b,hb⟩ := h
  let V := inverseCover p U
  let Y := inverseCover (q ≫ p) U
  let M := (InvertibleSheaf.pullback q).obj L
  let s (i) : Γ(M.obj,Y i) := q.pullbackSections L.obj (V i) (b.basis i)
  have hs (i) : M.obj.nonvanishingLocus (s i) = Y i := by
    have h₁ : IsAffineOpen (V i) := (hu i).preimage p
    have h₂ : IsAffineOpen (Y i) := h₁.preimage q
    have H := nonvanishingLocus_pullback_affine_frame q L ⟨V i,h₁⟩ ⟨Y i,h₂⟩
      le_rfl (b.basis i) (b.gen i)
    dsimp only at H
    erw [Scheme.Hom.pullbackSectionsLE_self] at H
    exact H
  let a : Frames M Y := ⟨s,hs⟩
  refine ⟨a,fun i j W hi hj ↦ ?_⟩
  let Z := V i ⊓ V j
  have hw : W ≤ q ⁻¹ᵁ Z := le_inf hi hj
  have hh (l : J) (hl : Z ≤ V l) (hl' : W ≤ Y l) :
      q.pullbackSectionsLE L.obj Z W hw (b.frame l hl) = a.frame l hl' := by
    rw [Frames.frame,q.pullbackSectionsLE_map L.obj (V l) W hl' (homOfLE hl) hw,
      Scheme.Hom.pullbackSectionsLE_apply]
    rfl
  have he : b.frame j (inf_le_right : Z ≤ V j) =
      entry p g i j Z inf_le_left inf_le_right • b.frame i inf_le_left := by
    rw [← hb]
    exact (b.scalar_spec i _ _).symm
  have he' := congrArg (q.pullbackSectionsLE L.obj Z W hw) he
  rw [map_smulₛₗ,hh j _ hj,hh i _ hi] at he'
  have hg : (q.appLE Z W hw).hom (entry p g i j Z inf_le_left inf_le_right) =
      entry (q ≫ p) g i j W hi hj :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE q p _ Z W
      (le_pair p inf_le_left inf_le_right) hw) _
  rw [hg] at he'
  apply (a.frame_bijective i hi).injective
  exact (a.scalar_spec i hi (a.frame j hj)).trans he'

end DKInequality.PicardLifting
