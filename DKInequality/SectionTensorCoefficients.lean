module

public import DKInequality.SectionZeroLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Local evaluations of pullbacks and tensor products of line sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality

universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Local evaluation of pulled back sections agrees with the semilinear pullback on sections. -/
theorem pullbackLineSection_app_one (g : X ⟶ Y)
    {L : InvertibleSheaf Y} (s : LineSection L) :
    (pullbackLineSection g s).app ⊤ (1 : Γ(X, ⊤)) =
      g.pullbackSections L.obj ⊤ (s.app ⊤ (1 : Γ(Y, ⊤))) := by
  rw [pullbackLineSection, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    g.pullbackObjUnitIso_inv_app_one]
  exact g.pullbackSections_naturality (𝟙_ Y.Modules) ⊤ s (1 : Γ(Y, ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- A tensor section evaluates on each open to the tensor of the two evaluations. -/
theorem tensorLineSection_app_one {L K : InvertibleSheaf X}
    (s : LineSection L) (t : LineSection K) (U : X.Opens) :
    (InvertibleSheaf.tensorProductObjIso L K).hom.app U
      ((tensorLineSection s t).app U (1 : Γ(X, U))) =
      Scheme.Modules.tmulRight L.obj (t.app U (1 : Γ(X, U))) (s.app U (1 : Γ(X, U))) := by
  have hunit : (λ_ (𝟙_ X.Modules)).inv = (ρ_ (𝟙_ X.Modules)).inv :=
    congrArg Iso.inv (Iso.ext unitors_equal)
  have hnat := Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U) s t
  have happ := congrArg (fun φ ↦ φ.hom
    ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] (1 : Γ(X, U)))) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
    at happ
  simp only [Scheme.Modules.sectionsFunctor_map] at happ
  have hs : s.val.app (.op U) (1 : Γ(X, U)) = s.app U (1 : Γ(X, U)) := rfl
  have ht : t.val.app (.op U) (1 : Γ(X, U)) = t.app U (1 : Γ(X, U)) := rfl
  erw [hs, ht] at happ
  erw [← Scheme.Modules.tmulRight_apply, ← Scheme.Modules.tmulRight_apply] at happ
  have happ' := happ
  change Scheme.Modules.tmulRight L.obj (t.app U (1 : Γ(X, U))) (s.app U (1 : Γ(X, U))) =
    (s ⊗ₘ t).app U (Scheme.Modules.tmulRight (𝟙_ X.Modules) (L := 𝟙_ X.Modules)
      (U := U) (1 : Γ(X, U)) (1 : Γ(X, U))) at happ'
  have heq : tensorLineSection s t ≫ (InvertibleSheaf.tensorProductObjIso L K).hom =
      (λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ t) := by
    simp [tensorLineSection]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, heq,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hunit,
    Scheme.Modules.rightUnitor_inv_app_eq_tmulRight]
  exact happ'.symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at one commutes with restricting the open. -/
theorem LineSection.restrict_app_one {L : InvertibleSheaf X} (s : LineSection L) (U : X.Opens) :
    L.obj.presheaf.map U.leTop.op (s.app ⊤ (1 : Γ(X, ⊤))) = s.app U (1 : Γ(X, U)) := by
  have h := Scheme.Modules.unitHomEquivTop_symm_val_app L.obj
    (L.obj.unitHomEquivTop s) U (1 : Γ(X, U))
  rw [Equiv.symm_apply_apply, Scheme.Modules.unitHomEquivTop_apply, one_smul] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- On a smaller open, local evaluation of a pulled back line section is the
semilinear pullback of its evaluation over the target open. -/
theorem pullbackLineSection_app_one_of_le (g : X ⟶ Y)
    {L : InvertibleSheaf Y} (s : LineSection L) (U : Y.Opens) (V : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) :
    (pullbackLineSection g s).app V (1 : Γ(X, V)) =
      g.pullbackSectionsLE L.obj U V hV (s.app U (1 : Γ(Y, U))) := by
  let ht : V ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by simp
  have hm := g.pullbackSectionsLE_map L.obj ⊤ V ht U.leTop hV (s.app ⊤ (1 : Γ(Y, ⊤)))
  rw [LineSection.restrict_app_one s U] at hm
  rw [hm, Scheme.Hom.pullbackSectionsLE_apply, ← pullbackLineSection_app_one g s]
  exact (LineSection.restrict_app_one (pullbackLineSection g s) V).symm

set_option backward.isDefEq.respectTransparency false in
/-- The left unitor on sections sends the tensor of one and a section to that section. -/
theorem leftUnitor_inv_app_tmul {D : X.Modules} {U : X.Opens} (z : Γ(D, U)) :
    (λ_ D).inv.app U z = Scheme.Modules.tmulRight (𝟙_ X.Modules) z (1 : Γ(X, U)) := by
  have h := congrArg (fun φ ↦ φ.hom ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] z))
    (Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor U) D)
  simp only [Scheme.Modules.sectionsFunctor_ε, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul,
    Scheme.Modules.sectionsFunctor_map] at h
  have hz : (λ_ D).hom.app U (Scheme.Modules.tmulRight (𝟙_ X.Modules) z (1 : Γ(X, U))) = z := by
    erw [Scheme.Modules.tmulRight_apply]
    exact h.symm
  have hv := congrArg ((λ_ D).inv.app U) hz
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app] at hv
  exact hv.symm

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering a map on the left tensor factor acts on the left local section. -/
theorem whiskerRight_app_tmul {D M N : X.Modules} (f : M ⟶ N)
    {U : X.Opens} (z : Γ(D, U)) (v : Γ(M, U)) :
    (f ▷ D).app U (Scheme.Modules.tmulRight M z v) =
      Scheme.Modules.tmulRight N z (f.app U v) := by
  have h := congrArg (fun φ ↦ φ.hom (v ⊗ₜ[Γ(X, U)] z))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) f D)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, Scheme.Modules.sectionsFunctor_map] at h
  erw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  exact h.symm

end DKInequality
