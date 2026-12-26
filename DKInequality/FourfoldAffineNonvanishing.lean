module

public import DKInequality.FourfoldGeneralVertexNonempty
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Noetherian

/-! A section of a globally generated polarization on a proper scheme has affine
nonvanishing locus. We use the closure of the graph of the affinization map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme} {L : InvertibleSheaf X}

private theorem generator_coefficient (s t : Γ(L.obj, ⊤)) {V : X.Opens}
    (hV : V ≤ L.obj.nonvanishingLocus t) :
    ∃ a : Γ(X, V), a • L.obj.presheaf.map V.leTop.op t = L.obj.presheaf.map V.leTop.op s ∧
      X.basicOpen a = V ⊓ L.obj.nonvanishingLocus s := by
  have ht : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map V.leTop.op t) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hV
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus ht (L.obj.presheaf.map V.leTop.op s)
  refine ⟨a, ha, ?_⟩
  dsimp only at ha
  rw [← inf_eq_left.mpr ((X.basicOpen_le a).trans ht), ← nonvanishingLocus_smul, ha,
    nonvanishingLocus_map]

private theorem restrict_coefficient (s t : Γ(L.obj, ⊤)) {V W : X.Opens}
    (a : Γ(X, V)) (ha : a • L.obj.presheaf.map V.leTop.op t = L.obj.presheaf.map V.leTop.op s)
    (i : W ⟶ V) :
    X.presheaf.map i.op a • L.obj.presheaf.map W.leTop.op t = L.obj.presheaf.map W.leTop.op s := by
  have h := congrArg (L.obj.presheaf.map i.op) ha
  rw [L.obj.map_smul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp] at h
  exact h

private theorem reciprocal (s t : Γ(L.obj, ⊤)) {U V W : X.Opens}
    (ht : V ≤ L.obj.nonvanishingLocus t)
    (a : Γ(X, V)) (ha : a • L.obj.presheaf.map V.leTop.op t = L.obj.presheaf.map V.leTop.op s)
    (r : Γ(X, U)) (hr : r • L.obj.presheaf.map U.leTop.op s = L.obj.presheaf.map U.leTop.op t)
    (i : W ⟶ V) (j : W ⟶ U) :
    X.presheaf.map i.op a * X.presheaf.map j.op r = 1 := by
  have h : W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map W.leTop.op t) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl (i.le.trans ht)
  apply injective_smul_of_le_nonvanishingLocus h
  dsimp only
  rw [one_smul, mul_comm, mul_smul, restrict_coefficient s t a ha i, restrict_coefficient t s r hr j]

/-- Functions on the open which extend across the graph closure include all
ratios of sections by the chosen section. These ratios exclude boundary points. -/
private theorem range_extension (hL : HasAffineNonvanishingCover L) (s : Γ(L.obj, ⊤))
    {U : X.Opens} (hU : U = L.obj.nonvanishingLocus s)
    {Z : Scheme} (l : U.toScheme ⟶ Z) [QuasiCompact l] [IsSchemeTheoreticallyDominant l]
    (p : Z ⟶ X) (hl : l ≫ p = U.ι) (he : Function.Surjective l.appTop) :
    Set.range p ⊆ Set.range U.ι := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, hyt, _⟩ := hL (p y)
  let V := L.obj.nonvanishingLocus t
  obtain ⟨a, ha, hDa⟩ := generator_coefficient s t (V := V) le_rfl
  obtain ⟨r, hr, _⟩ := generator_coefficient t s hU.le
  obtain ⟨v, hv⟩ := he (U.ι.appLE U ⊤ U.ι_preimage_self.ge r)
  let W := l ⁻¹ᵁ p ⁻¹ᵁ V
  have hW : W ≤ U.ι ⁻¹ᵁ V := by
    change (l ≫ p) ⁻¹ᵁ V ≤ _
    rw [hl]
  have hW' : W ≤ U.ι ⁻¹ᵁ U := le_top.trans U.ι_preimage_self.ge
  have h₁ : l.app (p ⁻¹ᵁ V) (p.app V a) = U.ι.appLE V W hW a := by
    have h : p.app V ≫ l.app (p ⁻¹ᵁ V) = U.ι.appLE V W hW := by
      rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app hl]
      rfl
    rw [← CommRingCat.comp_apply, h]
  have h₂ : l.app (p ⁻¹ᵁ V) (Z.presheaf.map (p ⁻¹ᵁ V).leTop.op v) = U.ι.appLE U W hW' r := by
    rw [← CommRingCat.comp_apply, l.naturality, CommRingCat.comp_apply]
    change U.toScheme.presheaf.map W.leTop.op (l.appTop v) = _
    rw [hv, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hu : IsUnit (p.app V a) := by
    apply IsUnit.of_mul_eq_one (Z.presheaf.map (p ⁻¹ᵁ V).leTop.op v)
    apply l.app_injective (p ⁻¹ᵁ V)
    rw [map_mul, map_one, h₁, h₂, Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE]
    exact reciprocal s t (V := V) le_rfl a ha r hr _ _
  have hm : y ∈ p ⁻¹ᵁ X.basicOpen a := by
    rw [Scheme.preimage_basicOpen, Z.basicOpen_of_isUnit hu]
    exact hyt
  rw [hDa, ← hU] at hm
  exact ⟨⟨p y, hm.2⟩, rfl⟩

private theorem nonvanishing_quasiAffine (hL : HasAffineNonvanishingCover L)
    (s : Γ(L.obj, ⊤)) {U : X.Opens} (hU : U = L.obj.nonvanishingLocus s)
    [CompactSpace U.toScheme] : U.toScheme.IsQuasiAffine := by
  have : IsAffineHom U.ι := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨t, ht, ht'⟩ := hL x
    refine ⟨L.obj.nonvanishingLocus t, ht, ht', ?_⟩
    obtain ⟨a, _, ha⟩ := generator_coefficient s t le_rfl
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
      U.opensRange_ι, inf_comm, hU, ← ha]
    exact ht'.basicOpen a
  let M := (InvertibleSheaf.pullback U.ι).obj L
  have hs : M.obj.nonvanishingLocus (pullbackGlobal U.ι s) = ⊤ := by
    rw [nonvanishingLocus_pullbackGlobal U.ι L s, ← hU, U.ι_preimage_self]
  apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
  intro x
  obtain ⟨v, hx, hv⟩ := hL.pullback U.ι x
  obtain ⟨r, rfl⟩ := surjective_smul_of_le_nonvanishingLocus hs.ge v
  rw [nonvanishingLocus_smul, hs, inf_top_eq] at hv hx
  exact ⟨r, hv, hx⟩

private theorem closed_graph_surjective {Y Z : Scheme} [CompactSpace Y]
    (l : Y ⟶ Z) [QuasiCompact l] [IsSchemeTheoreticallyDominant l]
    (q : Z ⟶ Spec Γ(Y, ⊤)) [UniversallyClosed q] (hq : l ≫ q = Y.toSpecΓ)
    (m : Z ⟶ Y) (hm : l ≫ m = 𝟙 _) : Surjective Y.toSpecΓ := by
  have hmq : m ≫ Y.toSpecΓ = q := by
    rw [← cancel_mono (Spec Γ(Y, ⊤)).toSpecΓ, Scheme.toSpecΓ_naturality,
      Scheme.toSpecΓ_naturality q]
    have : (m ≫ Y.toSpecΓ).appTop = q.appTop := by
      have : Mono l.appTop := ConcreteCategory.mono_of_injective _ (l.app_injective ⊤)
      rw [← cancel_mono l.appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hq,
        ← Category.assoc, hm, Category.id_comp]
    rw [this]
  apply surjective_of_isDominant_of_isClosed_range
  have hr : Set.range Y.toSpecΓ = Set.range q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨l y, congrArg (fun t ↦ t y) hq⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨m z, congrArg (fun t ↦ t z) hmq⟩
  rw [hr]
  exact q.isClosedMap.isClosed_range

/-- On a proper scheme over a field, an affine nonvanishing cover suffices for
*every* global section of the same line bundle to have affine nonvanishing locus. -/
theorem affine_nonvanishing_of_proper {k : Type} [Field k] (a : X ⟶ Spec (.of k))
    [IsProper a] (hL : HasAffineNonvanishingCover L) (s : Γ(L.obj, ⊤)) :
    IsAffineOpen (L.obj.nonvanishingLocus s) := by
  let U := L.obj.nonvanishingLocus s
  let Y := U.toScheme
  have : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType a
  have : IsNoetherian Y := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType U.ι
  have : Y.IsQuasiAffine := nonvanishing_quasiAffine hL s rfl
  let b := Spec.map (U.ι ≫ a).appTop ≫ inv (Spec (.of k)).toSpecΓ
  let g : Y ⟶ pullback a b := pullback.lift U.ι Y.toSpecΓ (by
    dsimp only [b, Y]
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id])
  let p := g.imageι ≫ pullback.fst a b
  let q := g.imageι ≫ pullback.snd a b
  have hp : g.toImage ≫ p = U.ι := by simp [p, g]
  have hq : g.toImage ≫ q = Y.toSpecΓ := by simp [q, g]
  have he : Function.Surjective g.toImage.appTop := by
    intro r
    refine ⟨q.appTop ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv r), ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hq, Scheme.toSpecΓ_appTop,
      ← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  have hr := range_extension hL s (U := U) rfl g.toImage p hp he
  let m := IsOpenImmersion.lift U.ι p hr
  have hm : g.toImage ≫ m = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, Category.id_comp, IsOpenImmersion.lift_fac]
    exact hp
  have : Surjective Y.toSpecΓ := closed_graph_surjective g.toImage q hq m hm
  exact ⟨(isIso_iff_isOpenImmersion_and_surjective Y.toSpecΓ).mpr ⟨inferInstance, inferInstance⟩⟩

end DKInequality.ProjectiveFourfold
