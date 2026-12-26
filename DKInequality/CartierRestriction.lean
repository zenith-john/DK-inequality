module

public import DKInequality.CartierRestrictionAux

/-! Restriction of the first syzygy along a closed immersion. For an effective
Cartier divisor the conormal factor is the restriction of the ideal line bundle.
The proof only uses that the presentation's middle term is finite locally free. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.CartierRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D Y : Scheme.{0}} (i : D ⟶ Y) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
theorem act_mono (V : Y.Modules) [V.IsLocallyFree] [V.IsFiniteType] :
    Mono (act i V) := by
  have : Mono (V ◁ i.ker.sheafι) :=
    (shortExact_map_tensorLeft V i.ker.shortExact_toPushforwardSubscheme).mono_f
  unfold act
  infer_instance

variable {K V : Y.Modules} {E : D.Modules} {f : K ⟶ V}
    {g : V ⟶ (pushforward i).obj E} {w : f ≫ g = 0}

omit [IsClosedImmersion i] in
private def tensor_cokernel (h : (ShortComplex.mk f g w).ShortExact) :
    cokernel (f ▷ i.ker.sheaf) ≅ (pushforward i).obj E ⊗ i.ker.sheaf :=
  (PreservesCokernel.iso (tensorRight i.ker.sheaf) f).symm ≪≫
    (tensorRight i.ker.sheaf).mapIso (cokernelIsoLast h)

private def conormalTermIso [E.IsQuasicoherent] (h : (ShortComplex.mk f g w).ShortExact) :
    (Scheme.Modules.pullback i).obj (cokernel (f ▷ i.ker.sheaf)) ≅
      (Scheme.Modules.pullback i).obj i.ker.sheaf ⊗ E :=
  (Scheme.Modules.pullback i).mapIso (tensor_cokernel i h ≪≫ β_ _ _) ≪≫
    (pullbackTensorLeftIso i i.ker.sheaf).app ((pushforward i).obj E) ≪≫
    (tensorLeft _).mapIso (counitIso i E)

omit [IsClosedImmersion i] in
/-- Multiplication V ⊗ I → V factors through K. This yields the filtration
I K ⊆ I V ⊆ K ⊆ V from which both sequences arise. -/
private theorem factor_act [V.IsLocallyFree] [V.IsFiniteType]
    (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ t : V ⊗ i.ker.sheaf ⟶ K, Mono t ∧
      (f ▷ i.ker.sheaf) ≫ t = act i K ∧ t ≫ f = act i V := by
  have hf : Mono f := h.mono_f
  have hz : act i V ≫ g = 0 := by rw [act_natural, act_pushforward_zero, comp_zero]
  let t := h.exact.lift (act i V) hz
  have ht : t ≫ f = act i V := h.exact.lift_f (act i V) hz
  have : Mono (act i V) := act_mono i V
  refine ⟨t, mono_of_mono_fac ht, ?_, ht⟩
  rw [← cancel_mono f, Category.assoc, ht, act_natural]

/-- For a closed immersion and a presentation of the pushforward of E,
the restricted presentation gives two short exact sequences with the same
middle quotient W. These state the four-term sequence
0 → i*I ⊗ E → i*K → i*V → E → 0. -/
theorem restrict_shortExact [K.IsQuasicoherent] [V.IsLocallyFree] [V.IsFiniteType]
    [E.IsQuasicoherent] (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ W : D.Modules, W.IsQuasicoherent ∧
      Extension ((Scheme.Modules.pullback i).obj i.ker.sheaf ⊗ E)
        ((Scheme.Modules.pullback i).obj K) W ∧
      Extension W ((Scheme.Modules.pullback i).obj V) E := by
  let F := Scheme.Modules.pullback i
  have : Mono f := h.mono_f
  obtain ⟨t, ht, hk, hv⟩ := factor_act i h
  have h₁ : Extension (cokernel (f ▷ i.ker.sheaf)) (cokernel (act i K)) (cokernel t) := by
    rw [← hk]
    exact extension_cokernel_comp _ _
  have h₂ : Extension (cokernel t) (cokernel (act i V)) (cokernel f) := by
    rw [← hv]
    exact extension_cokernel_comp _ _
  have : (cokernel t).IsQuasicoherent := isQuasicoherent_cokernel t
  refine ⟨F.obj (cokernel t), isQuasicoherent_pullback _ _, ?_, ?_⟩
  · exact (pullback_extension i h₁ (act_cokernel_zero i K)).transport
      (conormalTermIso i h) (pullbackCokernelActIso i K) (Iso.refl _)
  · exact (pullback_extension i h₂ (act_cokernel_zero i V)).transport
      (Iso.refl _) (pullbackCokernelActIso i V)
      (F.mapIso (cokernelIsoLast h) ≪≫ counitIso i E)

end DKInequality.CartierRestriction
