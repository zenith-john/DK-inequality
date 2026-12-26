module

public import DKInequality.RelativeProjOpenRestriction
public import DKInequality.ThreefoldFirstResolutionGeometry
public import DKInequality.ThreefoldGraphClosure
public import DKInequality.HigherDimensional
public import DKInequality.CartierComplement
import DKInequality.ThreefoldKernelGluing
import DKInequality.ThreefoldPointBlowupSmooth
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-! The elementary transformation over the complement of the exceptional divisor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u
variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

/-- The open where the two projective bundles are identified by the elementary transform. -/
abbrev threefoldTransformOpen : (threefoldBlownUpBase o).Opens :=
  (threefoldExceptionalIdeal o).support.compl

set_option quotPrecheck false
local notation "B" => threefoldBlownUpBase o
local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j" => (threefoldTransformOpen o).ι
local notation "P" => FiniteLocallyFreeSheaf.pullback j
local notation "b" => (threefoldBaseBlowupMap o ≫ p)
local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)
local notation "I" => ULift (Fin 2)

instance threefoldTransformOpen_isAffineHom : IsAffineHom (threefoldTransformOpen o).ι :=
  isAffineHom_cartierComplement (threefoldExceptionalIdeal o) (threefoldExceptionalIdeal_isEffectiveCartier o)

private theorem exceptional_preimage_image_eq_bot (V : (D).Opens) :
    threefoldExceptionalι o ⁻¹ᵁ j ''ᵁ V = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y, _, hy⟩ := hx
  have hE : threefoldExceptionalι o x ∈ (threefoldExceptionalIdeal o).support := by
    change threefoldExceptionalι o x ∈ (↑(threefoldExceptionalIdeal o).support : Set B)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self x
  have hy' : y.val = threefoldExceptionalι o x := hy
  exact (y.property (hy'.symm ▸ hE)).elim

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the actual elementary-transform kernel becomes invertible on the
complement of the exceptional divisor. -/
theorem threefoldKernelInclusion_isIso_pullback
    (L : InvertibleSheaf (threefoldExceptional o)) (a c : Γ(L.obj, ⊤)) :
    IsIso ((Scheme.Modules.pullback j).map (kernel.ι (threefoldExceptionalSectionRow o L a c))) := by
  let F := Scheme.Modules.restrictFunctor j
  let f : (SheafOfModules.unit (B).ringCatSheaf ⊞ SheafOfModules.unit (B).ringCatSheaf : (B).Modules) ⟶
      threefoldExceptionalQuotient o L := threefoldExceptionalSectionRow o L a c
  have hz : F.map f = 0 := by
    ext V t
    have hbot := exceptional_preimage_image_eq_bot o V
    have : Subsingleton Γ(L.obj, threefoldExceptionalι o ⁻¹ᵁ j ''ᵁ V) := by
      rw [hbot]
      exact Module.subsingleton Γ(threefoldExceptional o, (⊥ : (threefoldExceptional o).Opens)) _
    exact Subsingleton.elim (α := Γ(L.obj, threefoldExceptionalι o ⁻¹ᵁ j ''ᵁ V)) _ _
  have := kernel.ι_of_zero hz
  have hf : IsIso (F.map (kernel.ι f)) := by
    rw [← kernelComparison_comp_ι]
    infer_instance
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  have : IsIso (e.hom.app (kernel f) ≫ (Scheme.Modules.pullback j).map (kernel.ι f)) := by
    rw [← e.hom.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (e.hom.app (kernel f)) ((Scheme.Modules.pullback j).map (kernel.ι f))

/-- The two summands of the structure sheaf give the fixed free rank-two bundle. -/
@[expose] def unitBiprodIsoFree (X : Scheme.{u}) :
    SheafOfModules.unit X.ringCatSheaf ⊞ SheafOfModules.unit X.ringCatSheaf ≅
      (FiniteLocallyFreeSheaf.free X I).obj := by
  let e := (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm
  let h : (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ≃ ULift.{u} (Fin 2) :=
    { toFun := fun s ↦ ⟨s.elim (fun _ ↦ 0) (fun _ ↦ 1)⟩
      invFun := fun i ↦ if i.down = 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit
      left_inv := by rintro (a | a) <;> cases a <;> decide
      right_inv := by rintro ⟨i⟩; fin_cases i <;> decide }
  exact biprod.isoCoprod _ _ ≪≫ coprod.mapIso e e ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
    (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso h.toIso ≪≫
    eqToIso (FiniteLocallyFreeSheaf.free_obj X I).symm

open FiniteLocallyFreeSheaf in
/-- The ambient rank-two module from which the elementary-transform bundle is cut out. -/
@[expose] def threefoldAmbientBundle : FiniteLocallyFreeSheaf B :=
  ⟨_, (Scheme.Modules.isFiniteLocallyFree B).prop_of_iso (unitBiprodIsoFree B).symm
    (free B I).property⟩

open FiniteLocallyFreeSheaf in
/-- The inclusion of the actual elementary-transform kernel into the trivial bundle. -/
@[expose] def threefoldKernelBundleInclusion
    (L : InvertibleSheaf (threefoldExceptional o)) (a c : Γ(L.obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a c)) :
    (⟨threefoldElementaryKernel o L a c, hV⟩ : FiniteLocallyFreeSheaf B) ⟶
      threefoldAmbientBundle o :=
  ObjectProperty.homMk (kernel.ι (threefoldExceptionalSectionRow o L a c))

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
private def pullbackThreefoldAmbientIsoFree :
    (P).obj (threefoldAmbientBundle o) ≅ free D I :=
  ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj j (threefoldAmbientBundle o)) ≪≫
      (Scheme.Modules.pullback j).mapIso (unitBiprodIsoFree B ≪≫ eqToIso (free_obj B I)) ≪≫
      SheafOfModules.pullbackObjFreeIso (j).toRingCatSheafHom I ≪≫ eqToIso (free_obj D I).symm)

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
private theorem isIso_pullbackThreefoldKernelBundleInclusion
    (L : InvertibleSheaf (threefoldExceptional o)) (a c : Γ(L.obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a c)) :
    IsIso ((P).map (threefoldKernelBundleInclusion o L a c hV)) := by
  let V : FiniteLocallyFreeSheaf B := ⟨threefoldElementaryKernel o L a c, hV⟩
  let F := threefoldAmbientBundle o
  let f := threefoldKernelBundleInclusion o L a c hV
  have : IsIso ((Scheme.Modules.pullback j).map f.hom) :=
    threefoldKernelInclusion_isIso_pullback o L a c
  let e : (P).obj V ≅ (P).obj F := ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj j V) ≪≫
      asIso ((Scheme.Modules.pullback j).map f.hom) ≪≫ (eqToIso (pullback_obj_obj j F)).symm)
  have he : e.hom = (P).map f := by
    apply ObjectProperty.hom_ext
    simp only [e, ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      eqToIso.inv, asIso_hom, pullback_map_hom, ObjectProperty.homMk_hom]
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
private def pullbackDualIsoFree {X Y : Scheme.{u}} (i : X ⟶ Y) (V : FiniteLocallyFreeSheaf Y)
    (e : (FiniteLocallyFreeSheaf.pullback i).obj V ≅ free X I) :
    (QuasicoherentSheaf.pullback i).obj ((toQuasicoherent Y).obj (dual V)) ≅
      QuasicoherentSheaf.free X I := by
  let ed := pullbackDualIso i V ≪≫ dualFunctor.mapIso e.symm.op ≪≫ (freeIsoDual X I).symm
  exact ((pullbackToQuasicoherentIso i).app (dual V)).symm ≪≫ (toQuasicoherent X).mapIso ed ≪≫
    ObjectProperty.isoMk _ (eqToIso (free_obj X I) ≪≫ eqToIso (QuasicoherentSheaf.free_obj X I).symm)

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
private theorem pullbackDualIsoFree_comp {X Y : Scheme.{u}} (i : X ⟶ Y)
    {V F : FiniteLocallyFreeSheaf Y} (f : V ⟶ F) [IsIso ((FiniteLocallyFreeSheaf.pullback i).map f)]
    (s : (FiniteLocallyFreeSheaf.pullback i).obj F ≅ free X I) :
    (QuasicoherentSheaf.pullback i).map ((toQuasicoherent Y).map (dualFunctor.map f.op)) ≫
      (pullbackDualIsoFree i V (asIso ((FiniteLocallyFreeSheaf.pullback i).map f) ≪≫ s)).hom =
      (pullbackDualIsoFree i F s).hom := by
  let p := FiniteLocallyFreeSheaf.pullback i
  let fd : dual F ⟶ dual V := dualFunctor.map f.op
  let T := toQuasicoherent X
  let e := (pullbackToQuasicoherentIso i).inv
  let g := asIso (p.map f)
  have hd : dualFunctor.map (p.map f).op ≫ (dualFunctor.mapIso (g ≪≫ s).symm.op).hom =
      (dualFunctor.mapIso s.symm.op).hom := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    simp [g]
  have h := pullbackDualIso_naturality i f
  have h' := e.naturality fd
  change (QuasicoherentSheaf.pullback i).map ((toQuasicoherent Y).map fd) ≫ e.app (dual V) =
    e.app (dual F) ≫ T.map (p.map fd) at h'
  change (QuasicoherentSheaf.pullback i).map ((toQuasicoherent Y).map fd) ≫
    (e.app (dual V) ≫ T.map ((pullbackDualIso i V).hom ≫
      ((dualFunctor.mapIso (g ≪≫ s).symm.op).hom ≫ (freeIsoDual X I).inv)) ≫ _) =
    e.app (dual F) ≫ T.map ((pullbackDualIso i F).hom ≫
      ((dualFunctor.mapIso s.symm.op).hom ≫ (freeIsoDual X I).inv)) ≫ _
  rw [reassoc_of% h', ← T.map_comp_assoc, ← Category.assoc (p.map fd), h, Category.assoc,
    ← Category.assoc (dualFunctor.map (p.map f).op), hd]

/-- The dual of the trivial ambient bundle with its fixed coordinates on the transform open. -/
def pullbackThreefoldAmbientDualIsoFree :=
  pullbackDualIsoFree j (threefoldAmbientBundle o) (pullbackThreefoldAmbientIsoFree o)

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
def pullbackThreefoldKernelDualIsoFree
    (L : InvertibleSheaf (threefoldExceptional o)) (a c : Γ(L.obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a c)) :
    let V : FiniteLocallyFreeSheaf B := ⟨threefoldElementaryKernel o L a c, hV⟩
    (QuasicoherentSheaf.pullback j).obj ((toQuasicoherent B).obj (dual V)) ≅
      QuasicoherentSheaf.free D I := by
  haveI := isIso_pullbackThreefoldKernelBundleInclusion o L a c hV
  exact pullbackDualIsoFree j _
    (asIso ((P).map (threefoldKernelBundleInclusion o L a c hV)) ≪≫
      pullbackThreefoldAmbientIsoFree o)

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
/-- The pullback of the dual inclusion intertwines the fixed trivializations on the
transform open. -/
theorem pullbackThreefoldKernelDualIsoFree_comp_inclusion
    (L : InvertibleSheaf (threefoldExceptional o)) (a c : Γ(L.obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a c)) :
    (QuasicoherentSheaf.pullback j).map ((toQuasicoherent B).map
        (dualFunctor.map (threefoldKernelBundleInclusion o L a c hV).op)) ≫
      (pullbackThreefoldKernelDualIsoFree o L a c hV).hom =
      (pullbackThreefoldAmbientDualIsoFree o).hom := by
  have := isIso_pullbackThreefoldKernelBundleInclusion o L a c hV
  exact pullbackDualIsoFree_comp j (threefoldKernelBundleInclusion o L a c hV)
    (pullbackThreefoldAmbientIsoFree o)

variable (m : ℕ) (a c : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a c))

/-- The source open of the rational map from the transform target to the trivial bundle. -/
abbrev threefoldTargetTransformOpen : (threefoldTarget o m a c hV).Opens :=
  threefoldTargetProjection o m a c hV ⁻¹ᵁ threefoldTransformOpen o

set_option backward.isDefEq.respectTransparency false in
/-- On the complement of the exceptional divisor, the actual target is the trivial
projective-line bundle via the dual of the elementary-kernel inclusion. -/
@[expose] def threefoldOpenTransformIso :
    { e : (threefoldTargetTransformOpen o m a c hV).toScheme ≅ threefoldProduct (j ≫ b) //
      e.hom ≫ pullback.fst (j ≫ b) pLine =
        (threefoldTargetProjection o m a c hV ∣_ threefoldTransformOpen o) } := by
  let V : FiniteLocallyFreeSheaf B := ⟨_, hV⟩
  let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
  let A := threefoldTargetAlgebra o m a c hV
  let d := relativeProjIsoOfGradedIso ((gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
    (gradedSymmetricAlgebra D).mapIso
      (pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a c hV))
  let hs := isPullback_relativeProjOpenRestrictionMap A j
  let hr := isPullback_morphismRestrict (threefoldTargetProjection o m a c hV) (threefoldTransformOpen o)
  let e := hr.isoPullback ≪≫ hs.isoPullback.symm
  let f := (freeRankTwoRelativeProjIsoThreefoldProduct (j ≫ b)).val
  have hf : f.hom ≫ pullback.fst (j ≫ b) pLine = (freeSymmetricAlgebra D I).obj.relativeProjToBase :=
    (freeRankTwoRelativeProjIsoThreefoldProduct (j ≫ b)).property
  refine ⟨e ≪≫ d ≪≫ f, ?_⟩
  change (hr.isoPullback.hom ≫ hs.isoPullback.inv) ≫ (d.hom ≫ f.hom) ≫ _ = _
  simp only [Category.assoc]
  have hd : d.hom ≫ (freeSymmetricAlgebra D I).obj.relativeProjToBase =
      ((GradedQuasicoherentAlgebra.pullback j).obj A).obj.relativeProjToBase :=
    relativeProjIsoOfGradedIso_over ((gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
      (gradedSymmetricAlgebra D).mapIso
        (pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a c hV))
  have hs' : hs.isoPullback.inv ≫ ((GradedQuasicoherentAlgebra.pullback j).obj A).obj.relativeProjToBase =
      pullback.fst j A.obj.relativeProjToBase :=
    (congrArg (hs.isoPullback.inv ≫ ·) hs.isoPullback_hom_fst).symm.trans (Iso.inv_hom_id_assoc _ _)
  exact (congrArg (hr.isoPullback.hom ≫ hs.isoPullback.inv ≫ d.hom ≫ ·) hf).trans
    ((congrArg (hr.isoPullback.hom ≫ hs.isoPullback.inv ≫ ·) hd).trans
      ((congrArg (hr.isoPullback.hom ≫ ·) hs').trans hr.isoPullback_hom_fst))

/-- The elementary transformation restricted to the open on which its kernel inclusion
is invertible, regarded as a morphism to the actual intermediate scheme. -/
@[expose] def threefoldOpenTransformMap : (threefoldTargetTransformOpen o m a c hV).toScheme ⟶
    threefoldIntermediate o :=
  (threefoldOpenTransformIso o m a c hV).val.hom ≫
    projectiveSpaceProductMap b j 1

set_option backward.isDefEq.respectTransparency false in
/-- The open transform maps isomorphically to the restriction of the intermediate
scheme over the same base open. -/
theorem threefoldOpenTransformMap_cartesian :
    IsPullback (threefoldTargetProjection o m a c hV ∣_ threefoldTransformOpen o)
      (threefoldOpenTransformMap o m a c hV) j (pullback.fst b pLine) := by
  let e := (threefoldOpenTransformIso o m a c hV).val
  have he : IsPullback (threefoldTargetProjection o m a c hV ∣_ threefoldTransformOpen o)
      e.hom (𝟙 D) (pullback.fst (j ≫ b) pLine) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Category.comp_id]
    exact (threefoldOpenTransformIso o m a c hV).property.symm
  simpa only [Category.id_comp, threefoldOpenTransformMap, e] using
    he.paste_vert (projectiveSpaceProductMap_cartesian b j 1).flip

theorem threefoldOpenTransformMap_over :
    threefoldOpenTransformMap o m a c hV ≫ pullback.fst b pLine =
      (threefoldTargetTransformOpen o m a c hV).ι ≫ threefoldTargetProjection o m a c hV := by
  rw [← (threefoldOpenTransformMap_cartesian o m a c hV).w, morphismRestrict_ι]

/-- The scheme-theoretic graph closure of the elementary transformation, with the
actual target and intermediate schemes as its two factors. -/
abbrev threefoldTransformGraph : Scheme.{u} :=
  graphClosure (threefoldTargetProjection o m a c hV) (pullback.fst b pLine)
    (threefoldTargetTransformOpen o m a c hV) (threefoldOpenTransformMap o m a c hV)
    (threefoldOpenTransformMap_over o m a c hV)

/-- The second projection of the common resolution diagram, defined on the graph closure. -/
abbrev threefoldTransformGraphToTarget :
    threefoldTransformGraph o m a c hV ⟶ threefoldTarget o m a c hV :=
  graphClosureFst _ _ _ _ (threefoldOpenTransformMap_over o m a c hV)

/-- The projection from the graph closure to the trivial bundle over the blown-up base. -/
abbrev threefoldTransformGraphToIntermediate :
    threefoldTransformGraph o m a c hV ⟶ threefoldIntermediate o :=
  graphClosureSnd _ _ _ _ (threefoldOpenTransformMap_over o m a c hV)

/-- The projection from the graph closure to the manuscript's product source. -/
abbrev threefoldTransformGraphToSource :
    threefoldTransformGraph o m a c hV ⟶ threefoldProduct p :=
  threefoldTransformGraphToIntermediate o m a c hV ≫ threefoldIntermediateToSource o

set_option backward.isDefEq.respectTransparency false in
/-- The graph closure is projective over the ground field when its two factors are. -/
theorem threefoldTransformGraph_projective
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩)
    (hY : @Scheme.IsProjectiveOver k _ (threefoldTarget o m a c hV)
      ⟨threefoldTargetProjection o m a c hV ≫ b⟩) :
    @Scheme.IsProjectiveOver k _ (threefoldTransformGraph o m a c hV)
      ⟨threefoldTransformGraphToIntermediate o m a c hV ≫ threefoldIntermediateToField o⟩ := by
  let π := threefoldTargetProjection o m a c hV
  let ρ := pullback.fst b pLine
  let _ : (B).Over (Spec (.of k)) := ⟨b⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have : IsProper b := Scheme.IsProjectiveOver.isProper k
  let _ : (threefoldTarget o m a c hV).Over (Spec (.of k)) := ⟨π ≫ b⟩
  let _ : (threefoldIntermediate o).Over (Spec (.of k)) := ⟨ρ ≫ b⟩
  have : (threefoldTarget o m a c hV).IsProjectiveOver k := hY
  have : (threefoldIntermediate o).IsProjectiveOver k := threefoldIntermediate_projective o hS
  let Z := pullback (π ≫ b) (ρ ≫ b)
  let z := pullback.snd (π ≫ b) (ρ ≫ b) ≫ ρ ≫ b
  let _ : Z.Over (Spec (.of k)) := ⟨z⟩
  have : Z.IsProjectiveOver k := isProjectiveOver_pullback_of_over k pullback.condition
  let G := threefoldTransformGraph o m a c hV
  let i : G ⟶ pullback π ρ := (opensGraph π ρ _ _ (threefoldOpenTransformMap_over o m a c hV)).imageι
  let f : G ⟶ Z := i ≫ pullback.mapDesc π ρ b
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (opensGraph π ρ _ _
    (threefoldOpenTransformMap_over o m a c hV)).imageι)
  have : IsClosedImmersion f := by dsimp only [f]; infer_instance
  let _ : G.Over (Spec (.of k)) :=
    ⟨threefoldTransformGraphToIntermediate o m a c hV ≫ threefoldIntermediateToField o⟩
  have : f.IsOver (Spec (.of k)) := ⟨by
    change (i ≫ pullback.mapDesc π ρ b) ≫ z =
      graphClosureSnd π ρ _ _ (threefoldOpenTransformMap_over o m a c hV) ≫ ρ ≫ b
    rw [graphClosureSnd_def]
    simp [i, z, pullback.mapDesc, Category.assoc]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k f

theorem threefoldTransformGraphToIntermediate_proper :
    IsProper (threefoldTransformGraphToIntermediate o m a c hV) := by
  have := threefoldTargetProjection_isProper o m a c hV
  exact inferInstanceAs (IsProper (graphClosureSnd _ _ _ _ (threefoldOpenTransformMap_over o m a c hV)))

/-- The graph closure of the open transform of an integral target is integral. -/
theorem threefoldTransformGraph_integral [IsIntegral (threefoldTarget o m a c hV)]
    [Nonempty (threefoldTargetTransformOpen o m a c hV)]
    [QuasiCompact (threefoldTargetTransformOpen o m a c hV).ι] :
    IsIntegral (threefoldTransformGraph o m a c hV) := by
  have : IsProper (pullback.fst b pLine) := inferInstance
  infer_instance

theorem threefoldTransformGraphToTarget_modification
    (hdense : Dense ((threefoldTargetTransformOpen o m a c hV) : Set (threefoldTarget o m a c hV)))
    [QuasiCompact (threefoldTargetTransformOpen o m a c hV).ι] :
    IsModification (threefoldTransformGraphToTarget o m a c hV) := by
  have : IsProper (pullback.fst b pLine) := inferInstance
  exact isModification_graphClosureFst hdense

/-- For generating sections, the two projections of the actual graph closure are
modifications, with the indicated isomorphisms away from the exceptional divisor. -/
theorem threefoldTransformGraph_modifications
    [SmoothOfRelativeDimension 2 p]
    (hcover : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus c = ⊤) :
    IsModification (threefoldTransformGraphToTarget o m a c hV) ∧
      IsModification (threefoldTransformGraphToIntermediate o m a c hV) := by
  have hb := threefoldBaseBlowup_smooth o
  have : Smooth b := SmoothOfRelativeDimension.smooth 2 b
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  let π := threefoldTargetProjection o m a c hV
  have hRank := threefoldElementaryKernel_rank_of_noCommonZero o _ a c hV hcover
  have : SmoothOfRelativeDimension 1 π :=
    threefoldTargetProjection_smoothOfRelativeDimension o m a c hV hRank
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsLocallyNoetherian (threefoldTarget o m a c hV) := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsSchemeTheoreticallyDominant j :=
    (threefoldExceptionalIdeal_isEffectiveCartier o).isSchemeTheoreticallyDominant_support_compl_ι
  have hd : Dense ((threefoldTransformOpen o) : Set B) := by
    simpa only [DenseRange, Scheme.Opens.range_ι] using (j).denseRange
  have : IsProper π := threefoldTargetProjection_isProper o m a c hV
  have : IsProper (pullback.fst b pLine) := inferInstance
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : Smooth pLine := SmoothOfRelativeDimension.smooth 1 pLine
  exact ⟨threefoldTransformGraphToTarget_modification o m a c hV (hd.preimage π.isOpenMap),
    isModification_graphClosureSnd_of_cartesian_open π (pullback.fst b pLine) (threefoldTransformOpen o)
      (threefoldOpenTransformMap o m a c hV) (threefoldOpenTransformMap_over o m a c hV)
      (threefoldOpenTransformMap_cartesian o m a c hV) (hd.preimage (pullback.fst b pLine).isOpenMap)⟩

theorem threefoldTransformGraphToSource_modification [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    (hcover : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus c = ⊤) :
    IsModification (threefoldTransformGraphToSource o m a c hV) := by
  have := (threefoldTransformGraph_modifications o m a c hV hcover).2
  have := threefoldIntermediateToSource_modification o
  infer_instance

end DKInequality
