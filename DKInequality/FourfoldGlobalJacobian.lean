module

public import DKInequality.FourfoldVertexJacobian
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The global Jacobian ideals on the simultaneous incidence. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}
variable (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)

local notation "T₀" => simultaneousIncidence a f
local notation "s₀" => simultaneousToImage a f
local notation "t₀" => simultaneousToRow a f

theorem simultaneous_canonical_images [IsAlgClosed k] [SmoothOfRelativeDimension 6 a]
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    letI : (T₀).Over (Spec (.of k)) := ⟨s₀ ≫ imageIncidenceToBase a f ≫ a⟩
    letI : (imageIncidence a f).Over (Spec (.of k)) := ⟨imageIncidenceToBase a f ≫ a⟩
    letI : (rowIncidence a f).Over (Spec (.of k)) := ⟨rowIncidenceToBase a f ≫ a⟩
    letI : (s₀).IsOver (Spec (.of k)) := ⟨rfl⟩
    letI : (t₀).IsOver (Spec (.of k)) := ⟨(pullback.condition_assoc a).symm⟩
    let E := simultaneousVertexIdeal a f
    imageSubobject (canonicalPullbackMap k t₀ 4) =
      imageSubobject (idealAction E (forms k T₀ 4)) ∧
    imageSubobject (canonicalPullbackMap k s₀ 4) =
      imageSubobject (idealAction (E ^ 2) (forms k T₀ 4)) := by
  let _ : (T₀).Over (Spec (.of k)) := ⟨s₀ ≫ imageIncidenceToBase a f ≫ a⟩
  let _ : (imageIncidence a f).Over (Spec (.of k)) := ⟨imageIncidenceToBase a f ≫ a⟩
  let _ : (rowIncidence a f).Over (Spec (.of k)) := ⟨rowIncidenceToBase a f ≫ a⟩
  have : (s₀).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : (t₀).IsOver (Spec (.of k)) := ⟨(pullback.condition_assoc a).symm⟩
  let p := s₀ ≫ imageIncidenceToBase a f
  let E := simultaneousVertexIdeal a f
  have hlocal (y : T₀) :
    ∃ (T : Scheme) (m : T ⟶ T₀), y ∈ Set.range m ∧ IsOpenImmersion m ∧
      let F := Scheme.Modules.pullback m
      imageSubobject (F.map (canonicalPullbackMap k t₀ 4)) =
        imageSubobject (F.map (idealAction E (forms k T₀ 4))) ∧
      imageSubobject (F.map (canonicalPullbackMap k s₀ 4)) =
        imageSubobject (F.map (idealAction (E ^ 2) (forms k T₀ 4))) := by
    by_cases hy : p y ∈ Set.range (vertexIdeal f).subschemeι
    · obtain ⟨z, hz⟩ := hy
      exact vertex_canonical_images a f y z hz
    rw [(vertexIdeal f).range_subschemeι] at hy
    let U : (T₀).Opens := E.support.compl
    have hU : U = simultaneousComponentOpen a f (matrixNonzeroOpen f) := by
      dsimp only [U, E, simultaneousVertexIdeal]
      rw [compl_support_comap, matrixNonzeroOpen_eq_vertex_support_compl]
      rfl
    have hy' : y ∈ U := by
      dsimp only [U, E, simultaneousVertexIdeal]
      rw [compl_support_comap]
      exact hy
    have hs : IsOpenImmersion (U.ι ≫ s₀) := by
      have := (simultaneousRankOne_isIso a f).1
      rw [hU, simultaneousComponentOpen, ← morphismRestrict_ι]
      exact inferInstanceAs (IsOpenImmersion
        (simultaneousComponentToImage a f (matrixNonzeroOpen f) ≫
          (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι))
    have ht : IsOpenImmersion (U.ι ≫ t₀) := by
      have := (simultaneousRankOne_isIso a f).2
      rw [hU, ← simultaneousComponentToRow_ι]
      infer_instance
    have hu : E.comap U.ι = ⊤ := (comap_eq_top_iff _ _).mpr U.ι_preimage_self
    let _ : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ T₀ ↘ Spec (.of k)⟩
    have : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
    exact ⟨_, U.ι, ⟨⟨y, hy'⟩, rfl⟩, inferInstance,
      canonical_image_on_open k t₀ E 4 U.ι hu,
      canonical_image_on_open k s₀ (E ^ 2) 4 U.ι
        (by rw [pow_two, comap_mul, hu, Scheme.IdealSheafData.top_mul])⟩
  choose T m hm ho he using hlocal
  have hc : TopologicalSpace.IsOpenCover fun y ↦ (m y).opensRange := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (m y).mem_opensRange.mpr (hm y)⟩
  exact ⟨moduleImageSubobject_eq_of_openCover m hc _ _ (fun y ↦ (he y).1),
    moduleImageSubobject_eq_of_openCover m hc _ _ (fun y ↦ (he y).2)⟩

end DKInequality.ProjectiveFourfold
