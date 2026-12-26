module

public import DKInequality.FourfoldDivisorTrivialization
public import DKInequality.FourfoldNonvertexConormal
public import DKInequality.FourfoldProductFlag

/-! Common open neighborhoods for excision along the product of a fiber of
the exceptional divisor with projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Base change of a trivialization along an auxiliary factor. The chart
respects the given closed immersion and the section of the trivial product. -/
private theorem product_chart
    {U S K D C R D' C' P : Scheme.{0}}
    {s : S ⟶ K} {d : D ⟶ K} {q : C ⟶ K} {π : R ⟶ K} {c : K ⟶ S}
    {x : C ⟶ D} {a : C' ⟶ D'} [IsClosedImmersion a]
    {f : C' ⟶ C} {p : D' ⟶ D} {h : D' ⟶ R}
    {j : P ⟶ D} [IsOpenImmersion j] {b : C ⟶ P} {v : P ⟶ U} {r : P ⟶ C}
    {i : U ⟶ S} [IsOpenImmersion i] {u : K ⟶ U}
    (hu : u ≫ i = c) (hb : b ≫ j = x) (hr : b ≫ r = 𝟙 _) (hv : b ≫ v = q ≫ u)
    (hprod : IsPullback r v q (i ≫ s)) (hcompat : j ≫ d = r ≫ q)
    (ha : IsPullback a f p x) (hM : IsPullback h p π d)
    {t : C' ⟶ K} (ht : a ≫ p ≫ d = t) :
    ∃ (W : Scheme.{0}) (l : W ⟶ D') (z : W ⟶ pullback s t) (k : C' ⟶ W),
      IsOpenImmersion l ∧ IsOpenImmersion z ∧ IsClosedImmersion k ∧ k ≫ l = a ∧
      (k ≫ z) ≫ pullback.fst _ _ = t ≫ c ∧ (k ≫ z) ≫ pullback.snd _ _ = 𝟙 _ ∧
      l ≫ p ≫ d = z ≫ pullback.snd _ _ ≫ t := by
  have hq : x ≫ d = q := by
    rw [← hb, Category.assoc, hcompat, ← Category.assoc, hr, Category.id_comp]
  have hC := ha.paste_horiz hM
  rw [hq] at hC
  have hf : f ≫ q = t := by rw [← hq, ← Category.assoc, ← ha.w, Category.assoc, ht]
  let W := pullback p j
  let l := pullback.fst p j
  let η := pullback.snd p j
  have hw : IsPullback l η p j := IsPullback.of_hasPullback _ _
  obtain ⟨k, hkl, hkη⟩ := hw.exists_lift a (f ≫ b) (by rw [Category.assoc, hb, ha.w])
  have : IsClosedImmersion (k ≫ l) := by rw [hkl]; infer_instance
  have hR := hw.paste_horiz hM
  rw [hcompat] at hR
  obtain ⟨w, hwh, hwf⟩ := hC.exists_lift (l ≫ h) (η ≫ r) (by
    rw [Category.assoc η]
    exact hR.w)
  have hur : IsPullback w η f r := IsPullback.of_right (by rw [hwh]; exact hR) hwf hC
  have hUV := hur.paste_vert hprod
  rw [hf] at hUV
  have hz := (IsPullback.of_hasPullback s t).flip
  obtain ⟨z, hzsnd, hzfst⟩ := hz.exists_lift w ((η ≫ v) ≫ i) (by
    rw [Category.assoc (η ≫ v)]
    exact hUV.w)
  have hzi : IsPullback z (η ≫ v) (pullback.fst s t) i :=
    IsPullback.of_right (by rw [hzsnd]; exact hUV) hzfst hz
  have hkw : k ≫ w = 𝟙 _ := by
    apply hC.hom_ext
    · rw [Category.assoc, hwh, ← Category.assoc, hkl, Category.id_comp]
    · rw [Category.assoc, hwf, ← Category.assoc, hkη, Category.assoc, hr,
        Category.comp_id, Category.id_comp]
  refine ⟨W, l, z, k, inferInstance, MorphismProperty.of_isPullback hzi.flip inferInstance,
    IsClosedImmersion.of_comp k l, hkl, ?_, ?_, ?_⟩
  · rw [Category.assoc, hzfst, Category.assoc, ← Category.assoc k η, hkη,
      Category.assoc, ← Category.assoc b, hv, Category.assoc, hu, ← Category.assoc, hf]
  · rw [Category.assoc, hzsnd, hkw]
  · rw [← Category.assoc l, hw.w, Category.assoc, hcompat,
      ← Category.assoc z, hzsnd, ← hf, ← Category.assoc w, hwf, Category.assoc]

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)

/-- The product of the exceptional curve has a common open neighborhood
in the divisor product and the trivial family over the center. Its embedding
on the latter side is exactly the section at the given complex point. -/
theorem curveProduct_excision_chart (c : Spec (.of ℂ) ⟶ B.I.subscheme)
    (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _) :
    let t := B.curveProductι m c ≫ (Ym).toBase
    ∃ (U : Scheme.{0}) (u : U ⟶ B.divisorProduct m)
      (v : U ⟶ pullback (B.I.subschemeι ≫ B.Z.toBase) t) (k : B.curveProduct m c ⟶ U),
      IsOpenImmersion u ∧ IsOpenImmersion v ∧ IsClosedImmersion k ∧
      k ≫ u = B.curveInDivisorProduct m c ∧ (k ≫ v) ≫ pullback.fst _ _ = t ≫ c ∧
      (k ≫ v) ≫ pullback.snd _ _ = 𝟙 _ ∧
      u ≫ (B.divisorProductVariety m).toBase = v ≫ pullback.snd _ _ ≫ t := by
  intro t
  have : IsClosedImmersion c :=
    isClosedImmersion_of_comp_eq_id (B.I.subschemeι ≫ B.Z.toBase) c hc
  obtain ⟨U, u, hu, P, j, b, v, r, hj, _, hb, hr, hbu, hprod, hcompat⟩ :=
    B.exceptionalCurve_excision_chart c hc
  have ht : B.curveInDivisorProduct m c ≫ (B.divisorProductVariety m).toBase = t := by
    rw [← B.divisorProductMap_over m, ← Category.assoc]
    exact congrArg (· ≫ (Ym).toBase) (B.curveProduct_factor m c)
  exact product_chart hu hb hr hbu.w hprod hcompat (B.curveInDivisorProduct_cartesian m c)
    (IsPullback.of_hasPullback (B.D.subschemeι ≫ B.Y.toBase) (projectiveSpaceMap ℂ m)).flip ht

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
