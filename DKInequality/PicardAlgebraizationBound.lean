module

public import DKInequality.PicardAlgebraizationFiltration
public import DKInequality.PicardAlgebraizationVanishing

/-! Bounds on the first cohomology of the kernel of restriction. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.CartierRestriction
open DKInequality.CoherentDerived

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000


variable {X D E : Scheme.{0}} (j : E ⟶ X) (r : D ⟶ E) [IsClosedImmersion j] [IsClosedImmersion r]
variable [X.Over (Spec (.of ℂ))] [E.Over (Spec (.of ℂ))]

def Bounded (M : X.Modules) (n : ℕ) : Prop :=
  Module.Finite ℂ (Cohomology M 1) ∧ Module.finrank ℂ (Cohomology M 1) ≤ n

theorem Bounded.of_iso {M N : X.Modules} {n : ℕ} (e : M ≅ N) (h : Bounded N n) :
    Bounded M n := by
  have := h.1
  let f := cohomologyBaseLinearEquivOfIso ℂ e 1
  exact ⟨Module.Finite.equiv f.symm,f.finrank_eq.trans_le h.2⟩

theorem Bounded.push [X.IsSeparated] [CompactSpace X] [j.IsOver (Spec (.of ℂ))]
    {M : E.Modules} [M.IsQuasicoherent] {n : ℕ} (h : Bounded M n) :
    Bounded ((pushforward j).obj M) n := by
  have := h.1
  let f := j.cohomologyPushforwardBaseLinearEquivOfCompactSpace ℂ M 1
  exact ⟨Module.Finite.equiv f.symm,f.finrank_eq.trans_le h.2⟩

theorem Bounded.add {A B T : X.Modules} {m n : ℕ} (h : Extension A B T)
    (ha : Bounded A m) (ht : Bounded T n) : Bounded B (m+n) := by
  obtain ⟨f,g,w,hs⟩ := h
  have := ha.1
  have := ht.1
  have hb : Module.Finite ℂ (Cohomology B 1) :=
    finiteDimensional_cohomology_X₂ ℂ X hs 1
  let u := cohomologyMapBaseLinear ℂ X f 1
  let v := cohomologyMapBaseLinear ℂ X g 1
  have he : Function.Exact u v := by
    unfold u v
    rw [coe_cohomologyMapBaseLinear,coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyMap hs 1
  refine ⟨hb,?_⟩
  rw [← v.finrank_range_add_finrank_ker,he.linearMap_ker_eq,add_comm]
  exact Nat.add_le_add (u.finrank_range_le.trans ha.2) ((Submodule.finrank_le _).trans ht.2)

theorem bounded_filtration [X.IsSeparated] [CompactSpace X] [j.IsOver (Spec (.of ℂ))]
    (q : D ⟶ X) (hq : r ≫ j = q) (Q : InvertibleSheaf X) (a b : ℕ)
    (ha : Bounded (Q.obj ⊗ j.ker.sheaf) a)
    (hb : Bounded (((InvertibleSheaf.pullback j).obj Q).obj ⊗ r.ker.sheaf) b) :
    Bounded (Q.obj ⊗ q.ker.sheaf) (a+b) := by
  rw [← hq]
  exact Bounded.add (tensor_filtration j r Q) ha (Bounded.push j hb)

theorem bounded_layer [X.IsSeparated] [CompactSpace X] [j.IsOver (Spec (.of ℂ))]
    (Q : InvertibleSheaf X) (P : InvertibleSheaf E)
    (F : X.Modules) (e : F ≅ (pushforward j).obj P.obj)
    (n : ℕ) (h : Bounded (((InvertibleSheaf.pullback j).obj Q).tensorProduct P).obj n) :
    Bounded (Q.obj ⊗ F) n := by
  let u := ((InvertibleSheaf.pullback j).obj Q).tensorProductObjIso P
  exact Bounded.of_iso ((tensorLeft Q.obj).mapIso e ≪≫ tensorPush j Q P.obj ≪≫
    (pushforward j).mapIso u.symm) (Bounded.push j h)

omit [IsClosedImmersion j] [E.Over (Spec (.of ℂ))] in
theorem bounded_base [IsIso j] (Q : InvertibleSheaf X) :
    Bounded (Q.obj ⊗ j.ker.sheaf) 0 := by
  have hz : IsZero j.ker.sheaf := by
    rw [Scheme.Hom.ker_eq_bot_of_isIso]
    exact Scheme.IdealSheafData.isZero_sheaf_bot
  have : Subsingleton (Cohomology (Q.obj ⊗ j.ker.sheaf) 1) :=
    AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor X 1).map_isZero
      ((tensorLeft Q.obj).map_isZero hz))
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton.le⟩

end DKInequality.PicardAlgebraization
