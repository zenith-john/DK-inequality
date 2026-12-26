module

public import DKInequality.FourfoldUniversalJacobian
public import DKInequality.FourfoldJacobianSheaf
public import DKInequality.FourfoldFlagModel

/-! Étale transfer of the two incidence Jacobians. -/

open AlgebraicGeometry CategoryTheory MvPolynomial KaehlerDifferential TauCeti
open scoped Pointwise

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

set_option maxHeartbeats 600000

theorem etale_D_frame {P : Type} [CommRing P] [Algebra k P]
    (g : P →+* S) (hg : g.Etale) (hc : ∀ t, g (algebraMap k P t) = algebraMap k S t)
    (x : Fin 4 → P) (b : Module.Basis (Fin 4) P Ω[P⁄k]) (hb : ⇑b = D k P ∘ x) :
    ∃ d : Module.Basis (Fin 4) S Ω[S⁄k], ⇑d = D k S ∘ g ∘ x := by
  let _ := g.toAlgebra
  have : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq fun t ↦ (hc t).symm
  have : Algebra.Etale P S := (RingHom.etale_algebraMap (R := P) (S := S)).mp hg
  refine ⟨kaehlerBasisOfFormallyEtale k P S b, funext fun i ↦ ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, hb, Function.comp_apply, KaehlerDifferential.map_D]
  rfl

/-- The image projection has exponent two, the row projection exponent one. -/
inductive FlagSide
  | row
  | image

def FlagSide.order : FlagSide → ℕ
  | .row => 1
  | .image => 2

def FlagSide.map (k : Type) [Field k] : FlagSide → RowModel k →+* SimultaneousChartRing k
  | .row => algebraMap _ _
  | .image => (flagImageMap k).toRingHom

theorem FlagSide.map_scalar (side : FlagSide) (t : k) :
    side.map k (C t) = algebraMap k (SimultaneousChartRing k) t := by
  cases side
  · rfl
  · exact (flagImageMap k).commutes t

variable [Algebra R S] [IsScalarTower k R S]

theorem FlagSide.etale_range (side : FlagSide)
    (ρ : RowModel k →+* R) (τ : SimultaneousChartRing k →+* S)
    (hr : ρ.Etale) (ht : τ.Etale)
    (hrk : ∀ t, ρ (C t) = algebraMap k R t)
    (htk : ∀ t, τ (algebraMap k _ t) = algebraMap k S t)
    (hw : (algebraMap R S).comp ρ = τ.comp (side.map k)) :
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := S) 4) =
      (Ideal.span {τ (flagScale k)} : Ideal S) ^ side.order •
        (⊤ : Submodule S (⋀[S]^4 Ω[S⁄k])) := by
  obtain ⟨b₀, hb₀⟩ := exists_basis_D_polynomialCoordinates
    (AlgEquiv.refl : RowModel k ≃ₐ[k] RowModel k)
  obtain ⟨b, hb⟩ := etale_D_frame (k := k) ρ hr hrk (fun i ↦ X i) b₀ (funext hb₀)
  obtain ⟨d₀, hd₀⟩ := flag_basis k
  obtain ⟨d, hd⟩ := etale_D_frame τ ht htk _ d₀ hd₀
  have hw' (i : Fin 4) : algebraMap R S (ρ (X i)) = τ (side.map k (X i)) :=
    DFunLike.congr_fun hw _
  cases side with
  | row =>
    rw [order, pow_one]
    refine row_chart_range _ (τ (flagScale k)) (τ (flagSlope k))
      (τ (flagRatio k 1)) (τ (flagRatio k 2)) ?_ b hb d ?_
    · funext i
      rw [Function.comp_apply, Function.comp_apply, hw', FlagSide.map]
      fin_cases i
      · rfl
      · exact (congrArg τ (simultaneousChart_relation k)).trans (map_mul τ _ _)
      · rfl
      · rfl
    · rw [hd]
      funext i
      fin_cases i <;> rfl
  | image =>
    let e : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
    refine image_chart_range _ (τ (flagScale k)) (τ (flagRatio k 1))
      (τ (flagRatio k 2)) (τ (flagSlope k)) ?_ b hb (d.reindex e) ?_
    · funext i
      rw [Function.comp_apply, Function.comp_apply, hw']
      change τ (flagImageMap k (X i)) = _
      rw [flagImageMap, aeval_X]
      fin_cases i
      · rfl
      · exact map_mul τ _ _
      · exact map_mul τ _ _
      · rfl
    · have he : ⇑e.symm = ![0, 2, 3, 1] := by
        funext i
        fin_cases i <;> decide
      funext i
      rw [Module.Basis.reindex_apply, he, hd]
      fin_cases i <;> rfl

end DKInequality.ProjectiveFourfold
