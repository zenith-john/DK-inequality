module

public import DKInequality.FourfoldComponentBlowup
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-! Schematic strict transforms after removing the support of an ideal. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {X Y T : Scheme}

/-- The schematic closure of the part of the subscheme of `I` outside `E`. -/
abbrev strictAway (I E : X.IdealSheafData) : X.IdealSheafData :=
  ((I.subschemeι ⁻¹ᵁ E.support.compl).ι ≫ I.subschemeι).ker

theorem strictAway_eq_map (I E : X.IdealSheafData) :
    let U : X.Opens := E.support.compl
    strictAway I E = (I.comap U.ι).map U.ι := by
  intro U
  have h := (isPullback_morphismRestrict I.subschemeι U)
  have hk := ker_eq_comap_of_isPullback I.subschemeι h
  rw [I.ker_subschemeι] at hk
  change ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι).ker = _
  rw [← h.w, Scheme.Hom.ker_comp, hk]

theorem strictAway_mul (J E : X.IdealSheafData)
    (hE : (E.comap J.subschemeι).IsEffectiveCartier) :
    strictAway (E * J) E = J := by
  let U : X.Opens := E.support.compl
  have hU : E.comap U.ι = ⊤ := (comap_eq_top_iff E U.ι).mpr U.ι_preimage_self
  have hs : strictAway (E * J) E = strictAway J E := by
    rw [strictAway_eq_map, strictAway_eq_map]
    change ((E * J).comap U.ι).map U.ι = _
    rw [comap_mul, hU, Scheme.IdealSheafData.top_mul]
  have hd := hE.isSchemeTheoreticallyDominant_support_compl_ι
  rw [compl_support_comap] at hd
  rw [hs, strictAway, Scheme.Hom.ker_comp, (J.subschemeι ⁻¹ᵁ U).ι.ker_eq_bot,
    map_bot, J.ker_subschemeι]

theorem flag_subscheme_pullback (J : X.IdealSheafData) (l : Y ⟶ X) :
    IsPullback (J.comap l).subschemeι
      ((J.comap l).subschemeMap J l (J.le_map_comap l)) l J.subschemeι :=
  IsPullback.of_iso_pullback
    ⟨((J.comap l).subschemeMap_subschemeι J l _).symm⟩
    (J.comapIso l) (J.comapIso_hom_fst l) (J.comapIso_hom_snd l)

theorem strictAway_comap [IsNoetherian X] (I E : X.IdealSheafData)
    (m : Y ⟶ X) [IsOpenImmersion m] :
    (strictAway I E).comap m = strictAway (I.comap m) (E.comap m) := by
  let U : X.Opens := E.support.compl
  let J := I.comap U.ι
  let t := m ∣_ U
  let s := (m ⁻¹ᵁ U).ι
  have hp := (flag_subscheme_pullback J t).flip.paste_vert (isPullback_morphismRestrict m U)
  have he : (J.map U.ι).comap m = (J.comap t).map s :=
    (ker_eq_comap_of_isPullback_of_isOpenImmersion m hp.flip).symm
  rw [strictAway_eq_map, strictAway_eq_map]
  rw [compl_support_comap]
  change (J.map U.ι).comap m = ((I.comap m).comap s).map s
  rw [he]
  dsimp only [J, t, s]
  rw [← comap_comp, morphismRestrict_ι, comap_comp]

/-- A product decomposition identifies the residual ideal with the
schematic strict transform if the exceptional equation remains regular
modulo that residual ideal. This criterion persists after flat base change. -/
theorem strictAway_of_flat_model [IsNoetherian X] (I E : X.IdealSheafData)
    (m : Y ⟶ X) [IsOpenImmersion m] (l : Y ⟶ T) [Flat l] (F J : T.IdealSheafData)
    (hI : I.comap m = (F * J).comap l) (hE : E.comap m = F.comap l)
    (hJ : (F.comap J.subschemeι).IsEffectiveCartier) :
    (strictAway I E).comap m = J.comap l := by
  let j := (J.comap l).subschemeMap J l (J.le_map_comap l)
  have hp := flag_subscheme_pullback J l
  have : Flat j := MorphismProperty.of_isPullback hp (inferInstance : Flat l)
  rw [strictAway_comap, hI, hE, comap_mul]
  apply strictAway_mul
  rw [← comap_comp, hp.w, comap_comp]
  exact hJ.comap j

theorem strictAway_off [IsNoetherian X] (I E : X.IdealSheafData) :
    let U : X.Opens := E.support.compl
    (strictAway I E).comap U.ι = I.comap U.ι := by
  intro U
  have hU : E.comap U.ι = ⊤ := (comap_eq_top_iff E U.ι).mpr U.ι_preimage_self
  rw [strictAway_comap, hU]
  have h : ((⊤ : U.toScheme.IdealSheafData).comap (I.comap U.ι).subschemeι).IsEffectiveCartier := by
    rw [comap_top]
    exact isEffectiveCartier_top _
  simpa only [Scheme.IdealSheafData.top_mul] using strictAway_mul _ _ h

end DKInequality.ProjectiveFourfold
