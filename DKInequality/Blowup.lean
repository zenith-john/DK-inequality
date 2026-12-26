module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The scheme-level lift used after (local-ideal) and (ideal).
TauCeti supplies the blowup, effectivity of its exceptional ideal, and its universal property. -/

open CategoryTheory AlgebraicGeometry

@[expose] public section

namespace DKInequality

variable {Z U : Scheme} (b : U ⟶ Z)
  (I : Z.IdealSheafData) (E J : U.IdealSheafData)

/-- Pull back the flag identity to the blowup of the strict transform. -/
theorem flag_pullback_ideal (hflag : I.comap b = E * J) :
    I.comap (J.blowupToBase ≫ b) = E.comap J.blowupToBase * J.comap J.blowupToBase := by
  rw [Scheme.IdealSheafData.comap_comp, hflag, Scheme.IdealSheafData.comap_mul]

/-- The lift from the common roof to the blowup of the original center.
`E` is the ideal of the first exceptional divisor and `J` is the ideal of the strict transform.
The flag identity and effectivity of the pulled-back first exceptional ideal are inputs. -/
theorem flag_resolution_lift (hflag : I.comap b = E * J)
    (hE : (E.comap J.blowupToBase).IsEffectiveCartier) :
    ∃! q : J.blowup ⟶ I.blowup, q ≫ I.blowupToBase = J.blowupToBase ≫ b := by
  apply I.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier
  rw [flag_pullback_ideal b I E J hflag]
  exact TauCeti.isEffectiveCartier_mul hE J.isEffectiveCartier_comap_blowupToBase

/-- The ideal-sheaf form of the total-transform calculation for the new exceptional divisor. -/
theorem flag_exceptional_pullback (hflag : I.comap b = E * J)
    {q : J.blowup ⟶ I.blowup} (hq : q ≫ I.blowupToBase = J.blowupToBase ≫ b) :
    (I.comap I.blowupToBase).comap q =
      E.comap J.blowupToBase * J.comap J.blowupToBase := by
  rw [← Scheme.IdealSheafData.comap_comp, hq, flag_pullback_ideal b I E J hflag]

end DKInequality
