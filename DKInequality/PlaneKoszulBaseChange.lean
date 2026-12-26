module

public import DKInequality.PlaneKoszul
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! Flat base change of the local resolution used for the exceptional plane. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived.KoszulPair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X Y Z T : Scheme.{0}} {i : Z ⟶ X} [IsClosedImmersion i]
  {j : T ⟶ Y} {f : Y ⟶ X} {g : T ⟶ Z}

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

def dualIso (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual E).obj ≅
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj :=
  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f E)

theorem qc {A B : X.Modules} (e : A ≅ B) [B.IsQuasicoherent] : A.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm
    (show B.IsQuasicoherent from inferInstance)

/-- Both syzygies and the ideal are transported along the same cartesian square. -/
def baseChange (P : KoszulPair i) (h : IsPullback j g f i) [Flat f] : KoszulPair j where
  first := (FiniteLocallyFreeSheaf.pullback f).obj P.first
  second := (FiniteLocallyFreeSheaf.pullback f).obj P.second
  seq := P.seq.map (Scheme.Modules.pullback f)
  exact_seq := by
    have hqc (E : FiniteLocallyFreeSheaf X) : E.obj.IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
    have := hqc (FiniteLocallyFreeSheaf.dual P.first)
    have := hqc (FiniteLocallyFreeSheaf.dual P.second)
    have : P.seq.X₁.IsQuasicoherent := qc P.left
    have : P.seq.X₂.IsQuasicoherent := @qc X _ _ P.middle (Scheme.Modules.isQuasicoherent_biprod _ _)
    exact f.shortExact_map_pullback_of_flat _ P.exact_seq
  left := (Scheme.Modules.pullback f).mapIso P.left ≪≫ dualIso f P.second
  middle := (Scheme.Modules.pullback f).mapIso P.middle ≪≫
    (Scheme.Modules.pullback f).mapBiprod _ _ ≪≫
      biprod.mapIso (dualIso f P.first) (dualIso f P.first)
  right := (Scheme.Modules.pullback f).mapIso P.right ≪≫ asIso (i.ker.pullbackSheafHom f) ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf (ker_eq_comap_of_isPullback i h).symm)

/-- Restricting either bundle to the new closed subscheme commutes with base change. -/
def restrictIso (h : IsPullback j g f i) (E : FiniteLocallyFreeSheaf X)
    {L : Z.Modules} (e : (Scheme.Modules.pullback i).obj E.obj ≅ L) :
    (Scheme.Modules.pullback j).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ≅
      (Scheme.Modules.pullback g).obj L :=
  (Scheme.Modules.pullback j).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≪≫
    (Scheme.Modules.pullbackComp j f).app E.obj ≪≫
    (Scheme.Modules.pullbackCongr h.w).app E.obj ≪≫
    ((Scheme.Modules.pullbackComp g i).app E.obj).symm ≪≫ (Scheme.Modules.pullback g).mapIso e

end DKInequality.CoherentDerived.KoszulPair
