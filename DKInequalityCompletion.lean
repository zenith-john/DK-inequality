module

import DKInequality
public meta import DKInequality.Checker

/-! Opt-in completion checks. Each reference proposition has the scheme-theoretic
existence quantifiers and categorical conclusions of the corresponding paper result. -/

#require_theorem DKInequality.paperFourfoldProducts : DKInequality.PaperFourfoldProducts
#require_theorem DKInequality.paperHigherDimensional : DKInequality.PaperHigherDimensional
#require_theorem DKInequality.paperThreefold : DKInequality.PaperThreefold
