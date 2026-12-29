import FiniteHermiteGabor

/-!
Run with `lake env lean CheckAxioms.lean`.  Prints the final statements and the axioms they use.
-/

#check @FHG.hermiteCand_not_critical
#check @FHG.hermiteCand_not_isLocalMinOn
#check @FHG.gap_eventually
#check @FHG.liminf_gap
#check @FHG.minimality_clause_false
#check @FHG.minimality_clause_one
#check @FHG.nonvanishing_clause_eventually

#print axioms FHG.hermiteCand_not_critical
#print axioms FHG.hermiteCand_not_isLocalMinOn
#print axioms FHG.gap_eventually
#print axioms FHG.liminf_gap
#print axioms FHG.minimality_clause_false
#print axioms FHG.minimality_clause_one
#print axioms FHG.nonvanishing_clause_eventually
