import CJ

/-! Inspect the forward semantics and the logical dependencies of the results. -/
#print CJ.Reset
#print CJ.ExactMax
#print CJ.Shortest
#print CJ.good

#check CJ.reset_iff
#check CJ.Conjecture16
#check CJ.targets
#check CJ.uniqueShortest

#print axioms CJ.reset_iff
#print axioms CJ.formula
#print axioms CJ.Conjecture16
#print axioms CJ.noCycle
#print axioms CJ.onlySteps
#print axioms CJ.sources
#print axioms CJ.count
#print axioms CJ.subsets
#print axioms CJ.CardosoFamily
#print axioms CJ.targets
#print axioms CJ.uniqueShortest
