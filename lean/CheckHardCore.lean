import CriticalCounting.Walks.Prop31.Headline

/-! Print the hard-core statements, the definitions they use, and the axioms behind the proofs. -/

open CriticalCounting.Walks

#check @Prop31.hardcore_qptas
#print axioms Prop31.hardcore_qptas

#check @HardCore.Alg.hcAlg_correct
#print axioms HardCore.Alg.hcAlg_correct

#check @Prop31.Final.hcAlgM_quasipoly_unconditional
#print axioms Prop31.Final.hcAlgM_quasipoly_unconditional

#check @Prop31.Final.prop31
#print axioms Prop31.Final.prop31

#print HardCore.Prop31
#print CriticalCounting.lamC
#print CriticalCounting.hcZ
