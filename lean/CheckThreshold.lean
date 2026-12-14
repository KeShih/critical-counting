import CriticalCounting.Threshold

/-! Print the assumptions and axioms behind the degree-independent estimates. -/
open CriticalCounting.Threshold

#check pair_credit
#print axioms pair_credit
#check Row.telescope
#print axioms Row.telescope
#check Block.potential
#print axioms Block.potential
#check Walk.moment_le
#print axioms Walk.moment_le
#check surviving_orders
#print axioms surviving_orders
#check survival_probability
#print axioms survival_probability
#check scan_error
#print axioms scan_error
#check tail_error
#print axioms tail_error
#check precision
#print axioms precision
#check depth_suffices
#print axioms depth_suffices
#check list_width
#print axioms list_width
#check bit_bound
#print axioms bit_bound
#check Spin.insert_ratio
#print axioms Spin.insert_ratio
#check Spin.corr_insert
#print axioms Spin.corr_insert
#check Spin.corr_le_one
#print axioms Spin.corr_le_one
#check Spin.comparison
#print axioms Spin.comparison
