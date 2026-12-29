import CritFPTAS.MSARunFinal
import CritFPTAS.CITNMN_val
import CritFPTAS.CITNMN_citNM_time_le
import CritFPTAS.MSATabN_tabLawM_val
import CritFPTAS.MSATabN_tabRowM_time
import CritFPTAS.MSATabN_tabLawM_time
import CritFPTAS.MSATabN_tabEnum_length

namespace CritFPTAS.MilestoneAAsm

/-! ## The six upstream statements of RUN-M, from root theorems -/

theorem u_citNM_val : MSARun.U_citNM_val := @CITNM.citNM_val_proof
theorem u_citNM_time : MSARun.U_citNM_time := @CITNM.citNM_time_le
theorem u_tabLawM_val : MSARun.U_tabLawM_val := @MSATab.tabLawM_val_proof
theorem u_tabRowM_time : MSARun.U_tabRowM_time := @MSATab.tabRowM_time_proof
theorem u_tabLawM_time : MSARun.U_tabLawM_time := @MSATab.tabLawM_time_proof
theorem u_tabEnum_length : MSARun.U_tabEnum_length := @MSATab.tabEnum_length_proof

end CritFPTAS.MilestoneAAsm
