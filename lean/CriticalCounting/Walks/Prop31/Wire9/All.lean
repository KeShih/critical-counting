import CriticalCounting.Walks.Prop31.Wire9.OneWordClosed

/-!
# Walks Prop 3.1, lane L17 (Wire9): umbrella module

Phase 1 (`Root`, `Third`, `ThirdB`, `Pivots`, `Types`, `OneWord`): the (eq:one) bound with the third
term of (eq:remaining) wired from lane L14 into lane L13. Phase 2 (`CalSym` … `CalRB2`, `TreeWord`,
`CalIdom*`, `CalRBc`, `CalProbe*`, `OneWordRB*`, `OneWordFinal`): L13's `ExtHyps.RB` from L10's
`rbound` on the calibrated continuation tree, and `oneWord_final`. Phase 3 (`CalAO`, `CalAO2`,
`OneWordAO`, `CalBp`, `OneWordClosed`): the row inputs `hAO` (L16 `pertHyp_cal`) and `hbp`
(L16 `bpN_sq_le`) discharged, and `oneWord_closed`. See `STATUS.md`.
-/
