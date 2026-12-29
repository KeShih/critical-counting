import CritFPTAS.CA1V2I_A
import CritFPTAS.CA1V2I_B_base
import CritFPTAS.CA1V2I_B
import CritFPTAS.CA1V2I_N_wire
import CritFPTAS.CA1V2I_Selected
import CritFPTAS.CA1V2I_PriceSupport
import CritFPTAS.CA1V2I_N_prices
import CritFPTAS.CA1V2I_Root

/-!
# CA-1 v2 interface

See `reports/CA1V2-design.md` §4 and Appendix A.3. All names below are in
`CritFPTAS.CA1V2J` unless qualified. Fields are listed in constructor order.

* `Design` returns `Data hd Q` with fields `g Z aux`.
  The fields of `g : CritFPTAS.CA2.SlotData hd Q` are `plan Cg C18 make`.
  Each `Aux` has fields `count rounds bracket localVal relative recorded ban`.
* `Stage2 F` requires `Stage (F hd Q)` for every `hd Q`. At each positive loss,
  `Stage` pairs a `Prices` proof with an `Each` proof for every admissible instance.
* `Prices` has fields `ok budget tag z geo stat rate`.
* `Each` has fields `pref arrival initial run grouped missing origin walls paid
  graded grid tags valued agreement analytic localJet jetAt keys issue wall
  reach funding product degree regroup registers out`.
* `Each.funding` uses `Funding` with fields `path ends routed hlaw succMeas geo
  n18 spin disint statMeas`.
* `Each.out` uses `Outputs` with fields `cap kbd hol deg names aux r18 r18hom
  length fore envBd bslBd locl pcent r19 b26 realSD realQ normQ measR measV`.
-/
