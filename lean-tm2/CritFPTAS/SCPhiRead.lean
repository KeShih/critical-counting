import CritFPTAS.SCPhiPlace
import CritFPTAS.AHPacket
import CritFPTAS.AHSchedule

/-!
# node D7: the readout objects built from Φ's placement form (`SCPhiRead`)

Obligation `d6phi`.  Design log: `reports/SCPHI-design.md` §§2–4.

## Source

`proof/readout.md` §§1–2 (schedule, names, classes, `S`, `D`, `ĉ`, `z`), `proof/packets.md` §§1–5
(request tables, records, corrections, `Q`), with the binding repairs:
* **R-G1 / Convention P** (`ℓ₀ = 1`): names attach to scheduled intervals whose times are the padded
  span `[f − ℓ₀, l + g − ℓ₀]` (`IRec.schedIv`).
* **R-G2 (i)** "one request table per kind: (R13) flag writes, (R13) openings, (R14) requests, and
  records processed last" (`ReqKind`, `trialKind`; W-D §3.8 F4), **(ii)** the W-support convention
  ("the W-phase support as the set defining maximal components": `IRec.supp` of `SCPhiPlace` is
  used both for clusters and for the `W` factors in `Qiss`).
* **S7** (G8): ONE term set, shared by D6, D7 and RD4: the pieces and names of the PD data
  (`PhiIn.pdMk`, filled by M2's `RDModel` in the consumer check) are the interval records of
  `SCPhiPlace` at the horizon `t`, with the (Z4) Taylor order as a counter
  ("The Taylor orders in the deformation of the shortened blocks are counters in the records",
  `readout.md:7`) and the cutoffs at `H` (`packets.md:83`).
* **CERT** (G8 S13, M-17): records are issued iff they are candidate clusters carrying a certificate
  (`packets.md:44`: "Require the record to have a certificate satisfying (R10)"); the certificate
  features follow the W-D §3.3 table (`Feature`, `IRec.features`).

The products `S = ∏(1 + X_a/p_m)`, the request average `Q`, and the increments `z_a`, `ĉ_{ax}`,
`w_j` are those of M2's interface (`AHRDModel`, kept abstract there and not imported here); this
file supplies the objects they are built from.  The pathwise request product `Q_b` with its
registers (packets §§1–3) and the realization on the readout table are **not** built here (design
log §4.3, node D7-Q).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ} {Pth : Type}

/-- **Sites**: path positions to times `Fin (t+1)` (W-D §2: "On a simple path, times and path
sites are interchangeable"; positions beyond `t` are the terminal dummy time `t`). -/
def toSite (t p : ℕ) : Fin (t + 1) := ⟨min p t, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The sites of a set of positions. -/
def siteSet (t : ℕ) (S : Finset ℕ) : Finset (Fin (t + 1)) := S.image (toSite t)

/-- **The kind of a name** (`readout.md:11`: "the terminal directional pivot in class `D` … the
other class `S`, consisting of types `O, P`"; `:72` "The other multipliers for slot `x`"), mirroring
M2's `NKind`. -/
inductive NK (d : ℕ)
  | O
  | P
  | D (x : Fin d)
  deriving DecidableEq

namespace IRec

variable (K : PhiConst) (I : IRec d)

/-- The kind of an interval record as a name. -/
def nk : NK d :=
  match I.tkind with
  | .O => .O
  | .P => .P
  | .D => .D I.tslot
  | .wall => .O

/-- **The shape `(k, l, G)`** of (R18) (`readout.md` §2). -/
def shape : ℕ × ℕ × ℕ := (I.kDeg, I.lCont, I.Gst)

/-- First padded position `f − ℓ₀`. -/
def padStart : ℕ := I.first - ell0

/-- The padded length `m = |π|`. -/
def padLen : ℕ := I.last + K.g - ell0 + 1 - I.padStart

/-- The offset of the processing time: the pivot for class `D` (`readout.md:11` "Use the offset to
prescribe the terminal directional pivot in class `D`"), the last offset for class `S` ("For the
other class `S` … fix the last offset"). -/
def offS : ℕ := if I.tkind = .D then I.tmark - I.padStart else I.padLen K - 1

/-- **The scheduled interval of a name** (`readout.md` §1; M2's `nIv`): start the first padded
site, length the padded length, the offset, and the class; `none` if it does not fit in `Fin (t+1)`
or is longer than `H` ("Exclude single intervals longer than `H`"). -/
def schedIv (t H : ℕ) : Option (AH.SchedInterval (t + 1) H) :=
  if h : I.padStart < t + 1 ∧ 1 ≤ I.padLen K ∧ I.padLen K ≤ H ∧ I.offS K < I.padLen K ∧
      I.padStart + I.padLen K ≤ t + 1 then
    some ⟨(⟨I.padStart, h.1⟩,
      ⟨(⟨I.padLen K, Nat.lt_succ_of_le h.2.2.1⟩,
        ⟨I.offS K, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt h.2.2.2.1) h.2.2.1)⟩,
        decide (I.tkind = .D)), ⟨h.2.1, h.2.2.2.1⟩⟩), h.2.2.2.2⟩
  else none

end IRec

/-! ## 1. Certificates (W-D §3.3; G8 S13 CERT) -/

/-- **The record-forcing features** (W-D §3.3 table, rows "Arrow or contact", "Wall decoration",
"(Z1) change", "A_i(r) … E_i(r) … (U4) correction", "Short window", "(B22) difference, (U2), (K8)
remote entry", "(R13)/(R14) auxiliary requests"); corrections are handled by forbiddance. -/
inductive Feature
  | contact
  | wall
  | change
  | levCorr
  | shortWin
  | b22
  | lowU2
  | aux
  deriving DecidableEq, Repr

/-- The features of one row. -/
def RowD.features (r : RowD) : List Feature :=
  (if r.tgt.isSome then [.contact] else []) ++
  (match r.term with
    | .z4 => [.change]
    | .n16A _ => [.levCorr]
    | .n16E _ => [.levCorr]
    | .u4E _ _ => [.levCorr]
    | .u2hi _ => [.levCorr]
    | .shortJ => [.shortWin]
    | .u2lo => [.lowU2]
    | .static => []) ++
  (if r.alt.isSome then [.b22] else [])

/-- **The features of a record**: those of its rows, a wall decoration, an auxiliary degree. -/
def IRec.features (I : IRec d) : List Feature :=
  I.rows.flatMap RowD.features ++ (if I.tkind = .wall ∨ 0 < I.dec then [.wall] else []) ++
    (if 0 < I.aux then [.aux] else [])

/-- **Certified record** (W-D §3.3: "Every record must carry a positive certificate whose count obeys
(R10)"): some featured row has a certificate event at its issuing position within radius its row
charge (`certEv p η i h`: an (N5) cycle or excess lag of radius `h` at `i`, an (N18) static gate, or
a short window `R* ≤ C₁(1+m)`, read on the path `p` and, for the static gates, on the hidden data
`η` (W-D §3.3: "A_i(r) with ℓ ≤ r < H_i | hidden static gate ℓ ≤ r < R_i", `ℓ` the retained level, a
function of the hidden data; statement review v1, P3); for a wall, the end, missing slot or
identification at its span). -/
def IRec.Certified {Hd : Type} (certEv : Pth → Hd → ℕ → ℕ → Prop) (p : Pth) (η : Hd)
    (I : IRec d) : Prop :=
  (∃ r ∈ I.rows, r.features ≠ [] ∧ certEv p η r.pos (r.kappa + 1)) ∨
    ((I.tkind = .wall ∨ 0 < I.dec ∨ 0 < I.aux) ∧
      ∃ i, I.first ≤ i ∧ i ≤ I.last ∧ certEv p η i (I.dec + 1))

/-! ## 2. Request kinds (R-G2 (i); W-D §3.8) -/

/-- **One request table per kind** (W-D §3.8: "1. T_13f … 2. T_13o … 3. T_14 … 4. T_rec: records …
processed last"). -/
inductive ReqKind
  | f13
  | o13
  | r14
  | rcd
  deriving DecidableEq, Repr

/-- The kind served by each of the `4 + 4` request trials at a departure (M2 judgment 8: "four base
copies, four dummy copies"): copy `i` and dummy copy `4 + i` serve the same kind. -/
def trialKind (i : Fin (4 + 4)) : ReqKind :=
  match i.val % 4 with
  | 0 => .f13
  | 1 => .o13
  | 2 => .r14
  | _ => .rcd

/-- **The order inside a departure** (R-AC10: "apply the default maps first, then the tables
T_13f, T_13o, T_14, T_rec in this order"). -/
def ReqKind.rank : ReqKind → ℕ
  | .f13 => 0
  | .o13 => 1
  | .r14 => 2
  | .rcd => 3

/-! ## 2′. The slot-sum envelope convention (X-15; binding decision (6)) -/

/-- **The slot-sum envelope** of an optional directional item with slot coefficients `l x`
(SPINCORE X-15 / G8 S3: "If each optional item's envelope `v_C` bounds the **slot sum**
`Σ_x |l_{C,x}|` (stops §3: 'Sum over slot choices in positive estimates') … So the formal definition
of `v_C` must use the slot sum"): `Σ_x ‖l x‖`, never the sup over the chosen slot of the centred
combination (G8 S3's counterexample: `l ≡ c` has centred value `0` for every `J` but `B_j = d²c`). -/
noncomputable def slotSumEnv (l : Fin d → ℂ) : ℝ := ∑ x, ‖l x‖

/-- The centred directional combination `Σ_x (1 − d·1{J = x}) l x` (`readout.md:100`; (W1)). -/
noncomputable def dirComb (l : Fin d → ℂ) (J : Fin d) : ℂ :=
  ∑ x, (1 - (d : ℂ) * (if J = x then 1 else 0)) * l x

/-- The slot-sum envelope bounds every centred combination: `|Σ_x (1 − d·1{J=x}) l x| ≤
(d+1) Σ_x |l x|` (**proved**). -/
theorem dirComb_le_slotSum (l : Fin d → ℂ) (J : Fin d) :
    ‖dirComb l J‖ ≤ ((d : ℝ) + 1) * slotSumEnv l := by
  unfold dirComb slotSumEnv
  calc ‖∑ x, (1 - (d : ℂ) * (if J = x then 1 else 0)) * l x‖
      ≤ ∑ x, ‖(1 - (d : ℂ) * (if J = x then 1 else 0)) * l x‖ := norm_sum_le _ _
    _ ≤ ∑ x, ((d : ℝ) + 1) * ‖l x‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs
        · rw [mul_one]
          calc ‖(1 : ℂ) - d‖ ≤ ‖(1 : ℂ)‖ + ‖(d : ℂ)‖ := norm_sub_le _ _
            _ = (d : ℝ) + 1 := by simp; ring
        · simp
    _ = ((d : ℝ) + 1) * ∑ x, ‖l x‖ := by rw [Finset.mul_sum]

/-- G8 S3's counterexample to the sup reading (**proved**): with constant slot coefficients the
centred combination vanishes for every chosen slot, while the slot sum is `d·‖c‖`. -/
theorem dirComb_const (c : ℂ) (J : Fin d) : dirComb (fun _ => c) J = ((d : ℂ) - d) * c := by
  unfold dirComb
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-! ## 3. The finite `W` law (`packets.md:46`; the witness of `AH.exists_finite_W_law`) -/

/-- The number of atoms `N + 3` of the `W` law exact through order `N`. -/
def wK (N : ℕ) : ℕ := N + 3

/-- The `W` weights `(1 + cos(2πk/M))/M` (the explicit witness of `AH.exists_finite_W_law`). -/
noncomputable def wP (N : ℕ) (k : Fin (wK N)) : ℝ :=
  (1 + Real.cos (2 * Real.pi * k / (wK N))) / (wK N)

/-- The `W` atoms `2 e^{2πik/M}` ("as the source's `W_a = 2e^{it_a}`"). -/
noncomputable def wV (N : ℕ) (k : Fin (wK N)) : ℂ := 2 * AH.unitRoot (wK N) k

/-! ## 4. The retained placement form and the PD data (S7) -/

namespace PhiIn

variable (K : PhiConst) (In : PhiIn d Pth)

/-- **The retained recorded pieces** at horizon `t`: a record of the universe at horizon `t` with
cost at most `H`, together with its (Z4) Taylor order `β ≤ H` (`packets.md:83`: "Fix the cutoffs on
the cost `z`, on the three original degrees and on the Taylor order at `v=0`, all at most `H`"). -/
noncomputable def pieceSetR (t : ℕ) : Finset (IRec d × ℕ) := by
  classical exact ((In.pieceSet K t).filter fun I => I.cost K ≤ K.Hc) ×ˢ range (K.Hc + 1)

/-- **The retained names** at horizon `t`: implicit-shaped records of the universe at horizon `t`
with cost at most `H`. -/
noncomputable def nameSetR (t : ℕ) : Finset (IRec d) := by
  classical exact (In.nameSet K t).filter fun I => I.cost K ≤ K.Hc

/-- The Taylor coefficient of order `β` at `0`. -/
noncomputable def tcoef (β : ℕ) (f : ℂ → ℂ) : ℂ := ((β.factorial : ℂ))⁻¹ * iteratedDeriv β f 0

/-- **The retained weight** of a record at Taylor order `β`: the weight `wFun` with `v` replaced by
the counter `v^β` times the `β`-th Taylor coefficient. -/
noncomputable def wRet (p : Pth) (I : IRec d) (β : ℕ) (η : In.Hid) (a : In.A20H K) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (sgnC I.sgn * tcoef β (In.val p I η) * In.a20Fac K p I η a) * monoU I.udeg *
    MvPolynomial.X 3 ^ I.cost K * MvPolynomial.X 4 ^ β * MvPolynomial.X 5 ^ I.aux

/-- The PD data at time horizon `t` (sites `Fin (t+1)`), path `p` and hidden data `(η, a)`, with the
readout parts (`W` law, request average `Q`, schedule space, law and product `S`) as arguments:
pieces, names, supports (Convention P padded spans, (B22) windows, arrow targets), validity,
weights, forbiddance. -/
noncomputable def pdMk (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) (WK : ℕ) (Wp : Fin WK → ℝ)
    (Wv : Fin WK → ℂ)
    (Q : (Fin (t + 1) → ℂ) → ({I // I ∈ In.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ)
    (Sched : Type) [Fintype Sched] (schedLaw : Sched → ℝ)
    (S : Sched → ({I // I ∈ In.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) where
  Piece := {x // x ∈ In.pieceSetR K t}
  Name := {I // I ∈ In.nameSetR K t}
  Site := Fin (t + 1)
  supp := fun x => siteSet t (x.1.1.supp K)
  pad := fun n => siteSet t (n.1.pad K)
  csupp := fun n => siteSet t (n.1.pad K)
  valid := fun R => ValidR K (fun x : {x // x ∈ In.pieceSetR K t} => x.1.1) (In.filt p η) R
  wrec := fun R => ∏ x ∈ R, In.wRet K p x.1.1 x.1.2 η a
  xImp := fun n => In.wRet K p n.1 0 η a
  forbids := fun x n => ForbidsR K x.1.1 n.1
  permForb := fun n => PermForbR K (In.obs p) n.1
  Pl := Finset {x // x ∈ In.pieceSetR K t} × Finset {I // I ∈ In.nameSetR K t}
  split := id
  wPl := fun 𝔭 => (∏ x ∈ 𝔭.1, In.wRet K p x.1.1 x.1.2 η a) * ∏ n ∈ 𝔭.2, In.wRet K p n.1 0 η a
  PValid := fun 𝔭 => PValidR K (fun x : {x // x ∈ In.pieceSetR K t} => x.1.1)
    (fun n : {I // I ∈ In.nameSetR K t} => n.1) (In.filt p η) (In.obs p) 𝔭.1 𝔭.2
  m := 2
  WK := WK
  Wp := Wp
  Wv := Wv
  Q := Q
  Sched := Sched
  schedLaw := schedLaw
  S := S

/-- The core PD data (readout parts trivial; used to define the candidate clusters). -/
noncomputable def pdCore (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) :=
  In.pdMk K t p η a 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) Unit (fun _ => 1) (fun _ _ => 1)

open Classical in
/-- **The issued clusters** (`packets.md:44`; CERT): candidate clusters (`AH.PlacementData.candidates`
of the core data) that contain a certified record, or consist of permanently forbidden corrections
only. -/
noncomputable def issued (certEv : Pth → In.Hid → ℕ → ℕ → Prop) (t : ℕ) (p : Pth) (η : In.Hid)
    (a : In.A20H K) :
    Finset (Finset (In.pdCore K t p η a).Piece × Finset (In.pdCore K t p η a).Name) :=
  (In.pdCore K t p η a).candidates.filter fun c =>
    (∃ x ∈ c.1, x.1.1.Certified certEv p η) ∨
      (c.1 = ∅ ∧ ∀ n ∈ c.2, PermForbR K (In.obs p) n.1)

/- `PhiIn.toPD` (v0) was removed at the statement review v1 (P8 (d)): it duplicated M2's
`RDModel.toPD` (S7, one object); the readout parts are supplied through `pdMk` by the consumer
(`mkRDModel` in the consumer check). -/

end PhiIn

end CritFPTAS.SC.Phi
