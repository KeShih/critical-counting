import CritFPTAS.CA1V2_P22K_A1_I

/-!
# CA-1 v2, P22K-A1_2. The exact right shift of a part and jet twins

Status report: `scratch/p7k-status/P22-A1_2.md`.
Frozen upstream: `CA1V2_P22K_A1_I.lean` (sha256 81fe5d25…b8b2fe0), unchanged.

`partShift k` moves every absolute time of a part `k` places to the right. Field audit
(`CA1V2I_A.lean:410–449`, `CA1V2_D2.lean:110–150`, `CA1V2_D3.lean:150–200`, `CA1V2_D4.lean`):

* `Source` is re-encoded by `D2.source` from its decoded data (transition, end flags, rows,
  centered set), each reindexed on `Fin t`. A transition code `r+2` is the long arm from the
  absolute time `r` (`D2.armVal`), so it becomes `r+k+2`; codes `0`, `1` are relative.
* Work items, words and records use the shifts `shI`, `shW`, `shR` of `d6phiN_lemmaB_inj.lean:640`.
* A step: `origin`, `leaf`, `omitted` and run starts are absolute; `rule`, `extreme` (a rank) and
  the event block are relative. In the frontier tape (`D3.Move.frontiers`) the entries
  `0,1,3,4,6,7,10,11,13,14,19,20` are absolute; in each six-entry run query (`D3.Move.query`) the
  entries `2,3` are absolute.
* The boundary tape `[z₁,z₂,|P|] ++ sort P ++ [flag₀,flag_t] ++ witnesses` (`D4.boundary`).
* Rows: `pos` is absolute; `RowX.rid = pos·(d+5)+role` and `RowX.wd` (word code = its mark),
  `TieName.tr` are absolute. The *cross-segment pointers* `RowD.tgt`, `RowD.decl`, `RowD.wit`,
  `RowX.out` (`dset`/`dstr` payload) and `RowX.rcv` name times of the *receiving* part
  (`D4.land`, `D4.matchInput`), which may lie in another time segment. `partShift` shifts them
  by `k` as well, but `JetTwin` erases them (`IRec2.core`): the jet never reads them.

Why no retimed copy of a part is evaluated in the other word: `D4.localMove` re-finds each step
with `find?` on exact frontier data (`gapL = f[8]`, `gapR = f[9]`, `extreme`, run queries
`f.drop 22`). These data are far from the part. A shifted copy breaks them near time `0`
(a negative offset and a far-left neighbour; or an ℕ-truncated query `start-(cap+1)`). So the
value half compares a part with its genuine twin, which carries its own frontier: `JetTwin`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH ReadoutAsm CA2 SC.Phi SC.Phi.N.lemmaB_inj_aux

variable {d t : ℕ} (k : ℕ)

/-! ## Time-indexed tables and sources -/

/-- Reindex a time-indexed table `k` places to the right. Earlier times get the default. -/
def reindex {α : Sort _} (dflt : α) (f : Fin t → α) : Fin t → α :=
  fun j => if _h : k ≤ j.val then f ⟨j.val - k, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else dflt

/-- Transition codes: `0` and `1` are relative, `r+2` is the long arm from the time `r`. -/
def codeShift : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | r+2 => r + k + 2

/-- The end flags stored in the first two entries of a branch tape (as in `D4.restrictSource`). -/
def ends (s : CA2.Source d t) (j : Fin t) : D2.Ends :=
  (decide ((s.branch j)[0]? = some 1), decide ((s.branch j)[1]? = some 1))

/-- Re-encode a source with all its data moved `k` places to the right. -/
def srcShift (s : CA2.Source d t) : CA2.Source d t :=
  D2.source s.initial (reindex k none fun j => (s.transition j).map (codeShift k))
    (reindex k (false,false) (ends s)) (reindex k (fun _ => (false,none)) (D2.row s))
    (univ.filter fun j => reindex k false (fun i => decide (i ∈ s.centered)) j = true)

/-! ## Steps and replays -/

/-- Absolute entries of a frontier tape (`D3.Move.frontiers`). -/
def frontierAbs : Finset ℕ := {0,1,3,4,6,7,10,11,13,14,19,20}

/-- Shift a frontier tape followed by its six-entry run queries. -/
def frontierShift (f : Tape) : Tape :=
  f.mapIdx fun i a =>
    if i < 22 then (if i ∈ frontierAbs then a + k else a)
    else if (i - 22) % 6 = 2 ∨ (i - 22) % 6 = 3 then a + k else a

/-- Keep the branch index and the event block, shift the frontier. -/
def choicesShift (c : Tape) : Tape :=
  c.take (2 + c[1]?.getD 0) ++ frontierShift k (c.drop (2 + c[1]?.getD 0))

def entryShift (r : ℕ × Bool × ℕ × Bool) : ℕ × Bool × ℕ × Bool := (r.1 + k, r.2)

def stepShift (s : CA2.Step) : CA2.Step :=
  { s with
    origin := s.origin + k
    leaf := (s.leaf.1 + k, s.leaf.2)
    omitted := s.omitted.image fun z => (z.1 + k, z.2)
    runs := s.runs.map (entryShift k)
    choices := choicesShift k s.choices }

def spanShift (z : ℕ × ℕ) : ℕ × ℕ := (z.1 + k, z.2 + k)

/-- Shift the two ends, the permanent sites and the witnesses; keep the count and the flags. -/
def boundaryShift (b : Tape) : Tape :=
  b.mapIdx fun i a =>
    if i < 2 ∨ (3 ≤ i ∧ i < 3 + b[2]?.getD 0) ∨ 5 + b[2]?.getD 0 ≤ i then a + k else a

def replayShift (h : CA2.Replay d t) : CA2.Replay d t where
  src := srcShift k h.src
  work := h.work.map (shI k)
  steps := h.steps.map (stepShift k)
  walls := h.walls.map (spanShift k)
  fixed := h.fixed.map (spanShift k)
  boundary := boundaryShift k h.boundary

/-! ## Records -/

/-- A code `Nat.pair time n`, with the time moved. -/
def pairShift (c : ℕ) : ℕ := Nat.pair (c.unpair.1 + k) c.unpair.2

def rowShift (r : RowD) : RowD :=
  { r with
    pos := r.pos + k
    tgt := r.tgt.map (· + k)
    decl := r.decl.map (pairShift k)
    wit := r.wit.map (pairShift k) }

def nameShift (n : TieName d) : TieName d := { n with tr := n.tr + k }

def outShift : OutK → OutK
  | .dset s => .dset (s + k)
  | .dstr w => .dstr (w + k)
  | o => o

def rxShift (u : RowX d) : RowX d :=
  { u with
    rid := u.rid + k * (d+5)
    wd := u.wd + k
    out := outShift k u.out
    rcv := u.rcv.map (· + k * (d+5))
    nm := u.nm.map (nameShift k) }

def irecShift (I : IRec d) : IRec d :=
  { I with
    str := I.str.map (shR k)
    strPiv := I.strPiv.map (· + k)
    term := shR k I.term
    tmark := I.tmark + k
    rows := I.rows.map (rowShift k) }

def recdShift (I : IRec2 d) : IRec2 d := ⟨irecShift k I.base, I.rx.map (rxShift k)⟩

/-- Declaration specs `[kind, z₁, z₂]` (`D4.declarations`). -/
def specShift (s : Tape) : Tape := s.mapIdx fun i a => if i = 0 then a else a + k

/-- **The exact right shift of a part.** -/
def partShift (I : CA2.Part d t) : CA2.Part d t where
  hist := replayShift k I.hist
  recd := recdShift k I.recd
  intrinsic := I.intrinsic
  receive := I.receive.map fun r => (r.1 + k * (d+5), pairShift k r.2.1, pairShift k r.2.2)
  roles := I.roles
  decl := I.decl.map (specShift k)
  depends := I.depends.image (· + k)
  positive := I.positive.map fun z => (z.1 + k, z.2)
  signedStops := I.signedStops.map fun z => (z.1 + k, z.2)
  cost := I.cost
  aux := I.aux

/-! ## Erasing the cross-segment pointers -/

def rowCore (r : RowD) : RowD := { r with tgt := none, decl := none, wit := none }

def outCore : OutK → OutK
  | .dset _ => .dset 0
  | .dstr _ => .dstr 0
  | o => o

def rxCore (u : RowX d) : RowX d := { u with out := outCore u.out, rcv := none }

/-- A record without the times of receiving parts. -/
def recdCore (I : IRec2 d) : IRec2 d :=
  ⟨{ I.base with rows := I.base.rows.map rowCore }, I.rx.map rxCore⟩

/-! ## Jet twins -/

/-- The step data read by `D4.localMove` besides the frontier, moved by `k`. -/
structure StepShift (s s' : CA2.Step) : Prop where
  origin : s'.origin = s.origin + k
  events : D4.events s' = D4.events s
  runs : s'.runs = s.runs.map (entryShift k)

/-- **Jet twins.** `J` is the exact `k`-right-shift of `I` on all data read by `jet`, apart
from step frontiers and cross-segment pointers. -/
structure JetTwin (I J : CA2.Part d t) : Prop where
  src : J.hist.src = srcShift k I.hist.src
  work : J.hist.work = I.hist.work.map (shI k)
  fixed : J.hist.fixed = I.hist.fixed.map (spanShift k)
  blockers : D4.blockers J.hist = (D4.blockers I.hist).image (· + k)
  steps : List.Forall₂ (StepShift k) I.hist.steps J.hist.steps
  recd : recdCore J.recd = recdCore (recdShift k I.recd)
  intrinsic : J.intrinsic = I.intrinsic
  cost : J.cost = I.cost
  aux : J.aux = I.aux

/-! ## Basic facts -/

private theorem take_choicesShift (c : Tape) :
    (choicesShift k c).take (2 + c[1]?.getD 0) = c.take (2 + c[1]?.getD 0) := by
  unfold choicesShift
  rw [List.take_append, List.take_take, min_self]
  have h0 : (frontierShift k (c.drop (2 + c[1]?.getD 0))).take
      (2 + c[1]?.getD 0 - (c.take (2 + c[1]?.getD 0)).length) = [] := by
    rw [List.take_eq_nil_iff]
    by_cases h : 2 + c[1]?.getD 0 ≤ c.length
    · left
      rw [List.length_take]
      omega
    · right
      unfold frontierShift
      rw [List.mapIdx_eq_nil_iff]
      exact List.drop_eq_nil_of_le (by omega)
  rw [h0, List.append_nil]

private theorem events_of_take {c c' : Tape}
    (h : c'.take (2 + c[1]?.getD 0) = c.take (2 + c[1]?.getD 0)) :
    (c'.drop 2).take (c'[1]?.getD 0) = (c.drop 2).take (c[1]?.getD 0) := by
  have h1 : c'[1]? = c[1]? := by
    have e := congrArg (fun l : Tape => l[1]?) h
    simp only [List.getElem?_take] at e
    rwa [if_pos (by omega), if_pos (by omega)] at e
  rw [h1]
  have key (l : Tape) : (l.drop 2).take (c[1]?.getD 0) = (l.take (2 + c[1]?.getD 0)).drop 2 := by
    rw [List.drop_take]
    congr 1
    omega
  rw [key, key, h]

@[simp] theorem events_stepShift (s : CA2.Step) : D4.events (stepShift k s) = D4.events s :=
  events_of_take (take_choicesShift k s.choices)

/-- The jet-read step data of a shifted step. -/
theorem stepShift_rel (s : CA2.Step) : StepShift k s (stepShift k s) :=
  ⟨rfl, events_stepShift k s, rfl⟩

private theorem parse_shift (b : Tape) :
    (((boundaryShift k b).drop 3).take ((boundaryShift k b)[2]?.getD 0)) =
      ((b.drop 3).take (b[2]?.getD 0)).map (· + k) := by
  have h2 : (boundaryShift k b)[2]? = b[2]? := by
    unfold boundaryShift
    rw [List.getElem?_mapIdx]
    cases b[2]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      rw [if_neg (by omega)]
  rw [h2]
  apply List.ext_getElem?
  intro i
  unfold boundaryShift
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_map, List.getElem?_mapIdx]
  by_cases hi : i < b[2]?.getD 0
  · rw [if_pos hi, if_pos hi]
    cases b[3+i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      rw [if_pos (by omega)]
  · rw [if_neg hi, if_neg hi]
    rfl

/-- The local blockers of a shifted replay. -/
theorem blockers_replayShift (h : CA2.Replay d t) :
    D4.blockers (replayShift k h) = (D4.blockers h).image (· + k) := by
  unfold D4.blockers
  change (((boundaryShift k h.boundary).drop 3).take
    ((boundaryShift k h.boundary)[2]?.getD 0)).toFinset = _
  rw [parse_shift]
  ext z
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]

theorem recdCore_partShift (I : CA2.Part d t) :
    recdCore (partShift k I).recd = recdCore (recdShift k I.recd) := rfl

/-- **Bridge.** A frontier twin of the shifted part is a jet twin. -/
theorem jetTwin_of_frontierTwin {x : Instc d} {I J : CA2.Part d x.t}
    (h : FrontierTwin x (partShift k I) J) : JetTwin k I J := by
  obtain ⟨⟨hs,hf,hb,hst⟩,hw,hr,hi,hc,ha⟩ := h
  refine ⟨hs.symm, hw.symm, hf.symm, ?_, ?_, ?_, hi.symm, hc.symm, ha.symm⟩
  · rw [← hb]
    exact blockers_replayShift k I.hist
  · change List.Forall₂ StepCore (I.hist.steps.map (stepShift k)) J.hist.steps at hst
    rw [List.forall₂_map_left_iff] at hst
    exact hst.imp fun s s' ⟨ho,he,hr⟩ =>
      ⟨ho.symm, he.symm.trans (events_stepShift k s), hr.symm⟩
  · rw [← hr]
    rfl

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
