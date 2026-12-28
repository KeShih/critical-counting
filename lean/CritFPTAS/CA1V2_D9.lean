import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D5
import CritFPTAS.CA1V2_D6
import CritFPTAS.CA1V2_D7
import CritFPTAS.CA1V2_D8
import CritFPTAS.RD4LN_coef4_locl
import CritFPTAS.RD12LDefs
import CritFPTAS.SCPhi2Read

/-!
# CA-1 v2, D9. Recorded lists and static intervals

CA1V2-design.md:85–89, CA1V2A-design.md:97–105 and packets.md §§4–5.
The numerical names and the sign table are those of D7. A recorded list
keeps its occurrence in the D8 expansion. A free interval has its own
local source and signed reduction. Only the union of the reasons for
excluding a free interval is projected to physical addresses.

The fields take `L p x`, with an additional leading `Q` for `coef`.
The terminal forecast is applied in CA2.Engine.weight (CA1V2I_A.lean:282).
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

variable {d m t h : ℕ}
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

namespace D9

/-! ## Two uses of the same signed expansion -/

/-- Run an isolated source with the two end sentinels of D2.beginReplay.
Take the one-block outputs, including every way of forming a preceding
stretch. This supplies local histories without a multiplicity for the
possible *external* frontiers in D3.Move.record. D4.menus already takes
the union over witnesses of the potential slot labels within one split.
Keep list multiplicities across sources, branches and splits. -/
def singles : List (Part d x.t) :=
  ((finals L p x ∅).flatMap (split L p x)).filterMap fun c =>
    match c with
    | [I] => some I
    | _ => none

/-- The projection agrees with the one defining D7.names. Check the
intrinsic degree, the paid pad and the priority owners before evaluation
(readout.md:7,29–39,62,72). These tests use only numerical data. -/
def fits (n : Name L p x) (I : Part d x.t) : Prop :=
  let a := D7.scheduled L p x n
  let δ := I.intrinsic
  let C := I.hist.src.centered
  I.recd.base.implicitShape = true ∧ I.cost ≤ H p x ∧
    D7.project (D6.Grid L p x) I = n.val ∧
    δ.1 + δ.2.1 + δ.2.2 = n.val.key.k ∧ a.len ≤ I.cost ∧
    (∀ k ∈ C, k.val ∈ a.times) ∧
    (n.val.key.kind = .P → C.Nonempty) ∧ (a.cls = true → C = ∅)

def address (w : Word d x.t) (n : Name L p x) : D7.SignAddr L p x :=
  D7.address L p x (SCB25.bareVtx x.P w (procTime (D7.scheduled L p x n))) n

/-- The two permanent endpoints, unused obstacles, filled stretches,
both signed B22 windows and the targets of arrows use the same union.
See SCPhi2Read.lean:55 and SCPhi3Valid.lean:130. -/
def forbidden (w : Word d x.t) (c : List (Part d x.t)) (n : Name L p x) : Prop :=
  ¬ Disjoint n.val.key.padPos (obsOf L.block.g (permanents x.P w)) ∨
    ∃ I ∈ c, ForbidsKey (D6.Grid L p x) I.recd.base n.val.key

/-- L3 on the whole recorded list. D4.valid already checks the other
placement conditions. An incoming arrow can land on the separate set
of a stretch. Its owner has the terminal mark in either case. -/
def allRecorded (c : List (Part d t)) : Prop :=
  ∀ I ∈ c, I.recd.base.implicitShape = true →
    ∃ J ∈ c, I.recd.base.tmark ∈ J.recd.base.tgts

end D9

open Classical in
/-- The fibre retains the entire local history behind a numerical name. -/
def fiber : Name L p x → List (Part d x.t) :=
  fun n => (D9.singles L p x).filter fun I => decide (D9.fits L p x n I)

def key : Word d x.t → Name L p x → Key x.V :=
  fun w n => (D9.address L p x w n).val

open Classical in
/-- One negative sign per physical key, regardless of how many names
or exclusion reasons refer to that key (packets.md:108–110). -/
def corrections : Word d x.t → List (Part d x.t) → Finset (Key x.V) :=
  fun w c => (univ.filter (D9.forbidden L p x w c)).image (key L p x w)

def relative : Name L p x → Tape :=
  fun n => D7.spelling L.block.g n.val

open Classical in
/-- Take the occurrences already consisting entirely of records. Deleting
subsets of free intervals from every placement would repeat the remaining
list, even for the empty product. All costs are nonnegative. -/
def recorded : Word d x.t → List (List (Part d x.t)) :=
  fun w => (D8.placements L p x w).filter fun c =>
    decide (D8.zGrade c ≤ H p x ∧ D9.allRecorded c)

def ban : Word d x.t → List (Part d x.t) → Name L p x → Prop :=
  D9.forbidden L p x

def iv : Name L p x → SchedInterval (x.t + 1) (H p x) := D7.scheduled L p x

def kind : Name L p x → NKind d := fun n => RD4L.toNKind n.val.key.kind

def shape : Name L p x → ℕ × ℕ × ℕ := fun n => n.val.key.shape

namespace D9

/-! ## The static multiplier (readout.md §§2.1–2.2)

Factor the priority monomials out of the initial tables, before applying
the linear W4 and W5 maps. This exposes the entire centered product even
when a particular draw gives zero. The remaining replay uses just slot
data. No posterior averaging or division by a priority value is involved.
-/

open AH.N.RD8S (slotL repW)

/-- The generating mean of the entire priority row. The unmarked mean
is invariant under transport of the chosen slot (pivots.md:133–137).
Use the first slot as its reference, also in unused D margins. -/
def meanFactor (v : D2.Row d) : ℝ :=
  if (D2.labels v).Nonempty then
    if hd : 0 < d then D2.priorityMean Q v ⟨0, hd⟩ else 0
  else 1

def residual (v : D2.Row d) (e : Letter d × Fin m) : ℝ :=
  D2.priority Q v e - D2.priorityMean Q v (slotL e.1)

def priorityFactor (s : Source d t) (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  (∏ k ∈ s.centered, residual Q (D2.row s k) (D3.draw w ρ k)) *
    ∏ k ∈ univ \ s.centered, meanFactor Q (D2.row s k)

/-- The spin part of D3.rowWeight, with the same omitted side. -/
def sideProduct (s : Source d t) (xs : List (Side d)) (σ : D3.Spins d) (k : Fin t) : ℝ :=
  let v := D2.row s k
  ∏ j, if (⟨k.val, j⟩ : Side d) ∈ xs then D3.sideScalar d (v j)
    else D2.sideVal d (σ.a k.val) (σ.z k.val j) (v j)

/-- D3.initialTable with the scalar above pulled out once per owner. -/
def spinTable (s : Source d t) (z : D4.Span) (xs : List (Side d))
    (ys : List (ℕ × FM)) : D3.Table d :=
  fun σ =>
    let ks := univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2
    (if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1) *
      (∏ k ∈ ks, D3.armWeight s ys σ k) * ∏ k ∈ ks, sideProduct s xs σ k

/-- As in D4.localLayer, execute each recorded event on the current
table. In particular a W8 factor already used in a join stays there. -/
def layer (a : Replay d t) : Option (D3.Layer d) :=
  let b := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
  let l : D3.Layer d :=
    { work := b.work
      free := fun u => spinTable a.src (u.s,u.e) (D3.keptSides u.st) (D3.keptForward u.st)
      frozen := a.fixed.map fun z => (z, spinTable a.src z [] []) }
  a.steps.foldlM (fun l s => (D4.localMove L.block.g l.work s).map l.applyMove) l

/-- Read the actual slot sequence for S. For D erase the current
designation and all subsequent slots before using any physical row.
The input at every raw coordinate witnesses nonemptiness of Fin d. -/
def slots (a : SchedInterval (t+1) h) (w : Word d t) : Word d t :=
  repW fun r =>
    if a.cls = true ∧ (procTime a).val ≤ (Fin.rev r).val then
      ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (w r).2.isLt⟩
    else slotL (w r)

def evaluate (a : Replay d t) (l : D3.Layer d) (σ : D3.Spins d) : ℝ :=
  ((SC.Phi.words a.work).map fun u => l.free u σ).prod *
    (l.frozen.map fun z => z.2 σ).prod

variable (w : Word d x.t) (η : Ω L p x)

/-- A completed bare direction has a scalar multiplier. Evaluate it
on formal vacant arguments, with no dependence on the word's margins.
For O and P use the joint labelling average of D8.replayFactor. -/
def replay (dir : Bool) (I : Part d x.t) : ℂ :=
  match layer L p I.hist with
  | none => 0
  | some l =>
    let s := I.hist.src
    let f := fun β : D3.Beta d x.t =>
      if (D8.sides I.hist).map (D8.imageSlot x w s β) = (D8.resolved I).map some then
        evaluate I.hist l (D3.physical x w s β η.1.1)
      else 0
    let r := if dir then evaluate I.hist l ⟨fun _ => 0, fun _ _ => 0⟩
      else (∑ β, f β) / Fintype.card (D3.Beta d x.t)
    PhiIn.sgnC I.recd.base.sgn * (r : ℂ)

/-- Select the actual internal successor from D4.stopMenus, including
its directional multiplier and static U4 term. Only the vacancy is
left at a terminal incidence. Engine.weight supplies the forecast and,
for D, the current slot difference. -/
def staticRow (I : IRec2 d) (q : D4.Inc d) : ℂ :=
  match q.1.ch with
  | .stop => if D8.successor x w q.1 then D8.row L p x w η I q 0 else 0
  | .fore => D8.vacancy L p x w η q.1.pos
  | _ => 0

def multiplier (dir : Bool) (I : Part d x.t) : ℂ :=
  replay L p x w η dir I * D8.coverFactor L p x w η I * D8.emit L p x w η I *
    ((D4.rows I.recd).map (staticRow L p x w η I.recd)).prod

/-- The physical sign is independent of the numerical name phase
inserted by the estimator. Both leaves of O share this single sign. -/
def scalar (ρ : Fin x.t → Fin m) (n : Name L p x) (I : Part d x.t) : ℂ :=
  let a := iv L p x n
  (1 + D7.sign L p x η (address L p x w n)) *
    (priorityFactor Q I.hist.src w ρ : ℂ) *
    multiplier L p x (slots a w) η a.cls I

end D9

/-- Sum over positions in the list. The only grades are the original
three and the cost. In particular a static emission carries no read. -/
def coef : Word d x.t → (Fin x.t → Fin m) → Ω L p x → Name L p x → RPol :=
  fun w ρ η n =>
    let f := fiber L p x n
    ∑ j : Fin f.length,
      let I := f.get j
      MvPolynomial.C (D9.scalar Q L p x w η ρ n I) * RD12L.d7Mono I.intrinsic I.cost 0 0

namespace D9
open ConcreteD

/-! ## Forecasts in the common row system -/

/-- Reconstruct D6.index from the last core and this leaf's own position
and slot. The time of the reverse trial can differ from both pivots. -/
def sideIndex (n : D7.Numerical d) (role : Role) (leaf : ℕ × Option ℕ) :
    Option (D6.Index d x.t) := do
  let (s,e) ← n.cores.getLast?
  let k ← leaf.2
  return .inl (← D6.atFin (x.t+1) s, ← D6.atFin (x.t+2) (e+1-s),
    ← D6.atFin (x.t+2+1) (leaf.1-s), ← D6.atFin (D0.roles d) (D4.roleNo role * (d+2) + k))

open Classical in
def side (w : Word d x.t) (η : Ω L p x) (n : Name L p x) (role : Role)
    (leaf : ℕ × Option ℕ) : ℂ :=
  let a := iv L p x n
  match sideIndex x n.val role leaf with
  | none => 0
  | some i =>
    if i ∈ rowsV d x.t 1 (D0.roles d) ∧ 0 < i.len ∧
        a.start.val ≤ i.st ∧ i.st + i.len ≤ a.start.val + a.len then
      (D6.baseline x w L (D6.observed x L p η.1) i : ℂ)
    else 0

end D9

/-- D6.baseline uses the actual physical request, with zero for missing
ordinary sides and separate explicit J terms on the short windows. -/
def fore : Word d x.t → Ω L p x → Name L p x → ℂ :=
  fun w η n =>
    let f := D9.side L p x w η n
    match kind L p x n, n.val.leaves with
    | .P, [a] => f .p a
    | .O, [a,b] => f .oA a * f .oB b
    | .D k, _ => D6.Bsl x w L (D6.observed x L p η.1) (procTime (iv L p x n)) k
    | _, _ => 0

def env : Word d x.t → Ω L p x → ℕ → ℕ → ℝ :=
  fun w η => D6.Wenv x w L (D6.observed x L p η.1)

def bs : Word d x.t → Ω L p x → ℕ → Fin d → ℂ :=
  fun w η => D6.Bsl x w L (D6.observed x L p η.1)

namespace D9

/-! ## Interfaces to the two occurrence lists -/

theorem mem_singles (I : Part d x.t) :
    I ∈ singles L p x ↔ ∃ b ∈ finals L p x ∅, [I] ∈ split L p x b := by
  rw [singles, List.mem_filterMap]
  constructor
  · rintro ⟨_ | ⟨J, _ | ⟨K, rest⟩⟩, hc, he⟩
    · contradiction
    · cases he
      exact List.mem_flatMap.mp hc
    · contradiction
  · exact fun h => ⟨[I], List.mem_flatMap.mpr h, rfl⟩

theorem mem_fiber (n : Name L p x) (I : Part d x.t) :
    I ∈ fiber L p x n ↔ I ∈ singles L p x ∧ fits L p x n I := by
  classical
  simp only [fiber, List.mem_filter, decide_eq_true_eq]

theorem grades (n : Name L p x) (j : Fin (fiber L p x n).length) :
    let I := (fiber L p x n).get j
    I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 = (shape L p x n).1 ∧
      (iv L p x n).len ≤ I.cost ∧ I.cost ≤ H p x := by
  have hf := ((mem_fiber L p x n _).mp (List.get_mem _ j)).2
  exact ⟨hf.2.2.2.1, hf.2.2.2.2.1, hf.2.1⟩

theorem mem_recorded (w : Word d x.t) (c : List (Part d x.t)) :
    c ∈ recorded L p x w ↔ c ∈ D8.placements L p x w ∧
      D8.zGrade c ≤ H p x ∧ allRecorded c := by
  classical
  simp only [recorded, List.mem_filter, decide_eq_true_eq]

theorem recorded_part (w : Word d x.t) {c : List (Part d x.t)}
    (hc : c ∈ recorded L p x w) {I : Part d x.t} (hI : I ∈ c) :
    I ∈ parts L p x := by
  classical
  have hm := ((mem_recorded L p x w c).mp hc).1
  exact mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨c, (List.mem_filter.mp hm).1, hI⟩)⟩

theorem iv_data (n : Name L p x) :
    let a := iv L p x n
    a.start.val = n.val.key.st ∧ a.len = n.val.key.len ∧ a.off = n.val.key.off ∧
      a.cls = decide (∃ s, n.val.key.kind = .D s) :=
  RD4L.schedIv_data (D7.scheduled_spec L p x n)

/-- Both schedule classes use the same displacement origin in D7.spelling. -/
theorem proc_eq (n : Name L p x) :
    (procTime (iv L p x n)).val = n.val.key.st + n.val.key.off := by
  obtain ⟨hs,hl,ho,hc⟩ := iv_data L p x n
  have ht := (D7.name_legal L p x n).2.2.2.2
  simp only [procTime, hs, hl, ho, hc]
  cases hk : n.val.key.kind <;> simp [hk] at ht ⊢ <;> omega

theorem key_eq (w : Word d x.t) (n : Name L p x) :
    key L p x w n = (SCB25.bareVtx x.P w (procTime (iv L p x n)), relative L p x n) :=
  rfl

open Classical in
theorem corrections_eq (w : Word d x.t) (c : List (Part d x.t)) :
    corrections L p x w c = (univ.filter (ban L p x w c)).image (key L p x w) :=
  rfl

/-! ## Separating scalar and spin dependence -/

open AH.N.RD8S (piS piS_sum slotL)

/-- The centered owner has zero mean for the generating pair law at
each fixed selected slot (ahm2bN_rd8_S.lean:164–175). -/
theorem residual_mean (v : D2.Row d) (J : Fin d) :
    ∑ e, piS Q (fun _ : Fin 1 => J) 0 e * residual Q v e = 0 := by
  let μ := piS Q (fun _ : Fin 1 => J) 0
  have hμ : ∑ e, μ e = 1 := piS_sum (by have := J.isLt; omega) Q _ _
  calc
    _ = ∑ e, μ e * (D2.priority Q v e - D2.priorityMean Q v J) := by
      refine sum_congr rfl fun e _ => ?_
      by_cases h : slotL e.1 = J
      · rw [residual, h]
      · simp [μ, piS, h]
    _ = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ, one_mul]
      exact sub_self _

/-- Direct factorization on one span, prior to transporting the mean
to the reference slot. This identity holds for arbitrary spin tables. -/
theorem initialTable_split (s : Source d t) (e : D3.Draw d m t)
    (z : D4.Span) (xs : List (Side d)) (ys : List (ℕ × FM)) (σ : D3.Spins d) :
    D3.initialTable Q s e z xs ys σ =
      (∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2),
        if k ∈ s.centered then residual Q (D2.row s k) (e k)
        else if (D2.labels (D2.row s k)).Nonempty then
          D2.priorityMean Q (D2.row s k) (slotL (e k).1) else 1) *
        spinTable s z xs ys σ := by
  simp only [D3.initialTable, D3.rowWeight, spinTable, sideProduct, residual,
    prod_mul_distrib]
  ac_rfl

/-- The scalar only sees the raw draws at centered chronological times. -/
theorem priority_congr (s : Source d t) {w w' : Word d t} {ρ ρ' : Fin t → Fin m}
    (he : ∀ k ∈ s.centered, letterAt w k = letterAt w' k ∧
      ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    priorityFactor Q s w ρ = priorityFactor Q s w' ρ' := by
  unfold priorityFactor
  refine congrArg (· * _) (prod_congr rfl fun k hk => ?_)
  exact congrArg (residual Q (D2.row s k)) (Prod.ext (he k hk).1 (he k hk).2)

/-- No assumption of a successful bare path enters this restriction. -/
theorem slots_congr (a : SchedInterval (t+1) h) {w w' : Word d t}
    (he : ∀ i : ℕ, (a.cls = true → i < (procTime a).val) →
      slotChron w i = slotChron w' i) :
    slots a w = slots a w' := by
  unfold slots
  apply congrArg AH.N.RD8S.repW
  funext r
  split
  · rfl
  · next h =>
      have e := he (Fin.rev r).val (fun hc => lt_of_not_ge fun he' => h ⟨hc,he'⟩)
      simp only [slotChron, dif_pos (Fin.rev r).isLt, Option.some.injEq, letterAt,
        Fin.eta, Fin.rev_rev] at e
      exact e

open ConcreteD

/-- The individual forecast and the envelope use the same D6 row
even on a failed continuation (ConcreteCA1L_FORE.lean:316). -/
theorem side_bound (w : Word d x.t) (η : Ω L p x) (n : Name L p x) (role : Role)
    (leaf : ℕ × Option ℕ) :
    ‖side L p x w η n role leaf‖ ≤
      env L p x w η (iv L p x n).start.val (iv L p x n).len := by
  classical
  have hn : 0 ≤ env L p x w η (iv L p x n).start.val (iv L p x n).len :=
    NNReal.coe_nonneg _
  unfold side
  dsimp only
  split
  · simpa only [norm_zero] using hn
  · next i _ =>
      split
      · next hi =>
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hmem : i ∈ (rowsV d x.t 1 (D0.roles d)).filter (fun u =>
              0 < u.len ∧ (iv L p x n).start.val ≤ u.st ∧
                u.st + u.len ≤ (iv L p x n).start.val + (iv L p x n).len) :=
            mem_filter.mpr hi
          have hle := NNReal.coe_le_coe.mpr (le_sup
            (f := fun u => Real.toNNReal |D6.baseline x w L (D6.observed x L p η.1) u|) hmem)
          rw [Real.coe_toNNReal _ (abs_nonneg _)] at hle
          exact hle
      · simpa only [norm_zero] using hn

end D9

end CritFPTAS.CA1V2J
end
