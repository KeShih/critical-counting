import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Levels

/-!
# P22K B1. Paying for the complete schedule

An early creation must be consumed by a record. A late close needs a preceding
opening, and the phase test charges either an opening or a single to a full test.
We count with descriptor lengths as weights, including one separator allowance
per auxiliary piece.

* `auxiliary_le_record` has no rank, geometry or retained-grade hypothesis.
* `pieceB1_of_local` reduces the frozen field to one inequality for a coded
  source, with its full correction cost included. The same inequality feeds
  `skeleton_budget` on the record-only rows.
* `spelling_bound` and `extra_origin` leave only earlier Z4 change tests
  outside the cap family at radii other than two. The latter may have a
  different realizing word, terminal span and charge.
* `pieceB1_proof_cx` reduces the field to the connected cover cost and
  the count of earlier long named tests with no short realization.
  `ByPrice.rank_digits` handles the proposed change of rank order.
  The frozen spelling still uses the dictionary's original order.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX

open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Des Cell Early Bank)
open D10 (Code Trial)
open B2.RowsCX (Atom)
open private B1.ite_sum_le B1.bounce_ge B1.walk_spec from CritFPTAS.CA1V2_P22K_B1
open private altKimi.designated from CritFPTAS.CA1V2_P22_alt_kimi_Budget
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

section Balance

variable (f : Des L p x → ℕ)

/-- A unit on the early bit when occupied and on the late bit when vacant. -/
private def units (c : Cell) : ℕ :=
  (if c.1 = .empty then 0 else 1) + (if c.2 then 0 else 1)

private def balance (B : Bank L p x) : ℕ := ∑ j, units (B j) * f j

private def debit : Write (Des L p x) → ℕ
  | .early j e g => if e = .empty ∧ g ≠ .empty then 0 else f j
  | .late j b g => if b = true ∧ g = false then 0 else f j

def writeCost (ws : List (Write (Des L p x))) : ℕ := (ws.map fun z => f z.addr).sum

private theorem balance_update (B : Bank L p x) (j : Des L p x) (c : Cell) :
    balance f (Function.update B j c) + units (B j) * f j =
      balance f B + units c * f j := by
  unfold balance
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun k => units (B k) * f k)
    (mem_univ j), Function.update_self]
  have he : (∑ k ∈ univ.erase j, units (Function.update B j c k) * f k) =
      ∑ k ∈ univ.erase j, units (B k) * f k := by
    apply sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he]
  omega

private theorem write_step (B C : Bank L p x) (z : Write (Des L p x))
    (hz : z.apply B = some C) :
    balance f B + f z.addr ≤ balance f C + 2 * debit f z := by
  cases z with
  | early j e g =>
    simp only [Write.apply] at hz
    split at hz
    · rename_i he
      subst e
      cases hz
      have h := balance_update f B j (g,(B j).2)
      have hh : units (B j) * f j + f j ≤
          units (g, (B j).2) * f j + 2 * (if (B j).1 = .empty ∧ g ≠ .empty then 0 else f j) := by
        simp only [units, Nat.add_mul, ite_mul, zero_mul, one_mul]
        split_ifs <;> first | omega | tauto
      simp only [debit, Write.addr]
      omega
    · cases hz
  | late j b g =>
    simp only [Write.apply] at hz
    split at hz
    · rename_i he
      subst b
      cases hz
      have h := balance_update f B j ((B j).1,g)
      have hh : units (B j) * f j + f j ≤
          units ((B j).1, g) * f j + 2 * (if (B j).2 = true ∧ g = false then 0 else f j) := by
        simp only [units, Nat.add_mul, ite_mul, zero_mul, one_mul]
        cases g <;> cases hb : (B j).2 <;> simp <;> omega
      simp only [debit, Write.addr]
      omega
    · cases hz

private theorem write_steps (ws : List (Write (Des L p x))) (B C : Bank L p x)
    (h : ws.foldlM Write.apply B = some C) :
    balance f B + writeCost f ws ≤ balance f C + 2 * (ws.map (debit f)).sum := by
  induction ws generalizing B with
  | nil => cases h; simp [writeCost]
  | cons z zs ih =>
    obtain ⟨B',hz,hzs⟩ := Option.bind_eq_some_iff.mp h
    have h' := write_step f B B' z hz
    have h'' := ih B' hzs
    simp only [writeCost, List.map_cons, List.sum_cons] at h'' ⊢
    omega

private theorem before_balance (a : Run.Event L p x) (B : Bank L p x) :
    balance f (fun j => a.before j (B j)) = balance f B := by
  apply sum_congr rfl
  intro j _
  simp only [Run.Event.before]
  split
  · cases h : B j with
    | mk e b => cases e <;> rfl
  · rfl

private theorem telescope (es : List (Run.Event L p x)) (B : Bank L p x)
    (hc : Run.cells es B ≠ 0) :
    balance f B + (es.map fun a => writeCost f a.writes).sum ≤
      balance f (D11.blank L p x) + 2 * (es.map fun a => (a.writes.map (debit f)).sum).sum := by
  classical
  induction es generalizing B with
  | nil =>
    rw [Run.cells_nil] at hc
    split at hc
    · subst B; simp
    · exact (hc rfl).elim
  | cons a es ih =>
    cases h : a.action B with
    | none => exact (hc (Run.cells_none _ _ _ h)).elim
    | some C =>
      rw [Run.cells_some _ _ _ _ h] at hc
      have ht := ih C (right_ne_zero_of_mul hc)
      have hs := write_steps f a.writes (fun j => a.before j (B j)) C h
      rw [before_balance] at hs
      simp only [List.map_cons,List.sum_cons]
      omega

private theorem aux_debit {a : Run.Event L p x} (ha : B2.AuxEvent L p x a) :
    (a.writes.map (debit f)).sum = (a.term.opens.map f).sum := by
  obtain ⟨ps,hw,_,_,_,ho,hp⟩ := ha
  rw [hw,ho]
  clear hw ho hp
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨j,k,y⟩ := q
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases k <;> simp [B2.opening,D11.auxWrite,debit]

def recordWrites (a : Run.Event L p x) :=
  if trialKind a.trial = .rcd then writeCost f a.writes else 0

private theorem sum_support {α : Type} [DecidableEq α] (f : α → ℕ) (l : List α) :
    ∑ j ∈ l.toFinset, f j ≤ (l.map f).sum := by
  rw [show l.toFinset = l.dedup.toFinset by ext; simp, List.sum_toFinset f (List.nodup_dedup _)]
  exact ((List.dedup_sublist l).map f).sum_le_sum fun _ _ => Nat.zero_le _

private theorem opens_le (es : List (Run.Event L p x)) (T : D11.Signs L p x)
    (hs : Run.survives es T)
    (hf : ∀ a ∈ es, ∀ j ∈ a.term.full, trialKind a.trial = .rcd ∧
      ∃ z ∈ a.writes, z.addr = j) :
    (es.map fun a => (a.term.opens.map f).sum).sum ≤ (es.map (recordWrites f)).sum := by
  let r := fun a : Run.Event L p x =>
    if trialKind a.trial = .rcd then a.writes.map Write.addr else []
  have hu : (es.flatMap fun a => a.term.opens).toFinset ⊆ (es.flatMap r).toFinset := by
    intro j hj
    obtain ⟨a,ha,hj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (hs.2.2.1 hj))
    obtain ⟨hk,z,hz,rfl⟩ := hf a ha j hj
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨a,ha,by simp only [r,if_pos hk]; exact List.mem_map_of_mem hz⟩)
  have he := (sum_le_sum_of_subset hu (f := f)).trans (sum_support f _)
  rw [List.sum_toFinset f hs.2.1] at he
  have eq (l : List (Run.Event L p x)) (g : Run.Event L p x → List (Des L p x)) :
      ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [eq,eq] at he
  refine he.trans_eq (congrArg List.sum (List.map_congr_left fun a _ => ?_))
  simp only [recordWrites,r]
  split <;> simp [writeCost,Function.comp_def]

end Balance

section Offers
open B2.RowsCX

def price (j : Des L p x) := 112 * j.2.1.val

variable {w : Word d x.t} {n : ℕ} {b : Trial}

/-- The label cutoff also handles batches whose combined upper bound exceeds it. -/
theorem encoded_bound (hw : x.P.live w) (hn : n ≤ x.t)
    {s : Code d} {zs : List (Atom L p x)} (hs : s.length ≤ cutL p.CQ x.n x.s)
    (hz : Encodes w n b s zs) :
    s.length ≤ writeCost price (zs.map Atom.wr) := by
  obtain ⟨hc,hm,hz⟩ := hz
  have he := hc.2.2.2
  rw [← hm] at he
  rw [he] at hs ⊢
  clear hc he hm
  by_cases hl : writeCost price (zs.map Atom.wr) ≤ cutL p.CQ x.n x.s
  · clear hs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨ha,hz'⟩ := hz z List.mem_cons_self
      simp only [writeCost,List.map_cons,List.sum_cons,wr_addr] at hl
      obtain ⟨t,ht,htl⟩ := code_bound hw hn ha ((Nat.le_add_right _ _).trans hl)
      have he := Option.some.inj (hz'.symm.trans ht)
      have h := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
        ((Nat.le_add_left _ _).trans hl)
      simp only [writeCost,List.map_cons,List.sum_cons,wr_addr,he] at h ⊢
      by_cases ht' : zs = []
      · simp [ht',price]; omega
      · rw [List.intercalate_cons_of_ne_nil (by simpa using ht'),List.length_append,
          List.length_append]
        simp only [List.length_singleton,price] at *
        omega
  · exact hs.trans (le_of_not_ge hl)

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

private theorem aux_length (hd : 2 ≤ d) (hw : x.P.live w)
    (k : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (a : Run.Event L p x) (ha : a ∈ Run.offers Q L p x w ρ u k b v G) :
    a.length ≤ writeCost price a.writes := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Nat.zero_le _
  obtain ⟨lab,_,he⟩ := List.mem_flatMap.mp ha
  obtain ⟨zs,hz,rfl⟩ := encodes_of_mem hd hw hf hb
    (show a ∈ B2.RowsCX.choices Q w ρ u k b v G lab from he)
  have ht := encoded_bound (s := List.ofFn lab.2) hw (Reports.time_le x k b)
    (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ lab.1.isLt) hz
  simpa only [List.length_ofFn,ev] using ht

def eventBill (a : Run.Event L p x) : ℕ :=
  if trialKind a.trial = .rcd then a.length + 3 * writeCost price a.writes else 0

private theorem offered {es : List (Run.Event L p x)}
    (he : es ∈ Run.schedules Q L p x w ρ u) (a : Run.Event L p x) (ha : a ∈ es) :
    ∃ (k : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x),
      P22.frame p x w k b = some (v,G) ∧ a ∈ Run.offers Q L p x w ρ u k b v G ∧
      a.trial = b := by
  obtain ⟨r,hr,ha'⟩ := B2.mem_product_mem he a ha
  obtain ⟨k,b,v,G,hf,rfl⟩ := B2.mem_rows Q L p x w ρ u hr
  exact ⟨k,b,v,G,hf,ha',(B2.offers_trial Q L p x w ρ u k b v G a ha').1⟩

/-- Charge every auxiliary label, including all separators, to the record
writes. Only the survival tests on opens and the nonzero cell product are used. -/
theorem lengths_le_bill (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {es : List (Run.Event L p x)} {T : D11.Signs L p x}
    (he : es ∈ Run.schedules Q L p x w ρ u) (hs : Run.survives es T)
    (hc : Run.cells es (D11.blank L p x) ≠ 0) :
    (es.map Run.Event.length).sum ≤ (es.map eventBill).sum := by
  have ho := opens_le price es T hs (by
    intro a ha j hj
    obtain ⟨k,b,v,G,_,ha',ht⟩ := offered Q w ρ u he a ha
    by_cases hb : trialKind b = .rcd
    · exact ⟨ht ▸ hb,B2.offers_rcd_full Q L p x w ρ u hg k b hb v G a ha' j hj⟩
    · obtain ⟨_,_,_,_,hf,_⟩ := B2.offers_aux Q L p x w ρ u k b hb v G a ha'
      rw [hf] at hj
      exact (List.not_mem_nil hj).elim)
  have hd' : (es.map fun a => (a.writes.map (debit price)).sum).sum ≤
      (es.map (recordWrites price)).sum + (es.map fun a => (a.term.opens.map price).sum).sum := by
    rw [← List.sum_map_add]
    apply List.sum_le_sum
    intro a ha
    obtain ⟨k,b,v,G,_,ha',ht⟩ := offered Q w ρ u he a ha
    by_cases hb : trialKind b = .rcd
    · refine le_trans ?_ (Nat.le_add_right _ _)
      simp only [recordWrites, ht, if_pos hb, writeCost]
      apply List.sum_le_sum
      intro z _
      cases z <;> simp only [debit,Write.addr] <;> split <;> omega
    · rw [aux_debit price (B2.offers_aux Q L p x w ρ u k b hb v G a ha')]
      exact Nat.le_add_left _ _
  have hl : (es.map Run.Event.length).sum + 4 * (es.map (recordWrites price)).sum ≤
      (es.map eventBill).sum + (es.map fun a => writeCost price a.writes).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
    apply List.sum_le_sum
    intro a ha
    obtain ⟨k,b,v,G,hf,ha',ht⟩ := offered Q w ρ u he a ha
    simp only [eventBill,recordWrites,ht]
    split
    · omega
    · rename_i hb
      have hh := aux_length Q w ρ u hd hw k b v G hf hb a ha'
      omega
  have h := telescope price es _ hc
  omega

end Offers

section Sources
open altKimi (Source Receipt)
variable {w : Word d x.t}

def bits (w : Word d x.t) (r : D11.Record L p x) : ℕ :=
  ((D11.demands L p x w r).map fun z => (D11.spelling L p x z.1).length).sum

def receiptCost (s : Source L p x) := s.codeLength + 336 * bits s.v s.recd

private theorem demand_price (a : D11.Probe x.V) (want : Bool)
    (q : Trace.Step L p x) (hq : q ∈ Trace.demand L p x w a want) :
    writeCost price q.writes = 112 * (D11.spelling L p x a).length := by
  obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
  have hp : price j = 112 * (D11.spelling L p x a).length := by
    unfold D11.desc D11.label at hj
    split at hj
    · simp only [Option.map_some,Option.toList_some,List.mem_singleton] at hj
      subst j
      rfl
    · exact (List.not_mem_nil hj).elim
  rcases List.mem_cons.mp hq with rfl | hq
  · simpa only [writeCost,List.map_singleton,List.sum_singleton,Write.addr] using hp
  rcases List.mem_cons.mp hq with rfl | hq
  · simpa only [writeCost,List.map_singleton,List.sum_singleton,Write.addr] using hp
  rw [List.mem_singleton.mp hq]
  exact (Nat.add_zero _).trans hp

private theorem product_price (w : Word d x.t) (ds : List (D11.Probe x.V × Bool))
    {qs : List (Trace.Step L p x)}
    (h : qs ∈ D4.product (ds.map fun z => Trace.demand L p x w z.1 z.2)) :
    writeCost price (Trace.combine qs).writes =
      112 * (ds.map fun z => (D11.spelling L p x z.1).length).sum := by
  induction ds generalizing qs with
  | nil => rw [List.mem_singleton.mp h]; rfl
  | cons a ds ih =>
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp h
    have hh := demand_price a.1 a.2 q hq
    have ht := ih hqs
    change writeCost price (q.writes ++ (Trace.combine qs).writes) = _
    rw [List.map_cons,List.sum_cons,Nat.mul_add,← hh,← ht]
    simp only [writeCost,List.map_append,List.sum_append]

private theorem selected_bill (Q : Quadrature d m) (u : Trace.Base L p x)
    (f : D11.Priorities x m) (g : D11.Context x) (c : Code d)
    {q : Trace.Step L p x} (hq : q ∈ Trace.lookup Q L p x u f g c)
    {t : Trace.Term L p x} (ht : t ∈ q.e) :
    ∃ s : Source L p x, Receipt [s] t ∧ D11.recordCode L p x s.v s.recd = some c ∧
      writeCost price q.writes = 112 * bits s.v s.recd := by
  classical
  simp only [Trace.lookup] at hq
  split at hq
  · exact (List.not_mem_nil hq).elim
  · rename_i w rs h
    obtain ⟨v,hv,hv'⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv'
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hq
    let s : Source L p x := ⟨v,(mem_filter.mp (mem_toList.mp hv)).2,
      r,(List.mem_filter.mp hr).1⟩
    refine ⟨s,altKimi.designated Q u f s h ht,
      (of_decide_eq_true (List.mem_filter.mp hr).2).2.2.2.2,?_⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp he
    exact product_price v (D11.demands L p x v r) hqs

def Coded (s : Source L p x) : Prop :=
  ∃ c, D11.recordCode L p x s.v s.recd = some c ∧ c.length ≤ cutL p.CQ x.n x.s

def rcdLength (a : Run.Event L p x) : ℕ :=
  if trialKind a.trial = .rcd then a.length else 0

theorem bill_sources (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (hg : 1 ≤ L.block.g)
    (a : Run.Event L p x) (ha : ∃ r ∈ B2.rows Q L p x w ρ u, a ∈ r) :
    ∃ l : List (Source L p x), Receipt l a.term ∧ eventBill a = (l.map receiptCost).sum ∧
      rcdLength a = (l.map Source.codeLength).sum ∧ ∀ s ∈ l, Coded s := by
  classical
  obtain ⟨r,hr,ha'⟩ := ha
  obtain ⟨k,b,v,G,_,rfl⟩ := B2.mem_rows Q L p x w ρ u hr
  have ht := (B2.offers_trial Q L p x w ρ u k b v G a ha').1
  by_cases hb : trialKind b = .rcd
  · rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨[],altKimi.Receipt.empty _,by simp [eventBill,writeCost],by simp [rcdLength],by simp⟩
    obtain ⟨lab,_,hl⟩ := List.mem_flatMap.mp ha'
    obtain ⟨q,hq,he'⟩ := List.mem_flatMap.mp hl
    obtain ⟨t,hmem,rfl⟩ := List.mem_map.mp he'
    rw [Dictionary.select_record_eq L p x Q hg _ u _ b hb] at hq
    split at hq
    · obtain ⟨s,hs,hc,hp⟩ := selected_bill Q u _ _ _ hq hmem
      refine ⟨[s],hs,?_,?_,?_⟩
      · change (if trialKind b = .rcd then lab.1.val + 3 * writeCost price q.writes else 0) =
          ([s].map receiptCost).sum
        simp only [if_pos hb,hp,List.map_singleton,List.sum_singleton,receiptCost,
          Source.codeLength,hc,Option.map_some,Option.getD_some,List.length_ofFn]
        omega
      · simp [rcdLength,hb,Source.codeLength,hc]
      · intro y hy
        rw [List.mem_singleton.mp hy]
        exact ⟨_,hc,by simpa only [List.length_ofFn] using Nat.le_of_lt_succ lab.1.isLt⟩
    · exact (List.not_mem_nil hq).elim
  · obtain ⟨l,hl,_,hn,_⟩ := altKimi.offer_sources Q w ρ u k b v G a ha'
    rw [hn (by rwa [ht])] at hl
    exact ⟨[],hl,by simp [eventBill,ht,hb],by simp [rcdLength,ht,hb],by simp⟩

/-- A local bound only on retained records whose code actually exists and fits. -/
def LocalBound (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ s : Source L p x, Coded s → s.charge ≤ H p x → receiptCost s ≤ L.charge * s.charge

/-- This statement applies both to whole schedules and to record skeletons.
The charge proof uses the same witnesses as the descriptor calculation. -/
theorem bill_le_depth (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (hg : 1 ≤ L.block.g)
    {T : D11.Signs L p x} (hT : D11.signCost L p x T ≤ H p x)
    {es : List (Run.Event L p x)}
    (he : ∀ a ∈ es, ∃ r ∈ B2.rows Q L p x w ρ u, a ∈ r)
    (hs : Run.survives es T)
    (hp : AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T)) (hl : LocalBound L p x) :
    (es.map eventBill).sum ≤ depth L p x := by
  classical
  have h (a) (ha : a ∈ es) := bill_sources Q w ρ u hg a (he a ha)
  choose! σ hσ hbill _hlen hcode using h
  have hsum := altKimi.source_charge_le σ es T hσ hs hp hT
  have heq : (es.map eventBill).sum = ((es.flatMap σ).map receiptCost).sum := by
    rw [List.map_congr_left hbill]
    generalize es = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
  rw [heq]
  refine le_trans ?_ (Nat.mul_le_mul_left L.charge hsum)
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro s hs'
  have hc := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := Source.charge) hs')).trans hsum
  obtain ⟨a,ha,hs'⟩ := List.mem_flatMap.mp hs'
  exact hl s (hcode a ha s hs') hc

theorem depth_of_local (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (hd : 2 ≤ d) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) {T : D11.Signs L p x} (hT : D11.signCost L p x T ≤ H p x)
    (hl : LocalBound L p x) : B2.Depth Q w ρ u T := by
  intro es he hs _ hc hp
  exact (lengths_le_bill Q w ρ u hd hg hw he hs hc).trans
    (bill_le_depth Q w ρ u hg hT (B2.mem_product_mem he) hs hp hl)

/-- The same bound suffices for the simultaneous auxiliary menu in B2. -/
theorem skeleton_budget (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (hg : 1 ≤ L.block.g)
    {T : D11.Signs L p x} (hT : D11.signCost L p x T ≤ H p x)
    {R : List (Run.Event L p x)} (hR : R ∈ D4.product ((B2.rows Q L p x w ρ u).filter B2.isRcd))
    (hi : B2.Ind T R = 1)
    (hp : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T)) (hl : LocalBound L p x)
    (hcut : depth L p x ≤ cutL p.CQ x.n x.s) : B2.RowsCX.Budget (B2.wD R) := by
  classical
  have hm (a) (ha : a ∈ R) := B2.mem_product_mem hR a ha
  have hk (a) (ha : a ∈ R) : trialKind a.trial = .rcd := by
    obtain ⟨r,hr,har⟩ := hm a ha
    obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
    exact B2.rcd_kind Q L p x w ρ u hr hk har
  have ho : (R.flatMap fun a => a.term.opens) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨r,hr,har⟩ := hm a ha
    obtain ⟨k,b,v,G,_,rfl⟩ := B2.mem_rows Q L p x w ρ u (List.mem_filter.mp hr).1
    have hb := hk a ha
    rw [(B2.offers_trial Q L p x w ρ u k b v G a har).1] at hb
    exact B2.offers_rcd_opens Q L p x w ρ u hg k b hb v G a har
  have hs : Run.survives R T := by
    unfold B2.Ind at hi
    split at hi
    · rename_i h
      exact ⟨h.1,by simp [ho],by simp [ho],h.2⟩
    · exact (zero_ne_one hi).elim
  have hle := bill_le_depth Q w ρ u hg hT (fun a ha => by
    obtain ⟨r,hr,har⟩ := hm a ha
    exact ⟨r,(List.mem_filter.mp hr).1,har⟩) hs hp hl
  refine (sum_support price ((R.flatMap Run.Event.writes).map Write.addr)).trans
    (le_trans ?_ (hle.trans hcut))
  have he (l : List (Run.Event L p x)) :
      (((l.flatMap Run.Event.writes).map Write.addr).map price).sum =
        (l.map fun a => writeCost price a.writes).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.map_append,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
      simp only [List.map_map,writeCost,Function.comp_def]
  rw [he]
  apply List.sum_le_sum
  intro a ha
  rw [eventBill,if_pos (hk a ha)]
  omega

end Sources

def PieceLocal : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → LocalBound (plan hd Q ε h) p x

theorem pieceB1_of_local (hl : PieceLocal) : B2.PieceB1 := by
  intro d m hd Q ε h p x hx w hw ρ u T _ hT _
  exact depth_of_local Q w ρ u hd (le_trans (by decide : 1 ≤ 6) (le_max_left _ _))
    hw hT (hl hd Q ε h p x hx)

/-- The inclusion is also used by the global singleton estimate. -/
private theorem earlier_mem (L : Plan d) (p : Par) (x : Instc d)
    {a b : D11.Probe x.V} (hb : b ∈ earlier L p x a) : b ∈ group L p x a := by
  rcases mem_union.mp hb with hb | hb
  · exact (mem_filter.mp hb).1
  · exact (mem_filter.mp (mem_toList.mp
      ((List.take_sublist _ _).subset (List.mem_toFinset.mp hb)))).1

/-! ## Local subproblems

The volume inequality below has the same walk and site terms as the
issuance estimate. There are 8 symbols per bit in the record name budget
and 336 more for the auxiliary requests. The rank-independent part keeps
the unary radii, cap estimates, and all descriptor header costs.
-/

section Volume
open altKimi (Source)
variable {w : Word d x.t} {r : D11.Record L p x}

/-- All name costs except the variable descriptor payloads. -/
def fixedNames (w : Word d x.t) (r : D11.Record L p x) : ℕ :=
  (r.neg.toList.map fun a => 2 * (D10.signBits a.val.2).length + 4).sum +
    ((D11.baseReads L x w r.parts).map fun a => 2 * a.2.length + 4).sum +
    4 * (D11.demands L p x w r).length

private theorem name_cost (w : Word d x.t) (r : D11.Record L p x) :
    ((Dictionary.namesOf L p x w r).map fun a => 2 * a.2.2.length + 4).sum =
      fixedNames w r + 2 * bits w r := by
  simp only [fixedNames,bits,Dictionary.namesOf,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,Dictionary.readLabel,List.length_map]
  generalize D11.demands L p x w r = ds
  induction ds with
  | nil => simp
  | cons z ds ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

def walkCost (w : Word d x.t) (r : D11.Record L p x) (n K : ℕ) :=
  n + 4 * (3 * (n+1) + fixedNames w r + (Dictionary.tailOf L p x w r).length + K) + 8

def windowBits (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z => baseBits d z.1.radius).sum

def rankBits (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z => changeBits L p x z.1).sum

theorem bits_bound (w : Word d x.t) (r : D11.Record L p x) :
    bits w r ≤ windowBits w r + rankBits w r := by
  unfold bits windowBits rankBits
  rw [← List.sum_map_add]
  exact List.sum_le_sum fun z _ => spelling_bound L p x z.1

def Cover (w : Word d x.t) (r : D11.Record L p x) (n K : ℕ) : Prop :=
  (∃ C : Finset x.V, SCLevelsN1518.isConn x.P.GS C ∧ A2.CX.route w r ⊆ C ∧
    4 * (C.card - 1) = n) ∧
  ∀ vs : List x.V, vs.Nodup → vs.length ≤ n+1 →
    (vs.map fun v => (D11.details x w r.parts v).length).sum ≤ K

def Paid (w : Word d x.t) (r : D11.Record L p x) : Prop :=
  ∃ n K, Cover w r n K ∧ walkCost w r n K + 344 * bits w r ≤ A2.CX.price r

theorem volume_of_paid (h : Paid w r) : A2.CX.Volume w r := by
  obtain ⟨n,K,⟨⟨C,hc,hs,rfl⟩,hK⟩,hp⟩ := h
  refine ⟨C,K,hc,hs,hK,?_⟩
  rw [name_cost]
  unfold walkCost at hp
  omega

theorem receipt_of_paid (hg : 1 ≤ L.block.g) (s : Source L p x)
    (hc : Coded s) (h : Paid s.v s.recd) (hb : A2.CX.price s.recd ≤ cutL p.CQ x.n x.s) :
    receiptCost s ≤ L.charge * s.charge := by
  obtain ⟨c,hc,_⟩ := hc
  obtain ⟨n,K,⟨⟨C,hconn,hsub,hn⟩,hK⟩,hp⟩ := h
  let z := D6.vertex x s.v (D11.issuer x s.v (A2.CX.need s.v s.recd))
  have hu : z ∈ A2.CX.need s.v s.recd :=
    (Contour.issuer_mem x s.v s.live _ (Contour.required_sub p x L s.v _ _)
      (Contour.record_nonempty p x L s.v hg s.live s.recd s.mem)).2
  have hz : z ∈ C := hsub (mem_union_left _ (mem_union_left _ hu))
  unfold walkCost at hp
  obtain ⟨b,hwalk,hl⟩ := A2.CX.tour (p := p) z _ _ hconn hz hsub (by omega)
  rw [hn] at hl
  obtain ⟨b',hb',hlen⟩ := B1.recordCode_length_le_linear s.v s.recd hc
  have eq : b = b' := Option.some.inj (hwalk.symm.trans hb')
  subst b'
  have hsum := hK (AH.decode x.P z b).dedup (List.nodup_dedup _) <|
    (List.dedup_sublist _).length_le.trans ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hl))
  rw [name_cost] at hlen
  change s.codeLength + 336 * bits s.v s.recd ≤ A2.CX.price s.recd
  simp only [Source.codeLength,hc,Option.map_some,Option.getD_some]
  dsimp only [z,A2.CX.need] at hsum
  omega

end Volume

/-- No allocation between the two costs is needed if a joint bound is available. -/
def PiecePaid : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x,
        Coded s → s.charge ≤ H p x → Paid s.v s.recd

theorem local_of_paid (hp : PiecePaid) : PieceLocal := by
  intro d m hd Q ε h p x hx s hc hret
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact receipt_of_paid hg s hc (hp hd Q ε h p x hx s hc hret)
    ((Nat.mul_le_mul_left (plan hd Q ε h).charge hret).trans
      (altKimi.depth_le_public hd Q h p x hx))

/-- Sufficient separate budgets. The split can be chosen per record. -/
abbrev Allowance :=
  ∀ {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}, altKimi.Source L p x → ℕ

def PieceTour (A : Allowance) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x →
        ∃ n K, Cover s.v s.recd n K ∧
          walkCost s.v s.recd n K + 344 * (windowBits s.v s.recd + A s) ≤ A2.CX.price s.recd

def PieceRank (A : Allowance) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x →
        rankBits s.v s.recd ≤ A s

theorem paid_of_tour_rank {A : Allowance} (ht : PieceTour A) (hr : PieceRank A) : PiecePaid := by
  intro d m hd Q ε h p x hx s hc hs
  obtain ⟨n,K,hK,hn⟩ := ht hd Q ε h p x hx s hc hs
  refine ⟨n,K,hK,le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 344 ?_) _) hn⟩
  exact (bits_bound s.v s.recd).trans (Nat.add_le_add_left (hr hd Q ε h p x hx s hc hs) _)

/-- Assembly into the frozen B1 field. -/
theorem pieceB1_of_tour_rank {A : Allowance} (h_tour : PieceTour A) (h_rank : PieceRank A) :
    B2.PieceB1 :=
  pieceB1_of_local (local_of_paid (paid_of_tour_rank h_tour h_rank))

theorem pieceB_of_tour_rank_rows {A : Allowance} (ht : PieceTour A) (hr : PieceRank A)
    (hrows : B2.PieceRows) : PieceB :=
  B2.pieceB_of_B1_rows (pieceB1_of_tour_rank ht hr) hrows


/-! ## A two-sided check on descriptor charges -/

section Lower

private theorem payload_sum (l : D11.Names x) (S : Finset x.V)
    (hs : (l.map Prod.fst).toFinset ⊆ S) :
    (∑ v ∈ S, (((l.filter fun z => z.1 == v).map Prod.snd).flatMap D10.entryBits).length) =
      (l.map fun a => (D10.entryBits a.2).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.1 ∈ S := hs (by simp)
    have ht : (l.map Prod.fst).toFinset ⊆ S := fun _ hv => hs (by simp [hv])
    have he (v : x.V) :
        ((((a :: l).filter fun z => z.1 == v).map Prod.snd).flatMap D10.entryBits).length =
          (if a.1 = v then (D10.entryBits a.2).length else 0) +
          (((l.filter fun z => z.1 == v).map Prod.snd).flatMap D10.entryBits).length := by
      by_cases h : a.1 = v <;> simp [h]
    simp only [he,sum_add_distrib,ih ht,sum_ite_eq,if_pos ha,List.map_cons,List.sum_cons]

theorem payload_le_frame (u : x.V) {U M : Finset x.V} {l : D11.Names x}
    {e : D5.Bits} {f : x.V → D5.Bits} {s : Code d}
    (hf : D11.frame p x u U M l e f = some s) :
    2 * (l.map fun a => (D10.entryBits a.2).length).sum ≤ s.length := by
  obtain ⟨w,hw,_,hs⟩ := Contour.frame_header p x u hf
  let vs := (AH.decode x.P u w).dedup
  let sec := D10.sectionBits ∘ Contour.plate x U M l
  let bs := vs.flatMap sec ++ (e ++ vs.flatMap f)
  have hl : (l.map Prod.fst).toFinset ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_toFinset.mp
      (B1.walk_spec u _ w hw (mem_union_right _ hv))))
  have hm : (l.map fun a => (D10.entryBits a.2).length).sum ≤ (vs.flatMap sec).length := by
    rw [← payload_sum _ _ hl,List.length_flatMap,← List.sum_toFinset _
      (show vs.Nodup from List.nodup_dedup _)]
    apply sum_le_sum
    intro v _
    simp only [sec,Function.comp_apply,D10.sectionBits,Contour.plate,
      List.length_cons,List.length_append]
    omega
  have he := B1.bounce_ge u ([true,true,true] ++ D5.tally bs.length ++ bs)
  rw [hs]
  change _ ≤ (D10.contour x u bs w).length
  unfold D10.contour
  rw [List.length_append]
  apply le_trans _ (Nat.le_add_right _ _)
  refine le_trans ?_ he
  simp only [List.length_append,List.length_cons,D5.tally,List.length_replicate,
    List.length_nil,bs]
  omega

/-- Each descriptor payload is present twice in its entry and the total
data size is again written in unary. This lower bound adds over demands. -/
theorem bits_le_code (w : Word d x.t) (r : D11.Record L p x) {s : Code d}
    (hc : D11.recordCode L p x w r = some s) :
    4 * bits w r + 8 * (D11.demands L p x w r).length ≤ s.length := by
  have h := payload_le_frame (l := Dictionary.namesOf L p x w r) _ hc
  apply le_trans _ h
  simp only [Dictionary.namesOf,List.map_append,List.sum_append]
  rw [Nat.mul_add]
  apply le_trans _ (Nat.le_add_left _ _)
  unfold bits
  generalize D11.demands L p x w r = ds
  induction ds with
  | nil => simp
  | cons z ds ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    simp only [D10.entryBits,D5.tally,List.length_cons,List.length_append,
      List.length_replicate,List.length_nil] at ih ⊢
    omega

theorem bill_le_code (s : altKimi.Source L p x) (hc : Coded s) :
    receiptCost s ≤ 85 * s.codeLength := by
  obtain ⟨c,hc,_⟩ := hc
  have h := bits_le_code s.v s.recd hc
  simp only [receiptCost,altKimi.Source.codeLength,hc,Option.map_some,Option.getD_some]
  omega

/-- This estimate has no geometric or dictionary hypothesis. It applies
even to high-grade histories, provided the cells and phases survive. -/
theorem auxiliary_le_record (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)
    (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {es : List (Run.Event L p x)} {T : D11.Signs L p x}
    (he : es ∈ Run.schedules Q L p x w ρ u) (hs : Run.survives es T)
    (hc : Run.cells es (D11.blank L p x) ≠ 0) :
    altKimi.auxiliaryLength es ≤ 84 * altKimi.recordLength es := by
  have h := lengths_le_bill Q w ρ u hd hg hw he hs hc
  have hrc (l : List (Run.Event L p x)) : altKimi.recordLength l = (l.map rcdLength).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases hk : trialKind a.trial = .rcd <;>
        simp [altKimi.recordLength,rcdLength,hk] at ih ⊢ <;> exact ih
  have hb : (es.map eventBill).sum ≤ 85 * altKimi.recordLength es := by
    rw [hrc,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro a ha
    obtain ⟨l,_,h₁,h₂,hl⟩ := bill_sources Q w ρ u hg a (B2.mem_product_mem he a ha)
    rw [h₁,h₂,← List.sum_map_mul_left]
    exact List.sum_le_sum fun s hs => bill_le_code s (hl s hs)
  rw [← altKimi.lengths_split] at h
  omega

end Lower

/-! ## Paying once per row

A row has at most four threshold claims (two of them full) and one
change claim. Stars always have radius two. Pass from the deduplicated
demand set to the list of generating rows only after assigning prices.
-/

section Rows
open D11 (Probe Claim)
variable {w : Word d x.t} {r : D11.Record L p x}

private theorem row_size (L : Plan d) (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) :
    let cs := D11.rowClaims L x w I q
    cs.length ≤ 5 ∧ (cs.filter fun c => c.test.full).length ≤ 3 ∧
      ∀ c ∈ cs, c.test.radius = D11.reach L I q.1 := by
  let R := D11.reach L I q.1
  let ch := D11.changeClaims L x w I q
  have hch : ch.length ≤ 1 ∧ ∀ c ∈ ch, c.test.radius = R := by
    unfold ch D11.changeClaims
    split
    · cases D6.index x I q <;> simp [D11.firstClaim,R]
    · simp
  let cs := if R = 0 then [] else D11.capClaims x w q.1.pos R
  have hc : cs.length ≤ 4 ∧ (cs.filter fun c => c.test.full).length ≤ 2 ∧
      ∀ c ∈ cs, c.test.radius = R := by
    unfold cs
    split
    · simp
    · rw [Dictionary.capClaims_eq]
      unfold Dictionary.boundary
      split <;> split <;> simp [D11.firstClaim]
  change (cs ++ ch).length ≤ 5 ∧ ((cs ++ ch).filter fun c => c.test.full).length ≤ 3 ∧ _
  rw [List.length_append,List.filter_append,List.length_append]
  have hl := List.length_filter_le (fun c : Claim x.V => c.test.full) ch
  refine ⟨by omega,by omega,?_⟩
  intro c h
  exact (List.mem_append.mp h).elim (hc.2.2 c) (hch.2 c)

def rowSum (r : D11.Record L p x) (f : IRec2 d → D4.Inc d → ℕ) :=
  (r.parts.map fun I => ((D4.rows I.recd).map (f I.recd)).sum).sum

private theorem flat_bound {α β : Type} (l : List α) (pieces : α → List β)
    (f : β → ℕ) (g : α → ℕ)
    (h : ∀ a ∈ l, ((pieces a).map f).sum ≤ g a) :
    ((l.flatMap pieces).map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sum_bound {α : Type} (l : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  have hh := List.sum_le_card_nsmul (l.map f) b (by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact h a ha)
  simpa only [List.length_map,smul_eq_mul] using hh

private def active (f : Probe x.V → ℕ) (c : Claim x.V) :=
  if c.test.bad.Nonempty then f c.test else 0

private theorem demand_bound (w : Word d x.t) (r : D11.Record L p x)
    (f : Probe x.V → ℕ) (g : IRec2 d → D4.Inc d → ℕ) (star : ℕ)
    (hs : ∀ i, active f (D11.starClaim x w i) ≤ star)
    (hr : ∀ I ∈ r.parts, ∀ q ∈ D4.rows I.recd,
      ((D11.rowClaims L x w I.recd q).map (active f)).sum ≤ g I.recd q) :
    ((D11.demands L p x w r).map fun z => f z.1).sum ≤
      (D11.margin L p x w r.parts r.neg).card * star + rowSum r g := by
  let cs := D11.claims L p x w r.parts r.neg
  have he : ((D11.demands L p x w r).map fun z => f z.1).sum ≤ (cs.map (active f)).sum := by
    let S := (cs.map Claim.test).toFinset.filter fun a => a.bad.Nonempty
    change ((S.toList.map _).map _).sum ≤ _
    simp only [List.map_map,Function.comp_def]
    rw [← List.sum_toFinset f (nodup_toList S), toList_toFinset]
    unfold S
    rw [sum_filter]
    rw [show active f = (fun c => if c.test.bad.Nonempty then f c.test else 0) from rfl]
    simpa only [List.map_map, Function.comp_def] using
      sum_support (fun a : Probe x.V => if a.bad.Nonempty then f a else 0) (cs.map Claim.test)
  apply he.trans
  unfold cs D11.claims
  rw [List.map_append,List.sum_append]
  apply Nat.add_le_add
  · rw [List.map_map,← length_toList]
    exact sum_bound _ _ star fun i _ => hs i
  · unfold rowSum
    apply flat_bound
    intro I hI
    exact flat_bound _ _ _ _ (hr I hI)

def windowCost (w : Word d x.t) (r : D11.Record L p x) :=
  (D11.margin L p x w r.parts r.neg).card * baseBits d 2 +
    rowSum r (fun I q => 5 * baseBits d (D11.reach L I q.1))

theorem windows_le (w : Word d x.t) (r : D11.Record L p x) :
    windowBits w r ≤ windowCost w r := by
  apply demand_bound w r (fun a => baseBits d a.radius)
  · intro i
    unfold active
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · intro I _ q _
    obtain ⟨h,_,hc⟩ := row_size (x := x) L w I.recd q
    refine (sum_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ h)
    intro c hm
    simp only [active,hc c hm]
    split <;> omega

/-- A bound on the number of distinct extra bad sets in front of a test.
Only full nonempty row tests of variable radius require this bound. -/
def PrefixCount (w : Word d x.t) (r : D11.Record L p x) (f : IRec2 d → D4.Inc d → ℕ) :=
  ∀ I ∈ r.parts, ∀ q ∈ D4.rows I.recd, ∀ c ∈ D11.rowClaims L x w I.recd q,
    c.test.full = true → c.test.radius ≠ 2 → c.test.bad.Nonempty →
      (extra L p x c.test).card < 2 ^ f I.recd q

theorem rank_le_rows (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {f : IRec2 d → D4.Inc d → ℕ} (h : PrefixCount w r f) :
    rankBits w r ≤ rowSum r (fun I q => 3 * f I q) := by
  have hz (a : Probe x.V) (ha : a.full ≠ true) : changeBits L p x a = 0 := by
    unfold changeBits
    split
    · rfl
    · rename_i hn
      have he : extra L p x a = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun S hs => ha (extra_origin L p x hR hg a hn S hs).1
      simp [he]
  have he (cs : List (Claim x.V)) :
      (cs.map (active (changeBits L p x))).sum =
        ((cs.filter fun c => c.test.full).map (active (changeBits L p x))).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
      split
      · rfl
      · rename_i hn
        simp [active,hz _ hn]
  refine le_trans (demand_bound w r (changeBits L p x) (fun I q => 3 * f I q) 0 ?_ ?_)
    (by simp)
  · intro i
    simp [active,changeBits,D11.starClaim]
  · intro I hI q hq
    rw [he]
    have hh := (row_size (x := x) L w I.recd q).2.1
    refine (sum_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ hh)
    intro c hc
    obtain ⟨hc,hf⟩ := List.mem_filter.mp hc
    unfold active changeBits
    split
    · rename_i hn
      split
      · exact Nat.zero_le _
      · rename_i ht
        exact (Nat.digits_length_le_iff (by decide) _).mpr (h I hI q hq c hc hf ht hn)
    · exact Nat.zero_le _

end Rows


/-! ## The per-site payload

Count each owner, issuing row and shift only at the vertex to which it
is addressed. The three count delimiters are the only per-vertex overhead.
-/

section Details
open D5 (Bits)
variable {w : Word d x.t} {r : D11.Record L p x}

private def owner (I : Part d x.t) :=
  let k := I.recd.base
  D5.fields [I.cost,k.tmark-k.first,k.last-k.tmark] ++ D5.vector I.roles

private def header (x : Instc d) (I : IRec2 d) (q : D4.Inc d) :=
  D5.header x I q ++ D11.termBits q.1.term

private def emit (b : Bits) := D5.tally b.length ++ b

private def headers (x : Instc d) (w : Word d x.t) (I : IRec2 d) (v : x.V) :=
  (D4.rows I).filterMap fun q =>
    if D6.vertex x w q.1.pos = v then some (header x I q) else none

private def cost {α : Type} (l : List α) (b : α → Bits) :=
  l.length + (l.flatMap b).length

private theorem cost_append {α : Type} (l l' : List α) (b : α → Bits) :
    cost (l ++ l') b = cost l b + cost l' b := by
  simp only [cost,List.flatMap_append,List.length_append]
  omega

private theorem filter_cost {α : Type} (l : List α) (u : α → x.V) (b : α → Bits)
    (vs : List x.V) (hv : vs.Nodup) :
    (vs.map fun v => cost (l.filter fun a => u a == v) b).sum ≤ cost l b := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have e (v : x.V) :
        cost ((a::l).filter fun y => u y == v) b =
          (if u a = v then (b a).length + 1 else 0) + cost (l.filter fun y => u y == v) b := by
      by_cases h : u a = v <;> simp [cost,h]
      omega
    simp only [e,List.sum_map_add]
    have h := B1.ite_sum_le x vs hv (u a) ((b a).length+1)
    simp only [cost,List.length_cons,List.flatMap_cons,List.length_append] at ih ⊢
    omega

private theorem header_cost (w : Word d x.t) (I : IRec2 d) (vs : List x.V) (hv : vs.Nodup) :
    (vs.map fun v => cost (headers x w I v) emit).sum ≤
      ((D4.rows I).map fun q => 2 * (header x I q).length + 2).sum := by
  unfold headers
  generalize D4.rows I = qs
  induction qs with
  | nil => simp [cost]
  | cons q qs ih =>
    let b := header x I q
    let u := D6.vertex x w q.1.pos
    let row := fun v (a : D4.Inc d) =>
      if D6.vertex x w a.1.pos = v then some (header x I a) else none
    have e (v : x.V) :
        cost ((q::qs).filterMap (row v)) emit =
          (if u = v then 2*b.length + 2 else 0) + cost (qs.filterMap (row v)) emit := by
      by_cases h : u = v
      · simp only [List.filterMap_cons,show row v q = some b from if_pos h,
          cost,List.length_cons,List.flatMap_cons,List.length_append]
        simp [emit,D5.tally,h]
        omega
      · simp [show row v q = none from if_neg h,h]
    change (vs.map fun v => cost ((q::qs).filterMap (row v)) emit).sum ≤ _
    simp only [e,List.map_cons,List.sum_cons]
    rw [List.sum_map_add]
    exact Nat.add_le_add (B1.ite_sum_le x vs hv u (2*b.length+2)) ih

private theorem headers_cost (w : Word d x.t) (l : D11.Parts x)
    (vs : List x.V) (hv : vs.Nodup) :
    (vs.map fun v => cost (l.flatMap fun I => headers x w I.recd v) emit).sum ≤
      (l.map fun I =>
        ((D4.rows I.recd).map fun q => 2 * (header x I.recd q).length + 2).sum).sum := by
  induction l with
  | nil => simp [cost]
  | cons I l ih =>
    simp only [List.flatMap_cons,cost_append,List.map_cons,List.sum_cons]
    rw [List.sum_map_add]
    exact Nat.add_le_add (header_cost w I.recd vs hv) ih

def detailCost (r : D11.Record L p x) (n : ℕ) :=
  3 * (n + 1) + cost r.parts (owner (x := x)) +
    rowSum r (fun I q => 2 * (header x I q).length + 2) + (r.parts.flatMap Part.receive).length

theorem details_le (w : Word d x.t) (r : D11.Record L p x) {n : ℕ}
    (vs : List x.V) (hv : vs.Nodup) (hn : vs.length ≤ n+1) :
    (vs.map fun v => (D11.details x w r.parts v).length).sum ≤ detailCost r n := by
  let l := r.parts
  let own := fun I : Part d x.t => D6.vertex x w I.recd.base.tmark
  have hc := filter_cost l own (owner (x := x)) vs hv
  have hr := headers_cost w l vs hv
  have hs := filter_cost (r.parts.flatMap Part.receive)
    (fun a => D6.vertex x w a.2.2.unpair.1) (fun _ => []) vs hv
  simp [cost] at hs
  have e (v : x.V) :
      (D11.details x w r.parts v).length =
      3 + cost (l.filter fun I => own I == v) (owner (x := x)) +
      cost (l.flatMap fun I => headers x w I.recd v) emit +
      ((r.parts.flatMap Part.receive).filter fun a => D6.vertex x w a.2.2.unpair.1 == v).length := by
    rw [show (owner (x := x)) = (fun I : Part d x.t =>
      D5.fields [I.cost,I.recd.base.tmark-I.recd.base.first,I.recd.base.last-I.recd.base.tmark] ++
        D5.vector I.roles) from rfl,
      show emit = (fun b => D5.tally b.length ++ b) from rfl]
    simp only [D11.details,cost,l,own,headers,header,List.length_append,
      altKimi.fields_length,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
  simp only [e,List.sum_map_add,detailCost]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ hc) hr) ?_
  · simpa [mul_comm] using Nat.mul_le_mul_left 3 hn
  · simpa only [List.length_flatMap] using hs

end Details

/-! ## Sufficient row estimates

These statements isolate the count of earlier change tests from the
combinatorics of the support. The row price is the radius plus the
terminal span on named rows, with one unit of overhead.
-/

abbrev Rate := ∀ {d : ℕ}, Plan d → ℕ

def rowPrice (C : Rate) (L : Plan d) (I : IRec2 d) (q : D4.Inc d) :=
  C L * (1 + D11.reach L I q.1 + if q.2.nm.isSome then I.base.term.span else 0)

def allocation (C : Rate) : Allowance :=
  fun {_} {L} {_} {_} s => rowSum s.recd (fun I q => 3 * rowPrice C L I q)

def RowPrefixes (C : Rate) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x →
        PrefixCount s.v s.recd (rowPrice C (plan hd Q ε h))

def RowTour (C : Rate) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x →
        ∃ S : Finset x.V, SCLevelsN1518.isConn x.P.GS S ∧ A2.CX.route s.v s.recd ⊆ S ∧
          let n := 4 * (S.card - 1)
          walkCost s.v s.recd n (detailCost s.recd n) +
            344 * (windowCost s.v s.recd + allocation C s) ≤ A2.CX.price s.recd

theorem rank_of_prefixes {C : Rate} (hc : RowPrefixes C) : PieceRank (allocation C) := by
  intro d m hd Q ε h p x hx s he hs
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact rank_le_rows hx.1 hg (hc hd Q ε h p x hx s he hs)

theorem tour_of_rows {C : Rate} (ht : RowTour C) : PieceTour (allocation C) := by
  intro d m hd Q ε h p x hx s he hs
  obtain ⟨S,hS,hr,hb⟩ := ht hd Q ε h p x hx s he hs
  refine ⟨4 * (S.card-1),detailCost s.recd (4 * (S.card-1)),⟨⟨S,hS,hr,rfl⟩,details_le s.v s.recd⟩,?_⟩
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 344
    (Nat.add_le_add_right (windows_le s.v s.recd) (allocation C s))) _) hb

theorem pieceB1_of_rows {C : Rate} (ht : RowTour C) (hc : RowPrefixes C) : B2.PieceB1 :=
  pieceB1_of_tour_rank (tour_of_rows ht) (rank_of_prefixes hc)


/-! ## The remaining long named tests

The coefficient below is also used in the independent estimate for the
sum of row prices. We allow earlier rows to read a segment longer than
the requesting row by a factor of 16(d+2). Even after this enlargement
there is one bit of slack to merge that family with the exceptions.
-/

def rate : Rate := fun {d} _ => 128 * (d+2)^2

def extent (L : Plan d) (I : IRec2 d) (q : D4.Inc d) :=
  1 + D11.reach L I q.1 + if q.2.nm.isSome then I.base.term.span else 0

def cutoff (L : Plan d) (I : IRec2 d) (q : D4.Inc d) :=
  16 * (d+2) * extent L I q

private theorem price_room (L : Plan d) (I : IRec2 d) (q : D4.Inc d) :
    D11.reach L I q.1 ≤ cutoff L I q ∧
    ByPrice.exponent d (cutoff L I q) ≤ rowPrice rate L I q := by
  have h : 1 ≤ extent L I q := by unfold extent; omega
  have hle : extent L I q ≤ cutoff L I q :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨(show D11.reach L I q.1 ≤ extent L I q by unfold extent; omega).trans hle,?_⟩
  change ByPrice.exponent d (16 * (d+2) * extent L I q) ≤ 128 * (d+2)^2 * extent L I q
  unfold ByPrice.exponent
  have h₁ := Nat.mul_le_mul_left ((d+2)^2+d+3) h
  have h₂ := Nat.mul_le_mul_right (extent L I q)
    (show (d+2)^2+d+3 + (3*d+11)*(16*(d+2)) ≤ 128*(d+2)^2 by nlinarith)
  rw [mul_one] at h₁
  rw [add_mul, mul_assoc (3*d+11)] at h₂
  omega

/-- The only remaining count at a row uses the original enumeration.
`outliers_origin` restricts it to named Z4 rows whose span exceeds
`cutoff`, even after taking alternative realizations into account. -/
def LongPrefixes (w : Word d x.t) (r : D11.Record L p x) : Prop :=
  ∀ I ∈ r.parts, ∀ q ∈ D4.rows I.recd, ∀ c ∈ D11.rowClaims L x w I.recd q,
    c.test.full = true → c.test.radius ≠ 2 → c.test.bad.Nonempty →
      (outliers L p x c.test (cutoff L I.recd q)).card < 2 ^ (rowPrice rate L I.recd q - 1)

theorem prefixes_of_long {w : Word d x.t} {r : D11.Record L p x}
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (hl : LongPrefixes w r) : PrefixCount w r (rowPrice rate L) := by
  intro I hi q hq c hc hf hne hb
  obtain ⟨h₁,h₂⟩ := price_room L I.recd q
  have hh := (row_size (x := x) L w I.recd q).2.2 c hc
  let n := cutoff L I.recd q
  let k := rowPrice rate L I.recd q
  have hlow : (3*d+11)*n+d+2+1 ≤ k := by
    unfold ByPrice.exponent at h₂
    dsimp only [n,k]
    omega
  refine (extra_card L p x hR hg hδ c.test n (hh.le.trans h₁)).trans_lt ?_
  have hu : 2^((3*d+11)*n+d+2) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^k = 2^(k-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hj : (outliers L p x c.test n).card < 2^(k-1) := hl I hi q hq c hc hf hne hb
  change _ < 2^k
  rw [he]
  omega

def PieceLong : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x →
        LongPrefixes s.v s.recd

theorem rows_of_long (hl : PieceLong) : RowPrefixes rate := by
  intro d m hd Q ε h p x hx s he hs
  exact prefixes_of_long hx.1 (le_trans (by decide : 2 ≤ 6) (le_max_left _ _))
    (P7.delta_le hd Q ε h) (hl hd Q ε h p x hx s he hs)

theorem pieceB1_proof_cx (h_tour : RowTour rate) (h_long : PieceLong) : B2.PieceB1 :=
  pieceB1_of_rows h_tour (rows_of_long h_long)

theorem pieceB_of_tour_long_rows (h_tour : RowTour rate) (h_long : PieceLong)
    (hrows : B2.PieceRows) : PieceB :=
  B2.pieceB_of_B1_rows (pieceB1_proof_cx h_tour h_long) hrows

namespace ByPrice

open D11 (Probe Claim)

/-- The proposed local change of indices, with the same radius and role bits. -/
def spelling (L : Plan d) (p : Par) (x : Instc d) (a : Probe x.V) : D5.Bits :=
  a.full :: (D5.tally a.radius ++
    (Nat.digits 2 (testRank L p x (group L p x a) a)).map fun k => k == 1)


open private P22.binary_injective from CritFPTAS.CA1V2_P22_Windows

private theorem strict {G : Finset (Probe x.V)} {a b : Probe x.V} (ha : a ∈ G)
    (h : testLevel L p x a < testLevel L p x b) :
    testRank L p x G a < testRank L p x G b := by
  have hi := rank_lt (L := L) (p := p) ha (le_refl _)
  refine hi.trans_le (le_trans (card_le_card ?_) (Nat.le_add_right _ _))
  intro c hc
  obtain ⟨hc,hle⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hc,hle.trans_lt h⟩

theorem rank_inj {G : Finset (Probe x.V)} {a b : Probe x.V} (ha : a ∈ G) (hb : b ∈ G)
    (he : testRank L p x G a = testRank L p x G b) : a = b := by
  have hl : testLevel L p x a = testLevel L p x b :=
    le_antisymm (le_of_not_gt fun h => (strict hb h).ne he.symm)
      (le_of_not_gt fun h => (strict ha h).ne he)
  unfold testRank at he
  rw [hl] at he
  have hmem : a ∈ (G.filter fun c => testLevel L p x c = testLevel L p x b).toList :=
    mem_toList.mpr (mem_filter.mpr ⟨ha,hl⟩)
  exact (List.idxOf_inj hmem).mp (Nat.add_left_cancel he)

theorem spelling_inj {a b : Probe x.V} (ha : a ∈ D11.probes L p x) (hb : b ∈ D11.probes L p x)
    (hu : a.center = b.center) (he : spelling L p x a = spelling L p x b) : a = b := by
  simp only [spelling,List.cons.injEq] at he
  obtain ⟨hf,he⟩ := he
  obtain ⟨hr,he⟩ := P22.tally_prefix _ _ _ _ he
  have hg : group L p x a = group L p x b := by unfold group; rw [hu,hr,hf]
  rw [hg] at he
  exact rank_inj (L := L) (p := p) (G := group L p x b) (mem_filter.mpr ⟨ha,hu,hr,hf⟩) (mem_filter.mpr ⟨hb,rfl,rfl,rfl⟩)
    (P22.binary_injective _ _ he)

private theorem length_eq (a : Probe x.V) :
    (spelling L p x a).length = a.radius +
      (Nat.digits 2 (testRank L p x (group L p x a) a)).length + 2 := by
  simp [spelling,D5.tally]
  omega

private theorem two (a : Probe x.V) (ha : a.radius = 2) :
    (spelling L p x a).length ≤ baseBits d 2 := by
  let G := group L p x a
  let f := testLevel L p x
  let lo := G.filter fun b => f b < f a
  let eq := G.filter fun b => f b = f a
  have hd : Disjoint lo eq := by
    unfold lo eq
    rw [disjoint_filter]
    exact fun _ _ hl he => hl.ne he
  have hi : testRank L p x G a ≤ G.card := by
    have hh : lo ∪ eq ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
    have hk := card_le_card hh
    rw [card_union_of_disjoint hd] at hk
    exact le_trans (Nat.add_le_add_left (List.idxOf_le_length.trans_eq (length_toList eq)) _) hk
  have hb : G.card ≤ 2^((d+2)^2) := by
    refine (altKimi.probeGroup_card_le a).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [ha]
    exact x.P.gsBall_card_le _ _
  have he : testRank L p x G a < 2 ^ ((d+2)^2+1) :=
    (hi.trans hb).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hh := (Nat.digits_length_le_iff (by decide) _).mpr he
  rw [length_eq]
  change a.radius + (Nat.digits 2 (testRank L p x G a)).length + 2 ≤ 2 + (d+2)^2 + 3
  omega

private theorem row_room (L : Plan d) (I : IRec2 d) (q : D4.Inc d) :
    5 * (D11.reach L I q.1 + exponent d (extent L I q) + 2) ≤ 3 * rowPrice rate L I q := by
  let n := extent L I q
  have h : 1 + D11.reach L I q.1 ≤ n := Nat.le_add_right _ _
  have h₁ := Nat.mul_le_mul_left ((d+2)^2+d+5) (show 1 ≤ n by omega)
  have h₂ := Nat.mul_le_mul_right n
    (show 5 * (1 + ((d+2)^2+d+5) + (3*d+11)) ≤ 3 * (128*(d+2)^2) by nlinarith)
  rw [mul_one] at h₁
  rw [mul_assoc 5,mul_assoc 3,add_mul,add_mul,one_mul] at h₂
  change 5 * (D11.reach L I q.1 + exponent d n + 2) ≤ 3 * (128*(d+2)^2 * n)
  unfold exponent
  omega

/-- At the revised indices all descriptor payloads fit the same record
allowance unconditionally, with no prefix or tour assumption. -/
theorem record_bits (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (s : altKimi.Source L p x) :
    ((D11.demands L p x s.v s.recd).map fun z => (spelling L p x z.1).length).sum ≤
      windowCost s.v s.recd + allocation rate s := by
  classical
  let f := fun a : Probe x.V => (spelling L p x a).length
  refine le_trans (demand_bound s.v s.recd f (fun I q => 3 * rowPrice rate L I q)
    (baseBits d 2) ?_ ?_) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · intro i
    unfold active
    split
    · exact two _ rfl
    · exact Nat.zero_le _
  intro I hi q hq
  obtain ⟨h,_,hc⟩ := row_size (x := x) L s.v I.recd q
  refine (sum_bound _ _ _ ?_).trans ((Nat.mul_le_mul_right _ h).trans (row_room L I.recd q))
  intro c hm
  unfold active
  split
  · rename_i hb
    have ha : c.test ∈ D11.probes L p x :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨s.v,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,s.live⟩),List.mem_flatMap.mpr
          ⟨s.recd,s.mem,List.mem_map.mpr ⟨c,List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨I,hi,List.mem_flatMap.mpr ⟨q,hq,hm⟩⟩),rfl⟩⟩⟩),hb⟩
    have hl : testLevel L p x c.test ≤ extent L I.recd q := by
      refine (level_row s.live s.mem hi hq hm).trans ?_
      rw [hc c hm]
      unfold extent
      omega
    dsimp only [f]
    rw [length_eq,hc c hm]
    exact Nat.add_le_add_right (Nat.add_le_add_left (rank_digits hR hg hδ ha hl) _) _
  · exact Nat.zero_le _

end ByPrice
end CritFPTAS.CA1V2J.P22.K.B1.CX
end
