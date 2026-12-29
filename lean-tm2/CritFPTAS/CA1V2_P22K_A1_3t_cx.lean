import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22_alt_kimi_Transport
import CritFPTAS.CA1V2_P7_Decode

/-!
# CA-1 v2, P22K-A1.3t. The time order test implicit in the role bits

Before the sign fix the record stored a cycle sign at a physical vertex but
selected the sign by time, and `CX.matching_nil_of_swap` ruled out every matching
target record for a reversed two-row cycle (scratch ca1v2-P22A13tcx/Refute.lean).
The staged sign fix (staged/p22-swap-fix, reports/P22K-signfix.md) selects the
sign by output dart; the time-order lemmas are removed below.

`CX.injectT_full` proves both injections for full observations. The conditional
assembly at the end isolates forward existence and pairing for the remaining
distinct realizing words. Neither obligation is assumed in the other.

Sources include packets.md:37–44, cover.md:50, CA1V2_D4.lean:617,675 and
CA1V2_D11.lean:342.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
namespace CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open D10 (Trial Code)
open D5 (Bits)
open private P7.read_fields from CritFPTAS.CA1V2_P7_Decode
open private P16.altAgy.W2.tour_chain P16.altAgy.W2.tour_length_le_of_nodup
  from CritFPTAS.CA1V2_P16_alt_agy_W2Decor

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d t m : ℕ}

/-! ## Recovering the lists of role tapes, one per physical vertex -/

private def ownerData (I : CA2.Part d t) : Bits :=
  let k := I.recd.base
  D5.fields [I.cost,k.tmark-k.first,k.last-k.tmark] ++ D5.vector I.roles

private theorem owner_prefix {c c' : List (CA2.Part d t)} (hl : c.length = c'.length)
    {a b : Bits} (he : c.flatMap ownerData ++ a = c'.flatMap ownerData ++ b) :
    c.map CA2.Part.roles = c'.map CA2.Part.roles ∧ a = b := by
  induction c generalizing c' with
  | nil => cases c' <;> simp_all
  | cons I c ih =>
    cases c' with
    | nil => contradiction
    | cons J c' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.flatMap_cons, ownerData, List.append_assoc] at he
      obtain ⟨_,he⟩ := P7.read_fields (by rfl) he
      obtain ⟨hr,he⟩ := P7.read_vector he
      obtain ⟨ht,hab⟩ := ih hl he
      exact ⟨by rw [List.map_cons, List.map_cons, hr, ht],hab⟩

private def rowData (s : Bits) := D5.tally s.length ++ s

private theorem skip_rows {r r' : List Bits} (hl : r.length = r'.length)
    {a b : Bits} (he : r.flatMap rowData ++ a = r'.flatMap rowData ++ b) : a = b := by
  induction r generalizing r' with
  | nil => cases r' <;> simp_all
  | cons u r ih =>
    cases r' with
    | nil => contradiction
    | cons v r' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.flatMap_cons, rowData, List.append_assoc] at he
      obtain ⟨hlen,he⟩ := tally_prefix _ _ _ _ he
      apply ih hl
      have e := congrArg (List.drop u.length) he
      rw [List.drop_left, hlen, List.drop_left] at e
      exact e

private theorem payload_prefix {c c' : List (CA2.Part d t)} {r r' : List Bits}
    {n n' : ℕ} {a b : Bits}
    (he : (D5.fields [c.length,r.length,n] ++ c.flatMap ownerData ++ r.flatMap rowData) ++ a =
      (D5.fields [c'.length,r'.length,n'] ++ c'.flatMap ownerData ++ r'.flatMap rowData) ++ b) :
    c.map CA2.Part.roles = c'.map CA2.Part.roles ∧ a = b := by
  simp only [List.append_assoc] at he
  obtain ⟨h,he⟩ := P7.read_fields (by rfl) he
  simp only [List.cons.injEq] at h
  obtain ⟨ho,he⟩ := owner_prefix h.1 he
  exact ⟨ho,skip_rows h.2.1 he⟩

variable {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t} {g : D11.Context x}
  {s : Code d} {q r : D11.Record L p x}

def site (x : Instc d) (v : Word d x.t) (I : CA2.Part d x.t) :=
  D6.vertex x v I.recd.base.tmark

def owners (x : Instc d) (v : Word d x.t) (c : D11.Parts x) (u : x.V) :=
  c.filter fun I => site x v I == u

private theorem decode_roles {vs : List x.V} {c c' : D11.Parts x}
    (he : vs.flatMap (D11.details x v c) = vs.flatMap (D11.details x w c')) :
    ∀ u ∈ vs, (owners x v c u).map CA2.Part.roles = (owners x w c' u).map CA2.Part.roles := by
  induction vs with
  | nil => simp
  | cons z vs ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at he
    unfold D11.details at he
    obtain ⟨hz,ht⟩ := payload_prefix he
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hz
    · exact ih ht u hu

/-! ## Geometry and the role bit in actual placements -/

def matrixRows (c : List (CA2.Part d t)) : List (D4.Inc d) :=
  (c.flatMap fun I => D4.rows I.recd).filter fun y => y.1.ch == .mat

private theorem wall_mark (R : ℕ) (h : CA2.Replay d t) (a : Fin d)
    (hk : (D4.skeleton R h a).tkind = .wall) :
    (D4.skeleton R h a).tmark = (D4.skeleton R h a).term.s := by
  change D4.kind (D4.terminal h) = .wall at hk
  change D4.mark (D4.terminal h) = (D4.termRec R h.src (D4.terminal h)).s
  cases e : D4.terminal h with
  | ob => rfl
  | wd u =>
    rw [e] at hk
    cases hu : u.st <;> simp [D4.kind,kindOf,hu,D4.mark,WSt.cdPiv,D4.termRec] at hk ⊢

private theorem emitted {c : D11.Parts x} (hc : c ∈ D8.placements L p x v)
    {I : CA2.Part d x.t} (hI : I ∈ c) :
    I.roles = D4.roles I.hist I.recd (matrixRows c) ∧
      (I.recd.base.tkind = .wall → I.recd.base.tmark = I.recd.base.term.s) ∧
      D4.cyclesOK (matrixRows c) := by
  classical
  have hcomp := of_decide_eq_true (List.mem_filter.mp hc).2
  have hd := (hcomp.resolve_left (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hw,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · rename_i hcy
    have eq := Option.some.inj he
    rw [← eq] at hI ⊢
    have hm : matrixRows (wired.map (D4.emit L x v (D4.matrix wired))) = D4.matrix wired := by
      rw [matrixRows,List.flatMap_map]
      rfl
    rw [hm]
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hI
    refine ⟨rfl,?_,hcy⟩
    obtain ⟨G,hG,hFG⟩ := P7.component_mem hw hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hFG
    obtain ⟨h,_,hg⟩ := P7.component_mem hfs hG
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hg
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp ha
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    exact wall_mark p.R h a
  · contradiction

private theorem in_pad (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : D11.Parts x} (hc : c ∈ D8.placements L p x v)
    {I : CA2.Part d x.t} (hI : I ∈ c) : P16.altAgy.W2.InPad L I := by
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸ hc :
    c ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  exact P16.altAgy.W2.inPad_of_placed hr hg
    (show (z.1,c) ∈ P21.Occurrence.placed L p x v by rw [← hzc]; exact hz) hI

theorem mark_le (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : D11.Parts x} (hc : c ∈ D8.placements L p x v)
    {I : CA2.Part d x.t} (hI : I ∈ c) : I.recd.base.tmark ≤ x.t := by
  obtain ⟨hf,ho⟩ := (P7.valid_of_placement L p x v hc (List.ne_nil_of_mem hI)).1 I hI
  by_cases hk : I.recd.base.tkind = .wall
  · rw [(emitted hc hI).2.1 hk]
    have hwall : Adv.WallSlice4 L.block (permanents x.P v) I.recd := by
      simpa only [if_pos hk] using ho.2
    exact hwall.1.trans (hf.last_le (by omega))
  · have hs := (suppOK4_iff_of_ne_wall hk).mp hf.2.2.2.2.2.2.2.1
    have hm := (in_pad hr hg hc hI).marks_sub _ (mem_insert_self _ _)
    exact Nat.lt_succ_iff.mp (mem_range.mp (hs (mem_union_left _ (mem_union_left _ hm))))

theorem owner_required (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hq : q ∈ D11.records L p x v)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) : site x v I ∈ D11.required L p x v q.parts q.neg := by
  have hm := mark_le hr hg (placement_of_records L p x hq) hI
  apply Contour.core_mem p x L v q.parts q.neg _ hm
  refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,hI,mem_toList.mpr ?_⟩))
  exact mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ (mem_insert_self _ _),
    mem_range.mpr (Nat.lt_succ_of_le hm)⟩)

/-- A matching report determines all the role tapes at each owner, including the parity bits. -/
theorem transfer_roles (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hv : x.P.live v) (hw : x.P.live w)
    (hq : q ∈ D11.matching L p x v g s) (hr' : r ∈ D11.matching L p x w g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) :
    ∃ J ∈ r.parts, site x w J = site x v I ∧ J.roles = I.roles := by
  obtain ⟨a,ha,he⟩ := altKimi.matching_details L p x hv hw hq hr'
  have hu := owner_required hr hg (records_of_matching L p x hq) hI
  have hsub := (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem ha)).2).2.1
  have hz := List.mem_dedup.mpr (List.mem_toFinset.mp
    (hsub (mem_union_left _ (mem_union_left _ hu))))
  have hm : I.roles ∈ (owners x v q.parts (site x v I)).map CA2.Part.roles :=
    List.mem_map.mpr ⟨I,List.mem_filter.mpr ⟨hI,beq_self_eq_true _⟩,rfl⟩
  rw [decode_roles he _ hz] at hm
  obtain ⟨J,hJ,hrJ⟩ := List.mem_map.mp hm
  exact ⟨J,(List.mem_filter.mp hJ).1,eq_of_beq (List.mem_filter.mp hJ).2,hrJ⟩

/-- The role tape of a P part with just one incidence and an assigned minus sign. -/
def negativeP (I : CA2.Part d t) : Prop :=
  ∃ a b c j l : ℕ, I.roles = [a,b,c,2,j,l,1]

private theorem single_of_negative {I : CA2.Part d t} {rs : List (D4.Inc d)}
    (h : I.roles = D4.roles I.hist I.recd rs) (hn : negativeP I) :
    ∃ a, D4.rows I.recd = [a] ∧ D4.parity rs a = true := by
  obtain ⟨a,b,c,j,l,he⟩ := hn
  rw [h] at he
  unfold D4.roles at he
  cases ht : D4.terminal I.hist with
  | ob => simp [ht] at he
  | wd u =>
    have hbad (hh : (D4.rows I.recd).map (fun q => (D4.parity rs q).toNat) =
        [2,j,l,1]) : False := by
      obtain ⟨q,_,hq⟩ := List.mem_map.mp (hh.symm ▸ (show 2 ∈ [2,j,l,1] by simp) :
        2 ∈ (D4.rows I.recd).map (fun q => (D4.parity rs q).toNat))
      cases hq' : D4.parity rs q <;> simp [hq'] at hq
    cases hu : u.st <;> simp [ht,hu,D4.sideCode] at he
    all_goals try exact (hbad he.2.2.2).elim
    obtain ⟨y,z,hh,hp⟩ := he.2.2.2.2.2
    exact ⟨(y,z),hh,hp⟩

/-! The time-order lemmas `parity_larger`, `later_owner`, `LaterAt`, `laterAt_of_matching`,
`matching_nil_of_last`, `parity_pair`, `Swap`, `no_laterAt_of_swap` and `matching_nil_of_swap`
stood here. They describe the identifier comparator of `D4.parity` before the sign fix
(`staged/p22-swap-fix`, reports/P22K-signfix.md) and are false for the physical comparator,
which keeps the minus of a two-cycle on the least output dart in every word
(`P22.K.SignFix.physical_rule_agrees`, `P22.K.SignFix.parityP_transport`). -/

open D11 (path sites atSite)

/-! ## A candidate repair of the comparator, leaving D4 unchanged

Replace the two rid projections in the comparison inside D4.parity by output.
The two other uses of the identifier in the call to D4.tour stay as they are.
-/

def output (q : D4.Inc d) : WithBot ℕ := q.1.matIO.map Prod.fst

theorem output_twin {k : ℕ} {I J : CA2.Part d t} (ht : JetTwin k I J) :
    (D4.rows J.recd).map output = (D4.rows I.recd).map output := by
  have e := congrArg (fun R : IRec2 d => (D4.rows R).map output) ht.recd
  simp only [rows_core,rows_shift,List.map_map] at e
  exact e

def dartMinus (cyc : List (D4.Inc d)) (a : D4.Inc d) : Bool :=
  decide (cyc.length % 2 = 0) && cyc.all fun b => decide (output a ≤ output b)

/-- Permuting or retiming a cycle does not affect the proposed sign at a fixed output. -/
theorem dartMinus_perm {cyc cyc' : List (D4.Inc d)} {a a' : D4.Inc d}
    (hc : (cyc.map output).Perm (cyc'.map output)) (ha : output a = output a') :
    dartMinus cyc a = dartMinus cyc' a' := by
  have hl : cyc.length = cyc'.length := by simpa using hc.length_eq
  simp only [dartMinus,hl,ha]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h y hy
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (hc.mem_iff.mpr (List.mem_map_of_mem hy))
    exact e ▸ h z hz
  · intro h y hy
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (hc.mem_iff.mp (List.mem_map_of_mem hy))
    exact e ▸ h z hz

/-- The new comparison still assigns exactly one minus per even cycle. Distinct
outputs are required only within that cycle, as in the frozen cycle check. -/
theorem dartMinus_unique {rs cyc : List (D4.Inc d)} {a : D4.Inc d}
    (hc : D4.cyclesOK rs) (ha : a ∈ rs)
    (ht : D4.tour rs a.2.rid rs.length a.2.rid = some cyc) (he : cyc.length % 2 = 0) :
    ∃! b, b ∈ cyc ∧ dartMinus cyc b = true := by
  classical
  obtain ⟨ys,hy,h2,hn⟩ := hc.2.2 a ha
  rw [ht, Option.some.injEq] at hy
  subst ys
  change (cyc.map output).Nodup at hn
  have hi := (List.nodup_map_iff_inj_on (hn.of_map _)).mp hn
  have hne : cyc.toFinset.Nonempty :=
    ⟨_,List.mem_toFinset.mpr (List.getElem_mem (show 0 < cyc.length by omega))⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ output hne
  simp only [List.mem_toFinset] at hb hmin
  simp only [dartMinus,he,decide_true,Bool.true_and,List.all_eq_true,decide_eq_true_eq]
  exact ⟨b,⟨hb,hmin⟩,fun c h => hi c h.1 b hb (le_antisymm (h.2 b hb) (hmin c h.1))⟩

/-! ## When can the verdict miss this comparison?

If the paths visit the same set and the first remote past hit for each row
occurs at the same radius, all absence tests pass. It is sufficient that a
common earlier vertex already occurs there and that the smaller ball misses
the entire path outside the observed window. This criterion makes no assumption
about the past order of the two matrix rows. -/

/-- A remote point of the common past shields a row at the first possible radius. -/
def commonPast (x : Instc d) (v w : Word d x.t) (i H : ℕ) : Prop :=
  let A := fun u => sites x u (range (atSite x u (D6.vertex x v i)))
  ∃ (k : ℕ) (z : x.V), Disjoint (Dictionary.far x v i H k) (path x v) ∧
    z ∈ Dictionary.far x v i H (k+1) ∧ z ∈ A v ∧ z ∈ A w

private theorem past_sub (x : Instc d) (v : Word d x.t) (z : x.V) :
    sites x v (range (atSite x v z)) ⊆ path x v := by
  apply image_mono
  apply range_mono
  unfold atSite
  cases h : (List.range (x.t+1)).find? (fun i => D6.vertex x v i == z) with
  | none => exact le_rfl
  | some i => exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le

private theorem past_iff (hp : path x v = path x w) (i H : ℕ)
    (hc : commonPast x v w i H) (r : ℕ) :
    Disjoint (Dictionary.far x v i H r)
      (sites x v (range (atSite x v (D6.vertex x v i)))) ↔
    Disjoint (Dictionary.far x v i H r)
      (sites x w (range (atSite x w (D6.vertex x v i)))) := by
  obtain ⟨k,z,hd,hz,hv,hw⟩ := hc
  rcases le_or_gt r k with h | h
  · have he := hd.mono_left (Dictionary.far_mono x v i H h)
    refine iff_of_true (he.mono_right (past_sub x v _)) ?_
    rw [hp] at he
    exact he.mono_right (past_sub x w _)
  · have hm := Dictionary.far_mono x v i H h hz
    exact iff_of_false (fun hd => disjoint_left.mp hd hm hv)
      (fun hd => disjoint_left.mp hd hm hw)

theorem verdict_of_commonPast (hp : path x v = path x w)
    (hc : ∀ I ∈ q.parts, ∀ a ∈ D4.rows I.recd,
      commonPast x v w a.1.pos (D11.reach L I.recd a.1)) :
    Dictionary.verdict L p x w v q ≠ 0 := by
  apply (Dictionary.verdict_iff L p x w v q).mpr
  intro c h
  by_cases he : c.test.full = true
  · simp [D11.absent,he,hp]
  rcases List.mem_append.mp h with hs | hr
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    exact (he rfl).elim
  obtain ⟨I,hI,hi⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hi
  rcases List.mem_append.mp hh with hcap | hchange
  · split at hcap
    · contradiction
    rw [Dictionary.capClaims_eq] at hcap
    rcases List.mem_append.mp hcap with hfull | hprev
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hfull
      exact (he rfl).elim
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hprev
    exact decide_eq_decide.mpr (past_iff hp _ _ (hc I hI a ha) r)
  · unfold D11.changeClaims at hchange
    split at hchange
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hchange
      exact (he rfl).elim
    · contradiction

open SC.Phi.N.lemmaB_inj_aux

/-! ## The positive case of full observations -/

private theorem src_zero (pin : Bool) (f : D2.Transitions t) (e : Fin t → D2.Ends)
    (r : D2.Sides d t) (C : Finset (Fin t)) :
    srcShift 0 (D2.source pin f e r C) = D2.source pin f e r C := by
  have hcode : codeShift 0 = id := by
    funext n
    match n with
    | 0 | 1 | _ + 2 => rfl
  have hend : ends (D2.source pin f e r C) = e := by
    funext i
    simp [ends,D2.source,D2.branch]
  have hr : D2.row (D2.source pin f e r C) = r := funext (D2.row_source pin f e r C)
  have hre {α : Type} (u : α) (a : Fin t → α) : reindex 0 u a = a := by
    funext i
    simp [reindex]
  have hc : (univ.filter fun i => decide (i ∈ C) = true) = C := by ext; simp
  unfold srcShift
  rw [hend,hr,hcode,hre,hre,hre]
  simp only [Option.map_id_fun,id_eq]
  congr 1

private theorem src_zero_of_record (hq : q ∈ D11.records L p x v) {I : CA2.Part d x.t}
    (hI : I ∈ q.parts) : srcShift 0 I.hist.src = I.hist.src := by
  have hc := placement_of_records L p x hq
  obtain ⟨z,hz,he⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸ hc :
    q.parts ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  have hm : I.hist ∈ z.2.map CA2.Part.hist := by rw [he]; exact List.mem_map_of_mem hI
  obtain ⟨⟨hidx,hsp⟩,_⟩ := (P21.Occurrence.placed_mem L p x v).mp hz
  obtain ⟨bs,_,hl⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x v) hidx hsp
  rw [show z.2.map CA2.Part.hist = _ from hl] at hm
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hm
  rw [← hb]
  exact src_zero ..

private theorem recd_zero (R : IRec2 d) : recdShift 0 R = R := by
  have hpair : pairShift 0 = id := funext fun c => Nat.pair_unpair c
  have hrow : rowShift 0 = id := by
    funext r
    simp [rowShift,hpair]
  have ho : outShift 0 = id := by funext a; cases a <;> rfl
  have hn : nameShift (d := d) 0 = id := by funext a; rfl
  have hr : rxShift (d := d) 0 = id := by
    funext a
    simp [rxShift,ho,hn]
  have hs : shR (d := d) 0 = id := funext shR_zero
  simp [recdShift,irecShift,hrow,hr,hs]

theorem twin_self (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (hq : q ∈ D11.records L p x v) {I : CA2.Part d x.t} (hI : I ∈ q.parts) :
    TwinPair Q L p x v v I I := by
  have hf := wf4_of_records L p x hg hq hI
  refine ⟨Or.inl ⟨0,⟨_,le_trans hf.2.2.1 (hf.last_le hg),by simp,rfl⟩,?_⟩,fun _ => Iff.rfl⟩
  refine ⟨(src_zero_of_record hq hI).symm,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · simp [show shI (d := d) 0 = id from funext shI_zero]
  · simp [show spanShift 0 = id by funext z; rfl]
  · simp
  · exact List.forall₂_same.mpr fun _ _ => ⟨rfl,rfl,by
      simp [show entryShift 0 = id by funext z; rfl]⟩
  · rw [recd_zero]

theorem injectT_self (Q : Quadrature d m) (hg : 1 ≤ L.block.g) :
    InjectT Q L p x v v g s := by
  refine ⟨id,Function.injective_id,fun i => ⟨_,List.Perm.refl _,?_⟩⟩
  exact List.forall₂_same.mpr fun I hI => twin_self Q hg
    (records_of_matching L p x (List.get_mem _ i)) hI

theorem injectT_full (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) {n : ℕ} {hn : n ≤ x.t}
    (hs : D11.pieces s = [s])
    (hq : q ∈ D11.matching L p x v (Reports.snap x w n hn s) s)
    (hf : D11.required L p x v q.parts q.neg = D11.path x v) :
    InjectT Q L p x v w (Reports.snap x w n hn s) s ∧
      InjectT Q L p x w v (Reports.snap x w n hn s) s := by
  have ha := Dictionary.agrees_of_match L p x w v hw hv n hn s s (by simp [hs]) q hq
  rw [hf] at ha
  have h := Dictionary.full_unique x w v hw hv ha
  subst v
  exact ⟨injectT_self Q hg,injectT_self Q hg⟩

end CX

open Finset AH ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## Separating existence from pairing

The restricted pairing obligation applies to two distinct realizing words on a
path too long for the margin to cover automatically. The assembly also uses the
existing forward obligation. This also identifies where any repair of
the role bit has to act, since the forward obligation makes no reference to twins.
-/

def A1_3tCommon : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v → v ≠ w → (plan hd Q ε h).block.g + 2 < x.t →
      D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s ≠ [] →
      D11.matching (plan hd Q ε h) p x w (Reports.snap x w n hn s) s ≠ [] →
      InjectT Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s ∧
        InjectT Q (plan hd Q ε h) p x w v (Reports.snap x w n hn s) s

theorem forward_of_a1_3t (h3 : A1_3t) : PieceA1b := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv q hq hne
  obtain ⟨τ,_⟩ := (h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne⟩).1
  obtain ⟨i,_⟩ := List.mem_iff_get.mp hq
  exact List.ne_nil_of_mem (List.get_mem _ (τ i))

theorem common_of_a1_3t (h3 : A1_3t) : A1_3tCommon := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv _ _ hvm hwm
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hvm
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hwm
  have he := Dictionary.same_of_matching (plan hd Q ε h) p x w v hw hv _ s r q hr hq
  have hvq : Dictionary.verdict (plan hd Q ε h) p x w v q = 1 :=
    Dictionary.Same.resolve _ p x w v he
  exact h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv
    ⟨q,hq,by rw [hvq]; exact one_ne_zero⟩

/-- Conditional assembly of the two structural obligations. -/
theorem a1_3t_proof_cx (hf : PieceA1b) (ht : A1_3tCommon) : A1_3t := by
  rintro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne⟩
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  by_cases he : v = w
  · subst v
    exact ⟨CX.injectT_self Q hg,CX.injectT_self Q hg⟩
  rcases le_or_gt x.t ((plan hd Q ε h).block.g + 2) with hshort | hlong
  · exact CX.injectT_full Q hg hw hv hp hq
      (Dictionary.short_required _ p x v hg hv hshort q (records_of_matching _ p x hq))
  exact ht hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv he hlong
    (List.ne_nil_of_mem hq) (hf hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv q hq hne)

theorem a1_3t_iff : A1_3t ↔ PieceA1b ∧ A1_3tCommon :=
  ⟨fun h => ⟨forward_of_a1_3t h,common_of_a1_3t h⟩,fun h => a1_3t_proof_cx h.1 h.2⟩

theorem transplant_of_common (h1 : A1_1) (hR : FacReplay) (hW : FacRows)
    (hf : PieceA1b) (ht : A1_3tCommon) : PieceA1' :=
  transplant_of_rest h1 hR hW (a1_3t_proof_cx hf ht)

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
