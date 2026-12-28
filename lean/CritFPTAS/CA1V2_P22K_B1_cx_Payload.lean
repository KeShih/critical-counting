import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22_alt_kimi_B1
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4
import CritFPTAS.CA1V2_P7K_S1_1b_Geo
import CritFPTAS.CA1V2_P22_Dictionary

/-!
# P22K B1. The unary payload of an occurrence

Use P25's stretch telescoping and header estimates on the actual wired rows.
For the extra U4 field in D11 the corresponding gap is charged a second
time by summing over links. Both row copies and all owner bits are paid.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
open P7K.S3w P25.altAgy.RowsZ4Bounds
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape.first P5.Shape.last P5.Shape.mark P5.terminal_local
  P5.pad_cost P5.site_price P5.radius from CritFPTAS.CA1V2_P5
open private P25.altAgy.RowsZ4.StretchOK P25.altAgy.RowsZ4.group_stretchOK
  P25.altAgy.RowsZ4.front_product_sums P25.altAgy.RowsZ4.back_rows_good
  P25.altAgy.RowsZ4.telescope_links_sum P25.altAgy.RowsZ4.wired_preserves_rows
  P25.altAgy.RowsZ4.row_project_eq from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t}

namespace Payload

-- These expressions are definitionally the fields used in detailCost.
private def owner (I : Part d x.t) :=
  let k := I.recd.base
  D5.fields [I.cost,k.tmark-k.first,k.last-k.tmark] ++ D5.vector I.roles

private def header (x : Instc d) (J : IRec2 d) (q : D4.Inc d) :=
  D5.header x J q ++ D11.termBits q.1.term

private theorem sum_bound {α : Type} (l : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  have hh := List.sum_le_card_nsmul (l.map f) b (by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact h a ha)
  simpa only [List.length_map,smul_eq_mul] using hh


private def gap : CTerm → ℕ
  | .u4E g _ => g
  | _ => 0

private theorem gap_terms {s : Fin d} {b : Bool} {g : ℕ} {t a : RowD}
    (ha : a.term = .static) (h : t ∈ D4.terms L x w s b g a) : gap t.term ≤ g := by
  simp only [D4.terms,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl|h|⟨k,_,rfl⟩
  · simp [ha,gap]
  · cases hc : a.ch <;> simp only [hc,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_cons,List.not_mem_nil,or_false] at h
    · rcases h with h|⟨j,_,h⟩
      · split at h <;> simp_all [gap]
      · rcases h with rfl|rfl <;> simp [gap]
    · obtain ⟨_,_,rfl⟩ := h; exact le_rfl
    all_goals rcases h with rfl|⟨_,_,rfl⟩ <;> simp [gap]
  · simp [gap]

private theorem gap_atSlot {q : D4.Inc d} {i j : ℕ} {s : Fin d} {n : Option (TieName d)}
    (h : q ∈ D4.atSlot L x w i j n s) : gap q.1.term = 0 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
  have hs : a.term = .static := by
    rcases List.mem_cons.mp ha with rfl|ha
    · rfl
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rfl
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rfl
    obtain ⟨⟨_,_⟩,_,ha⟩ := List.mem_filterMap.mp ha
    dsimp only at ha
    split at ha <;> cases ha
    rfl
  refine Nat.eq_zero_of_le_zero (gap_terms ?_ ht)
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hs
  split at hv
  · obtain ⟨_,_,hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> exact hs
  · contradiction

private theorem front_gap {front : List (D4.Inc d)} {js : List D2.Span}
    (h : front ∈ D4.product (js.map (D4.stopped L x w))) :
    (front.map fun q => gap q.1.term).sum ≤ (js.map fun ij => ij.2 - ij.1).sum := by
  have hh := product_map_iff.mp h
  clear h
  induction hh with
  | nil => exact le_rfl
  | cons h _ ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    unfold D4.stopped at h
    dsimp only at h
    split at h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact gap_terms rfl ha
    · contradiction

private theorem term_le (a : RowD) :
    (D11.termBits a.term).length ≤ a.kappa + gap a.term + 9 := by
  cases h : a.term <;> simp [D11.termBits,RowD.kappa,h,gap,altKimi.fields_length,D5.tally] <;> omega

private def row (L : Plan d) (x : Instc d) (w : Word d x.t) (J : IRec2 d) (q : D4.Inc d) :=
  2 * (header x J q).length + 2 +
    (2 * (D5.address x J q (D5.window L x w J.base q.1) []).2.length + 4)

private def scale (J : IRec2 d) (q : D4.Inc d) :=
  (D5.extents J.base q.1).1 + (D5.extents J.base q.1).2 +
    (if q.1.ch = .stop then D5.stopGap J.base q.1.pos else 0) +
    gap q.1.term + (D5.vector (D5.own J q)).length

private theorem row_arith (d k buf l r stop n own head term win : ℕ)
    (ht : term ≤ k+n+9)
    (hh : head ≤ (2*d+8)*k+9*d+46+l+r+stop+own)
    (hw : win ≤ (d+3)*(l+r+4*k+2*buf+12)+4) :
    2*(head+term)+2+(2*(head+win+0)+4) ≤
      256*(d+2)*(1+buf+k+(l+r+stop+n+own)) := by
  ring_nf at hh hw ⊢
  omega

private theorem row_le (L : Plan d) (w : Word d x.t) (J : IRec2 d) {q : D4.Inc d}
    (h : GoodRow q) (ht : q.1.pos ≤ x.t) :
    row L x w J q ≤ 256 * (d+2) * ((1 + L.block.Bbuf) + q.1.kappa + scale J q) := by
  have ht' := term_le q.1
  have hh := header_length_le x J h
  have hw := window_length_le L x w J h ht
  simp only [row,header,List.length_append,D5.address,List.length_map,List.length_nil,scale]
  exact row_arith _ _ _ _ _ _ _ _ _ _ _ ht' hh hw


private def role (f : ℕ) : Item d → Tape
  | .wd u =>
    match u.st with
    | .CO a b => [1] ++ D4.sideCode f a ++ D4.sideCode f b
    | .CP a => [2] ++ D4.sideCode f a
    | .CD i => [3,i-f]
    | _ => []
  | .ob .. => [0]

private theorem role_le (f : ℕ) (y : Item d)
    (hp : ∀ u, y = .wd u → u.s ≤ u.e ∧ u.StPos) :
    2 * (role f y).length + (role f y).sum ≤ 14 + 2 * (y.hi - f) + 2*d := by
  cases y with
  | ob => simp [role]; omega
  | wd u =>
    have hs := (hp u rfl).2
    change _ ≤ 14 + 2 * (u.e - f) + 2*d
    unfold WWord.StPos at hs
    cases he : u.st <;> simp [role,he,D4.sideCode] at hs ⊢
    all_goals omega

private theorem owner_le {I : Part d x.t} {B : D4.Block d}
    (hs : P25.altAgy.RowsZ4.StretchOK B) (hlo : B.span.1 ≤ B.terminal.lo)
    (hf : I.recd.base.first = B.span.1) (hl : I.recd.base.last = B.span.2)
    (hm : I.recd.base.tmark = D4.mark B.terminal)
    (ha : I.recd.base.term.s = B.terminal.lo) (hb : I.recd.base.term.e = B.terminal.hi)
    (ht : D4.terminal I.hist = B.terminal)
    (rs : List (D4.Inc d)) (hr : I.roles = D4.roles I.hist I.recd rs)
    (hrec : I.receive = D4.receipts I.recd) :
    1 + (owner (x := x) I).length + I.receive.length ≤
      I.cost + 26 + 2*d + 7 * P25.Volume.spanUnits B.span + 4 * (D4.rows I.recd).length := by
  let parity := fun q => (D4.parity rs q).toNat
  have hps := sum_bound (D4.rows I.recd) parity 1 fun q _ => by
    dsimp only [parity]; cases D4.parity rs q <;> decide
  have hrc : I.receive.length ≤ (D4.rows I.recd).length := by
    rw [hrec,D4.receipts]
    exact List.length_filterMap_le _ _
  have hroles : I.roles = [B.terminal.lo - B.span.1, D4.mark B.terminal - B.span.1,
      B.terminal.hi - B.span.1] ++ role B.span.1 B.terminal ++ (D4.rows I.recd).map parity := by
    rw [hr,D4.roles]
    simp only [hf,ht,ha,hm,hb]
    cases B.terminal <;> rfl
  have hh := role_le B.span.1 B.terminal hs.2.2.1
  have ht1 := hs.2.2.2
  have ht2 : B.span.2 = B.terminal.hi := rfl
  simp only [owner,List.length_append,vector_length,altKimi.fields_length,hroles,
    List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil,List.length_map,hf,hl,hm,P25.Volume.spanUnits]
  omega

private def extras (I : Part d x.t) :=
  1 + (owner (x := x) I).length + I.receive.length

private def payload (L : Plan d) (x : Instc d) (w : Word d x.t) (I : Part d x.t) :=
  extras (x := x) I + ((D4.rows I.recd).map (row L x w I.recd)).sum

private theorem budget (d B site c n e t : ℕ) (hc : 1 ≤ c) (hn : n ≤ c)
    (he : e ≤ c + 26 + 2*d + 7 * (site*c) + 4*n)
    (ht : t ≤ 256 * (d+2) * ((1+B)*n + c + (16*(site*c)+c+n+38+site*c))) :
    e+t ≤ 256 * (d+2) * (64 * (site+B+1)) * c := by
  have h1 := Nat.mul_le_mul_left (1+B) hn
  have h2 := Nat.mul_le_mul_left (256*(d+2)) (show
      (1+B)*n+c+(16*(site*c)+c+n+38+site*c) ≤ (B+17*site+42)*c by nlinarith)
  have h3 := Nat.mul_le_mul_left d hc
  nlinarith only [he,ht,h2,h3,hc,hn,Nat.zero_le (d*site*c),Nat.zero_le (site*c)]

section Recorded
open P25 P25.altAgy.RowsZ4 SC.Proj SCShort
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

-- Frame decomposition and the bounds through hK_le are adapted from
-- P25.altAgy.RowsZ4.rows_of_bump_bounds. Here there is no variation
-- measure or bump premise, and the reading word is w throughout.
private theorem payload_le (hr : 1 ≤ p.R) (w : Word d x.t) (c : List (Part d x.t))
    (hc : c ∈ recorded L₀ p x w) (I : Part d x.t) (hI : I ∈ c) :
    payload L₀ x w I ≤ 256 * (d+2) * (64 * ((L₀).site + (L₀).block.Bbuf + 1)) * I.cost := by
  classical
  have hpos := Dictionary.row_pos L₀ p x w hr
  have hmem := hI
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε); unfold D0.gap; omega
  -- Unpack `c ∈ recorded L₀ p x w` and `I ∈ c` to get the full frame & wiring decomposition.
  have hm := ((D9.mem_recorded L₀ p x w c).mp hc).1
  obtain ⟨hc', _⟩ := List.mem_filter.mp hm
  obtain ⟨a, ha, hc_sp⟩ := List.mem_flatMap.mp hc'
  unfold split at hc_sp
  split at hc_sp
  · simp at hc_sp
  split at hc_sp
  · simp at hc_sp; simp [hc_sp] at hI
  obtain ⟨bs, hbs, hm_bs⟩ := List.mem_flatMap.mp hc_sp
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm_bs).1)
  obtain ⟨fs, hfs, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨wired, hwire, he⟩ := List.mem_filterMap.mp hv
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
    obtain ⟨F, hF, hG_wire⟩ := P5.in_product hwire hG
    obtain ⟨a', ha', hF_fr⟩ := P5.in_product hfs hF
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨vs, hvs_prod, rfl⟩ := List.mem_map.mp hG_wire
    have hshape := P5.shape_of_frame p x L₀ v a B vs (D4.matrix wired) hF_fr
    have ha' : a ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
    have hInv := (P3.layer_valid p x L₀ w hr hg ha').1
    have hP := P5.group_proper (P3.Barrier.all_gaps hInv.gap hInv.lohi) hInv.lohi
      (by simp [P5.Before]) bs hbs B hB
    have hSt := P25.altAgy.RowsZ4.group_stretchOK x hInv (List.Subset.refl a.work)
      (P3.Barrier.all_gaps hInv.gap hInv.lohi) List.Pairwise.nil
      (fun _ h => by cases h) (fun _ h => by cases h) bs hbs B hB
    obtain ⟨hcost_pos, hpad_le⟩ := P5.pad_cost p x L₀ w hr hg
      (P5.site_price d (D0.small hd ε)) ha' hP hshape
    have hspan_le : Volume.spanUnits B.span ≤ (L₀).site * (D4.emit L₀ x v (D4.matrix wired)
        { F with recd := D4.project F.recd.base vs }).cost := by
      refine le_trans ?_ hpad_le
      rw [IRec.pad, P5.Shape.first hshape, P5.Shape.last hshape, padIv, Nat.card_Icc]
      change B.span.2 + 1 - B.span.1 ≤ B.span.2 + (L₀).block.g - ell0 + 1 - (B.span.1 - ell0)
      unfold ell0; omega
    -- Decompose `F` into `front ++ back` from `D4.frames`.
    have hframe := hF_fr
    obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hF_fr
    obtain ⟨front, hfront, hF2⟩ := List.mem_flatMap.mp hF1
    obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF2
    set I0 := D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R a B) slot
    set Ipart := D4.emit L₀ x v (D4.matrix wired)
      { hist := D4.restrictTo (L₀).block.g p.R a B,
        recd := D4.project (D4.project I0 (front ++ back)).base vs }
    set Irec := Ipart.recd
    have hrows_eq : D4.rows Irec = vs := P25.altAgy.RowsZ4.row_project_eq (D4.project I0 (front ++ back)).base vs
    have hFrows_eq : D4.rows (D4.project I0 (front ++ back)) = front ++ back :=
      P25.altAgy.RowsZ4.row_project_eq I0 (front ++ back)
    rw [hFrows_eq] at hvs_prod
    obtain ⟨hvs_len, hvs_pres⟩ := P25.altAgy.RowsZ4.wired_preserves_rows x v hvs_prod
    have hstr_eq : D4.stretch (D4.restrictTo (L₀).block.g p.R a B) = B.stretch := by
      change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
      rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
    have hI0_str : I0.str = B.stretch.map WWord.toRec := by
      simp only [I0, D4.skeleton, hstr_eq]
    have hI0_piv : I0.strPiv = B.stretch.map fun u => u.st.cdPiv.getD 0 := by
      simp only [I0, D4.skeleton, hstr_eq]
    have hI0_tm : I0.tmark = D4.mark B.terminal := by
      simp only [I0, D4.skeleton, P5.terminal_local]
    have hI0_term : I0.term.s = B.terminal.lo ∧ I0.term.e = B.terminal.hi := by
      simp only [I0, D4.skeleton, P5.terminal_local]
      cases B.terminal <;> exact ⟨rfl, rfl⟩
    have hIrec_base : Irec.base.str = I0.str ∧ Irec.base.strPiv = I0.strPiv ∧
        Irec.base.tmark = I0.tmark ∧ Irec.base.term = I0.term := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hfgood, hf_gap, hf_l, hf_h⟩ := P25.altAgy.RowsZ4.front_product_sums hd Q ε h x I0 B.stretch (D4.mark B.terminal)
      hI0_str hI0_piv hI0_tm hSt.1
      (fun u hu => ⟨(hSt.2.1 u hu).1, (hSt.2.1 u hu).2.1, lt_of_lt_of_le (hSt.2.1 u hu).2.2 hSt.2.2.2.1⟩)
      v hfront
    obtain ⟨hblen, hbgood⟩ := P25.altAgy.RowsZ4.back_rows_good hd Q ε h p x hSt v slot hback
    -- Split `vs` into `vsF ++ vsB` matching `front` and `back`.
    set vsF := vs.take front.length
    set vsB := vs.drop front.length
    have hvs_split : vs = vsF ++ vsB := (List.take_append_drop front.length vs).symm
    have hvsF_len : vsF.length = front.length := by
      simp only [vsF, List.length_take, hvs_len, List.length_append]; omega
    have hvsB_len : vsB.length = back.length := by
      simp only [vsB, List.length_drop, hvs_len, List.length_append]; omega
    -- Every `q ∈ vs` is `GoodRow` and satisfies `q.2.nm.isSome → q.1.pos < x.t`.
    have hvs_good : ∀ (i : ℕ) (hi : i < vs.length),
        GoodRow (vs[i]'hi) ∧ ((vs[i]'hi).2.nm.isSome → (vs[i]'hi).1.pos < x.t) := by
      intro i hi
      obtain ⟨hpos, hch, hterm, halt, htraj, hrho, hqry, hslot, hsite, hlegs, hphase, hmat, hnm, hkap⟩ :=
        hvs_pres i hi
      have hsrc : GoodRow ((front ++ back)[i]'(by omega)) ∧
          (((front ++ back)[i]'(by omega)).2.nm.isSome → ((front ++ back)[i]'(by omega)).1.pos < x.t) := by
        by_cases hlt : i < front.length
        · have heq : (front ++ back)[i]'(by omega) = front[i]'hlt := List.getElem_append_left hlt
          rw [heq]
          have hf := hfgood _ (List.getElem_mem hlt)
          exact ⟨hf.1, by simp [hf.2.2]⟩
        · have hge : front.length ≤ i := Nat.not_lt.mp hlt
          have hi_b : i - front.length < back.length := by
            have : i < front.length + back.length := by rw [← List.length_append, ← hvs_len]; exact hi
            omega
          have heq : (front ++ back)[i]'(by omega) = back[i - front.length]'hi_b :=
            List.getElem_append_right hge
          rw [heq]
          have hb' := hbgood _ (List.getElem_mem hi_b)
          exact ⟨hb'.1, hb'.2.2.2.2⟩
      obtain ⟨⟨hl1, ht1, hvs1, hsl1, hrh1, hst1⟩, hlt1⟩ := hsrc
      refine ⟨⟨by rw [hlegs]; exact hl1, by unfold legsEdgeCount at ht1 ⊢; rw [htraj, hlegs]; exact ht1,
          fun leg hleg => by rw [hlegs] at hleg; rw [hkap]; exact hvs1 leg hleg,
          by rw [hslot]; exact hsl1, fun hne => by rw [hrho]; exact hrh1 (hterm ▸ hne),
          fun hst => by rw [hch] at hst; rw [hnm, hlegs, halt]; exact hst1 hst⟩,
        fun hsome => by rw [hpos]; exact hlt1 (hnm ▸ hsome)⟩
    -- Transfer `front` sums (`stopGap`, `extents`) to `vsF` via indexwise equality.
    have htm_span : D4.mark B.terminal - (B.stretch.head?.map (·.s)).getD (D4.mark B.terminal) ≤
        Volume.spanUnits B.span := by
      have hspan1 : B.span.1 = (B.stretch.head?.map (·.s)).getD B.terminal.lo := rfl
      have hspan2 : B.span.2 = B.terminal.hi := rfl
      have h1 : B.span.1 ≤ (B.stretch.head?.map (·.s)).getD (D4.mark B.terminal) := by
        rw [hspan1]; cases B.stretch <;> simp [hSt.2.2.2.1]
      have h2 := hSt.2.2.2.2
      unfold Volume.spanUnits; omega
    have hvsF_eq : ∀ (f : D4.Inc d → ℕ),
        (∀ q r : D4.Inc d, q.1.pos = r.1.pos → q.1.ch = r.1.ch → q.1.alt = r.1.alt → f q = f r) →
        vsF.map f = front.map f := by
      intro f hf
      refine List.ext_getElem (by simp [hvsF_len]) fun i hi _ => ?_
      simp only [List.length_map, hvsF_len] at hi
      simp only [List.getElem_map, vsF, List.getElem_take]
      have hi_vs : i < vs.length := by rw [hvs_len, List.length_append]; omega
      obtain ⟨hpos, hch, _, halt, _⟩ := hvs_pres i hi_vs
      have hfb : (front ++ back)[i]'(by omega) = front[i]'hi := List.getElem_append_left hi
      rw [hfb] at hpos hch halt
      exact hf _ _ hpos hch halt
    have hvsF_gap : (vsF.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum ≤
        Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0) =
          front.map (fun q => D5.stopGap I0 q.1.pos) := by
        refine (hvsF_eq _ (fun q r hp hc _ => by simp [hp, hc])).trans ?_
        refine List.map_congr_left fun q hq => ?_
        rw [if_pos (hfgood q hq).2.1]
        simp only [D5.stopGap, hIrec_base.2.1, hIrec_base.2.2.1]
      rw [heq]; exact hf_gap.trans htm_span
    have hvsF_l : (vsF.map fun q => (D5.extents Irec.base q.1).1).sum ≤ Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => (D5.extents Irec.base q.1).1) =
          front.map (fun q => (D5.extents I0 q.1).1) := by
        refine (hvsF_eq _ (fun q r hp hc ha' => by simp [D5.extents, hp, hc, ha'])).trans ?_
        refine List.map_congr_left fun q _ => ?_
        simp only [D5.extents, D5.stopGap, hIrec_base.1, hIrec_base.2.1, hIrec_base.2.2.1, hIrec_base.2.2.2]
      rw [heq]; exact hf_l.trans htm_span
    have hvsF_h : (vsF.map fun q => (D5.extents Irec.base q.1).2).sum ≤ 2 * Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => (D5.extents Irec.base q.1).2) =
          front.map (fun q => (D5.extents I0 q.1).2) := by
        refine (hvsF_eq _ (fun q r hp hc ha' => by simp [D5.extents, hp, hc, ha'])).trans ?_
        refine List.map_congr_left fun q _ => ?_
        simp only [D5.extents, D5.stopGap, hIrec_base.1, hIrec_base.2.1, hIrec_base.2.2.1, hIrec_base.2.2.2]
      rw [heq]; exact hf_h.trans (Nat.mul_le_mul_left 2 htm_span)
    -- Properties of `vsB` rows (at most 2, non-stop, pos in `[B.terminal.lo, B.terminal.hi]`).
    have hvsB_props : ∀ q ∈ vsB, q.1.ch ≠ .stop ∧
        B.terminal.lo ≤ q.1.pos ∧ q.1.pos ≤ B.terminal.hi := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx : front.length + j < vs.length := by
        rw [hvs_len, List.length_append]; rw [hvsB_len] at hj; omega
      have hget : vsB[j]'hj = vs[front.length + j]'hidx := by simp [vsB]
      rw [hget]
      obtain ⟨hpos, hch, _⟩ := hvs_pres (front.length + j) hidx
      have hj_b : j < back.length := by rw [← hvsB_len]; exact hj
      have hfb : (front ++ back)[front.length + j]'(by omega) = back[j]'hj_b := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      rw [hfb] at hpos hch
      have hb' := hbgood _ (List.getElem_mem hj_b)
      exact ⟨hch.symm ▸ hb'.2.1, hpos ▸ hb'.2.2.1, hpos ▸ hb'.2.2.2.1⟩
    have hvsF_nm : ∀ q ∈ vsF, q.2.nm = none := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hlt : j < front.length := by rwa [hvsF_len] at hj
      have hi_vs : j < vs.length := by rw [hvs_len, List.length_append]; omega
      have hget : vsF[j]'hj = vs[j]'hi_vs := by simp [vsF]
      rw [hget]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnm, _⟩ := hvs_pres j hi_vs
      have hfb : (front ++ back)[j]'(by omega) = front[j]'hlt := List.getElem_append_left hlt
      rw [hfb] at hnm
      exact hnm.trans (hfgood _ (List.getElem_mem hlt)).2.2
    -- `D5.own Irec q` length bound: `0` on `vsF`, `≤ 19 + 4 * spanUnits B.span` on `vsB`.
    have hown_vsF : (vsF.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤ vsF.length := by
      have h1 : ∀ q ∈ vsF, (D5.vector (D5.own Irec q)).length = 1 := fun q hq => by
        simp [D5.own, hvsF_nm q hq, vector_length]
      calc (vsF.map fun q => (D5.vector (D5.own Irec q)).length).sum
          = (vsF.map fun _ => 1).sum := congrArg List.sum (List.map_congr_left h1)
        _ = vsF.length := by simp
        _ ≤ vsF.length := le_rfl
    have hown_vsB_pt : ∀ q ∈ vsB, (D5.vector (D5.own Irec q)).length ≤ 19 + 4 * Volume.spanUnits B.span := by
      intro q hq
      obtain ⟨_, hq_lo, hq_hi⟩ := hvsB_props q hq
      rw [vector_length]
      unfold D5.own
      split_ifs
      · rw [hrows_eq, hvs_split, List.flatMap_append]
        have hnil : ∀ f : D4.Inc d → List ℕ, (∀ a ∈ vsF, f a = []) → vsF.flatMap f = [] :=
          fun _ hf => List.flatMap_eq_nil_iff.mpr hf
        rw [hnil _ (fun a ha => by simp [hvsF_nm a ha]), List.nil_append]
        let f : D4.Inc d → List ℕ := fun a => match a.2.nm with
          | none => [] | some n => [D4.roleNo n.role, q.1.pos - a.1.pos, a.1.pos - q.1.pos]
        change 2 * (vsB.flatMap f).length + (vsB.flatMap f).sum + 1 ≤ 19 + 4 * Volume.spanUnits B.span
        have hlen_le : (vsB.flatMap f).length ≤ 6 := by
          rw [List.length_flatMap]
          have hm : ∀ k ∈ vsB.map (fun a => (f a).length), k ≤ 3 := by
            intro k hk; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
            dsimp only [f]; cases a.2.nm <;> simp
          calc _ ≤ vsB.length * 3 := by
                have := List.sum_le_card_nsmul _ 3 hm; rwa [List.length_map] at this
            _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (by omega)
            _ = 6 := rfl
        have hsum_le : (vsB.flatMap f).sum ≤ 6 + 4 * Volume.spanUnits B.span := by
          have hflat_sum : ∀ (l : List (D4.Inc d)) (g : D4.Inc d → List ℕ),
              (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
            intro l g; induction l with
            | nil => simp
            | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
          rw [hflat_sum]
          have hm : ∀ k ∈ vsB.map (fun a => (f a).sum), k ≤ 3 + 2 * Volume.spanUnits B.span := by
            intro k hk; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
            obtain ⟨_, ha_lo, ha_hi⟩ := hvsB_props a ha
            have hstart := hP.1
            have hspan2 : B.span.2 = B.terminal.hi := rfl
            dsimp only [f]
            cases ha_nm : a.2.nm with
            | none => simp
            | some n =>
              have hr : D4.roleNo n.role ≤ 3 := by cases n.role <;> decide
              simp only [List.sum_cons, List.sum_nil, add_zero]
              unfold Volume.spanUnits; omega
          calc _ ≤ vsB.length * (3 + 2 * Volume.spanUnits B.span) := by
                have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
            _ ≤ 2 * (3 + 2 * Volume.spanUnits B.span) := Nat.mul_le_mul_right _ (by omega)
            _ = 6 + 4 * Volume.spanUnits B.span := by ring
        omega
      · simp; omega
    -- Combine `vsF` and `vsB` sums for `gap`, `l`, `h`, `own`.
    have hterm_span : B.terminal.hi - B.terminal.lo ≤ Volume.spanUnits B.span := by
      have h1 := hP.1; have h2 : B.span.2 = B.terminal.hi := rfl
      unfold Volume.spanUnits; omega
    have hvs_gap : (vs.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum ≤
        Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append]
      have hzero : (vsB.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum = 0 :=
        List.sum_eq_zero fun n hn => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
          rw [if_neg (hvsB_props q hq).1]
      omega
    have hvsB_l : (vsB.map fun q => (D5.extents Irec.base q.1).1).sum ≤ 2 * Volume.spanUnits B.span := by
      have hm : ∀ k ∈ vsB.map (fun q => (D5.extents Irec.base q.1).1), k ≤ Volume.spanUnits B.span := by
        intro k hk; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        obtain ⟨hch, hlo, hhi⟩ := hvsB_props q hq
        unfold D5.extents; rw [if_neg hch]; dsimp only
        rw [hIrec_base.2.2.2, hI0_term.1]; omega
      calc _ ≤ vsB.length * Volume.spanUnits B.span := by
            have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
        _ ≤ 2 * Volume.spanUnits B.span := Nat.mul_le_mul_right _ (by omega)
    have hvsB_h : (vsB.map fun q => (D5.extents Irec.base q.1).2).sum ≤
        2 * Volume.spanUnits B.span + (vsB.map fun q => q.1.kappa).sum := by
      have hle_pt : ∀ q ∈ vsB, (D5.extents Irec.base q.1).2 ≤ Volume.spanUnits B.span + q.1.kappa := by
        intro q hq; obtain ⟨hch, hlo, hhi⟩ := hvsB_props q hq
        unfold D5.extents; rw [if_neg hch]; dsimp only
        rw [hIrec_base.2.2.2, hI0_term.2]
        have halt := alt_le_kappa q.1; omega
      have h1 : (vsB.map fun q => (D5.extents Irec.base q.1).2).sum ≤
          (vsB.map fun q => Volume.spanUnits B.span + q.1.kappa).sum := List.sum_le_sum hle_pt
      have h2 : (vsB.map fun q => Volume.spanUnits B.span + q.1.kappa).sum =
          vsB.length * Volume.spanUnits B.span + (vsB.map fun q => q.1.kappa).sum := by
        rw [List.sum_map_add]
        simp
      have h3 : vsB.length * Volume.spanUnits B.span ≤ 2 * Volume.spanUnits B.span :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hvs_l : (vs.map fun q => (D5.extents Irec.base q.1).1).sum ≤ 3 * Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append]; omega
    have hvs_h : (vs.map fun q => (D5.extents Irec.base q.1).2).sum ≤
        4 * Volume.spanUnits B.span + (vs.map fun q => q.1.kappa).sum := by
      rw [hvs_split, List.map_append, List.sum_append, List.map_append, List.sum_append]; omega
    have hvs_own : (vs.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤
        vs.length + 38 + 8 * Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append, List.length_append]
      have hB : (vsB.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤
          38 + 8 * Volume.spanUnits B.span := by
        have hm : ∀ k ∈ vsB.map (fun q => (D5.vector (D5.own Irec q)).length),
            k ≤ 19 + 4 * Volume.spanUnits B.span := fun k hk => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk; exact hown_vsB_pt q hq
        calc _ ≤ vsB.length * (19 + 4 * Volume.spanUnits B.span) := by
              have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
          _ ≤ 2 * (19 + 4 * Volume.spanUnits B.span) := Nat.mul_le_mul_right _ (by omega)
          _ = 38 + 8 * Volume.spanUnits B.span := by ring
      omega
    -- Cost accounting: `vs.length ≤ Ipart.cost`, `(vs.map kappa).sum ≤ Ipart.cost`, `1 ≤ Ipart.cost`.
    have hcost_eq : Ipart.cost = Irec.base.cost (L₀).block.toV1 := rfl
    have hN_le : vs.length ≤ Ipart.cost := by
      rw [hcost_eq]; unfold IRec.cost
      have : Irec.base.rows.length = vs.length := by simp [Irec, Ipart, D4.emit, D4.signed, D4.project]
      omega
    have hK_le : (vs.map fun q => q.1.kappa).sum ≤ Ipart.cost := by
      rw [hcost_eq]; unfold IRec.cost
      have : (Irec.base.rows.map RowD.kappa).sum = (vs.map fun q => q.1.kappa).sum := by
        simp [Irec, Ipart, D4.emit, D4.signed, D4.project, List.map_map, Function.comp_def]
      omega

    have hf_extra : (front.map fun q => gap q.1.term).sum ≤ Volume.spanUnits B.span := by
      have hlinks := front_gap (L := L₀) (x := x) (w := v)
        (js := I0.strPiv.zip (I0.strPiv.tail ++ [I0.tmark])) hfront
      rw [hI0_piv,hI0_tm] at hlinks
      have ht := (P25.altAgy.RowsZ4.telescope_links_sum B.stretch (D4.mark B.terminal) hSt.1
        (fun u hu => ⟨(hSt.2.1 u hu).1, (hSt.2.1 u hu).2.1,
          lt_of_lt_of_le (hSt.2.1 u hu).2.2 hSt.2.2.2.1⟩)).2.1
      refine hlinks.trans (ht.trans (le_trans (Nat.sub_le_sub_left ?_ _) htm_span))
      cases hw : B.stretch with
      | nil => simp
      | cons u l =>
        simpa using (hSt.2.1 u (by rw [hw]; simp)).1
    have hExtra : (vs.map fun q => gap q.1.term).sum ≤ Volume.spanUnits B.span := by
      have hprod := product_map_iff.mp hvs_prod
      have he : vs.map (fun q => gap q.1.term) = (front ++ back).map (fun q => gap q.1.term) :=
        forall₂_map_eq (fun _ _ hz => congrArg gap (arrows_same hz).term)
          hprod
      rw [he,List.map_append,List.sum_append]
      have hz : (back.map fun q => gap q.1.term).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
        have hrow : q ∈ D4.rows (D4.project I0 (front ++ back)) := by
          rw [hFrows_eq]
          exact List.mem_append_right _ hq
        rcases P7K.S1.Geo.frame_row_shape x v hframe hrow with ⟨hch,_⟩|⟨_,_,_,ha,_⟩
        · exact ((hbgood q hq).2.1 hch).elim
        exact gap_atSlot ha
      rw [hz,add_zero]
      exact hf_extra
    have ho : extras (x := x) Ipart ≤ Ipart.cost + 26 + 2*d + 7 * Volume.spanUnits B.span +
        4 * vs.length := by
      rw [← hrows_eq]
      exact owner_le (x := x) (I := Ipart) hSt hP.1 (P5.Shape.first hshape) (P5.Shape.last hshape)
        (P5.Shape.mark hshape) hI0_term.1 hI0_term.2 (P5.terminal_local _ _ _ _)
        (D4.matrix wired) rfl rfl
    change (extras (x := x) Ipart + ((D4.rows Irec).map (row L₀ x w Irec)).sum ≤
      256 * (d+2) * (64 * ((L₀).site + (L₀).block.Bbuf + 1)) * Ipart.cost)
    rw [hrows_eq]
    change Volume.spanUnits B.span ≤ (L₀).site * Ipart.cost at hspan_le
    refine budget _ _ _ _ _ _ _ hcost_pos hN_le (by omega) ?_
    have hs : (vs.map (scale Irec)).sum ≤
        16 * ((L₀).site*Ipart.cost)+Ipart.cost+vs.length+38+(L₀).site*Ipart.cost := by
      change (vs.map fun q => scale Irec q).sum ≤ _
      simp only [scale,List.sum_map_add]
      omega
    let fee := fun q : D4.Inc d => (1+(L₀).block.Bbuf) + q.1.kappa + scale Irec q
    calc
      _ ≤ (vs.map fun q => 256 * (d+2) * fee q).sum := by
        apply List.sum_le_sum
        intro q hq
        have hp : q.1.pos ≤ x.t := hpos hg _ hc _ hmem q (by change q ∈ D4.rows Irec; rwa [hrows_eq])
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
        exact row_le L₀ w Irec (hvs_good i hi).1 hp
      _ ≤ _ := by
        rw [List.sum_map_mul_left]
        apply Nat.mul_le_mul_left
        unfold fee
        rw [List.sum_map_add,List.sum_map_add]
        refine Nat.add_le_add (Nat.add_le_add ?_ hK_le) hs
        rw [Nat.mul_comm]
        exact sum_bound vs _ _ (fun _ _ => le_rfl)
  · contradiction

end Recorded

private def reads (L : Plan d) (x : Instc d) (w : Word d x.t) (J : IRec2 d) (q : D4.Inc d) :=
  if q.1.term = .z4 then some (D5.address x J q (D5.window L x w J.base q.1) []) else none

private def weight (a : ℕ × Tape) := 2*a.2.length + 4

private theorem row_data (L : Plan d) (x : Instc d) (w : Word d x.t) (J : IRec2 d)
    (qs : List (D4.Inc d)) :
    ((qs.filterMap (reads L x w J)).map weight).sum +
      (qs.map fun q => 2*(header x J q).length + 2).sum ≤ (qs.map (row L x w J)).sum := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    by_cases he : q.1.term = .z4 <;>
      simp only [reads,he,if_true,if_false,List.map_cons,List.sum_cons,weight,row] at ih ⊢ <;> omega


def data (L : Plan d) (x : Instc d) (w : Word d x.t) (a : List (Part d x.t)) :=
  ((D11.baseReads L x w a).map weight).sum +
    (a.length + (a.flatMap (owner (x := x))).length +
    (a.map fun I => ((D4.rows I.recd).map fun q => 2*(header x I.recd q).length+2).sum).sum +
    (a.flatMap Part.receive).length)

private theorem data_le (L : Plan d) (x : Instc d) (w : Word d x.t) (a : List (Part d x.t)) :
    data L x w a ≤ (a.map (payload L x w)).sum := by
  unfold data
  induction a with
  | nil => exact le_rfl
  | cons I a ih =>
    have hr := row_data L x w I.recd (D4.rows I.recd)
    have he : D11.baseReads L x w (I::a) =
        (D4.rows I.recd).filterMap (reads L x w I.recd) ++ D11.baseReads L x w a := rfl
    rw [he,List.map_append,List.sum_append]
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_cons,
      List.length_append,payload,extras] at ih ⊢
    omega

theorem recorded_data (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hR : 1 ≤ p.R) (c : List (Part d x.t)) (hc : c ∈ recorded (plan hd Q ε h) p x w) :
    let L := plan hd Q ε h
    data L x w c ≤ 256 * (d+2) * (64 * (L.site + L.block.Bbuf + 1)) * D8.zGrade c := by
  let L := plan hd Q ε h
  refine (data_le L x w c).trans ?_
  rw [D8.zGrade,← List.sum_map_mul_left]
  exact List.sum_le_sum (fun I hi => payload_le hd Q ε h p x hR w c hc I hi)

end Payload
end CritFPTAS.CA1V2J.P22.K.B1.CX
end
