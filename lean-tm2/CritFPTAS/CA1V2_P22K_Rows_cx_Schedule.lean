import CritFPTAS.CA1V2_P22K_Rows_cx_Exact
import CritFPTAS.CA1V2_P22K_Rows_cx_Records
import CritFPTAS.CA1V2_P22K_Rows_cx_Order
import CritFPTAS.CA1V2_P22K_Rows_cx_Scan
import CritFPTAS.CA1V2_P22K_Rows_cx_Price
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows

import CritFPTAS.CA1V2_P22K_Rows_cx_Reset
import CritFPTAS.CA1V2_P22K_Rows_cx_Visits
import CritFPTAS.CA1V2_P22K_Rows_cx_Space

/-! The unique consuming record for each address. This identifies both
the cell sweep and a schedule realizing the selected backup writes. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open D11 (atSite)
open scoped Classical
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}

def rtime : Slot → Option ℕ
  | some (.rcd,n) => some n
  | _ => none

theorem record_times {rs : List (List (Run.Event L p x))}
    (hs : rs ⊆ rows Q L p x w ρ u) (hR : R ∈ D4.product (rs.filter isRcd)) :
    (R.map fun a => atSite x w a.site) = (rs.map (slot w)).filterMap rtime := by
  induction rs generalizing R with
  | nil => rw [List.mem_singleton.mp hR]; rfl
  | cons r rs ih =>
    have hsub : rs ⊆ rows Q L p x w ρ u := fun _ he => hs (List.mem_cons_of_mem _ he)
    obtain ⟨k,b,v,G,_,rfl⟩ := mem_rows Q L p x w ρ u (hs List.mem_cons_self)
    by_cases hb : trialKind b = .rcd
    · rw [List.filter_cons_of_pos (by rw [isRcd_offers]; simp [hb])] at hR
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hR
      obtain ⟨es,hes,rfl⟩ := List.mem_map.mp hm
      rw [List.map_cons,ih hsub hes,(offers_trial Q L p x w ρ u k b v G a ha).2,List.map_cons]
      have he : slot w (Run.offers Q L p x w ρ u k b v G) = some (.rcd,atSite x w v) :=
        by rw [← hb]; rfl
      rw [he]; rfl
    · rw [List.filter_cons_of_neg (by rw [isRcd_offers]; simp [hb])] at hR
      rw [ih hsub hR,List.map_cons,List.filterMap_cons]
      have he : rtime (slot w (Run.offers Q L p x w ρ u k b v G)) = none := by
        change rtime (some (trialKind b,atSite x w v)) = none
        cases ht : trialKind b <;> first | rfl | exact (hb ht).elim
      rw [he]

theorem times_nodup (hw : x.P.live w) (ht : 1 ≤ x.t)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) :
    (R.map fun a => atSite x w a.site).Nodup := by
  have h := ordered hw ht hR
  rw [frows,slot_fix (List.Subset.refl _) hR] at h
  rw [record_times (List.Subset.refl _) hR,h,List.filterMap_flatMap]
  change ((List.range' 0 (x.t+1)).flatMap (fun i => [i])).Nodup
  rw [List.flatMap_singleton']
  exact List.nodup_range'


theorem single_filter {α β : Type} [DecidableEq β] {l : List α} {f : α → β}
    (h : (l.map f).Nodup) {z : α} (hz : z ∈ l) :
    (l.filter fun y => decide (f y = f z)) = [z] := by
  have hn := List.nodup_iff_count_eq_one.mp h (f z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [List.count_eq_length_filter,List.filter_map,List.length_map] at hn
  simp only [Function.comp_def,Bool.beq_eq_decide_eq] at hn
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hn
  have hm : z ∈ l.filter fun y => decide (f y = f z) := by simp [hz]
  rw [hy] at hm ⊢
  exact congrArg (fun a => [a]) (List.mem_singleton.mp hm).symm

theorem owners {α β : Type} {f : α → List β} {l : List α}
    (h : (l.flatMap f).Nodup) {z : β} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (ha' : z ∈ f a) (hb' : z ∈ f b) : a = b := by
  have hd := (List.nodup_flatMap.mp h).2
  let _ : Std.Symm (fun i k => List.Disjoint (f i) (f k)) := ⟨fun _ _ => List.Disjoint.symm⟩
  by_contra he
  have hd' : l.Pairwise (fun i k => List.Disjoint (f i) (f k)) := hd
  exact hd'.forall ha hb he ha' hb'

theorem records_inj
    (h : ∀ y ∈ R, Valid w (atSite x w y.site) y.writes y.term) (hi : Ind T R = 1) :
    ((R.flatMap Run.Event.writes).map Write.addr).Nodup ∧
      (R.flatMap fun a => a.term.full).Nodup := by
  have hn : (R.flatMap fun a => a.term.ids).Nodup := by
    unfold Ind at hi
    split at hi
    · exact ‹_ ∧ _›.1
    · exact (zero_ne_one hi).elim
  suffices hs :
      (((R.flatMap Run.Event.writes).map Write.addr).map Trace.fullId).Sublist
        (R.flatMap fun a => a.term.ids) ∧
      (R.flatMap fun a => a.term.full).Sublist ((R.flatMap Run.Event.writes).map Write.addr) by
    have hw' := List.Nodup.of_map _ (hs.1.nodup hn)
    exact ⟨hw',hs.2.nodup hw'⟩
  clear hi hn
  induction R with
  | nil => exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  | cons y ys ih =>
    obtain ⟨ha,hb⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    have hv := h y List.mem_cons_self
    simp only [List.flatMap_cons,List.map_append]
    exact ⟨hv.ids.append ha,hv.full.append hb⟩

/-- All information used by the recurrence, stated in terms of the recorded events. -/
structure Demand (w : Word d x.t) (R : List (Run.Event L p x)) (j : Des L p x)
    (a : Probe x.V) (e : Early) (t : ℕ) : Prop where
  mem : a ∈ D11.probes L p x
  name : D11.desc L p x a = some j
  seen : Observed w t a
  time : t ≤ x.t
  src : e ≠ .opened
  unique : ∀ y ∈ R, (loc j y).ws =
    if atSite x w y.site = t then [.early j e .empty] else []
  count : fullAt R j ≤ 1
  late : fullAt R j = 1 → a.full = true
  charge : target w R j = result w a e (fullAt R j)


theorem demand_exists (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hi : Ind T R = 1) (hj : j ∈ wD R) : ∃ a e t, Demand w R j a e t := by
  have h (y) (hy : y ∈ R) := valid_record hr hg hw hR hy
  obtain ⟨hinj,hfull⟩ := records_inj h hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨y,hy,hwz⟩ := List.mem_flatMap.mp hz
  obtain ⟨a,e,ha,hj,ho,he,hez⟩ := (h y hy).write z hwz
  refine ⟨a,e,atSite x w y.site,ha,hj,ho,?_,he,?_,?_,?_,?_⟩
  · obtain ⟨rs,hrs,he'⟩ := mem_product_mem hR y hy
    obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u (List.mem_filter.mp hrs).1
    rw [(offers_trial Q L p x w ρ u k b v G y he').2,frame_time hw hf]
    exact Reports.time_le x k b
  · intro y' hy'
    rw [List.map_flatMap] at hinj
    by_cases heq : y' = y
    · subst y'
      rw [if_pos rfl]
      exact (single_filter ((List.nodup_flatMap.mp hinj).1 y hy) hwz).trans
        (congrArg (fun a => [a]) hez)
    have hne : atSite x w y'.site ≠ atSite x w y.site :=
      fun h => heq (List.inj_on_of_nodup_map (times_nodup hw ht hR) hy' hy h)
    rw [if_neg hne]
    apply List.filter_eq_nil_iff.mpr
    intro z' hz' haddr
    exact heq (owners hinj hy' hy (List.mem_map.mpr ⟨z',hz',of_decide_eq_true haddr⟩)
      (List.mem_map.mpr ⟨z,hwz,rfl⟩))
  · have h := List.nodup_iff_count_le_one.mp hfull z.addr
    simpa only [fullAt,List.count_eq_length_filter,Bool.beq_eq_decide_eq] using h
  · intro h1
    have hm : z.addr ∈ R.flatMap (fun y => y.term.full) := by
      by_contra hc
      have hzero := hfull.count (a := z.addr)
      rw [if_neg hc,List.count_eq_length_filter] at hzero
      simp only [Bool.beq_eq_decide_eq] at hzero
      exact Nat.zero_ne_one (hzero.symm.trans h1)
    obtain ⟨y',hy',h'⟩ := List.mem_flatMap.mp hm
    obtain ⟨a',ha',hj',hf⟩ := (h y' hy').pos _ h'
    rw [desc_injective L p x ha ha' hj hj']
    exact hf
  · rw [target,srcAt,single_filter hinj hz,List.map_singleton,List.prod_singleton]
    have he : Dictionary.source L p x w z = Dictionary.centerValue x w a e := by
      calc
        _ = Dictionary.source L p x w (.early z.addr e .empty) := congrArg _ hez
        _ = _ := by simp [Dictionary.source,Dictionary.probeAt_eq L p x a z.addr ha hj]
    rw [he,Dictionary.lateValue,Dictionary.probeAt_eq L p x a z.addr ha hj]
    simp [result,tailValue]



variable {n : ℕ} {zs : List (Atom L p x)} {P : Finset (Des L p x)}
  {es A : List (Run.Event L p x)}

theorem ready_at (hp : prepared w (flagsAt w n P) R) (hj : j ∈ wD R) :
    ∃ y ∈ R, ∃ q ∈ y.writes, q.addr = j ∧
      q = .early j (if flagsAt w n P j then .flag else .empty) .empty ∧
      ∀ a ∈ D11.probes L p x, D11.desc L p x a = some j → a.full = true →
        j ∈ y.term.full ∧ D11.near13 x w a = 1 ∧ D11.near14 x w a = 1 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp hq
  exact ⟨_,hy,_,he,rfl,hp y hy q he⟩

theorem prepared_cells (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (ht : 1 ≤ x.t) (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hi : Ind T R = 1) (hp : prepared w (flagsAt w n P) R) (hs : P ⊆ wD R)
    (he : Timed w es) (hperm : es.Perm (R ++ A))
    (hk : ∀ a ∈ R, trialKind a.trial = .rcd)
    (ha : ∀ a ∈ A, trialKind a.trial ≠ .rcd ∧ Script w n P a) :
    Run.cells es (D11.blank L p x) = 1 := by
  unfold Run.cells
  apply Finset.prod_eq_one
  intro j _
  change Run.contract j es (.empty,false) = 1
  by_cases hf : flagsAt w n P j = true
  · obtain ⟨hm,hn⟩ := of_decide_eq_true hf
    obtain ⟨a,e,t,hd⟩ := demand_exists hr hg hw ht hR hi (hs hm)
    obtain ⟨y,hy,q,hq,heq,hq',_⟩ := ready_at hp (hs hm)
    have ee : e = .flag := by
      have hu : q ∈ (loc j y).ws := List.mem_filter.mpr ⟨hq,decide_eq_true heq⟩
      rw [hd.unique _ hy] at hu
      split at hu
      · rw [if_pos hf] at hq'
        rw [hq'] at hu
        exact (Write.early.inj (List.mem_singleton.mp hu)).2.1.symm
      · contradiction
    have hcenter : atSite x w j.1 ≤ t := by rw [center_eq hd.name]; exact hd.seen.1
    apply flagged he j hcenter hd.time
    intro r hr'
    rcases List.mem_append.mp (hperm.subset hr') with hr'|hr'
    · simp [hd.unique _ hr',flagWord,stamp,hk _ hr',ee]
    · obtain ⟨h₀,h₁⟩ := ha _ hr'
      rw [h₁.1]
      simp [instruction,flagWord,stamp,booked,hn,hm,h₀]
  · apply quiet
    intro r hr'
    rcases List.mem_append.mp (hperm.subset hr') with hr'|hr'
    · by_cases hj : j ∈ wD R
      · obtain ⟨a,e,t,hd⟩ := demand_exists hr hg hw ht hR hi hj
        rw [hd.unique _ hr']
        split
        · right; left
          rename_i he'
          have hm : Write.early j e .empty ∈ (loc j r).ws := by
            rw [hd.unique _ hr',if_pos he']; simp
          have hh := (hp r hr' _ (List.mem_filter.mp hm).1).1
          have hsrc : e = (if flagsAt w n P j then .flag else .empty) :=
            (Write.early.inj hh).2.1
          rw [hsrc,if_neg hf]
        · exact Or.inl rfl
      · left
        apply List.filter_eq_nil_iff.mpr
        intro q hq heq
        exact hj (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨q,List.mem_flatMap.mpr ⟨_,hr',hq⟩,of_decide_eq_true heq⟩))
    · rw [(ha _ hr').2.1,instruction]
      split
      · rename_i hh
        have hn : ¬ n ≤ atSite x w j.1 := fun h => hf (decide_eq_true ⟨hh.1,h⟩)
        rw [if_neg hn]
        exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl

theorem script_opens (he : Timed w es) (hperm : es.Perm (R ++ A))
    (hr : ∀ r ∈ R, r.term.opens = [])
    (ha : ∀ a ∈ A, Script w n P a) :
    (es.flatMap fun a => a.term.opens).Nodup ∧ (es.flatMap fun a => a.term.opens).toFinset ⊆ P := by
  have ho (a) (hm : a ∈ es) : a.term.opens.Nodup ∧
      ∀ j ∈ a.term.opens, j ∈ P ∧ stamp w a = some (.r14,n) := by
    rcases List.mem_append.mp (hperm.subset hm) with h|h
    · simp [hr _ h]
    exact ⟨(ha _ h).2.2,(ha _ h).2.1⟩
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun a hm => (ho _ hm).1,?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp he.unique)
    intro a b ha' hb' hne j hj hj'
    exact hne (((ho _ ha').2 j hj).2.trans ((ho _ hb').2 j hj').2.symm)
  · intro j hj
    obtain ⟨a,ha',hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hj)
    exact ((ho _ ha').2 _ hm).1


open private B1.CX.sum_support from CritFPTAS.CA1V2_P22K_B1_cx

theorem script_length (he : Timed w es) (hperm : es.Perm (R ++ A))
    (hn : n ≤ x.t) (hz : (zs.map Atom.j).Nodup)
    (hc : ∀ j ∈ (zs.map Atom.j).toFinset, atSite x w j.1 ≤ x.t)
    (hr : ∀ r ∈ R, trialKind r.trial = .rcd)
    (ha : ∀ a ∈ A, Script w n (zs.map Atom.j).toFinset a ∧
      ((a.writes.map Write.addr).map four).sum ≤ a.length) :
    (zs.map eight).sum ≤ 2 * (A.map Run.Event.length).sum := by
  have hsub : (zs.map Atom.j).toFinset ⊆ ((A.flatMap Run.Event.writes).map Write.addr).toFinset := by
    intro j hj
    have hslot : booked w n j ∈ es.map (stamp w) := by
      unfold booked
      split
      · exact he.contains (hc j hj) _
      · exact he.contains hn _
    obtain ⟨a,ha',he'⟩ := List.mem_map.mp hslot
    have ham : a ∈ A := by
      rcases List.mem_append.mp (hperm.subset ha') with hm|hm
      · unfold booked at he'
        split at he' <;> simp [stamp,hr _ hm] at he'
      exact hm
    have hws := (ha _ ham).1.1 j
    rw [instruction,if_pos ⟨hj,he'⟩] at hws
    have ht := (List.mem_filter.mp (show (if n ≤ atSite x w j.1 then
        Write.early j .empty .flag else .late j false false) ∈ (loc j a).ws from by
          rw [hws]; exact List.mem_singleton_self _))
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,List.mem_flatMap.mpr ⟨_,ham,ht.1⟩,of_decide_eq_true ht.2⟩)
  have hh := sum_le_sum_of_subset (f := four) hsub
  rw [List.sum_toFinset _ hz] at hh
  have hlen : (((A.flatMap Run.Event.writes).map Write.addr).map four).sum ≤
      (A.map Run.Event.length).sum := by
    rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
    exact List.sum_le_sum fun a hm => (ha _ hm).2
  have hle := hh.trans ((B1.CX.sum_support four _).trans hlen)
  apply le_trans _ (Nat.mul_le_mul_left 2 hle)
  unfold eight
  simp only [List.map_map,Function.comp_def,four,List.sum_map_mul_left]
  omega

/-- The schedule certifies the combined price of the record skeleton and
all selected witnesses. Only the phase and depth tests of B1 are used. -/
theorem schedule_check (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hi : Ind T R = 1) (hl : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T))
    (hn : n ≤ x.t) (hz : (zs.map Atom.j).Nodup)
    (hp : prepared w (flagsAt w n (zs.map Atom.j).toFinset) R)
    (hs : (zs.map Atom.j).toFinset ⊆ wD R)
    (hf : ∀ j ∈ (zs.map Atom.j).toFinset, j ∈ R.flatMap fun a => a.term.full)
    (hes : es ∈ D4.product (rows Q L p x w ρ u))
    (he : Timed w es) (hperm : es.Perm (R ++ A))
    (ha : ∀ a ∈ A, (Script w n (zs.map Atom.j).toFinset a ∧ IsUnit (wt a) ∧
       ((a.writes.map Write.addr).map four).sum ≤ a.length) ∧
       trialKind a.trial ≠ .rcd ∧ AuxEvent L p x a ∧ a.Valid)
    (hb : Depth Q w ρ u T) :
    2 * (R.map Run.Event.length).sum + (zs.map eight).sum ≤ 2 * depth L p x := by
  have hrc (a) (hma : a ∈ R) : trialKind a.trial = .rcd ∧ a.term.opens = [] := by
    obtain ⟨r,hr',ha'⟩ := mem_product_mem hR a hma
    obtain ⟨hr',hk⟩ := List.mem_filter.mp hr'
    have hu := issued (by omega : 1 ≤ L.block.g) hR a hma
    obtain ⟨_,_,_,_,hu⟩ := hu
    exact ⟨rcd_kind Q L p x w ρ u hr' hk ha',hu⟩
  have h₁ (a) (hm : a ∈ R) := (hrc a hm).1
  have hvalid (a) (hm : a ∈ es) : a.Valid := by
    rcases List.mem_append.mp (hperm.subset hm) with h'|h'
    · have hnd := (records_inj (fun _ hm' => valid_record hr hg hw hR hm') hi).1
      rw [List.map_flatMap] at hnd
      exact (List.nodup_flatMap.mp hnd).1 _ h'
    exact (ha _ h').2.2.2
  have hv : Run.survives es T := by
    have hii := (ind_perm T hperm (fun _ hm => (ha _ hm).2.2.1)).trans hi
    have hi' : (es.flatMap fun a => a.term.ids).Nodup ∧ (es.flatMap fun a => a.term.neg).toFinset = T := by
      unfold Ind at hii
      split at hii
      · assumption
      exact (zero_ne_one hii).elim
    obtain ⟨ho,hos⟩ := script_opens he hperm (fun _ hm => (hrc _ hm).2) (fun _ hm => (ha _ hm).1.1)
    refine ⟨hi'.1,ho,?_,hi'.2⟩
    intro j hj
    obtain ⟨a,hm,hj'⟩ := List.mem_flatMap.mp (hf _ (hos hj))
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,
      hperm.symm.subset (List.mem_append_left _ hm),hj'⟩)
  have hc := prepared_cells hr hg hw ht hR hi hp hs he hperm h₁
    (fun _ hm => ⟨(ha _ hm).2.1,(ha _ hm).1.1⟩)
  have hlo : AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) := by
    rw [pol_perm hperm h₁ (fun _ hm => (ha _ hm).2.1)]
    have hw' : IsUnit (es.map wt).prod := by
      apply List.prod_isUnit
      intro y hy
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp (hperm.subset hm) with hm|hm
      · simp [wt,h₁ _ hm]
      exact (ha _ hm).1.2.1
    obtain ⟨v,hv'⟩ := hw'
    rw [← hv']
    intro hm
    apply hl
    simpa [mul_assoc] using Ideal.mul_mem_right (↑(v⁻¹) : RPol) _ hm
  have hd := hb es hes hv hvalid (by rw [hc]; exact one_ne_zero) hlo
  rw [(hperm.map Run.Event.length).sum_eq,List.map_append,List.sum_append] at hd
  have hle := script_length he hperm hn hz (fun j hj => by
    obtain ⟨a,e,t,h⟩ := demand_exists hr hg hw ht hR hi (hs hj)
    rw [center_eq h.name]
    exact h.seen.1.trans h.time) h₁ (fun _ hm => ⟨(ha _ hm).1.1,(ha _ hm).1.2.2⟩)
  omega

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
