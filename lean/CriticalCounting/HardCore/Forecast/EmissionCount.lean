import CriticalCounting.HardCore.Forecast.ScoredRoots
import CriticalCounting.HardCore.Walk.Bridge
import CriticalCounting.HardCore.Geometry.Defs

/-!
# Physical multiplicity of nominal word erasures

This is a witness estimate restricted to the jointly live event. It
does not assume or assert bounded overlap on arbitrary independent
products of internally valid words. A single site may be emitted by
several words. Select one emitting turn in each such word. Earlier
emissions cannot contain the pivot of a later turn, and each selected
pivot belongs to the site's closed neighbourhood.

Integration notes (review). Status: sound, read-only review. live_overlap is a pointwise multiplicity bound on the jointly live event only. If the decoded draw of x under the owner's chronological assignment is live (liveS = true), at most d+2 of the nominal words Scored.wordsAt j (x j) contain a given site. Each such word is injected into a distinct emitting pivot in N[z], because legality makes later pivots avoid earlier emissions. sum_charge_le_overlap is generic double counting. live_green_total gives Σ_j G(z, J_j) ≤ (d+2)·G(z, ∪_j J_j) on live draws. With SlotCapacity.green_of_score, the sum of per-word Green costs on a live draw is then ≤ (d+2)·greenC·(L + M·charge_w(∪J))·L, with no factor m. This composition is not written. It does not prove hX of PulseColumns.columns_of_transport. hX is Σ_j E_{μ_j} G(x, J_j) under the independent passing law, which includes draws that are not jointly live. Closing it needs a probability ticket for live, light draws under that law and a bound on the off-event part (per-word cost times m times Pr[not live]). The average profile, numeric losses of discarded tags and the (U14) analytic and transported-log estimates are separate. No statement for arbitrary independent draws or for candidate multisets with extra predecessor labels. No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-capacity, file EmissionCount.lean (sha256 38120e64...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset HardCore HardCore.Walk ForecastLayers.Dyadic
open Chronology Branch Branch.Physical
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

private lemma emission_pivot {a b : NState V d} {z : V} (hz : z ∈ emission P a b) :
    ∃ v, a.map Prod.fst = some v ∧ v ∈ emission P a b ∧
      v ∈ insert z (G.neighborFinset z) := by
  cases a with
  | none => simp [emission] at hz
  | some a =>
    obtain ⟨v,p⟩ := a
    cases b with
    | none => simp [emission] at hz
    | some b =>
      obtain ⟨u,q⟩ := b
      let st : HState V d := ⟨∅,v,p⟩
      cases ho : P.slotOf st u with
      | none => simp [emission, show P.slotOf ⟨∅,v,p⟩ u = none from ho] at hz
      | some k =>
        have hh : emission P (some (v,p)) (some (u,q)) =
            insert v (((P.slots st).take k).filterMap id).toFinset := by
          simp [emission, show P.slotOf ⟨∅,v,p⟩ u = some k from ho, st]
        rw [hh] at hz ⊢
        refine ⟨v, rfl, mem_insert_self _ _, ?_⟩
        rcases mem_insert.mp hz with rfl | h
        · exact mem_insert_self _ _
        obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
        have hm : z ∈ ((P.slots st).filterMap id).toFinset :=
          List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a,List.mem_of_mem_take ha,he⟩)
        obtain ⟨i,hi⟩ := (P.mem_slots_somes st z).mp hm
        have hG : G.Adj v z := (P.adj_iff _ _).mpr ⟨p.succAbove i,hi⟩
        apply mem_insert_of_mem
        rw [G.mem_neighborFinset]
        exact hG.symm

omit [Fintype V] [DecidableRel G.Adj] in
private lemma pivot_avoid {S : Finset V} {p : ℕ → NState V d} {t a b : ℕ}
    (hl : Legal S (turns P p) t) (hab : a < b) (hb : b < t)
    {v : V} (hv : (p b).map Prod.fst = some v) :
    v ∉ (turns P p a).emits := by
  obtain ⟨z,hz,_,havoid⟩ := hl (b-1) (by omega)
  change (p (b-1+1)).map Prod.fst = some z at hz
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b), hv] at hz
  cases hz
  exact havoid a (by omega)

variable (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t)) (c : Coarse P s t r)

/-- Joint live replay is used only on the witness event. No independence
statement or probability mass is modified by this restriction. -/
theorem live_overlap (hinj : P.PortInj) (hd : 1 ≤ d) (x : Words P s t r)
    (hl : P.liveS s t (draw P s t r (rep P s t r c) x) = true) (z : V) :
    (univ.filter fun j => z ∈ Scored.wordsAt P s t r c j (x j)).card ≤ d+2 := by
  let σ := rep P s t r c
  let τ := draw P s t r σ x
  let p := P.Xs s t τ
  have hleg : Legal s.S (turns P p) t :=
    (replay P hinj s p (P.Xs_zero s t τ) t (P.decoded_step s hd t τ)).1.mp hl
  let K := univ.filter fun j => z ∈ Scored.wordsAt P s t r c j (x j)
  let N := insert z (G.neighborFinset z)
  have witness (j : ↥K) :
      ∃ i : Fin t, ∃ v : V, wordAt t r i = j.val ∧ (p i.val).map Prod.fst = some v ∧
        v ∈ (turns P p i.val).emits ∧ v ∈ N := by
    have hz : z ∈ wordErase (wordAt t r) (wordRow P s t r σ) j.val (x j.val) :=
      (mem_filter.mp j.property).2
    unfold wordErase at hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hz
    have ho : wordAt t r i = j.val := (mem_filter.mp hi).2
    rw [← ho,wordRow_agrees P s t r σ x i] at hu
    obtain ⟨v,hv,hm,hn⟩ := emission_pivot P
      (a := p i.val) (b := p (i.val+1)) (z := z) hu
    exact ⟨i,v,ho,hv,hm,hn⟩
  choose i v ho hv hm hn using witness
  let f : ↥K → ↥N := fun j => ⟨v j, hn j⟩
  have hf : Function.Injective f := by
    intro j k hjk
    have h : v j = v k := congrArg Subtype.val hjk
    rcases lt_trichotomy (i j).val (i k).val with hlt | heq | hgt
    · exact False.elim ((pivot_avoid P hleg hlt (i k).isLt (hv k)) (h ▸ hm j))
    · exact Subtype.ext ((ho j).symm.trans ((congrArg (wordAt t r) (Fin.ext heq)).trans (ho k)))
    · exact False.elim ((pivot_avoid P hleg hgt (i j).isLt (hv j)) (h.symm ▸ hm k))
  have hc : K.card ≤ N.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  refine hc.trans ((card_insert_le _ _).trans ?_)
  rw [G.card_neighborFinset_eq_degree]
  exact Nat.succ_le_succ (degree_le_of_portNumbering P z)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Double counting preserves the exact union, including a zero charge
at a point which is in no word. -/
theorem sum_charge_le_overlap {ι : Type*} [Fintype ι] {w : V → ℝ}
    (hw : ∀ y, 0 ≤ w y) (D : ι → Finset V) {K : ℕ}
    (ho : ∀ z, (univ.filter fun j => z ∈ D j).card ≤ K) :
    (∑ j, Scored.charge w (D j)) ≤ (K:ℝ) * Scored.charge w (univ.biUnion D) := by
  let U := univ.biUnion D
  have h (j : ι) : Scored.charge w (D j) =
      ∑ y ∈ U, if y ∈ D j then w y else 0 := by
    rw [← sum_filter]
    have he : U.filter (fun y => y ∈ D j) = D j := by
      ext y
      exact ⟨fun hy => (mem_filter.mp hy).2,fun hy =>
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hy⟩,hy⟩⟩
    rw [he]
    rfl
  simp_rw [h]
  rw [sum_comm]
  change _ ≤ (K:ℝ) * ∑ y ∈ U, w y
  rw [mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ho y) (hw y)

theorem live_green_total (hinj : P.PortInj) (hd : 1 ≤ d) (x : Words P s t r)
    (hl : P.liveS s t (draw P s t r (rep P s t r c) x) = true) (z : V) :
    (∑ j, Geometry.greenN G d z (Scored.wordsAt P s t r c j (x j))) ≤
      ((d:ℝ)+2) * Geometry.greenN G d z (univ.biUnion fun j => Scored.wordsAt P s t r c j (x j)) := by
  have h := sum_charge_le_overlap (w := green G d z) (fun y => green_nonneg _ _)
    (fun j => Scored.wordsAt P s t r c j (x j)) (live_overlap P s t r c hinj hd x hl)
  push_cast at h
  exact h

end CriticalCounting.ForecastSwap.LiftedPulse
