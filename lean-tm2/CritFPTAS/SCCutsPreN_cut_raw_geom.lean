import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node `cut_raw_geom`: proof (`cut_raw_geom_proof`, the frozen type `CutRawGeomStmt`)

Proves `CutRawGeomStmt` (`SCCutsPreStmts.lean:102`, template `SCCutsPreNodes.lean:63`; cuts.md:41).
-/

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.cut_raw_geom_aux

open CritFPTAS.SCCutsPre

/-! ## Words of bounded length -/

def wordsOfLen (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => univ.biUnion (fun a => (wordsOfLen α k).image (a :: ·))

def wordsLe (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (range (n + 1)).biUnion (wordsOfLen α)

lemma mem_wordsOfLen {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {w : List α} :
    w ∈ wordsOfLen α k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons a ws =>
      simp only [wordsOfLen, mem_biUnion, mem_univ, true_and, mem_image, ih, List.cons.injEq,
        List.length_cons, Nat.succ_inj]
      exact ⟨by rintro ⟨b, v, hv, rfl, rfl⟩; exact hv, fun h => ⟨a, ws, h, rfl, rfl⟩⟩

lemma mem_wordsLe {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {w : List α} :
    w ∈ wordsLe α n ↔ w.length ≤ n := by
  simp [wordsLe, mem_wordsOfLen]

/-! ## Walks, chains, distances, and cycle marks -/

section GraphLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma reachable_and_dist_le_of_chain {l : List V} {a b : V} (h1 : l.head? = some a)
    (h2 : l.getLast? = some b) (hc : l.IsChain G.Adj) :
    G.Reachable a b ∧ G.dist a b ≤ l.length - 1 := by
  have hne : l ≠ [] := by rintro rfl; simp at h1
  have e1 : l.head hne = a := by rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = b := by rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  let w : G.Walk a b := (SimpleGraph.Walk.ofSupport l hne hc).copy e1 e2
  have hw : w.length = l.length - 1 := by
    simp only [w, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  exact ⟨⟨w⟩, hw ▸ SimpleGraph.dist_le w⟩

lemma exists_geod_list {x y : V} (hr : G.Reachable x y) :
    ∃ q : List V, q.head? = some x ∧ q.getLast? = some y ∧ q.IsChain G.Adj ∧
      q.length = G.dist x y + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p.support, ?_, ?_, p.isChain_adj_support, by rw [p.length_support, hp]⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

lemma geod_list_dist {x y : V} {q : List V} (h1 : q.head? = some x) (h2 : q.getLast? = some y)
    (hc : q.IsChain G.Adj) (hlen : q.length = G.dist x y + 1) :
    ∀ (m : ℕ) (hm : m < q.length), G.dist x q[m] = m := by
  intro m hm
  have hm_le : m ≤ G.dist x y := by omega
  have hqne : q ≠ [] := by intro h; rw [h] at hm; simp at hm
  have htake_ne : q.take (m + 1) ≠ [] := by simp [hqne]
  have htake_h : (q.take (m + 1)).head? = some x := by
    cases q with
    | nil => simp at h1
    | cons a l => simpa using h1
  have htake_l : (q.take (m + 1)).getLast? = some q[m] := by
    rw [List.getLast?_eq_some_getLast htake_ne, List.getLast_eq_getElem]
    have hlen_t : (q.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
    simp [hlen_t]
  have htake := reachable_and_dist_le_of_chain htake_h htake_l (hc.take (m + 1))
  have hlen_t : (q.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
  have hd1 : G.dist x q[m] ≤ m := by have := htake.2; rw [hlen_t] at this; omega
  have hdrop_ne : q.drop m ≠ [] := by simp; omega
  have hdrop_h : (q.drop m).head? = some q[m] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hm]
  have hdrop_l : (q.drop m).getLast? = some y := by
    rw [List.getLast?_drop, if_neg (by omega), h2]
  have hdrop := reachable_and_dist_le_of_chain hdrop_h hdrop_l (hc.drop m)
  have hd2 : G.dist q[m] y ≤ G.dist x y - m := by
    have := hdrop.2; rw [List.length_drop, hlen] at this; omega
  have htri : G.dist x y ≤ G.dist x q[m] + G.dist q[m] y := htake.1.dist_triangle_left y
  omega

lemma nodup_of_dist_eq_idx {x : V} {u : List V}
    (hd : ∀ (m : ℕ) (hm : m < u.length), G.dist x u[m] = m) : u.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  have h1 := hd i.val i.isLt
  have h2 := hd j.val j.isLt
  rw [hij] at h1
  exact Fin.ext (h1.symm.trans h2)

lemma isNRWalk_of_chain_nodup {u : List V} (hc : u.IsChain G.Adj) (hnd : u.Nodup) :
    IsNRWalk G u := by
  refine ⟨hc, fun k hk heq => ?_⟩
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have hfin : (⟨k + 2, hk⟩ : Fin u.length) = ⟨k, by omega⟩ := hinj heq
  have : k + 2 = k := congrArg Fin.val hfin
  omega

lemma not_isMarkPre_singleton {x : V} : ¬ IsMarkPre G x [x] := by
  rintro ⟨s, c, h, hs1, hc, -, hh1, hh2, hlb, -, hp⟩
  have hsl : 1 ≤ s.length := by
    cases s with
    | nil => simp at hs1
    | cons _ _ => simp
  have hcl : 3 ≤ c.length := hc.1
  have htake_len : (c.take (h + 1)).length = h + 1 := List.length_take_of_le (by omega)
  have htail_len : (c.take (h + 1)).tail.length = h := by rw [List.length_tail, htake_len]; omega
  set j := s.length - 1 + h - (s.length - 1 - 8 * (c.length / 2 - h)) / 4
  have hj1 : 1 ≤ j := by
    have : (s.length - 1 - 8 * (c.length / 2 - h)) / 4 ≤ s.length - 1 := by omega
    omega
  have hj2 : j + 1 ≤ (s ++ (c.take (h + 1)).tail).length := by
    rw [List.length_append, htail_len]; omega
  have hlen : ([x] : List V).length = j + 1 := by
    rw [hp, List.length_take_of_le hj2]
  simp at hlen
  omega

lemma mark_of_geod_cyc {x : V} {u back : List V} {l : ℕ}
    (hu1 : u.head? = some x) (hch : u.IsChain G.Adj) (hnd : u.Nodup)
    (hl : l + 1 < u.length)
    (hcyc : IsCycList G (u.drop l ++ back))
    (hdiv : (u.drop l ++ back).length / 2 = u.length - 1 - l) :
    ∃ j ≤ u.length - 1, IsMarkPre G x (u.take (j + 1)) := by
  set s := u.take (l + 1)
  set c := u.drop l ++ back
  set h := u.length - 1 - l
  have hsl : s.length = l + 1 := List.length_take_of_le (by omega)
  have hsne : s ≠ [] := by intro h0; rw [h0] at hsl; simp at hsl
  have hs1 : s.head? = some x := by
    cases u with
    | nil => simp at hu1
    | cons a us => simpa [s] using hu1
  have hdrop_ne : u.drop l ≠ [] := by simp; omega
  have hc1 : c.head? = some u[l] := by
    rw [show c = u.drop l ++ back from rfl, List.head?_append_of_ne_nil _ hdrop_ne,
      List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have hslast : s.getLast? = c.head? := by
    rw [hc1, List.getLast?_eq_some_getLast hsne, List.getLast_eq_getElem]
    simp [s, hsl]
  have hdrop_len : (u.drop l).length = h + 1 := by rw [List.length_drop]; omega
  have hctake : c.take (h + 1) = u.drop l := by
    rw [show c = u.drop l ++ back from rfl, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hctail : (c.take (h + 1)).tail = u.drop (l + 1) := by
    rw [hctake, List.tail_drop]
  have hcat : s ++ (c.take (h + 1)).tail = u := by
    rw [hctail]; exact List.take_append_drop (l + 1) u
  have hnr : IsNRWalk G (s ++ (c.take (h + 1)).tail) := by
    rw [hcat]; exact isNRWalk_of_chain_nodup hch hnd
  refine ⟨l + h - l / 4, by omega, s, c, h, hs1, hcyc, hslast, by omega, by omega, by omega, hnr, ?_⟩
  rw [hcat]
  congr 1
  simp only [hsl, hdiv]
  omega

lemma exists_last_eq_idx {r q : List V} {m : ℕ} (hmr : m < r.length) (hmq : m < q.length)
    (h0 : r[0]'(by omega) = q[0]'(by omega)) (hm : r[m] ≠ q[m]) :
    ∃ (l : ℕ) (hl : l < m), r[l]'(by omega) = q[l]'(by omega) ∧
      ∀ (a : ℕ) (hal : l < a) (ham : a ≤ m), r[a]'(by omega) ≠ q[a]'(by omega) := by
  let S := (range (m + 1)).filter (fun i => r[i]? = q[i]?)
  have h0S : 0 ∈ S := by
    simp only [S, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h0]
  let l := S.max' ⟨0, h0S⟩
  have hlS : l ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hlm : l ≤ m := by
    have := (mem_filter.1 hlS).1
    rw [mem_range] at this; omega
  have hleq? : r[l]? = q[l]? := (mem_filter.1 hlS).2
  have hleq : r[l]'(by omega) = q[l]'(by omega) := by
    have h1 := hleq?
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hlt : l < m := by
    by_contra hge
    have hlm' : l = m := by omega
    have h1 := hleq?
    rw [hlm', List.getElem?_eq_getElem hmr, List.getElem?_eq_getElem hmq] at h1
    exact hm (Option.some.inj h1)
  refine ⟨l, hlt, hleq, fun a hal ham heq => ?_⟩
  have haS : a ∈ S := by
    simp only [S, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]
  have := Finset.le_max' S a haS
  omega

lemma mark_of_odd_shortcut {x : V} {k : ℕ} {r q : List V}
    (hr1 : r.head? = some x) (hrc : r.IsChain G.Adj) (hrl : r.length = k + 1)
    (hrd : ∀ (m : ℕ) (hm : m < r.length), G.dist x r[m] = m)
    (hq1 : q.head? = some x) (hqc : q.IsChain G.Adj) (hql : q.length = k + 1)
    (hqd : ∀ (m : ℕ) (hm : m < q.length), G.dist x q[m] = m)
    (hadj : G.Adj (r[k]'(by omega)) (q[k]'(by omega))) :
    ∃ j ≤ k, IsMarkPre G x (r.take (j + 1)) := by
  have hr0 : r[0]'(by omega) = x := by
    have hne : r ≠ [] := by intro h; rw [h] at hrl; simp at hrl
    rw [List.head?_eq_some_head hne, List.head_eq_getElem] at hr1
    exact Option.some.inj hr1
  have hq0 : q[0]'(by omega) = x := by
    have hne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
    rw [List.head?_eq_some_head hne, List.head_eq_getElem] at hq1
    exact Option.some.inj hq1
  obtain ⟨l, hlk, hleq, hmax⟩ := exists_last_eq_idx (by omega) (by omega) (hr0.trans hq0.symm)
    (G.ne_of_adj hadj)
  let back := (q.drop (l + 1)).reverse
  let c := r.drop l ++ back
  have hbl : back.length = k - l := by simp [back, hql]
  have hcl : c.length = 2 * (k - l) + 1 := by simp [c, hbl, hrl]; omega
  have hrnd : r.Nodup := nodup_of_dist_eq_idx hrd
  have hqnd : q.Nodup := nodup_of_dist_eq_idx hqd
  have hcnd : c.Nodup := by
    refine List.nodup_append.2 ⟨hrnd.drop, List.nodup_reverse.2 hqnd.drop, fun z hz1 z' hz2 hzz' => ?_⟩
    subst hzz'
    rw [List.mem_reverse] at hz2
    obtain ⟨a, ha, hza⟩ := List.getElem_of_mem hz1
    obtain ⟨b, hb, hzb⟩ := List.getElem_of_mem hz2
    rw [List.length_drop] at ha hb
    rw [List.getElem_drop] at hza hzb
    have hdist1 := hrd (l + a) (by omega)
    have hdist2 := hqd (l + 1 + b) (by omega)
    rw [hza] at hdist1
    rw [hzb] at hdist2
    have heq_idx : l + a = l + 1 + b := hdist1.symm.trans hdist2
    have hcontra : r[l + 1 + b]'(by omega) = q[l + 1 + b]'(by omega) := by
      have : r[l + a]'(by omega) = q[l + 1 + b]'(by omega) := hza.trans hzb.symm
      convert this using 2
      exact heq_idx.symm
    exact hmax (l + 1 + b) (by omega) (by omega) hcontra
  have hbc : back.IsChain G.Adj := by
    rw [show back = (q.drop (l + 1)).reverse from rfl, List.isChain_reverse]
    exact (hqc.drop (l + 1)).imp fun _ _ h => h.symm
  have hrdrop_ne : r.drop l ≠ [] := by simp; omega
  have hqdrop_ne : q.drop (l + 1) ≠ [] := by simp; omega
  have hcc : c.IsChain G.Adj := by
    refine List.isChain_append.2 ⟨hrc.drop l, hbc, fun u hu v hv => ?_⟩
    have hu' : u = r[k]'(by omega) := by
      rw [List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast (by intro h; rw [h] at hrl; simp at hrl),
        List.getLast_eq_getElem] at hu
      have := Option.some.inj hu
      simpa [hrl] using this.symm
    have hv' : v = q[k]'(by omega) := by
      rw [show back = (q.drop (l + 1)).reverse from rfl, List.head?_reverse,
        List.getLast?_drop, if_neg (by omega),
        List.getLast?_eq_some_getLast (by intro h; rw [h] at hql; simp at hql),
        List.getLast_eq_getElem] at hv
      have := Option.some.inj hv
      simpa [hql] using this.symm
    rw [hu', hv']; exact hadj
  have hclose : ∀ a b : V, c.head? = some a → c.getLast? = some b → G.Adj b a := by
    intro a b ha hb
    have ha' : a = q[l]'(by omega) := by
      rw [show c = r.drop l ++ back from rfl, List.head?_append_of_ne_nil _ hrdrop_ne,
        List.head?_drop, List.getElem?_eq_getElem (by omega)] at ha
      exact (Option.some.inj ha).symm.trans hleq
    have hb_ne : back ≠ [] := by intro h; rw [h] at hbl; simp at hbl; omega
    have hb' : b = q[l + 1]'(by omega) := by
      rw [show c = r.drop l ++ back from rfl, List.getLast?_append_of_ne_nil _ hb_ne,
        show back = (q.drop (l + 1)).reverse from rfl, List.getLast?_reverse,
        List.head?_drop, List.getElem?_eq_getElem (by omega)] at hb
      exact (Option.some.inj hb).symm
    rw [ha', hb']
    exact (List.isChain_iff_getElem.1 hqc l (by omega)).symm
  have hcyc : IsCycList G c := ⟨by rw [hcl]; omega, hcnd, hcc, hclose⟩
  have hdiv : c.length / 2 = r.length - 1 - l := by rw [hcl, hrl]; omega
  obtain ⟨j, hj, hmark⟩ := mark_of_geod_cyc hr1 hrc hrnd (by omega) hcyc hdiv
  exact ⟨j, by omega, hmark⟩

lemma mark_of_even_geod {x : V} {k : ℕ} {r q : List V}
    (hr1 : r.head? = some x) (hrc : r.IsChain G.Adj) (hrl : r.length = k + 2)
    (hrd : ∀ (m : ℕ) (hm : m < r.length), G.dist x r[m] = m)
    (hq1 : q.head? = some x) (hqc : q.IsChain G.Adj) (hql : q.length = k + 2)
    (hqd : ∀ (m : ℕ) (hm : m < q.length), G.dist x q[m] = m)
    (hend : r[k + 1]'(by omega) = q[k + 1]'(by omega))
    (hne : r[k]'(by omega) ≠ q[k]'(by omega)) :
    ∃ j ≤ k + 1, IsMarkPre G x (r.take (j + 1)) := by
  have hr0 : r[0]'(by omega) = x := by
    have h0 : r ≠ [] := by intro h; rw [h] at hrl; simp at hrl
    rw [List.head?_eq_some_head h0, List.head_eq_getElem] at hr1
    exact Option.some.inj hr1
  have hq0 : q[0]'(by omega) = x := by
    have h0 : q ≠ [] := by intro h; rw [h] at hql; simp at hql
    rw [List.head?_eq_some_head h0, List.head_eq_getElem] at hq1
    exact Option.some.inj hq1
  obtain ⟨l, hlk, hleq, hmax⟩ := exists_last_eq_idx (by omega) (by omega) (hr0.trans hq0.symm) hne
  let qmid := (q.drop (l + 1)).dropLast
  let back := qmid.reverse
  let c := r.drop l ++ back
  have hqml : qmid.length = k - l := by simp [qmid, hql]; omega
  have hbl : back.length = k - l := by simp [back, hqml]
  have hcl : c.length = 2 * (k + 1 - l) := by simp [c, hbl, hrl]; omega
  have hrnd : r.Nodup := nodup_of_dist_eq_idx hrd
  have hqnd : q.Nodup := nodup_of_dist_eq_idx hqd
  have hqmnd : qmid.Nodup := hqnd.drop.sublist (List.dropLast_sublist _)
  have hcnd : c.Nodup := by
    refine List.nodup_append.2 ⟨hrnd.drop, List.nodup_reverse.2 hqmnd, fun z hz1 z' hz2 hzz' => ?_⟩
    subst hzz'
    rw [List.mem_reverse] at hz2
    obtain ⟨a, ha, hza⟩ := List.getElem_of_mem hz1
    obtain ⟨b, hb, hzb⟩ := List.getElem_of_mem hz2
    rw [List.length_drop] at ha
    rw [List.getElem_drop] at hza
    have hzb' : q[l + 1 + b]'(by omega) = z := by
      have : qmid[b] = (q.drop (l + 1))[b]'(by simp [hql]; omega) := List.getElem_dropLast hb
      rw [← hzb, this, List.getElem_drop]
    have hdist1 := hrd (l + a) (by omega)
    have hdist2 := hqd (l + 1 + b) (by omega)
    rw [hza] at hdist1
    rw [hzb'] at hdist2
    have heq_idx : l + a = l + 1 + b := hdist1.symm.trans hdist2
    have hcontra : r[l + 1 + b]'(by omega) = q[l + 1 + b]'(by omega) := by
      have : r[l + a]'(by omega) = q[l + 1 + b]'(by omega) := hza.trans hzb'.symm
      convert this using 2
      exact heq_idx.symm
    exact hmax (l + 1 + b) (by omega) (by omega) hcontra
  have hbc : back.IsChain G.Adj := by
    rw [show back = qmid.reverse from rfl, List.isChain_reverse]
    exact ((hqc.drop (l + 1)).dropLast).imp fun _ _ h => h.symm
  have hrdrop_ne : r.drop l ≠ [] := by simp; omega
  have hqmne : qmid ≠ [] := by intro h; rw [h] at hqml; simp at hqml; omega
  have hcc : c.IsChain G.Adj := by
    refine List.isChain_append.2 ⟨hrc.drop l, hbc, fun u hu v hv => ?_⟩
    have hu' : u = q[k + 1]'(by omega) := by
      rw [List.getLast?_drop, if_neg (by omega),
        List.getLast?_eq_some_getLast (by intro h; rw [h] at hrl; simp at hrl),
        List.getLast_eq_getElem] at hu
      have : r[r.length - 1]'(by omega) = u := Option.some.inj hu
      rw [← this]
      simpa [hrl] using hend
    have hv' : v = q[k]'(by omega) := by
      rw [show back = qmid.reverse from rfl, List.head?_reverse,
        List.getLast?_eq_some_getLast hqmne, List.getLast_eq_getElem] at hv
      have h1 : qmid[qmid.length - 1]'(by omega) = v := Option.some.inj hv
      rw [← h1]
      have hlt_qm : qmid.length - 1 < (q.drop (l + 1)).dropLast.length := by
        change qmid.length - 1 < qmid.length; omega
      have h2 : qmid[qmid.length - 1]'(by omega) =
          (q.drop (l + 1))[qmid.length - 1]'(by simp [hql]; omega) :=
        List.getElem_dropLast hlt_qm
      rw [h2, List.getElem_drop]
      congr 1; omega
    rw [hu', hv']
    exact (List.isChain_iff_getElem.1 hqc k (by omega)).symm
  have hclose : ∀ a b : V, c.head? = some a → c.getLast? = some b → G.Adj b a := by
    intro a b ha hb
    have ha' : a = q[l]'(by omega) := by
      rw [show c = r.drop l ++ back from rfl, List.head?_append_of_ne_nil _ hrdrop_ne,
        List.head?_drop, List.getElem?_eq_getElem (by omega)] at ha
      exact (Option.some.inj ha).symm.trans hleq
    have hb_ne : back ≠ [] := by intro h; rw [h] at hbl; simp at hbl; omega
    have hb' : b = q[l + 1]'(by omega) := by
      rw [show c = r.drop l ++ back from rfl, List.getLast?_append_of_ne_nil _ hb_ne,
        show back = qmid.reverse from rfl, List.getLast?_reverse,
        List.head?_eq_some_head hqmne, List.head_eq_getElem] at hb
      have h1 : qmid[0]'(by omega) = b := Option.some.inj hb
      rw [← h1]
      have hlt_qm0 : 0 < (q.drop (l + 1)).dropLast.length := by
        change 0 < qmid.length; omega
      have h2 : qmid[0]'(by omega) = (q.drop (l + 1))[0]'(by simp [hql]; omega) :=
        List.getElem_dropLast hlt_qm0
      rw [h2, List.getElem_drop]
    rw [ha', hb']
    exact (List.isChain_iff_getElem.1 hqc l (by omega)).symm
  have hcyc : IsCycList G c := ⟨by rw [hcl]; omega, hcnd, hcc, hclose⟩
  have hdiv : c.length / 2 = r.length - 1 - l := by rw [hcl, hrl]; omega
  obtain ⟨j, hj, hmark⟩ := mark_of_geod_cyc hr1 hrc hrnd (by omega) hcyc hdiv
  exact ⟨j, by omega, hmark⟩

end GraphLemmas

/-! ## Neighbor slots and non-reversing walk evaluator -/

section Eval

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma exists_nbr (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∃ nbr : V → Fin (d + 1) → Option V,
      (∀ v i w, nbr v i = some w → G.Adj v w) ∧
      (∀ v i j w, nbr v i = some w → nbr v j = some w → i = j) ∧
      (∀ v w, G.Adj v w → ∃ i, nbr v i = some w) := by
  classical
  let e : ∀ v, ↥(G.neighborFinset v) ≃ Fin (G.neighborFinset v).card :=
    fun v => (G.neighborFinset v).equivFin
  let nbr : V → Fin (d + 1) → Option V := fun v i =>
    if h : i.val < (G.neighborFinset v).card then some ((e v).symm ⟨i.val, h⟩).val else none
  refine ⟨nbr, ?_, ?_, ?_⟩
  · intro v i w hw
    dsimp only [nbr] at hw
    split_ifs at hw with h
    have hmem := ((e v).symm ⟨i.val, h⟩).property
    have heq : ((e v).symm ⟨i.val, h⟩).val = w := Option.some.inj hw
    rw [← heq]
    exact (G.mem_neighborFinset v _).1 hmem
  · intro v i j w hi hj
    dsimp only [nbr] at hi hj
    split_ifs at hi with h1
    split_ifs at hj with h2
    have hval : ((e v).symm ⟨i.val, h1⟩).val = ((e v).symm ⟨j.val, h2⟩).val :=
      (Option.some.inj hi).trans (Option.some.inj hj).symm
    have hsub : (e v).symm ⟨i.val, h1⟩ = (e v).symm ⟨j.val, h2⟩ := Subtype.ext hval
    have hfin : (⟨i.val, h1⟩ : Fin (G.neighborFinset v).card) = ⟨j.val, h2⟩ :=
      (e v).symm.injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro v w hadj
    have hmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 hadj
    let k := e v ⟨w, hmem⟩
    have hcard : (G.neighborFinset v).card ≤ d + 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
    dsimp only [nbr]
    rw [dif_pos k.isLt]
    congr 1
    have hfin : (⟨k.val, k.isLt⟩ : Fin (G.neighborFinset v).card) = k := Fin.eta k k.isLt
    rw [hfin]
    exact congrArg Subtype.val ((e v).symm_apply_apply ⟨w, hmem⟩)

def prevOf (prev : Option V) (r : List V) : Option V :=
  if r.length ≤ 1 then prev else r.dropLast.getLast?

lemma prevOf_cons (prev : Option V) (v : V) {r : List V} (hne : r ≠ []) :
    prevOf prev (v :: r) = prevOf (some v) r := by
  cases r with
  | nil => exact absurd rfl hne
  | cons u rs =>
    cases rs with
    | nil => simp [prevOf]
    | cons u2 rs2 => simp [prevOf]

def evalFrom (nbr : V → Fin (d + 1) → Option V) (v : V) (prev : Option V) :
    List (Fin (d + 1)) → Option (List V)
  | [] => some [v]
  | i :: rest =>
    match nbr v i with
    | none => none
    | some w =>
      if prev = some w then none
      else (evalFrom nbr w (some v) rest).map (v :: ·)

lemma evalFrom_head? {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r : List V} (h : evalFrom nbr v prev γ = some r) :
    r.head? = some v := by
  cases γ with
  | nil => simp [evalFrom] at h; subst h; rfl
  | cons i rest =>
    simp only [evalFrom] at h
    cases hn : nbr v i with
    | none => simp [hn] at h
    | some w =>
      simp only [hn] at h
      split_ifs at h with hp
      cases he : evalFrom nbr w (some v) rest with
      | none => simp [he] at h
      | some r' => simp [he] at h; subst h; rfl

lemma evalFrom_ne_nil {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r : List V} (h : evalFrom nbr v prev γ = some r) : r ≠ [] := by
  intro h0; have := evalFrom_head? h; rw [h0] at this; simp at this

lemma evalFrom_length {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r : List V} (h : evalFrom nbr v prev γ = some r) :
    r.length = γ.length + 1 := by
  induction γ generalizing v prev r with
  | nil => simp [evalFrom] at h; subst h; rfl
  | cons i rest ih =>
    simp only [evalFrom] at h
    cases hn : nbr v i with
    | none => simp [hn] at h
    | some w =>
      simp only [hn] at h
      split_ifs at h with hp
      cases he : evalFrom nbr w (some v) rest with
      | none => simp [he] at h
      | some r' =>
        simp [he] at h; subst h
        simp [ih he]

lemma evalFrom_append_singleton_none {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} (j : Fin (d + 1)) (h : evalFrom nbr v prev γ = none) :
    evalFrom nbr v prev (γ ++ [j]) = none := by
  induction γ generalizing v prev with
  | nil => simp [evalFrom] at h
  | cons i rest ih =>
    simp only [List.cons_append, evalFrom] at h ⊢
    cases hn : nbr v i with
    | none => simp
    | some w =>
      simp only [hn] at h ⊢
      split_ifs at h ⊢ with hp
      · rfl
      · cases he : evalFrom nbr w (some v) rest with
        | none => rw [ih he]; rfl
        | some r' => simp [he] at h

lemma evalFrom_append_singleton_some {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r : List V} (j : Fin (d + 1))
    (h : evalFrom nbr v prev γ = some r) :
    evalFrom nbr v prev (γ ++ [j]) =
      match nbr (r.getLastD v) j with
      | none => none
      | some w => if prevOf prev r = some w then none else some (r ++ [w]) := by
  induction γ generalizing v prev r with
  | nil =>
    simp only [evalFrom, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, evalFrom, List.getLastD, prevOf, List.length_singleton,
      le_refl, ↓reduceIte]
    cases hnj : nbr v j <;> simp [hnj]
  | cons i rest ih =>
    simp only [evalFrom] at h
    cases hn : nbr v i with
    | none => simp [hn] at h
    | some u =>
      simp only [hn] at h
      split_ifs at h with hp
      cases he : evalFrom nbr u (some v) rest with
      | none => simp [he] at h
      | some r' =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst h
        have hr'ne : r' ≠ [] := evalFrom_ne_nil he
        have hlast : (v :: r').getLastD v = r'.getLastD u := by
          cases r' with
          | nil => exact absurd rfl hr'ne
          | cons a as => simp only [List.getLastD_cons]
        have hprev : prevOf prev (v :: r') = prevOf (some v) r' := prevOf_cons prev v hr'ne
        simp only [List.cons_append, evalFrom, hn, hp, ↓reduceIte, ih he, hlast, hprev]
        cases hnj : nbr (r'.getLastD u) j with
        | none => rfl
        | some w =>
          dsimp only
          split_ifs <;> simp

lemma evalFrom_append_singleton_eq_some {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r r' : List V} {j : Fin (d + 1)}
    (hγ : evalFrom nbr v prev γ = some r')
    (h : evalFrom nbr v prev (γ ++ [j]) = some r) :
    ∃ w, nbr (r'.getLastD v) j = some w ∧ prevOf prev r' ≠ some w ∧ r = r' ++ [w] := by
  rw [evalFrom_append_singleton_some j hγ] at h
  generalize hn : nbr (r'.getLastD v) j = o at h
  cases o with
  | none => simp at h
  | some w =>
    dsimp only at h
    split_ifs at h with hp
    exact ⟨w, rfl, hp, (Option.some.inj h).symm⟩

lemma evalFrom_append_singleton_of_nbr {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {γ : List (Fin (d + 1))} {r' : List V} {j : Fin (d + 1)} {w : V}
    (hγ : evalFrom nbr v prev γ = some r')
    (hn : nbr (r'.getLastD v) j = some w) (hp : prevOf prev r' ≠ some w) :
    evalFrom nbr v prev (γ ++ [j]) = some (r' ++ [w]) := by
  rw [evalFrom_append_singleton_some j hγ, hn]
  dsimp only
  rw [if_neg hp]

lemma evalFrom_isSome_of_prefix {nbr : V → Fin (d + 1) → Option V} {v : V} {prev : Option V}
    {δ γ : List (Fin (d + 1))} (hpre : δ <+: γ) (h : (evalFrom nbr v prev γ).isSome) :
    (evalFrom nbr v prev δ).isSome := by
  rcases hpre with ⟨suf, rfl⟩
  induction suf using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton suf' j ih =>
    apply ih
    rw [← List.append_assoc] at h
    cases he : evalFrom nbr v prev (δ ++ suf') with
    | none =>
      rw [evalFrom_append_singleton_none j he] at h
      simp at h
    | some _ => simp

lemma evalFrom_isChain {nbr : V → Fin (d + 1) → Option V}
    (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w)
    {x : V} {pre : Option V} {γ : List (Fin (d + 1))} {r : List V}
    (h : evalFrom nbr x pre γ = some r) : r.IsChain G.Adj := by
  induction γ using List.reverseRecOn generalizing r with
  | nil => simp [evalFrom] at h; subst h; exact List.isChain_singleton x
  | append_singleton γ' j ih =>
    cases he : evalFrom nbr x pre γ' with
    | none => rw [evalFrom_append_singleton_none j he] at h; simp at h
    | some r' =>
      obtain ⟨w, hn, _, rfl⟩ := evalFrom_append_singleton_eq_some he h
      refine List.isChain_append.2 ⟨ih he, List.isChain_singleton w, fun a ha b hb => ?_⟩
      have hr'ne : r' ≠ [] := evalFrom_ne_nil he
      rw [List.getLast?_eq_some_getLast hr'ne] at ha
      have ha' : a = r'.getLastD x := by
        simp only [Option.mem_def, Option.some.injEq] at ha
        simpa [List.getLast?_eq_some_getLast hr'ne] using ha.symm
      have hb' : b = w := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        exact hb.symm
      rw [ha', hb']
      exact hnbr_adj _ j _ hn

end Eval

/-! ## The stopped raw cut and its IND induction -/

section RawCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

def isStopped (nbr : V → Fin (d + 1) → Option V) (x : V) (pre : Option V) (n : ℕ)
    (γ : List (Fin (d + 1))) : Prop :=
  γ.length = n ∨ ∃ r, evalFrom nbr x pre γ = some r ∧ IsMarkPre G x r

def mkCut (nbr : V → Fin (d + 1) → Option V) (x : V) (pre : Option V) (n : ℕ) : Cut V d := by
  classical
  let S := (wordsLe (Fin (d + 1)) n).filter (fun γ =>
    (evalFrom nbr x pre γ).isSome ∧ ∀ δ, δ <+: γ → ¬ isStopped G d nbr x pre n δ)
  let P := (wordsLe (Fin (d + 1)) n).filter (fun γ =>
    (evalFrom nbr x pre γ).isSome ∧ γ ≠ [] ∧ γ.dropLast ∈ S ∧ isStopped G d nbr x pre n γ)
  let lab : List (Fin (d + 1)) → V := fun γ =>
    match evalFrom nbr x pre γ with
    | some r => r.getLastD x
    | none => x
  exact ⟨S, P, lab⟩

variable {G d}
variable {nbr : V → Fin (d + 1) → Option V} {x : V} {pre : Option V} {n : ℕ}

lemma mem_mkCut_S {γ : List (Fin (d + 1))} :
    γ ∈ (mkCut G d nbr x pre n).S ↔
      γ.length ≤ n ∧ (evalFrom nbr x pre γ).isSome ∧
        ∀ δ, δ <+: γ → ¬ isStopped G d nbr x pre n δ := by
  classical
  simp [mkCut, mem_wordsLe, and_assoc]

lemma mem_mkCut_P {γ : List (Fin (d + 1))} :
    γ ∈ (mkCut G d nbr x pre n).P ↔
      γ.length ≤ n ∧ (evalFrom nbr x pre γ).isSome ∧ γ ≠ [] ∧
        γ.dropLast ∈ (mkCut G d nbr x pre n).S ∧ isStopped G d nbr x pre n γ := by
  classical
  simp [mkCut, mem_wordsLe, and_assoc]

lemma mkCut_lab_of_some {γ : List (Fin (d + 1))} {r : List V}
    (h : evalFrom nbr x pre γ = some r) :
    (mkCut G d nbr x pre n).lab γ = r.getLastD x := by
  classical
  simp [mkCut, h]

lemma mkCut_valid {γ : List (Fin (d + 1))}
    (h : γ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P) :
    (evalFrom nbr x pre γ).isSome := by
  rcases Finset.mem_union.1 h with hS | hP
  · exact (mem_mkCut_S.1 hS).2.1
  · exact (mem_mkCut_P.1 hP).2.1

lemma route_nil (T : Cut V d) : route d T [] = [T.lab []] := by simp [route]

lemma route_concat (T : Cut V d) (γ : List (Fin (d + 1))) (i : Fin (d + 1)) :
    route d T (γ ++ [i]) = route d T γ ++ [T.lab (γ ++ [i])] := by
  simp [route, List.inits_append]

lemma length_route (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).length = γ.length + 1 := by simp [route]

lemma route_getLast? (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).getLast? = some (T.lab γ) := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i _ => rw [route_concat]; simp

lemma route_head? (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).head? = some (T.lab []) := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i ih =>
    have hne : route d T γ' ≠ [] := by intro h; have := length_route T γ'; rw [h] at this; simp at this
    rw [route_concat, List.head?_append_of_ne_nil _ hne, ih]

lemma route_take (T : Cut V d) (γ : List (Fin (d + 1))) {j : ℕ} (hj : j ≤ γ.length) :
    route d T (γ.take j) = (route d T γ).take (j + 1) := by
  induction γ using List.reverseRecOn with
  | nil =>
    have : j = 0 := by simpa using hj
    subst this; simp [route_nil]
  | append_singleton γ' i ih =>
    by_cases hje : j = γ'.length + 1
    · subst hje
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [length_route]; simp)]
    · have hj' : j ≤ γ'.length := by simp at hj; omega
      rw [List.take_append_of_le_length hj', route_concat,
        List.take_append_of_le_length (by rw [length_route]; omega), ih hj']

lemma route_getElem (T : Cut V d) (γ : List (Fin (d + 1))) {m : ℕ} (hm : m < (route d T γ).length) :
    (route d T γ)[m] = T.lab (γ.take m) := by
  have hm' : m ≤ γ.length := by rw [length_route] at hm; omega
  have h1 := route_getLast? T (γ.take m)
  rw [route_take T γ hm'] at h1
  have hrne : route d T γ ≠ [] := by
    intro h; have := length_route T γ; rw [h] at this; simp at this
  have hne : (route d T γ).take (m + 1) ≠ [] := by simp [hrne]
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at h1
  have hlen : ((route d T γ).take (m + 1)).length = m + 1 :=
    List.length_take_of_le (by rw [length_route]; omega)
  have h2 := Option.some.inj h1
  simpa [hlen] using h2

lemma mkCut_route_eq_evalFrom {γ : List (Fin (d + 1))} {r : List V}
    (h : evalFrom nbr x pre γ = some r) :
    route d (mkCut G d nbr x pre n) γ = r := by
  induction γ using List.reverseRecOn generalizing r with
  | nil =>
    simp [evalFrom] at h; subst h
    rw [route_nil, mkCut_lab_of_some (r := [x]) rfl]
    rfl
  | append_singleton γ' j ih =>
    cases he : evalFrom nbr x pre γ' with
    | none => rw [evalFrom_append_singleton_none j he] at h; simp at h
    | some r' =>
      obtain ⟨w, hn, hp, rfl⟩ := evalFrom_append_singleton_eq_some he h
      have heval : evalFrom nbr x pre (γ' ++ [j]) = some (r' ++ [w]) :=
        evalFrom_append_singleton_of_nbr he hn hp
      rw [route_concat, ih he, mkCut_lab_of_some heval]
      simp

lemma mkCut_prefix_mem_S {γ δ : List (Fin (d + 1))}
    (hγ : γ ∈ (mkCut G d nbr x pre n).S) (hδ : δ <+: γ) :
    δ ∈ (mkCut G d nbr x pre n).S := by
  obtain ⟨hlen, hval, hns⟩ := mem_mkCut_S.1 hγ
  exact mem_mkCut_S.2 ⟨hδ.length_le.trans hlen, evalFrom_isSome_of_prefix hδ hval,
    fun τ hτ => hns τ (hτ.trans hδ)⟩

lemma mkCut_no_mark_prefix {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (mkCut G d nbr x pre n).S) {j : ℕ} (hj : j ≤ γ.length) :
    ¬ IsMarkPre G x ((route d (mkCut G d nbr x pre n) γ).take (j + 1)) := by
  intro hmark
  have hpre : γ.take j <+: γ := List.take_prefix j γ
  have htakeS : γ.take j ∈ (mkCut G d nbr x pre n).S := mkCut_prefix_mem_S hγ hpre
  obtain ⟨_, hval, hns⟩ := mem_mkCut_S.1 htakeS
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hval
  have hreq : route d (mkCut G d nbr x pre n) (γ.take j) = r := mkCut_route_eq_evalFrom hr
  rw [← route_take _ _ hj, hreq] at hmark
  exact hns (γ.take j) List.prefix_rfl (Or.inr ⟨r, hr, hmark⟩)

lemma mkCut_root_mem (hn : 1 ≤ n) : ([] : List (Fin (d + 1))) ∈ (mkCut G d nbr x pre n).S := by
  refine mem_mkCut_S.2 ⟨by simp, by simp [evalFrom], fun δ hδ hstop => ?_⟩
  have hnil : δ = [] := List.prefix_nil.1 hδ
  subst hnil
  rcases hstop with hlen | ⟨r, hr, hmark⟩
  · simp at hlen; omega
  · simp [evalFrom] at hr; subst hr
    exact not_isMarkPre_singleton hmark

lemma mkCut_root_lab : (mkCut G d nbr x pre n).lab [] = x := by
  rw [mkCut_lab_of_some (r := [x]) rfl]; rfl

lemma mkCut_disj : Disjoint (mkCut G d nbr x pre n).S (mkCut G d nbr x pre n).P := by
  rw [Finset.disjoint_left]
  intro γ hS hP
  exact (mem_mkCut_S.1 hS).2.2 γ List.prefix_rfl (mem_mkCut_P.1 hP).2.2.2.2

lemma mkCut_par_mem :
    ∀ γ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P,
      γ ≠ [] → γ.dropLast ∈ (mkCut G d nbr x pre n).S := by
  intro γ hγ _
  rcases Finset.mem_union.1 hγ with hS | hP
  · exact mkCut_prefix_mem_S hS (List.dropLast_prefix γ)
  · exact (mem_mkCut_P.1 hP).2.2.2.1

lemma mkCut_adj (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w) :
    ∀ γ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P,
      γ ≠ [] → G.Adj ((mkCut G d nbr x pre n).lab γ.dropLast) ((mkCut G d nbr x pre n).lab γ) := by
  intro γ hγ hne
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mkCut_valid hγ)
  have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdlS : γ.dropLast ∈ (mkCut G d nbr x pre n).S := mkCut_par_mem γ hγ hne
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hdlS).2.1
  have hr_sp : evalFrom nbr x pre (γ.dropLast ++ [γ.getLast hne]) = some r := by rwa [← hsplit]
  obtain ⟨w, hn, _, rfl⟩ := evalFrom_append_singleton_eq_some hr' hr_sp
  rw [mkCut_lab_of_some hr', mkCut_lab_of_some hr]
  simpa using hnbr_adj _ _ _ hn

lemma mkCut_kids_inj (hnbr_inj : ∀ v i j w, nbr v i = some w → nbr v j = some w → i = j) :
    ∀ (γ : List (Fin (d + 1))) (i j : Fin (d + 1)),
      γ ++ [i] ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P →
      γ ++ [j] ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P →
      (mkCut G d nbr x pre n).lab (γ ++ [i]) = (mkCut G d nbr x pre n).lab (γ ++ [j]) →
      i = j := by
  intro γ i j hi hj heq
  have hγS : γ ∈ (mkCut G d nbr x pre n).S := by
    have := mkCut_par_mem (γ ++ [i]) hi (by simp); simpa using this
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hγS).2.1
  obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.1 (mkCut_valid hi)
  obtain ⟨rj, hrj⟩ := Option.isSome_iff_exists.1 (mkCut_valid hj)
  obtain ⟨wi, hni, _, rfl⟩ := evalFrom_append_singleton_eq_some hr hri
  obtain ⟨wj, hnj, _, rfl⟩ := evalFrom_append_singleton_eq_some hr hrj
  rw [mkCut_lab_of_some hri, mkCut_lab_of_some hrj] at heq
  simp at heq
  subst heq
  exact hnbr_inj _ i j _ hni hnj

lemma mkCut_no_back :
    ∀ (γ : List (Fin (d + 1))) (i : Fin (d + 1)),
      γ ++ [i] ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P →
      (γ ≠ [] → (mkCut G d nbr x pre n).lab (γ ++ [i]) ≠ (mkCut G d nbr x pre n).lab γ.dropLast) ∧
      (γ = [] → pre ≠ some ((mkCut G d nbr x pre n).lab [i])) := by
  intro γ i hi
  have hγS : γ ∈ (mkCut G d nbr x pre n).S := by
    have := mkCut_par_mem (γ ++ [i]) hi (by simp); simpa using this
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hγS).2.1
  obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.1 (mkCut_valid hi)
  obtain ⟨w, _, hp, rfl⟩ := evalFrom_append_singleton_eq_some hr hri
  have hlabi : (mkCut G d nbr x pre n).lab (γ ++ [i]) = w := by
    rw [mkCut_lab_of_some hri]; simp
  refine ⟨fun hne => ?_, fun hnil => ?_⟩
  · have hdlS : γ.dropLast ∈ (mkCut G d nbr x pre n).S := mkCut_prefix_mem_S hγS (List.dropLast_prefix γ)
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hdlS).2.1
    have hrlen : r.length = γ.length + 1 := evalFrom_length hr
    have hgt1 : ¬ r.length ≤ 1 := by
      have : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
      omega
    have hprev : prevOf pre r = r.dropLast.getLast? := by simp [prevOf, hgt1]
    have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hr_split : evalFrom nbr x pre (γ.dropLast ++ [γ.getLast hne]) = some r := by
      rwa [← hsplit]
    obtain ⟨v, _, _, hr_eq⟩ := evalFrom_append_singleton_eq_some hr0 hr_split
    have hr_dl : r.dropLast = r0 := by rw [hr_eq, List.dropLast_concat]
    have hr0ne : r0 ≠ [] := evalFrom_ne_nil hr0
    have hr0last : r0.getLast? = some (r0.getLastD x) := by
      simp [List.getLast?_eq_some_getLast hr0ne]
    rw [hlabi, mkCut_lab_of_some hr0]
    intro heq
    rw [hprev, hr_dl, hr0last, heq] at hp
    exact hp rfl
  · subst hnil
    simp [evalFrom] at hr; subst hr
    simp only [prevOf, List.length_singleton, le_refl, ↓reduceIte] at hp
    rw [show (mkCut G d nbr x pre n).lab [i] = w from hlabi]
    exact hp

lemma mkCut_complete (hnbr_surj : ∀ v w, G.Adj v w → ∃ i, nbr v i = some w) :
    ∀ γ ∈ (mkCut G d nbr x pre n).S, ∀ z : V, G.Adj ((mkCut G d nbr x pre n).lab γ) z →
      (γ ≠ [] ∧ z = (mkCut G d nbr x pre n).lab γ.dropLast) ∨ (γ = [] ∧ pre = some z) ∨
        ∃ i, γ ++ [i] ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P ∧
          (mkCut G d nbr x pre n).lab (γ ++ [i]) = z := by
  intro γ hγ z hadj
  obtain ⟨hlen, hval, hns⟩ := mem_mkCut_S.1 hγ
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hval
  have hlab : (mkCut G d nbr x pre n).lab γ = r.getLastD x := mkCut_lab_of_some hr
  rw [hlab] at hadj
  obtain ⟨i, hi⟩ := hnbr_surj (r.getLastD x) z hadj
  by_cases hp : prevOf pre r = some z
  · by_cases hnil : γ = []
    · subst hnil
      simp [evalFrom] at hr; subst hr
      simp [prevOf] at hp
      exact Or.inr (Or.inl ⟨rfl, hp⟩)
    · left
      refine ⟨hnil, ?_⟩
      have hdlS : γ.dropLast ∈ (mkCut G d nbr x pre n).S := mkCut_prefix_mem_S hγ (List.dropLast_prefix γ)
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hdlS).2.1
      have hrlen : r.length = γ.length + 1 := evalFrom_length hr
      have hgt1 : ¬ r.length ≤ 1 := by
        have : 1 ≤ γ.length := List.length_pos_of_ne_nil hnil; omega
      have hprev : prevOf pre r = r.dropLast.getLast? := by simp [prevOf, hgt1]
      have hsplit : γ = γ.dropLast ++ [γ.getLast hnil] := (List.dropLast_append_getLast hnil).symm
      have hr_split : evalFrom nbr x pre (γ.dropLast ++ [γ.getLast hnil]) = some r := by
        rwa [← hsplit]
      obtain ⟨v, _, _, hr_eq⟩ := evalFrom_append_singleton_eq_some hr0 hr_split
      have hr_dl : r.dropLast = r0 := by rw [hr_eq, List.dropLast_concat]
      have hr0ne : r0 ≠ [] := evalFrom_ne_nil hr0
      have hr0last : r0.getLast? = some (r0.getLastD x) := by
        simp [List.getLast?_eq_some_getLast hr0ne]
      rw [hprev, hr_dl, hr0last] at hp
      rw [mkCut_lab_of_some hr0]
      exact (Option.some.inj hp).symm
  · right; right
    have heval : evalFrom nbr x pre (γ ++ [i]) = some (r ++ [z]) :=
      evalFrom_append_singleton_of_nbr hr hi hp
    have hlt : γ.length < n := by
      have hne : γ.length ≠ n := fun h => hns γ List.prefix_rfl (Or.inl h)
      omega
    have hlen' : (γ ++ [i]).length ≤ n := by simp; omega
    have hlab' : (mkCut G d nbr x pre n).lab (γ ++ [i]) = z := by
      rw [mkCut_lab_of_some heval]; simp
    refine ⟨i, ?_, hlab'⟩
    by_cases hstop : isStopped G d nbr x pre n (γ ++ [i])
    · exact Finset.mem_union_right _ (mem_mkCut_P.2 ⟨hlen', by simp [heval], by simp, by simpa using hγ, hstop⟩)
    · refine Finset.mem_union_left _ (mem_mkCut_S.2 ⟨hlen', by simp [heval], fun δ hδ => ?_⟩)
      rcases List.prefix_concat_iff.1 hδ with rfl | hδ'
      · exact hstop
      · exact hns δ hδ'

lemma mkCut_depthLe : DepthLe d pre (mkCut G d nbr x pre n) n := by
  refine ⟨fun γ hγ => (mem_mkCut_P.1 hγ).1, fun γ hγ _ => ?_⟩
  obtain ⟨hlen, _, hns⟩ := mem_mkCut_S.1 hγ
  have hne : γ.length ≠ n := fun h => hns γ List.prefix_rfl (Or.inl h)
  omega

lemma mkCut_leaf_mark :
    ∀ γ ∈ (mkCut G d nbr x pre n).P, γ.length < n →
      IsMarkPre G x (route d (mkCut G d nbr x pre n) γ) := by
  intro γ hγ hlt
  obtain ⟨_, _, _, _, hstop⟩ := mem_mkCut_P.1 hγ
  rcases hstop with heq | ⟨r, hr, hmark⟩
  · omega
  · rwa [mkCut_route_eq_evalFrom hr]

lemma mkCut_eq_of_route_eq (hnbr_inj : ∀ v i j w, nbr v i = some w → nbr v j = some w → i = j) :
    ∀ γ₁ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P,
      ∀ γ₂ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P,
        route d (mkCut G d nbr x pre n) γ₁ = route d (mkCut G d nbr x pre n) γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ using List.reverseRecOn with
  | nil =>
    intro _ γ₂ _ hreq
    have hlen : γ₂.length = 0 := by
      have := congrArg List.length hreq
      simp only [length_route, List.length_nil] at this; omega
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  | append_singleton γ₁' i₁ ih =>
    intro h₁ γ₂ h₂ hreq
    have hne₂ : γ₂ ≠ [] := by
      intro h0; subst h0
      have := congrArg List.length hreq
      simp [length_route] at this
    have hsplit : γ₂ = γ₂.dropLast ++ [γ₂.getLast hne₂] := (List.dropLast_append_getLast hne₂).symm
    set γ₂' := γ₂.dropLast
    set i₂ := γ₂.getLast hne₂
    rw [hsplit] at h₂ hreq
    rw [route_concat, route_concat] at hreq
    have hpar₁ : γ₁' ∈ (mkCut G d nbr x pre n).S := by
      have := mkCut_par_mem (γ₁' ++ [i₁]) h₁ (by simp); simpa using this
    have hpar₂ : γ₂' ∈ (mkCut G d nbr x pre n).S := by
      have := mkCut_par_mem (γ₂' ++ [i₂]) h₂ (by simp); simpa using this
    have hlen_eq : (route d (mkCut G d nbr x pre n) γ₁').length =
        (route d (mkCut G d nbr x pre n) γ₂').length := by
      have := congrArg List.length hreq
      simp at this; exact this
    have ⟨hreq', hlab_eq⟩ := List.append_inj hreq hlen_eq
    have hγ' : γ₁' = γ₂' := ih (Finset.mem_union_left _ hpar₁) γ₂' (Finset.mem_union_left _ hpar₂) hreq'
    rw [hγ'] at h₁ hlab_eq ⊢
    have hlab_eq' : (mkCut G d nbr x pre n).lab (γ₂' ++ [i₁]) =
        (mkCut G d nbr x pre n).lab (γ₂' ++ [i₂]) := by simpa using hlab_eq
    have hi : i₁ = i₂ := mkCut_kids_inj hnbr_inj γ₂' i₁ i₂ h₁ h₂ hlab_eq'
    rw [hsplit, hi]

/-- Joint strong induction on depth `k`: geodesic on `S ∪ P` and unique geodesic on `S`. -/
lemma mkCut_geod_and_uniq
    (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w) :
    ∀ k : ℕ,
      (∀ γ ∈ (mkCut G d nbr x pre n).S ∪ (mkCut G d nbr x pre n).P,
        γ.length = k → G.dist x ((mkCut G d nbr x pre n).lab γ) = k) ∧
      (∀ γ ∈ (mkCut G d nbr x pre n).S, γ.length = k →
        ∀ q : List V, q.head? = some x → q.getLast? = some ((mkCut G d nbr x pre n).lab γ) →
          q.IsChain G.Adj → q.length = k + 1 → q = route d (mkCut G d nbr x pre n) γ) := by
  set T := mkCut G d nbr x pre n
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro γ _ hlen
        have hnil : γ = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        rw [mkCut_root_lab]; exact SimpleGraph.dist_self
      · intro γ _ hlen q hq1 _ _ hql
        have hnil : γ = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        rw [route_nil, mkCut_root_lab]
        cases q with
        | nil => simp at hql
        | cons a qs =>
          cases qs with
          | nil => simpa using hq1
          | cons _ _ => simp at hql
    | succ k =>
      have hGeod : ∀ γ ∈ T.S ∪ T.P, γ.length = k + 1 → G.dist x (T.lab γ) = k + 1 := by
        intro γ hγ hlen
        have hne : γ ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
        have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
        set γ' := γ.dropLast
        set i := γ.getLast hne
        have hγ'S : γ' ∈ T.S := mkCut_par_mem γ hγ hne
        have hγ'len : γ'.length = k := by simp [γ', hlen]
        have hdv : G.dist x (T.lab γ') = k :=
          (ih k (Nat.lt_succ_self k)).1 γ' (Finset.mem_union_left _ hγ'S) hγ'len
        have hadj : G.Adj (T.lab γ') (T.lab γ) := mkCut_adj hnbr_adj γ hγ hne
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mkCut_valid hγ)
        have hreq : route d T γ = r := mkCut_route_eq_evalFrom hr
        have hrc : (route d T γ).IsChain G.Adj := hreq ▸ evalFrom_isChain hnbr_adj hr
        have hr_reach := reachable_and_dist_le_of_chain
          (by rw [route_head?, mkCut_root_lab]) (route_getLast? T γ) hrc
        have hdw_le : G.dist x (T.lab γ) ≤ k + 1 := by
          have := hr_reach.2; rw [length_route, hlen] at this; omega
        have hdiff := hadj.diff_dist_adj (u := x)
        rw [hdv] at hdiff
        rcases hdiff with hEq | hSucc | hPred
        · -- Case 2: `G.dist x (T.lab γ) = k` -> odd cycle mark on `route d T γ'`
          exfalso
          obtain ⟨q, hq1, hq2, hqc, hql⟩ := exists_geod_list hr_reach.1
          rw [hEq] at hql
          have hqd : ∀ (m : ℕ) (hm : m < q.length), G.dist x q[m] = m :=
            geod_list_dist hq1 hq2 hqc (by rw [hql, hEq])
          obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hγ'S).2.1
          have hr'eq : route d T γ' = r' := mkCut_route_eq_evalFrom hr'
          have hr'c : (route d T γ').IsChain G.Adj := hr'eq ▸ evalFrom_isChain hnbr_adj hr'
          have hr'l : (route d T γ').length = k + 1 := by rw [length_route, hγ'len]
          have hr'1 : (route d T γ').head? = some x := by rw [route_head?, mkCut_root_lab]
          have hr'd : ∀ (m : ℕ) (hm : m < (route d T γ').length),
              G.dist x (route d T γ')[m] = m := by
            intro m hm
            rw [route_getElem T γ' hm]
            have hmle : m ≤ k := by omega
            have htmS : γ'.take m ∈ T.S := mkCut_prefix_mem_S hγ'S (List.take_prefix m γ')
            have htm_len : (γ'.take m).length = m := List.length_take_of_le (by omega)
            exact (ih m (by omega)).1 _ (Finset.mem_union_left _ htmS) htm_len
          have hr'k : (route d T γ')[k]'(by omega) = T.lab γ' := by
            rw [route_getElem T γ' (by omega), List.take_of_length_le (by omega)]
          have hqk : q[k]'(by omega) = T.lab γ := by
            have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
            rw [List.getLast?_eq_some_getLast hqne, List.getLast_eq_getElem] at hq2
            have := Option.some.inj hq2
            simpa [hql] using this
          have hadj_end : G.Adj ((route d T γ')[k]'(by omega)) (q[k]'(by omega)) := by
            rw [hr'k, hqk]; exact hadj
          obtain ⟨j, hj, hmark⟩ := mark_of_odd_shortcut hr'1 hr'c hr'l hr'd hq1 hqc hql hqd hadj_end
          exact mkCut_no_mark_prefix hγ'S (by omega) hmark
        · exact hSucc
        · -- Case 1: `G.dist x (T.lab γ) = k - 1` -> predecessor contradicts `no_back`
          exfalso
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'
            have hγ'nil : γ' = [] := List.eq_nil_of_length_eq_zero hγ'len
            rw [hγ'nil, mkCut_root_lab] at hadj
            have hdist1 : G.dist x (T.lab γ) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
            omega
          obtain ⟨q, hq1, hq2, hqc, hql⟩ := exists_geod_list hr_reach.1
          rw [hPred] at hql
          have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
          have hqv_1 : (q ++ [T.lab γ']).head? = some x := by
            rw [List.head?_append_of_ne_nil _ hqne, hq1]
          have hqv_2 : (q ++ [T.lab γ']).getLast? = some (T.lab γ') := by simp
          have hqv_c : (q ++ [T.lab γ']).IsChain G.Adj := by
            refine List.isChain_append.2 ⟨hqc, List.isChain_singleton _, fun a ha b hb => ?_⟩
            rw [hq2] at ha
            simp only [Option.mem_def, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            rw [← ha, ← hb]; exact hadj.symm
          have hqv_l : (q ++ [T.lab γ']).length = k + 1 := by simp [hql]; omega
          have huniq := (ih k (Nat.lt_succ_self k)).2 γ' hγ'S hγ'len
            (q ++ [T.lab γ']) hqv_1 hqv_2 hqv_c hqv_l
          have hγ'ne : γ' ≠ [] := by intro h0; rw [h0] at hγ'len; simp at hγ'len; omega
          have hγ'split : γ' = γ'.dropLast ++ [γ'.getLast hγ'ne] :=
            (List.dropLast_append_getLast hγ'ne).symm
          have hr'_eq : route d T γ' = route d T γ'.dropLast ++ [T.lab γ'] := by
            conv_lhs => rw [hγ'split]
            rw [route_concat, ← hγ'split]
          rw [hr'_eq] at huniq
          have hq_eq : q = route d T γ'.dropLast := List.append_cancel_right huniq
          have hlab_eq : T.lab γ = T.lab γ'.dropLast := by
            have := hq2
            rw [hq_eq, route_getLast?] at this
            exact (Option.some.inj this).symm
          have hnb := (mkCut_no_back γ' i (by rwa [← hsplit])).1 hγ'ne
          rw [← hsplit] at hnb
          exact hnb hlab_eq
      refine ⟨hGeod, fun γ hγ hlen q hq1 hq2 hqc hql => ?_⟩
      by_contra hneq
      have hne : γ ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
      have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
      set γ' := γ.dropLast
      set i := γ.getLast hne
      have hγ'S : γ' ∈ T.S := mkCut_par_mem γ (Finset.mem_union_left _ hγ) hne
      have hγ'len : γ'.length = k := by simp [γ', hlen]
      have hdw : G.dist x (T.lab γ) = k + 1 := hGeod γ (Finset.mem_union_left _ hγ) hlen
      have hqd : ∀ (m : ℕ) (hm : m < q.length), G.dist x q[m] = m :=
        geod_list_dist hq1 hq2 hqc (by rw [hql, hdw])
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 hγ).2.1
      have hreq : route d T γ = r := mkCut_route_eq_evalFrom hr
      have hrc : (route d T γ).IsChain G.Adj := hreq ▸ evalFrom_isChain hnbr_adj hr
      have hrl : (route d T γ).length = k + 2 := by rw [length_route, hlen]
      have hr1 : (route d T γ).head? = some x := by rw [route_head?, mkCut_root_lab]
      have hrd : ∀ (m : ℕ) (hm : m < (route d T γ).length), G.dist x (route d T γ)[m] = m := by
        intro m hm
        rw [route_getElem T γ hm]
        by_cases hmk : m ≤ k
        · have htmS : γ.take m ∈ T.S := mkCut_prefix_mem_S hγ (List.take_prefix m γ)
          have htm_len : (γ.take m).length = m := List.length_take_of_le (by omega)
          exact (ih m (by omega)).1 _ (Finset.mem_union_left _ htmS) htm_len
        · have hme : m = k + 1 := by omega
          subst hme
          rw [List.take_of_length_le (by omega)]
          exact hdw
      have hr_end : (route d T γ)[k + 1]'(by omega) = T.lab γ := by
        rw [route_getElem T γ (by omega), List.take_of_length_le (by omega)]
      have hq_end : q[k + 1]'(by omega) = T.lab γ := by
        have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
        rw [List.getLast?_eq_some_getLast hqne, List.getLast_eq_getElem] at hq2
        have := Option.some.inj hq2
        simpa [hql] using this
      have hr_k : (route d T γ)[k]'(by omega) = T.lab γ' := by
        rw [route_getElem T γ (by omega)]
        congr 1
        rw [hsplit, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hqk_ne : (route d T γ)[k]'(by omega) ≠ q[k]'(by omega) := by
        intro heq
        have hdl_len : q.dropLast.length = k + 1 := by simp [hql]
        have hdl_ne : q.dropLast ≠ [] := by intro h; rw [h] at hdl_len; simp at hdl_len
        have hdl_1 : q.dropLast.head? = some x := by
          have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
          have hqsp := (List.dropLast_append_getLast hqne).symm
          have := hq1
          rw [hqsp, List.head?_append_of_ne_nil _ hdl_ne] at this
          exact this
        have hdl_2 : q.dropLast.getLast? = some (T.lab γ') := by
          rw [List.getLast?_eq_some_getLast hdl_ne, List.getLast_eq_getElem]
          have h1 : q.dropLast[q.dropLast.length - 1]'(by omega) =
              q[q.dropLast.length - 1]'(by omega) := List.getElem_dropLast (by omega)
          rw [h1]
          have h2 : q[q.dropLast.length - 1]'(by omega) = q[k]'(by omega) := by congr 1; omega
          rw [h2, ← heq, hr_k]
        have huniq := (ih k (Nat.lt_succ_self k)).2 γ' hγ'S hγ'len q.dropLast hdl_1 hdl_2
          hqc.dropLast hdl_len
        have hqne : q ≠ [] := by intro h; rw [h] at hql; simp at hql
        have hq_last : q.getLast hqne = T.lab γ := by
          rw [List.getLast?_eq_some_getLast hqne] at hq2
          exact Option.some.inj hq2
        have hq_eq : q = route d T γ := by
          calc q = q.dropLast ++ [q.getLast hqne] := (List.dropLast_append_getLast hqne).symm
            _ = route d T γ' ++ [T.lab γ] := by rw [huniq, hq_last]
            _ = route d T (γ' ++ [i]) := by rw [route_concat, ← hsplit]
            _ = route d T γ := by rw [← hsplit]
        exact hneq hq_eq
      obtain ⟨j, hj, hmark⟩ := mark_of_even_geod hr1 hrc hrl hrd hq1 hqc hql hqd
        (hr_end.trans hq_end.symm) hqk_ne
      exact mkCut_no_mark_prefix hγ (by omega) hmark

lemma mkCut_isGeod (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w) :
    IsGeod d G x (mkCut G d nbr x pre n) :=
  fun γ hγ => (mkCut_geod_and_uniq hnbr_adj γ.length).1 γ hγ rfl

lemma mkCut_inj
    (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w)
    (hnbr_inj : ∀ v i j w, nbr v i = some w → nbr v j = some w → i = j) :
    Set.InjOn (mkCut G d nbr x pre n).lab ((mkCut G d nbr x pre n).S : Set (List (Fin (d + 1)))) := by
  intro γ₁ h₁ γ₂ h₂ heq
  set T := mkCut G d nbr x pre n
  have hlen : γ₁.length = γ₂.length := by
    have h1 := mkCut_isGeod (G := G) hnbr_adj γ₁ (Finset.mem_union_left _ h₁)
    have h2 := mkCut_isGeod (G := G) hnbr_adj γ₂ (Finset.mem_union_left _ h₂)
    rw [← h1, ← h2, heq]
  obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.1 (mem_mkCut_S.1 h₂).2.1
  have hr₂c : (route d T γ₂).IsChain G.Adj :=
    mkCut_route_eq_evalFrom (G := G) hr₂ ▸ evalFrom_isChain hnbr_adj hr₂
  have huniq := (mkCut_geod_and_uniq (G := G) hnbr_adj γ₁.length).2 γ₁ h₁ rfl (route d T γ₂)
    (by rw [route_head?, mkCut_root_lab])
    (by rw [route_getLast?, heq]) hr₂c (by rw [length_route, hlen])
  exact mkCut_eq_of_route_eq (G := G) hnbr_inj γ₁ (Finset.mem_union_left _ h₁)
    γ₂ (Finset.mem_union_left _ h₂) huniq.symm

lemma mkCut_bdry_out
    (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w)
    (hnbr_inj : ∀ v i j w, nbr v i = some w → nbr v j = some w → i = j) :
    ∀ γ ∈ (mkCut G d nbr x pre n).P, ∀ γ' ∈ (mkCut G d nbr x pre n).S,
      (mkCut G d nbr x pre n).lab γ ≠ (mkCut G d nbr x pre n).lab γ' := by
  intro γ hP γ' hS heq
  set T := mkCut G d nbr x pre n
  have hlen : γ.length = γ'.length := by
    have h1 := mkCut_isGeod (G := G) hnbr_adj γ (Finset.mem_union_right _ hP)
    have h2 := mkCut_isGeod (G := G) hnbr_adj γ' (Finset.mem_union_left _ hS)
    rw [← h1, ← h2, heq]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (mem_mkCut_P.1 hP).2.1
  have hrc : (route d T γ).IsChain G.Adj :=
    mkCut_route_eq_evalFrom (G := G) hr ▸ evalFrom_isChain hnbr_adj hr
  have huniq := (mkCut_geod_and_uniq (G := G) hnbr_adj γ'.length).2 γ' hS rfl (route d T γ)
    (by rw [route_head?, mkCut_root_lab])
    (by rw [route_getLast?, heq]) hrc (by rw [length_route, hlen])
  have hγeq : γ = γ' := mkCut_eq_of_route_eq (G := G) hnbr_inj γ (Finset.mem_union_right _ hP)
    γ' (Finset.mem_union_left _ hS) huniq
  subst hγeq
  exact Finset.disjoint_left.1 mkCut_disj hS hP

lemma mkCut_pre_out (hnbr_adj : ∀ v i w, nbr v i = some w → G.Adj v w)
    (hpre : ∀ a, pre = some a → G.Adj x a) :
    ∀ a, pre = some a → ∀ γ ∈ (mkCut G d nbr x pre n).S,
      (mkCut G d nbr x pre n).lab γ ≠ a := by
  intro a ha γ hγ heq
  have hd1 : G.dist x a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (hpre a ha)
  have hlen : γ.length = 1 := by
    have := mkCut_isGeod hnbr_adj γ (Finset.mem_union_left _ hγ)
    rw [heq, hd1] at this; exact this.symm
  cases γ with
  | nil => simp at hlen
  | cons i rest =>
    cases rest with
    | nil =>
      have hnb := (mkCut_no_back [] i (Finset.mem_union_left _ hγ)).2 rfl
      rw [heq] at hnb
      exact hnb ha
    | cons _ _ => simp at hlen

end RawCut

end CritFPTAS.SCCutsPre.N.cut_raw_geom_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre CritFPTAS.SCCutsPre.N.cut_raw_geom_aux

/-- **NODE cut_raw_geom proved** (`SCCutsPreNodes.lean:63`, cuts.md:41). -/
theorem cut_raw_geom_proof {d : ℕ} (hd : 2 ≤ d) : CutRawGeomStmt d := by
  intro V _ _ G _ hdeg x pre hpre n hn
  obtain ⟨nbr, hadj, hinj, hsurj⟩ := exists_nbr (G := G) (d := d) hdeg
  refine ⟨mkCut G d nbr x pre n, ?_, mkCut_isGeod hadj, mkCut_depthLe, mkCut_leaf_mark⟩
  exact
    { root_mem := mkCut_root_mem hn
      root_lab := mkCut_root_lab
      disj := mkCut_disj
      par_mem := mkCut_par_mem
      adj := mkCut_adj hadj
      inj := mkCut_inj hadj hinj
      bdry_out := mkCut_bdry_out hadj hinj
      kids_inj := mkCut_kids_inj hinj
      complete := mkCut_complete hsurj
      no_back := mkCut_no_back
      pre_out := mkCut_pre_out hadj hpre }

end CritFPTAS.SCCutsPre.N
