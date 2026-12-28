import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCForestCoreBase
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.CycleSumBound
import Mathlib.Combinatorics.SimpleGraph.Girth

open Finset
open scoped BigOperators

namespace CritFPTAS.SCLevels.N

open SimpleGraph
open CritFPTAS.SCLevels

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma n5_cyc_greenLen_ge_path {G : SimpleGraph V} [DecidableRel G.Adj]
    (d k : ℕ) {x y : V} (p : G.Path x y) (hp : p.1.length = k) :
    ((d : ℝ)⁻¹) ^ k ≤ Walks.greenLen G d k x y := by
  unfold Walks.greenLen
  have hmem : p ∈ (univ : Finset (G.Path x y)).filter (fun q => q.1.length = k) := by
    simp [hp]
  simpa [hp] using Finset.single_le_sum
    (f := fun q : G.Path x y => ((d : ℝ)⁻¹) ^ q.1.length)
    (fun q _ => by positivity) hmem

private lemma n5_cyc_cycleSum_ge_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : ℕ) {z : V} (c : G.Walk z z) (hc : c.IsCycle) :
    (1 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ c.length ≤ cycleSum G d z := by
  let u := c.snd
  have hu : G.Adj z u := c.adj_snd hc.not_nil
  let p : G.Path u z := ⟨c.tail, hc.isPath_tail⟩
  have hpl : 2 ≤ p.1.length := by
    have hlen := c.length_tail_add_one hc.not_nil
    have h3 := hc.three_le_length
    dsimp [p]
    omega
  unfold cycleSum
  have humem : u ∈ univ.filter (G.Adj z) := by simp [u, hu]
  have hp_mem : p ∈ (univ : Finset (G.Path u z)).filter (fun q => 2 ≤ q.1.length) := by
    simp [hpl]
  have htail : ((d : ℝ)⁻¹) ^ p.1.length ≤ Walks.greenTail G d 2 u z := by
    unfold Walks.greenTail
    exact Finset.single_le_sum
      (f := fun q : G.Path u z => ((d : ℝ)⁻¹) ^ q.1.length)
      (fun q _ => by positivity) hp_mem
  have hsum := Finset.single_le_sum
    (f := fun u : V => (d : ℝ)⁻¹ * Walks.greenTail G d 2 u z)
    (fun w _ => mul_nonneg (by positivity) (Walks.greenTail_nonneg G d 2 w z)) humem
  have hlen := c.length_tail_add_one hc.not_nil
  have hpow : ((d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ p.1.length = ((d : ℝ)⁻¹) ^ c.length := by
    dsimp [p]
    rw [← pow_succ']
    congr 1
  calc
    (1 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ c.length =
        (1 / 2 : ℝ) * (((d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ p.1.length) := by rw [hpow]
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ)⁻¹ * Walks.greenTail G d 2 u z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ w ∈ univ.filter (G.Adj z),
        (d : ℝ)⁻¹ * Walks.greenTail G d 2 w z :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)

open SCForest SCForest.N.core_of_f10_aux

private lemma n5_cyc_exists_root_path {G : SimpleGraph V} {x y : V} {par : V → Option V}
    (hpar : IsBFSForest G {x} par) (hy : Rooted G {x} y) :
    ∃ p : G.Path y x, p.1.length = depth G {x} y ∧
      (∀ w ∈ p.1.support, depth G {x} w ≤ depth G {x} y) ∧
      (∀ e ∈ p.1.edges, IsForestEdge par e) ∧
      ∀ w (hw : w ∈ p.1.support), (p.1.takeUntil w hw).length + depth G {x} w = depth G {x} y := by
  generalize hn : depth G {x} y = n
  induction n generalizing y with
  | zero =>
      have hy0 : depth G {x} y = 0 := hn
      have hyx : y = x := by
        have h := mem_of_depth_zero hy hy0
        simpa using h
      subst y
      refine ⟨(Path.nil : G.Path x x), by simpa using hy0.symm, ?_, ?_, ?_⟩
      · intro w hw
        have hwx : w = x := by simpa using hw
        subst w
        exact hy0.le
      · simp
      · intro w hw
        have hwx : w = x := by simpa using hw
        subst w
        simp [hy0]
  | succ n ih =>
      have hyX : y ∉ ({x} : Finset V) := by
        intro h
        rw [depth_of_mem h] at hn
        omega
      obtain ⟨z, hyz, hadj, hdep⟩ := (hpar y).1 ⟨hy, hyX⟩
      have hz : Rooted G {x} z := rooted_of_adj hadj.symm hy
      have hzdep : depth G {x} z = n := by omega
      obtain ⟨p, hplen, hpbound, hpedges, hpprefix⟩ := ih hz hzdep
      have hy_not : y ∉ p.1.support := by
        intro hym
        have hle := hpbound y hym
        omega
      let w : G.Walk y x := Walk.cons hadj p.1
      have hwpath : w.IsPath := (Walk.cons_isPath_iff hadj p.1).2 ⟨p.2, hy_not⟩
      refine ⟨⟨w, hwpath⟩, ?_, ?_, ?_, ?_⟩
      · simp [w, hplen, hn]
      · intro a ha
        change a ∈ y :: p.1.support at ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact le_of_eq hn
        · exact (hpbound a ha).trans (by omega)
      · intro e he
        change e ∈ s(y, z) :: p.1.edges at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨y, z, rfl, hyz⟩
        · exact hpedges e he
      · intro a ha
        by_cases hay : a = y
        · subst a
          simp [Walk.takeUntil, hn]
        · have hap : a ∈ p.1.support := by
            change a ∈ y :: p.1.support at ha
            simp [hay] at ha
            exact ha
          have heq := Walk.takeUntil_cons (w := a) hap (Ne.symm hay) hadj
          change ((Walk.cons hadj p.1).takeUntil a ha).length + depth G {x} a = n + 1
          rw [heq]
          simp only [Walk.length_cons]
          have hp := hpprefix a hap
          omega

private lemma n5_cyc_depth_of_parent {G : SimpleGraph V} {x a b : V} {par : V → Option V}
    (hpar : IsBFSForest G {x} par) (h : par a = some b) :
    depth G {x} b + 1 = depth G {x} a := by
  have ha : Rooted G {x} a ∧ a ∉ ({x} : Finset V) := by
    by_contra hc
    have h' : a ∈ ({x} : Finset V) ∨ ¬ Rooted G {x} a := by tauto
    rw [(hpar a).2 h'] at h
    simp at h
  obtain ⟨y, hy, hadj, hdep⟩ := (hpar a).1 ha
  obtain rfl := Option.some.inj (h.symm.trans hy)
  exact hdep

private lemma n5_cyc_exists_nonforest_edge_of_cycle {G : SimpleGraph V} {x z : V}
    {par : V → Option V} (hpar : IsBFSForest G {x} par) {c : G.Walk z z} (hc : c.IsCycle) :
    ∃ e ∈ c.edges, ¬ IsForestEdge par e := by
  classical
  by_contra! hf
  have hne : c.support.toFinset.Nonempty := ⟨z, by simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c.support.toFinset
    (fun w => depth G {x} w) hne
  have hmc : m ∈ c.support := List.mem_toFinset.1 hm
  let r := c.rotate m hmc
  have hr : r.IsCycle := hc.rotate hmc
  have hrfor : ∀ e ∈ r.edges, IsForestEdge par e := by
    intro e he
    apply hf e
    exact (c.rotate_edges m hmc).perm.mem_iff.mp he
  have hparent : ∀ a : V, s(m, a) ∈ r.edges → depth G {x} a ≤ depth G {x} m →
      par m = some a := by
    intro a hea hda
    obtain ⟨u, w, heq, huw⟩ := hrfor _ hea
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw
    · have hdep := n5_cyc_depth_of_parent hpar huw
      omega
  have hsmem : s(m, r.snd) ∈ r.edges := r.mk_start_snd_mem_edges hr.not_nil
  have hpmem : s(m, r.penultimate) ∈ r.edges := by
    have h := r.mk_penultimate_end_mem_edges hr.not_nil
    simpa only [Sym2.eq_swap] using h
  have hssupp : r.snd ∈ c.support := by
    have h := r.snd_mem_support_of_mem_edges hsmem
    change r.snd ∈ (c.rotate m hmc).support at h
    rw [Walk.mem_support_rotate_iff] at h
    exact h
  have hpsupp : r.penultimate ∈ c.support := by
    have h := r.snd_mem_support_of_mem_edges hpmem
    change r.penultimate ∈ (c.rotate m hmc).support at h
    rw [Walk.mem_support_rotate_iff] at h
    exact h
  have hds : depth G {x} r.snd ≤ depth G {x} m :=
    hmax r.snd (List.mem_toFinset.2 hssupp)
  have hdp : depth G {x} r.penultimate ≤ depth G {x} m :=
    hmax r.penultimate (List.mem_toFinset.2 hpsupp)
  have hs := hparent r.snd hsmem hds
  have hp := hparent r.penultimate hpmem hdp
  exact hr.snd_ne_penultimate (Option.some.inj (hs.symm.trans hp))

private lemma n5_cyc_exists_stem_cycle_of_cycle {G : SimpleGraph V} {x z : V}
    {par : V → Option V} (hpar : IsBFSForest G {x} par) {c : G.Walk z z} (hc : c.IsCycle)
    (h : ℕ) (hsupp : ∀ w ∈ c.support, G.edist x w ≤ h) :
    ∃ (w : V) (p : G.Path x w) (c' : G.Walk w w),
      p.1.length ≤ h ∧ c'.IsCycle ∧ p.1.length + c'.length ≤ 2 * h + 1 := by
  classical
  obtain ⟨e, he, hnforest⟩ := n5_cyc_exists_nonforest_edge_of_cycle hpar hc
  obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
  have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet _).1 (c.edges_subset_edgeSet he)
  have hasupp : a ∈ c.support := c.fst_mem_support_of_mem_edges he
  have hbsupp : b ∈ c.support := c.snd_mem_support_of_mem_edges he
  have haball : G.edist x a ≤ h := hsupp a hasupp
  have hbball : G.edist x b ≤ h := hsupp b hbsupp
  have hroot : ∀ w : V, G.edist x w ≤ h → Rooted G {x} w := by
    intro w hw
    have htop : G.edist x w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hw
    exact ⟨x, by simp, (reachable_of_edist_ne_top htop).symm⟩
  have hdepth : ∀ w : V, G.edist x w ≤ h → depth G {x} w ≤ h := by
    intro w hw
    have htop : G.edist x w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hw
    obtain ⟨q, hq⟩ := G.exists_walk_of_edist_ne_top htop
    have hd := depth_le_walk (G := G) (X := {x}) (x := w) (i := x) (by simp) q.reverse
    rw [Walk.length_reverse] at hd
    have hd' : (depth G {x} w : ℕ∞) ≤ G.edist x w := by
      rw [← hq]
      exact_mod_cast hd
    have hdh : (depth G {x} w : ℕ∞) ≤ (h : ℕ∞) := hd'.trans hw
    exact_mod_cast hdh
  obtain ⟨p, hplen, hpbound, hpedges, hpprefix⟩ :=
    n5_cyc_exists_root_path hpar (hroot a haball)
  obtain ⟨q, hqlen, hqbound, hqedges, hqprefix⟩ :=
    n5_cyc_exists_root_path hpar (hroot b hbball)
  let S := p.1.support.toFinset ∩ q.1.support.toFinset
  have hSne : S.Nonempty := ⟨x, by simp [S]⟩
  obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image S (fun z => depth G {x} z) hSne
  have hwp : w ∈ p.1.support := List.mem_toFinset.1 (Finset.mem_inter.1 hwS).1
  have hwq : w ∈ q.1.support := List.mem_toFinset.1 (Finset.mem_inter.1 hwS).2
  let p1 := p.1.takeUntil w hwp
  let q1 := q.1.takeUntil w hwq
  have hp1path : p1.IsPath := p.2.takeUntil hwp
  have hq1path : q1.IsPath := q.2.takeUntil hwq
  have hcommon : ∀ t : V, t ∈ p1.support → t ∈ q1.support → t = w := by
    intro t htp htq
    have htpfull : t ∈ p.1.support := p.1.support_takeUntil_subset_support hwp htp
    have htqfull : t ∈ q.1.support := q.1.support_takeUntil_subset_support hwq htq
    have htS : t ∈ S := by simp [S, htpfull, htqfull]
    have hle := hwmax t htS
    by_contra htw
    have hlt : (p1.takeUntil t htp).length < p1.length :=
      p1.length_takeUntil_lt_length htp htw
    have heqtake := Walk.takeUntil_takeUntil p.1 hwp htp
    change (p1.takeUntil t htp).length < (p.1.takeUntil w hwp).length at hlt
    rw [heqtake] at hlt
    have hpt := hpprefix t htpfull
    have hpw := hpprefix w hwp
    omega
  let r := p1.append q1.reverse
  have hrpath : r.IsPath := by
    apply Walk.IsPath.mk'
    rw [show r.support = p1.support ++ q1.reverse.support.tail from Walk.support_append _ _]
    rw [List.nodup_append']
    refine ⟨hp1path.support_nodup, hq1path.reverse.support_nodup.tail, ?_⟩
    rw [List.disjoint_left]
    intro t htp htqr
    have htqrev : t ∈ q1.reverse.support := List.mem_of_mem_tail htqr
    have htq : t ∈ q1.support := by simpa using htqrev
    have htw : t = w := hcommon t htp htq
    subst t
    have hnod := hq1path.reverse.support_nodup
    rw [← q1.reverse.cons_tail_support] at hnod
    exact (List.nodup_cons.1 hnod).1 htqr
  have hredges : ∀ e ∈ r.edges, IsForestEdge par e := by
    intro e he
    simp only [r, p1, q1, Walk.edges_append, Walk.edges_reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with hpref | hqref
    · exact hpedges e (p.1.edges_takeUntil_subset_edges hwp hpref)
    · exact hqedges e (q.1.edges_takeUntil_subset_edges hwq hqref)
  let cA : G.Walk a a := hadj.toWalk.append r.reverse
  have hcA : cA.IsCycle := by
    change (Walk.cons hadj r.reverse).IsCycle
    rw [Walk.cons_isCycle_iff]
    refine ⟨(Walk.isPath_reverse_iff r).2 hrpath, ?_⟩
    intro he
    have he' : s(a, b) ∈ r.edges := by simpa using he
    exact hnforest (hredges _ he')
  have hwr : w ∈ r.support := by
    rw [show r.support = p1.support ++ q1.reverse.support.tail from Walk.support_append _ _]
    exact List.mem_append_left _ p1.end_mem_support
  have hwrev : w ∈ r.reverse.support := by simpa using hwr
  have hwcA : w ∈ cA.support := by
    change w ∈ (hadj.toWalk.append r.reverse).support
    rw [Walk.mem_support_append_iff]
    exact Or.inr hwrev
  let cW := cA.rotate w hwcA
  have hcW : cW.IsCycle := hcA.rotate hwcA
  have hwroot : Rooted G {x} w := ⟨x, by simp, (p.1.dropUntil w hwp).reachable⟩
  obtain ⟨i, hi, s, hs⟩ := depth_spec hwroot
  have hix : i = x := by simpa using hi
  subst i
  have hedw : G.edist x w ≤ (depth G {x} w : ℕ∞) := by
    rw [SimpleGraph.edist_comm, ← hs]
    exact SimpleGraph.edist_le s
  have hwdepth : depth G {x} w ≤ h := (hpbound w hwp).trans (hdepth a haball)
  have hwball : G.edist x w ≤ (h : ℕ∞) := hedw.trans (by exact_mod_cast hwdepth)
  obtain ⟨root, hrootlen, hrbound, hredges', hrprefix⟩ := n5_cyc_exists_root_path hpar hwroot
  refine ⟨w, root.reverse, cW, ?_, hcW, ?_⟩
  · simpa [hrootlen] using hwdepth
  · have hpw := hpprefix w hwp
    have hqw := hqprefix w hwq
    have ha := hdepth a haball
    have hb := hdepth b hbball
    change root.reverse.1.length + (cA.rotate w hwcA).length ≤ 2 * h + 1
    simp only [Path.reverse, Walk.length_reverse, Walk.length_rotate, cA, Walk.length_append,
      Adj.length_toWalk, r]
    rw [hrootlen]
    change depth G {x} w + (1 + (p1.length + q1.length)) ≤ 2 * h + 1
    change (p.1.takeUntil w hwp).length + depth G {x} w = depth G {x} a at hpw
    change (q.1.takeUntil w hwq).length + depth G {x} w = depth G {x} b at hqw
    change p1.length + depth G {x} w = depth G {x} a at hpw
    change q1.length + depth G {x} w = depth G {x} b at hqw
    omega

private lemma n5_cyc_exists_stem_cycle_ball {G : SimpleGraph V} [DecidableRel G.Adj]
    (x : V) (h : ℕ) (hnon : ¬ (G.induce (SC.Phi.Geo3.ballLv G x h)).IsAcyclic) :
    ∃ (w : V) (p : G.Path x w) (c : G.Walk w w),
      p.1.length ≤ h ∧ c.IsCycle ∧ p.1.length + c.length ≤ 2 * h + 1 := by
  classical
  have hchain : ([x] : List V).IsChain G.Adj := by simp
  have hpar : IsBFSForest G {x} (oforest G [x]) := by
    simpa using (oforest_spec (G := G) hchain).1
  rw [SimpleGraph.IsAcyclic] at hnon
  push_neg at hnon
  obtain ⟨z, c, hc⟩ := hnon
  let cG : G.Walk z.1 z.1 := c.map (SimpleGraph.Embedding.induce _).toHom
  have hcG : cG.IsCycle := hc.map Subtype.val_injective
  apply n5_cyc_exists_stem_cycle_of_cycle hpar hcG h
  intro w hw
  change w ∈ cG.support at hw
  change w ∈ (c.map (SimpleGraph.Embedding.induce _).toHom).support at hw
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact u.2

private lemma n5_cyc_cycleSum_le_V0c {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    cycleSum G d y ≤ SCCutsPre.V0c G d y := by
  have hcc : cycleSum G d y ≤ SCCutsPre.cutCharge G d y :=
    SCCutsPre.N.cut_raw_aux.cycleSum_le_cutCharge G hd hdeg y
  have hg : ∀ z, 0 ≤ SCPos0.posE G d z + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d z := by
    intro z
    exact add_nonneg (add_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
      (SCCutsPre.N.cutCharge_nonneg hd G hdeg z)
  have hself := SCCutsPre.N.self_le_sop G d hg y
  have hD1 : cycleSum G d y ≤ 1 :=
    (CritFPTAS.cycleSum_le_three_quarters d hd G hdeg y).trans (by norm_num)
  unfold SCCutsPre.V0c SCTransport.V0
  refine le_min hD1 ?_
  have hpos : 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ :=
    add_nonneg (SCPos0.posE_nonneg G d y) (by positivity)
  linarith

private lemma n5_cyc_V0c_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) : 0 ≤ SCCutsPre.V0c G d y := by
  have hg : ∀ z, 0 ≤ SCPos0.posE G d z + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d z := by
    intro z
    exact add_nonneg (add_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
      (SCCutsPre.N.cutCharge_nonneg hd G hdeg z)
  exact le_min zero_le_one (SCCutsPre.N.sop_nonneg G d hg y)

private lemma n5_cyc_Vc_zero {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ) (y : V) :
    SCCutsPre.Vc G d (fun _ => 0) y = SCCutsPre.V0c G d y := by
  unfold SCCutsPre.Vc SCTransport.Vfun SCCutsPre.V0c
  simp [SCTransport.Sop]
  exact min_le_left _ _

private lemma n5_cyc_cycle_mass_lower {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (x : V) {h : ℕ}
    (hnon : ¬ (G.induce (SC.Phi.Geo3.ballLv G x h)).IsAcyclic) :
    (1 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ (2 * h + 1) ≤
      ∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k x z * cycleSum G d z := by
  obtain ⟨w, p, c, hp, hc, htot⟩ := n5_cyc_exists_stem_cycle_ball x h hnon
  have hg : ((d : ℝ)⁻¹) ^ p.1.length ≤ Walks.greenLen G d p.1.length x w :=
    n5_cyc_greenLen_ge_path d p.1.length p rfl
  have hcy := n5_cyc_cycleSum_ge_cycle d c hc
  have hprod : (1 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ (p.1.length + c.length) ≤
      Walks.greenLen G d p.1.length x w * cycleSum G d w := by
    rw [pow_add]
    calc
      (1 / 2 : ℝ) * (((d : ℝ)⁻¹) ^ p.1.length * ((d : ℝ)⁻¹) ^ c.length) =
          ((d : ℝ)⁻¹) ^ p.1.length * ((1 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ c.length) := by ring
      _ ≤ Walks.greenLen G d p.1.length x w * cycleSum G d w :=
        mul_le_mul hg hcy (by positivity) (SCPos0.greenLen_nonneg G d p.1.length x w)
  have hpow : ((d : ℝ)⁻¹) ^ (2 * h + 1) ≤ ((d : ℝ)⁻¹) ^ (p.1.length + c.length) :=
    pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) htot
  have hterm : Walks.greenLen G d p.1.length x w * cycleSum G d w ≤
      ∑ z, Walks.greenLen G d p.1.length x z * cycleSum G d z :=
    Finset.single_le_sum
      (fun z _ => mul_nonneg (SCPos0.greenLen_nonneg G d p.1.length x z)
        (SCPos0.cycleSum_nonneg G d z)) (Finset.mem_univ w)
  have hsum : (∑ z, Walks.greenLen G d p.1.length x z * cycleSum G d z) ≤
      ∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k x z * cycleSum G d z := by
    refine Finset.single_le_sum
      (f := fun k : ℕ => ∑ z, Walks.greenLen G d k x z * cycleSum G d z)
      (fun k _ => Finset.sum_nonneg fun z _ => ?_) (Finset.mem_range.2 (by omega))
    exact mul_nonneg (SCPos0.greenLen_nonneg G d k x z) (SCPos0.cycleSum_nonneg G d z)
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans (hprod.trans (hterm.trans hsum))

private lemma n5_cyc_bad_pivot_bound {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (x : V) {h : ℕ}
    (hbad : ∃ h', 1 ≤ h' ∧ h' ≤ h ∧
      ¬ (G.induce (SC.Phi.Geo3.ballLv G x h')).IsAcyclic) :
    1 ≤ 2 * (d : ℝ) ^ (2 * h + 1) *
      ∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k x z * cycleSum G d z := by
  obtain ⟨h', hh'1, hh'h, hnon⟩ := hbad
  let S' := ∑ k ∈ range (h' + 1), ∑ z, Walks.greenLen G d k x z * cycleSum G d z
  let S := ∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k x z * cycleSum G d z
  have hmass := n5_cyc_cycle_mass_lower hd x hnon
  have hS'0 : 0 ≤ S' := by
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (SCPos0.greenLen_nonneg G d k x z) (SCPos0.cycleSum_nonneg G d z)
  have hSS : S' ≤ S := by
    have hr : range (h' + 1) ⊆ range (h + 1) := by
      intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    apply Finset.sum_le_sum_of_subset_of_nonneg hr
    intro k _ _
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (SCPos0.greenLen_nonneg G d k x z) (SCPos0.cycleSum_nonneg G d z)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbase : 1 ≤ 2 * (d : ℝ) ^ (2 * h' + 1) * S' := by
    rw [inv_pow] at hmass
    have hm := mul_le_mul_of_nonneg_left hmass
      (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ (2 * h' + 1) by positivity)
    have heq : 2 * (d : ℝ) ^ (2 * h' + 1) *
        ((1 / 2 : ℝ) * (((d : ℝ) ^ (2 * h' + 1))⁻¹)) = 1 := by
      field_simp
    change 2 * (d : ℝ) ^ (2 * h' + 1) *
      ((1 / 2 : ℝ) * (((d : ℝ) ^ (2 * h' + 1))⁻¹)) ≤
        2 * (d : ℝ) ^ (2 * h' + 1) * S' at hm
    rw [heq] at hm
    exact hm
  have hpow : (d : ℝ) ^ (2 * h' + 1) ≤ (d : ℝ) ^ (2 * h + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega)
  have hmul : (d : ℝ) ^ (2 * h' + 1) * S' ≤ (d : ℝ) ^ (2 * h + 1) * S :=
    mul_le_mul hpow hSS hS'0 (pow_nonneg hd0.le _)
  have hfinal : 2 * (d : ℝ) ^ (2 * h' + 1) * S' ≤ 2 * (d : ℝ) ^ (2 * h + 1) * S :=
    by nlinarith [hmul]
  exact hbase.trans hfinal

/-- [N5-CYC], proof of levels.md:57. -/
theorem n5_cyc_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : N5CycStmt d := by
  obtain ⟨C, h₀, hC, H4⟩ := hP4
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro V _ _ G _ hdeg v N hbb h
  classical
  let A := (range (N + 1)).filter (fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧
    ¬ (G.induce (SC.Phi.Geo3.ballLv G (v i) h')).IsAcyclic)
  change (A.card : ℝ) ≤ _
  have hmassP4 : ∀ i k : ℕ, (∑ z, Walks.greenLen G d k (v i) z * cycleSum G d z) ≤
      C * (1 + (k : ℝ)) ^ 5 * SCCutsPre.V0c G d (v i) := by
    intro i k
    have hp := (H4 V G hdeg).2.1 (fun _ => 0) (fun z => by simp) k (v i)
    simp only [n5_cyc_Vc_zero] at hp
    refine (Finset.sum_le_sum fun z _ => ?_).trans hp
    exact mul_le_mul_of_nonneg_left (n5_cyc_cycleSum_le_V0c hd hdeg z)
      (SCPos0.greenLen_nonneg G d k (v i) z)
  have hsumM : ∀ i : ℕ, (∑ k ∈ range (h + 1),
      ∑ z, Walks.greenLen G d k (v i) z * cycleSum G d z) ≤
      C * (1 + (h : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by
    intro i
    calc
      (∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k (v i) z * cycleSum G d z) ≤
          ∑ k ∈ range (h + 1), C * (1 + (k : ℝ)) ^ 5 * SCCutsPre.V0c G d (v i) :=
        Finset.sum_le_sum fun k _ => hmassP4 i k
      _ ≤ ∑ k ∈ range (h + 1), C * (1 + (h : ℝ)) ^ 5 * SCCutsPre.V0c G d (v i) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ h := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
        have hkR : (k : ℝ) ≤ (h : ℝ) := by exact_mod_cast hk'
        have hp : (1 + (k : ℝ)) ^ 5 ≤ (1 + (h : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
          (n5_cyc_V0c_nonneg hd hdeg (v i))
      _ = C * (1 + (h : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  let K : ℝ := 2 * C * (d : ℝ) ^ (2 * h + 1) * (1 + (h : ℝ)) ^ 6
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hbadBound : ∀ i ∈ A, (1 : ℝ) ≤ K * SCCutsPre.V0c G d (v i) := by
    intro i hi
    have hiBad := (Finset.mem_filter.1 hi).2
    have hb := n5_cyc_bad_pivot_bound hd (v i) hiBad
    have hm := mul_le_mul_of_nonneg_left (hsumM i)
      (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ (2 * h + 1) by positivity)
    calc
      (1 : ℝ) ≤ 2 * (d : ℝ) ^ (2 * h + 1) *
          ∑ k ∈ range (h + 1), ∑ z, Walks.greenLen G d k (v i) z * cycleSum G d z := hb
      _ ≤ 2 * (d : ℝ) ^ (2 * h + 1) *
          (C * (1 + (h : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i)) := hm
      _ = K * SCCutsPre.V0c G d (v i) := by dsimp [K]; ring
  have hinj : Set.InjOn v A := by
    intro i hi j hj hij
    apply hbb.2 i j
    · exact Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    · exact Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    · exact hij
  have himgsub : A.image v ⊆ (bbList v N).toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hiN : i < N + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    apply List.mem_toFinset.2
    unfold bbList
    simp only [List.mem_map, List.mem_range]
    exact ⟨i, hiN, rfl⟩
  have hcharge : (∑ i ∈ A, SCCutsPre.V0c G d (v i)) ≤
      ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x := by
    rw [← Finset.sum_image (f := fun x => SCCutsPre.V0c G d x) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himgsub
      (fun x _ _ => n5_cyc_V0c_nonneg hd hdeg x)
  calc
    (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ A, K * SCCutsPre.V0c G d (v i) := Finset.sum_le_sum hbadBound
    _ = K * ∑ i ∈ A, SCCutsPre.V0c G d (v i) := by rw [Finset.mul_sum]
    _ ≤ K * ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x :=
      mul_le_mul_of_nonneg_left hcharge hK0
    _ = 2 * C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
        ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x := by dsimp [K]; ring

end CritFPTAS.SCLevels.N

#print axioms CritFPTAS.SCLevels.N.n5_cyc_proof
