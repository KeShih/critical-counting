import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreN_p9_norm
import CritFPTAS.sccutspreN_cut_markov
import CritFPTAS.SCCutsPreN_p8
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.SCTransportFinal
import CritFPTAS.snprobFinal
import CritFPTAS.WalksPaths

/-!
# CUTS-SPARSE node `[Q-GRAPH]`: proof of `q_graph_proof` (`cuts.md:250-256`, `SCCutsSparseNodes.lean:94`)

Proves `CritFPTAS.SCCutsSparse.N.q_graph_proof` (verbatim type of frozen `N.q_graph`) from
`P9NormStmt`, `P9ColStmt`, `CutMarkovStmt`, `P1ProfileStmt`, `P9BallStmt`, and root `SCHeat.heat_H1`,
`SCHeat.heat_H12`, `SCProb.hbRes_hcMu`, `SCTransport.q2r_Hset_anti`, `SCCutsPre.isBal_mono`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

section QGraphHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Full-ball cut realization (`cuts.md:244`) -/

private def pathWord {d : ℕ} (sl : Walks.SlotLabel G d) : List V → List (Fin (d + 1))
  | [] => []
  | [_] => []
  | u :: v :: rest => sl.slot u v :: pathWord sl (v :: rest)

private def walkFrom {d : ℕ} (sl : Walks.SlotLabel G d) : V → List (Fin (d + 1)) → V
  | z, [] => z
  | z, i :: rest => walkFrom sl (sl.jmap (z, i)).1 rest

private lemma pathWord_length {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ p : List V, (pathWord sl p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    simp only [pathWord, List.length_cons]
    have ih := pathWord_length sl (v :: rest)
    simp only [List.length_cons] at ih
    omega

private lemma pathWord_concat {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ (p : List V) (w : V) (hp : p ≠ []),
      pathWord sl (p ++ [w]) = pathWord sl p ++ [sl.slot (p.getLast hp) w]
  | [], _, hp => absurd rfl hp
  | [_], _, _ => by simp [pathWord]
  | u :: v :: rest, w, _ => by
    have ih := pathWord_concat sl (v :: rest) w (List.cons_ne_nil v rest)
    simpa [pathWord] using congrArg (fun l => sl.slot u v :: l) ih

private lemma pathWord_dropLast {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ p : List V, (pathWord sl p).dropLast = pathWord sl p.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | u :: v :: w :: rest => by
    have ih := pathWord_dropLast sl (v :: w :: rest)
    have h1 : (sl.slot v w :: pathWord sl (w :: rest)) ≠ [] := List.cons_ne_nil _ _
    have h2 : (v :: w :: rest) ≠ [] := List.cons_ne_nil _ _
    have h3 : (w :: rest) ≠ [] := List.cons_ne_nil _ _
    calc (pathWord sl (u :: v :: w :: rest)).dropLast
        = sl.slot u v :: (pathWord sl (v :: w :: rest)).dropLast := by
          simp only [pathWord, List.dropLast_cons_of_ne_nil h1]
      _ = sl.slot u v :: pathWord sl (v :: w :: rest).dropLast := by rw [ih]
      _ = pathWord sl (u :: v :: w :: rest).dropLast := by
          simp only [List.dropLast_cons_of_ne_nil h2, List.dropLast_cons_of_ne_nil h3, pathWord]

private lemma walkFrom_pathWord {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ (p : List V) (z : V), p.head? = some z → p.IsChain G.Adj →
      walkFrom sl z (pathWord sl p) = p.getLastD z
  | [], _, h, _ => by simp at h
  | [u], z, h, _ => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h; rfl
  | u :: v :: rest, z, h, hch => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    obtain ⟨huv, hch'⟩ := List.isChain_cons_cons.1 hch
    simp only [pathWord, walkFrom, sl.jmap_edge huv]
    rw [walkFrom_pathWord sl (v :: rest) v rfl hch']
    have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast hne]
    rfl

private lemma mem_pfrom_dropLast {x : V} {p : List V} (hp : p ∈ Walks.pfrom G x)
    (hlen : 2 ≤ p.length) :
    p.dropLast ∈ Walks.pfrom G x ∧ G.Adj (p.dropLast.getLastD x) (p.getLastD x) := by
  obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hp
  have hpne : p ≠ [] := Walks.ne_nil_of_head hhead
  have hdlne : p.dropLast ≠ [] := by
    intro h
    have : p.dropLast.length = 0 := by rw [h]; rfl
    rw [List.length_dropLast] at this; omega
  have hsplit : p = p.dropLast ++ [p.getLast hpne] := (List.dropLast_append_getLast hpne).symm
  have hhead' : p.dropLast.head? = some x := by
    rw [hsplit, List.head?_append_of_ne_nil _ hdlne] at hhead
    exact hhead
  have hnd' : p.dropLast.Nodup := by
    rw [hsplit] at hnd; exact (List.nodup_append.1 hnd).1
  have hch_sp := hch
  rw [hsplit] at hch_sp
  obtain ⟨hch', -, hconn⟩ := List.isChain_append.1 hch_sp
  have hadj : G.Adj (p.dropLast.getLast hdlne) (p.getLast hpne) :=
    hconn (p.dropLast.getLast hdlne) (List.getLast?_eq_some_getLast hdlne) (p.getLast hpne) rfl
  have e1 : p.dropLast.getLastD x = p.dropLast.getLast hdlne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdlne]; rfl
  have e2 : p.getLastD x = p.getLast hpne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne]; rfl
  exact ⟨Walks.mem_pfrom.2 ⟨hhead', hnd', hch'⟩, by rwa [e1, e2]⟩

private lemma mem_pfrom_append {x z : V} {p : List V} (hp : p ∈ Walks.pfrom G x)
    (hadj : G.Adj (p.getLastD x) z) (hz : z ∉ p) : p ++ [z] ∈ Walks.pfrom G x := by
  obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hp
  have hpne : p ≠ [] := Walks.ne_nil_of_head hhead
  refine Walks.mem_pfrom.2 ⟨by rw [List.head?_append_of_ne_nil _ hpne]; exact hhead, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton z, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb; subst hb
    exact fun h => hz (h ▸ ha)
  · refine List.isChain_append.2 ⟨hch, List.isChain_singleton z, ?_⟩
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hpne] at ha
    simp only [Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    have e : p.getLastD x = p.getLast hpne := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne]; rfl
    rwa [← e]

private lemma fullBall_adj_dichotomy {d s : ℕ} {x z : V} {p : List V}
    (hFB : SCCutsPre.FullBall G d x s) (hp : p ∈ Walks.pfrom G x) (hlen : p.length ≤ s)
    (hadj : G.Adj (p.getLastD x) z) :
    (2 ≤ p.length ∧ z = p.dropLast.getLastD x) ∨ p ++ [z] ∈ Walks.pfrom G x := by
  by_cases hz : z ∈ p
  · left
    obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hp
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hz
    set q := l₁ ++ [z] with hq_def
    have hpq : p = q ++ l₂ := by simpa [hq_def, List.append_assoc] using hsplit
    have hqne : q ≠ [] := by simp [hq_def]
    have hq_head : q.head? = some x := by
      rw [hpq, List.head?_append_of_ne_nil _ hqne] at hhead; exact hhead
    have hnd_sp := hnd; rw [hpq] at hnd_sp
    obtain ⟨hq_nd, -, hdisj⟩ := List.nodup_append.1 hnd_sp
    have hch_sp := hch; rw [hpq] at hch_sp
    have hq_ch : q.IsChain G.Adj := (List.isChain_append.1 hch_sp).1
    have hq_pf : q ∈ Walks.pfrom G x := Walks.mem_pfrom.2 ⟨hq_head, hq_nd, hq_ch⟩
    set u := p.getLastD x with hu_def
    have hl2_ne : l₂ ≠ [] := by
      rintro rfl
      rw [List.append_nil] at hpq
      have : u = z := by rw [hu_def, hpq, hq_def]; simp [List.getLastD_eq_getLast?]
      exact G.ne_of_adj hadj this
    have hu_mem : u ∈ l₂ := by
      rw [hu_def, hpq, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hl2_ne,
        List.getLast?_eq_some_getLast hl2_ne]
      exact List.getLast_mem hl2_ne
    have hu_not_q : u ∉ q := fun huq => hdisj u huq u hu_mem rfl
    have hq_last : q.getLastD x = z := by simp [hq_def, List.getLastD_eq_getLast?]
    have hqu_pf : q ++ [u] ∈ Walks.pfrom G x :=
      mem_pfrom_append hq_pf (by rw [hq_last]; exact hadj.symm) hu_not_q
    have hqu_len : (q ++ [u]).length ≤ s + 1 := by
      have hl2_pos : 1 ≤ l₂.length := List.length_pos_iff.2 hl2_ne
      have hplen : p.length = q.length + l₂.length := by rw [hpq, List.length_append]
      simp only [List.length_append, List.length_singleton]; omega
    have hqu_last : (q ++ [u]).getLastD x = u := by simp [List.getLastD_eq_getLast?]
    have heq : q ++ [u] = p := hFB.2 _ hqu_pf _ hp hqu_len (by omega) hqu_last
    have hl2_eq : l₂ = [u] := (List.append_cancel_left (heq.trans hpq)).symm
    have hplen2 : 2 ≤ p.length := by rw [hpq, hl2_eq, hq_def]; simp
    have hdl : p.dropLast = q := by rw [← heq]; simp
    exact ⟨hplen2, by rw [hdl, hq_last]⟩
  · exact Or.inr (mem_pfrom_append hp hadj hz)

/-- The depth-`s` full-ball cut presentation at `x` (`cuts.md:244`). -/
private def ballCut {d : ℕ} (sl : Walks.SlotLabel G d) (x : V) (s : ℕ) : SCCutsPre.Cut V d where
  S := ((Walks.pfrom G x).filter (fun p => p.length ≤ s)).image (pathWord sl)
  P := ((Walks.pfrom G x).filter (fun p => p.length = s + 1)).image (pathWord sl)
  lab := walkFrom sl x

private lemma ballCut_mem_union {d : ℕ} (sl : Walks.SlotLabel G d) (x : V) (s : ℕ)
    {γ : List (Fin (d + 1))} :
    γ ∈ (ballCut sl x s).S ∪ (ballCut sl x s).P ↔
      ∃ p ∈ Walks.pfrom G x, p.length ≤ s + 1 ∧ pathWord sl p = γ := by
  simp only [ballCut, mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨p, ⟨hp, hle⟩, rfl⟩ | ⟨p, ⟨hp, heq⟩, rfl⟩)
    · exact ⟨p, hp, by omega, rfl⟩
    · exact ⟨p, hp, by omega, rfl⟩
  · rintro ⟨p, hp, hle, rfl⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨p, ⟨hp, by omega⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, heq⟩, rfl⟩

private lemma ballCut_isCut {d s : ℕ} (sl : Walks.SlotLabel G d) {x : V}
    (hs : 1 ≤ s) (hFB : SCCutsPre.FullBall G d x s) :
    SCCutsPre.IsCut G d x none (ballCut sl x s) := by
  set T := ballCut sl x s
  refine
    { root_mem := by
        simp only [T, ballCut, mem_image, mem_filter]
        exact ⟨[x], ⟨Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩,
          by simpa using hs⟩, rfl⟩
      root_lab := rfl
      disj := Finset.disjoint_left.2 fun γ hS hP => by
        simp only [T, ballCut, mem_image, mem_filter] at hS hP
        obtain ⟨p₁, ⟨_, h1⟩, rfl⟩ := hS
        obtain ⟨p₂, ⟨_, h2⟩, heq⟩ := hP
        have e := congrArg List.length heq
        rw [pathWord_length, pathWord_length] at e
        omega
      par_mem := fun γ hγ hne => by
        obtain ⟨p, hp, hle, rfl⟩ := (ballCut_mem_union sl x s).1 hγ
        have hp2 : 2 ≤ p.length := by
          have hl : (pathWord sl p).length ≠ 0 := by intro h; exact hne (List.eq_nil_of_length_eq_zero h)
          rw [pathWord_length] at hl; omega
        have hdl := (mem_pfrom_dropLast hp hp2).1
        simp only [T, ballCut, mem_image, mem_filter]
        exact ⟨p.dropLast, ⟨hdl, by rw [List.length_dropLast]; omega⟩, (pathWord_dropLast sl p).symm⟩
      adj := fun γ hγ hne => by
        obtain ⟨p, hp, hle, rfl⟩ := (ballCut_mem_union sl x s).1 hγ
        have hp2 : 2 ≤ p.length := by
          have hl : (pathWord sl p).length ≠ 0 := by intro h; exact hne (List.eq_nil_of_length_eq_zero h)
          rw [pathWord_length] at hl; omega
        obtain ⟨hdl, hadj⟩ := mem_pfrom_dropLast hp hp2
        obtain ⟨hh1, -, hc1⟩ := Walks.mem_pfrom.1 hdl
        obtain ⟨hh2, -, hc2⟩ := Walks.mem_pfrom.1 hp
        change G.Adj (walkFrom sl x (pathWord sl p).dropLast) (walkFrom sl x (pathWord sl p))
        rw [pathWord_dropLast, walkFrom_pathWord sl _ x hh1 hc1, walkFrom_pathWord sl _ x hh2 hc2]
        exact hadj
      inj := fun γ₁ h₁ γ₂ h₂ heq => by
        simp only [T, ballCut, mem_coe, mem_image, mem_filter] at h₁ h₂
        obtain ⟨p₁, ⟨hp₁, hl₁⟩, rfl⟩ := h₁
        obtain ⟨p₂, ⟨hp₂, hl₂⟩, rfl⟩ := h₂
        obtain ⟨hh₁, -, hc₁⟩ := Walks.mem_pfrom.1 hp₁
        obtain ⟨hh₂, -, hc₂⟩ := Walks.mem_pfrom.1 hp₂
        change walkFrom sl x (pathWord sl p₁) = walkFrom sl x (pathWord sl p₂) at heq
        rw [walkFrom_pathWord sl _ x hh₁ hc₁, walkFrom_pathWord sl _ x hh₂ hc₂] at heq
        exact congrArg (pathWord sl) (hFB.2 _ hp₁ _ hp₂ (by omega) (by omega) heq)
      bdry_out := fun γ hP γ' hS heq => by
        simp only [T, ballCut, mem_image, mem_filter] at hP hS
        obtain ⟨p₁, ⟨hp₁, hl₁⟩, rfl⟩ := hP
        obtain ⟨p₂, ⟨hp₂, hl₂⟩, rfl⟩ := hS
        obtain ⟨hh₁, -, hc₁⟩ := Walks.mem_pfrom.1 hp₁
        obtain ⟨hh₂, -, hc₂⟩ := Walks.mem_pfrom.1 hp₂
        change walkFrom sl x (pathWord sl p₁) = walkFrom sl x (pathWord sl p₂) at heq
        rw [walkFrom_pathWord sl _ x hh₁ hc₁, walkFrom_pathWord sl _ x hh₂ hc₂] at heq
        have hp := hFB.2 _ hp₁ _ hp₂ (by omega) (by omega) heq
        rw [hp] at hl₁; omega
      kids_inj := fun γ i j hi hj heq => by
        obtain ⟨p₁, hp₁, hl₁, he₁⟩ := (ballCut_mem_union sl x s).1 hi
        obtain ⟨p₂, hp₂, hl₂, he₂⟩ := (ballCut_mem_union sl x s).1 hj
        obtain ⟨hh₁, -, hc₁⟩ := Walks.mem_pfrom.1 hp₁
        obtain ⟨hh₂, -, hc₂⟩ := Walks.mem_pfrom.1 hp₂
        change walkFrom sl x (γ ++ [i]) = walkFrom sl x (γ ++ [j]) at heq
        rw [← he₁, ← he₂, walkFrom_pathWord sl _ x hh₁ hc₁,
          walkFrom_pathWord sl _ x hh₂ hc₂] at heq
        have hp := hFB.2 _ hp₁ _ hp₂ hl₁ hl₂ heq
        have hw : γ ++ [i] = γ ++ [j] := he₁.symm.trans (by rw [hp, he₂])
        simpa using List.append_cancel_left hw
      complete := fun γ hS z hadj => by
        simp only [T, ballCut, mem_image, mem_filter] at hS
        obtain ⟨p, ⟨hp, hle⟩, rfl⟩ := hS
        obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hp
        have hlab : T.lab (pathWord sl p) = p.getLastD x := walkFrom_pathWord sl _ x hhead hch
        rw [hlab] at hadj
        rcases fullBall_adj_dichotomy hFB hp hle hadj with ⟨hp2, hz⟩ | hext
        · left
          have hne : pathWord sl p ≠ [] := by
            intro h; have := pathWord_length sl p; rw [h] at this; simp at this; omega
          obtain ⟨hdl, -⟩ := mem_pfrom_dropLast hp hp2
          obtain ⟨hhd, -, hcd⟩ := Walks.mem_pfrom.1 hdl
          refine ⟨hne, ?_⟩
          change z = walkFrom sl x (pathWord sl p).dropLast
          rw [pathWord_dropLast, walkFrom_pathWord sl _ x hhd hcd, hz]
        · right; right
          have hpne : p ≠ [] := Walks.ne_nil_of_head hhead
          refine ⟨sl.slot (p.getLast hpne) z, ?_, ?_⟩
          · refine (ballCut_mem_union sl x s).2 ⟨p ++ [z], hext, by simp; omega, ?_⟩
            exact pathWord_concat sl p z hpne
          · obtain ⟨hhe, -, hce⟩ := Walks.mem_pfrom.1 hext
            change walkFrom sl x (pathWord sl p ++ [sl.slot (p.getLast hpne) z]) = z
            rw [← pathWord_concat sl p z hpne, walkFrom_pathWord sl _ x hhe hce]
            simp [List.getLastD_eq_getLast?]
      no_back := fun γ i hi => by
        refine ⟨fun hγ => ?_, fun _ => by simp⟩
        obtain ⟨p₁, hp₁, hl₁, he₁⟩ := (ballCut_mem_union sl x s).1 hi
        have hγS : γ ∈ T.S := by
          have hp2 : 2 ≤ p₁.length := by
            have := congrArg List.length he₁; rw [pathWord_length] at this
            simp only [List.length_append, List.length_singleton] at this; omega
          have hdl := (mem_pfrom_dropLast hp₁ hp2).1
          simp only [T, ballCut, mem_image, mem_filter]
          refine ⟨p₁.dropLast, ⟨hdl, by rw [List.length_dropLast]; omega⟩, ?_⟩
          rw [← pathWord_dropLast, he₁]; simp
        have hdlS : γ.dropLast ∈ T.S := by
          simp only [T, ballCut, mem_image, mem_filter] at hγS ⊢
          obtain ⟨q, ⟨hq, hql⟩, hqe⟩ := hγS
          have hq2 : 2 ≤ q.length := by
            have hl : (pathWord sl q).length ≠ 0 := by
              rw [hqe]; intro h; exact hγ (List.eq_nil_of_length_eq_zero h)
            rw [pathWord_length] at hl; omega
          refine ⟨q.dropLast, ⟨(mem_pfrom_dropLast hq hq2).1, by rw [List.length_dropLast]; omega⟩, ?_⟩
          rw [← pathWord_dropLast, hqe]
        simp only [T, ballCut, mem_image, mem_filter] at hdlS
        obtain ⟨p₂, ⟨hp₂, hl₂⟩, he₂⟩ := hdlS
        intro heq
        obtain ⟨hh₁, -, hc₁⟩ := Walks.mem_pfrom.1 hp₁
        obtain ⟨hh₂, -, hc₂⟩ := Walks.mem_pfrom.1 hp₂
        change walkFrom sl x (γ ++ [i]) = walkFrom sl x γ.dropLast at heq
        rw [← he₁, ← he₂, walkFrom_pathWord sl _ x hh₁ hc₁,
          walkFrom_pathWord sl _ x hh₂ hc₂] at heq
        have hp := hFB.2 _ hp₁ _ hp₂ hl₁ (by omega) heq
        have hlen := congrArg List.length (he₁.symm.trans (by rw [hp, he₂]))
        simp only [List.length_append, List.length_singleton, List.length_dropLast] at hlen
        omega
      pre_out := fun _ h => by simp at h }

private lemma ballCut_P_len {d s : ℕ} (sl : Walks.SlotLabel G d) (x : V)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ (ballCut sl x s).P) : γ.length = s := by
  simp only [ballCut, mem_image, mem_filter] at hγ
  obtain ⟨p, ⟨_, hlen⟩, rfl⟩ := hγ
  rw [pathWord_length]; omega

private lemma ballCut_S_len {d s : ℕ} (sl : Walks.SlotLabel G d) (x : V)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ (ballCut sl x s).S) : γ.length ≤ s := by
  simp only [ballCut, mem_image, mem_filter] at hγ
  obtain ⟨p, ⟨_, hlen⟩, rfl⟩ := hγ
  rw [pathWord_length]; omega

private lemma ballCut_isBalanced {d s : ℕ} (sl : Walks.SlotLabel G d) (x : V) :
    SCHeat.IsBalanced 1 (ballCut sl x s).S (ballCut sl x s).P := by
  intro v _ γ hγ γ' hγ' _ _
  rw [ballCut_P_len sl x hγ, ballCut_P_len sl x hγ', one_mul]

private lemma ballCut_bdry {d : ℕ} (sl : Walks.SlotLabel G d) (x : V) (s : ℕ) :
    SCCutsPre.bdry d (ballCut sl x s) = SCLarge.sphere G x s := by
  unfold SCCutsPre.bdry ballCut SCLarge.sphere
  rw [Finset.image_image]
  refine Finset.image_congr fun p hp => ?_
  obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 (mem_filter.1 hp).1
  exact walkFrom_pathWord sl p x hhead hch

private lemma ballCut_adj_mem_S {d s : ℕ} (sl : Walks.SlotLabel G d) {a x : V}
    (hax : G.Adj a x) (hs : 2 ≤ s) :
    [sl.slot x a] ∈ (ballCut sl x s).S ∧ (ballCut sl x s).lab [sl.slot x a] = a := by
  have hp : [x, a] ∈ Walks.pfrom G x :=
    Walks.mem_pfrom.2 ⟨rfl, by simp [(G.ne_of_adj hax).symm], by simp [hax.symm]⟩
  refine ⟨?_, ?_⟩
  · simp only [ballCut, mem_image, mem_filter]
    exact ⟨[x, a], ⟨hp, by simpa using hs⟩, rfl⟩
  · change walkFrom sl x [sl.slot x a] = a
    simp [walkFrom, sl.jmap_edge hax.symm]

private lemma ballCut_rowObs_eq {d s : ℕ} (sl : Walks.SlotLabel G d) {a x : V}
    (hax : G.Adj a x) (hs : 2 ≤ s) :
    SCCutsPre.rowObs (ballCut sl x s) (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1)
        (fun k => if k = sl.slot x a then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0) =
      SCCutsPre.Yrow (SCCutsPre.muC G d) a x := by
  funext σ
  unfold SCCutsPre.rowObs SCCutsPre.Yrow
  have hlab0 : (ballCut sl x s).lab [] = x := rfl
  have hlab1 : (ballCut sl x s).lab [sl.slot x a] = a := (ballCut_adj_mem_S sl hax hs).2
  have hsum : ∑ k : Fin (d + 1),
      (if k = sl.slot x a then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0) *
        SCCutsPre.occB ((ballCut sl x s).lab [k]) σ =
      -SCCutsPre.sRow (SCCutsPre.muC G d) a x * SCCutsPre.occB a σ := by
    rw [Finset.sum_eq_single (sl.slot x a)]
    · rw [if_pos rfl, hlab1]
    · intro k _ hk; rw [if_neg hk, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [hlab0, hsum]
  ring

/-! ### 2. Cut-level `(H1)` representation, omission, and weighted `ℓ²` bounds -/

private lemma geom_inv_d_sum_le {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ l ∈ range N, ((d : ℝ)⁻¹) ^ l ≤ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hq1 : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ hd0 (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hq_lt1 : (d : ℝ)⁻¹ < 1 := by linarith
  rw [geom_sum_eq (ne_of_lt hq_lt1)]
  have h1q : 0 < 1 - (d : ℝ)⁻¹ := by linarith
  have hpow : 0 ≤ ((d : ℝ)⁻¹) ^ N := pow_nonneg hq0 N
  have e : (((d : ℝ)⁻¹) ^ N - 1) / ((d : ℝ)⁻¹ - 1) = (1 - ((d : ℝ)⁻¹) ^ N) / (1 - (d : ℝ)⁻¹) := by
    have h1 : (d : ℝ)⁻¹ - 1 ≠ 0 := by linarith
    have h2 : 1 - (d : ℝ)⁻¹ ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]; ring
  rw [e, div_le_iff₀ h1q]
  linarith

/-- Positive `muC` mass implies `jOf T σ ∈ indepSets (treeG _) (pinS T.S T.P T.lab σ)`. -/
private lemma jOf_mem_indepSets_pinS {d : ℕ} (hd : 2 ≤ d) {x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T) {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) :
    SCCutsPre.N.cut_markov_aux.jOf T σ ∈
      indepSets (SCHeat.treeG (Fin (d + 1))) (SCHeat.pinS T.S T.P T.lab σ) := by
  have hindG : IsIndep G (SCProb.occSet σ) :=
    (SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) σ).1 hσ
  rw [SCAn.Poisson.mem_indepSets_iff]
  refine ⟨?_, ?_⟩
  · intro γ hγ
    obtain ⟨hγS, hγt⟩ := mem_filter.1 hγ
    refine mem_filter.2 ⟨hγS, fun γ' hγ' hpar => ?_⟩
    by_contra hne_false
    have hγ't : σ (T.lab γ') = true := by simpa using hne_false
    have hne : γ' ≠ [] := fun h => SCCutsPre.N.cut_markov_aux.nil_not_mem_P hcut (h ▸ hγ')
    have hadj := hcut.adj γ' (mem_union_right _ hγ') hne
    rw [hpar] at hadj
    exact hindG (T.lab γ) (by simp [SCProb.occSet, hγt])
      (T.lab γ') (by simp [SCProb.occSet, hγ't]) hadj
  · have hJsub : SCCutsPre.N.cut_markov_aux.jOf T σ ⊆ T.S := filter_subset _ _
    rw [← SCCutsPre.N.cut_markov_aux.isIndep_image_iff hcut hJsub]
    intro u hu v hv hadj
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hu
    obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hv
    exact hindG (T.lab γ) (by simp [SCProb.occSet, (mem_filter.1 hγ).2])
      (T.lab γ') (by simp [SCProb.occSet, (mem_filter.1 hγ').2]) hadj

/-- On free interior sites `u ∈ pinS`, tree `hD` agrees with graph `SCProb.hbRes`. -/
private lemma hD_eq_hbRes {d : ℕ} (hd : 2 ≤ d) {x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T) {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ)
    {u : List (Fin (d + 1))} (hu : u ∈ SCHeat.pinS T.S T.P T.lab σ) :
    SCHeat.hD (fun _ => lamc d) u (SCCutsPre.N.cut_markov_aux.jOf T σ) =
      SCProb.hbRes (SCCutsPre.muC G d) (T.lab u) σ := by
  unfold SCCutsPre.muC at hσ ⊢
  rw [SCProb.hbRes_hcMu G (fun _ => lamc d) (fun _ => (lamc_pos hd).le) σ hσ (T.lab u)]
  unfold SCHeat.hD SCAn.Poisson.hcD
  obtain ⟨huS, hpin⟩ := mem_filter.1 hu
  have h1 : (u ∈ SCCutsPre.N.cut_markov_aux.jOf T σ) ↔ σ (T.lab u) = true := by
    simp [SCCutsPre.N.cut_markov_aux.jOf, huS]
  have h2 : (∀ w ∈ SCCutsPre.N.cut_markov_aux.jOf T σ, ¬ (SCHeat.treeG (Fin (d + 1))).Adj u w) ↔
      (∀ y ∈ SCProb.occSet σ, ¬ G.Adj (T.lab u) y) := by
    constructor
    · intro h y hy hadj
      have hyt : σ y = true := (mem_filter.1 hy).2
      rcases hcut.complete u huS y hadj with ⟨hne, rfl⟩ | ⟨-, hpre⟩ | ⟨i, hi, rfl⟩
      · have hpar : u.dropLast ∈ T.S := hcut.par_mem u (mem_union_left _ huS) hne
        have hmem : u.dropLast ∈ SCCutsPre.N.cut_markov_aux.jOf T σ :=
          mem_filter.2 ⟨hpar, hyt⟩
        exact h u.dropLast hmem ((SCCutsPre.N.cut_markov_aux.adj_iff_tree hcut huS hpar).1 hadj)
      · simp at hpre
      · rcases mem_union.1 hi with hiS | hiP
        · have hmem : u ++ [i] ∈ SCCutsPre.N.cut_markov_aux.jOf T σ :=
            mem_filter.2 ⟨hiS, hyt⟩
          exact h (u ++ [i]) hmem (Or.inl ⟨i, rfl⟩)
        · have hfalse := hpin (u ++ [i]) hiP List.dropLast_concat
          rw [hfalse] at hyt
          exact Bool.false_ne_true hyt
    · intro h w hw hadj
      obtain ⟨hwS, hwt⟩ := mem_filter.1 hw
      exact h (T.lab w) (mem_filter.2 ⟨mem_univ _, hwt⟩)
        ((SCCutsPre.N.cut_markov_aux.adj_iff_tree hcut huS hwS).2 hadj)
  simp only [h1, h2]

/-- Interior vertices of `T` at depth `l` ending at `z` contribute at most `Walks.greenLen G d l x z`. -/
private lemma card_interior_le_greenLen {d : ℕ} {x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T) (l : ℕ) (z : V) :
    ((T.S.filter (fun u => u.length = l ∧ T.lab u = z)).card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤
      Walks.greenLen G d l x z := by
  set Q := T.S.filter (fun u => u.length = l ∧ T.lab u = z)
  set Rset := (univ : Finset (G.Path x z)).filter (fun p => p.1.length = l)
  let toPath : ↥Q → ↥Rset := fun ⟨u, hu⟩ =>
    let huS : u ∈ T.S := (mem_filter.1 hu).1
    let hlen : u.length = l := (mem_filter.1 hu).2.1
    let hlab : T.lab u = z := (mem_filter.1 hu).2.2
    let hspec := SCCutsPre.N.p9_norm_aux.route_spec hcut u (mem_union_left _ huS)
    let hne : SCCutsPre.route d T u ≠ [] := fun h => by
      have := SCCutsPre.N.p9_norm_aux.length_route T u; rw [h] at this; simp at this
    let hh : (SCCutsPre.route d T u).head hne = x := by
      have := hspec.1; rw [List.head?_eq_some_head hne] at this; simpa using this
    let hl : (SCCutsPre.route d T u).getLast hne = z := by
      have := SCCutsPre.N.p9_norm_aux.route_getLast? T u
      rw [List.getLast?_eq_some_getLast hne, hlab] at this; simpa using this
    let w : G.Walk x z := (SimpleGraph.Walk.ofSupport (SCCutsPre.route d T u) hne hspec.2.2).copy hh hl
    ⟨⟨w, (SimpleGraph.Walk.isPath_def w).2 (by simp [w, hspec.2.1])⟩,
      mem_filter.2 ⟨mem_univ _, by simp [w, SCCutsPre.N.p9_norm_aux.length_route, hlen]⟩⟩
  have hinj : Function.Injective toPath := by
    intro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ heq
    have hsupp : (toPath ⟨u₁, h₁⟩).1.1.support = (toPath ⟨u₂, h₂⟩).1.1.support :=
      congrArg (fun p : ↥Rset => p.1.1.support) heq
    have hreq : SCCutsPre.route d T u₁ = SCCutsPre.route d T u₂ := by simpa [toPath] using hsupp
    exact Subtype.ext (SCCutsPre.N.p9_norm_aux.route_injOn hcut
      (mem_union_left _ (mem_filter.1 h₁).1) (mem_union_left _ (mem_filter.1 h₂).1) hreq)
  have hcard : Q.card ≤ Rset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toPath hinj
  have hG : Walks.greenLen G d l x z = (Rset.card : ℝ) * ((d : ℝ)⁻¹) ^ l := by
    unfold Walks.greenLen
    rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], Finset.sum_const, nsmul_eq_mul]
  rw [hG]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Pushforward of tree `(H1)` coefficients on a cut `T` to graph vertices. -/
private def cutCoef {d : ℕ} (T : SCCutsPre.Cut V d)
    (cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ) (z : V) (σ : V → Bool) : ℝ :=
  ∑ u ∈ (SCHeat.pinS T.S T.P T.lab σ).filter (fun u => T.lab u = z),
    2 * cTree (SCHeat.pinS T.S T.P T.lab σ) u ((SCCutsPre.N.cut_markov_aux.jOf T σ).erase u)

private lemma cutCoef_lab {d : ℕ} {x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T)
    (cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ)
    (σ : V → Bool) {u : List (Fin (d + 1))} (hu : u ∈ SCHeat.pinS T.S T.P T.lab σ) :
    cutCoef T cTree (T.lab u) σ =
      2 * cTree (SCHeat.pinS T.S T.P T.lab σ) u ((SCCutsPre.N.cut_markov_aux.jOf T σ).erase u) := by
  have hfil : (SCHeat.pinS T.S T.P T.lab σ).filter (fun v => T.lab v = T.lab u) = {u} := by
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hlv⟩
      exact hcut.inj (mem_filter.1 hv).1 (mem_filter.1 hu).1 hlv
    · rintro rfl; exact ⟨hu, rfl⟩
  simp only [cutCoef, hfil, Finset.sum_singleton]

private lemma cutCoef_zero_of_not_mem {d : ℕ} (T : SCCutsPre.Cut V d)
    (cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ)
    (σ : V → Bool) {z : V} (hz : z ∉ (SCHeat.pinS T.S T.P T.lab σ).image T.lab) :
    cutCoef T cTree z σ = 0 := by
  have hfil : (SCHeat.pinS T.S T.P T.lab σ).filter (fun v => T.lab v = z) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv hlv
    exact hz (mem_image.2 ⟨v, hv, hlv⟩)
  simp only [cutCoef, hfil, Finset.sum_empty]

/-- Unconditional omission property: `cutCoef` omits the tested spin `σ z` (`cuts.md:250`). -/
private lemma cutCoef_omit {d : ℕ} {x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T)
    (cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ)
    (z : V) (σ : V → Bool) :
    cutCoef T cTree z (SCProb.flipAt σ z) = cutCoef T cTree z σ := by
  by_cases hex : ∃ u ∈ T.S, T.lab u = z
  · obtain ⟨u, huS, hzu⟩ := hex
    have hpin_eq : SCHeat.pinS T.S T.P T.lab (SCProb.flipAt σ z) = SCHeat.pinS T.S T.P T.lab σ := by
      ext v
      simp only [SCHeat.pinS, mem_filter]
      refine and_congr_right fun _ => forall₂_congr fun γ' hγ' => forall_congr' fun _ => ?_
      have hne : T.lab γ' ≠ z := by rw [← hzu]; exact hcut.bdry_out γ' hγ' u huS
      simp [SCProb.flipAt, Function.update_of_ne hne]
    have hJ_eq : (SCCutsPre.N.cut_markov_aux.jOf T (SCProb.flipAt σ z)).erase u =
        (SCCutsPre.N.cut_markov_aux.jOf T σ).erase u := by
      ext v
      simp only [mem_erase, SCCutsPre.N.cut_markov_aux.jOf, mem_filter]
      refine and_congr_right fun hvu => and_congr_right fun hvS => ?_
      have hne : T.lab v ≠ z := by
        rw [← hzu]; intro heq; exact hvu (hcut.inj hvS huS heq)
      simp [SCProb.flipAt, Function.update_of_ne hne]
    simp only [cutCoef, hpin_eq]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_eq : v = u :=
      hcut.inj (mem_filter.1 (mem_filter.1 hv).1).1 huS ((mem_filter.1 hv).2.trans hzu.symm)
    rw [hv_eq, hJ_eq]
  · have h0 : ∀ τ : V → Bool, cutCoef T cTree z τ = 0 := fun τ =>
      cutCoef_zero_of_not_mem T cTree τ (fun h => by
        obtain ⟨u, hu, hlu⟩ := mem_image.1 h
        exact hex ⟨u, (mem_filter.1 hu).1, hlu⟩)
    rw [h0, h0]

/-- Existence and bounds of `(H1)` coefficients at `b = 2` on a full cut `T` (`cuts.md:250-256`). -/
private lemma cut_h1_data {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hM : SCCutsPre.CutMarkovStmt d) {C_H1 : ℝ} (hC_H1 : 0 ≤ C_H1)
    (hH1_2 : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
      SCHeat.HeatTree d (lamc d) S lam → ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
      ∃ c : List α → Finset (List α) → ℝ,
        (∀ I : SCHeat.Cfg S, SCHeat.linObs a0 w I.1 - SCHeat.hcE S lam (SCHeat.linObs a0 w) =
          ∑ z ∈ S, c z (I.1.erase z) * SCHeat.hD lam z I.1) ∧
        (∀ (I : SCHeat.Cfg S) (l : ℕ), ∑ z ∈ SCHeat.level S l,
          ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * c z (I.1.erase z)| ^ (2 : ℝ) ≤ C_H1))
    {x : V} {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x none T)
    (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ) (hw2 : |a0| + ∑ k, |w k| ≤ 2)
    (hwS : ∀ k, w k ≠ 0 → [k] ∈ T.S) :
    ∃ c : V → (V → Bool) → ℝ,
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        SCCutsPre.rowObs T c0 a0 w σ -
          SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w) σ =
        ∑ z, c z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, c z (SCProb.flipAt σ z) = c z σ) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → ∑ z, c z σ ^ 2 ≤ 8 * C_H1) ∧
      (∀ (Lmax : ℕ), (∀ u ∈ T.S, u.length ≤ Lmax) → ∀ σ, 0 < SCCutsPre.muC G d σ →
        ∀ v : V → ℝ, (∑ z, |c z σ| * |v z|) ^ 2 ≤
          4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l x z) * v z ^ 2) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hPT : SCHeat.PinTree d (lamc d) T.S T.P (fun _ => lamc d) :=
    SCCutsPre.N.p9_norm_aux.isCut_pinTree (lamLo := lamc d) (lam := fun _ => lamc d)
      hdeg hcut (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have hw_half : |a0 / 2| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    simp only [abs_div, abs_two, ← Finset.sum_div]; linarith
  let cTree : Finset (List (Fin (d + 1))) → List (Fin (d + 1)) →
      Finset (List (Fin (d + 1))) → ℝ := fun Sf =>
    if h : SCHeat.HeatTree d (lamc d) Sf (fun _ => lamc d) then
      Classical.choose (hH1_2 (Fin (d + 1)) Sf (fun _ => lamc d) h
        (a0 / 2) (fun k => w k / 2) hw_half)
    else fun _ _ => 0
  have hcTree_spec : ∀ (Sf : Finset (List (Fin (d + 1))))
      (h : SCHeat.HeatTree d (lamc d) Sf (fun _ => lamc d)),
      (∀ I : SCHeat.Cfg Sf,
        SCHeat.linObs (a0 / 2) (fun k => w k / 2) I.1 -
          SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) =
        ∑ u ∈ Sf, cTree Sf u (I.1.erase u) * SCHeat.hD (fun _ => lamc d) u I.1) ∧
      (∀ (I : SCHeat.Cfg Sf) (l : ℕ),
        ∑ u ∈ SCHeat.level Sf l,
          ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * cTree Sf u (I.1.erase u)| ^ (2 : ℝ) ≤ C_H1) := by
    intro Sf h
    simp only [cTree, dif_pos h]
    exact Classical.choose_spec (hH1_2 (Fin (d + 1)) Sf (fun _ => lamc d) h
      (a0 / 2) (fun k => w k / 2) hw_half)
  have hlevel_bd : ∀ (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) (l : ℕ),
      ∑ u ∈ SCHeat.level (SCHeat.pinS T.S T.P T.lab σ) l,
        (d : ℝ) ^ l * (2 * cTree (SCHeat.pinS T.S T.P T.lab σ) u
          ((SCCutsPre.N.cut_markov_aux.jOf T σ).erase u)) ^ 2 ≤ 4 * C_H1 := by
    intro σ hσ l
    set Sf := SCHeat.pinS T.S T.P T.lab σ
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ
    have hI : J ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf := jOf_mem_indepSets_pinS hd hcut hσ
    have hbd := (hcTree_spec Sf (hPT.heat T.lab σ)).2 ⟨J, hI⟩ l
    have heq : ∑ u ∈ SCHeat.level Sf l, (d : ℝ) ^ l * (2 * cTree Sf u (J.erase u)) ^ 2 =
        4 * ∑ u ∈ SCHeat.level Sf l,
          ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * cTree Sf u (J.erase u)| ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, mul_pow,
        ← mul_assoc, inv_pow]
      have hne : ((d : ℝ) ^ l) ≠ 0 := pow_ne_zero l hd0.ne'
      field_simp [hne]; push_cast; ring
    rw [heq]
    linarith
  refine ⟨cutCoef T cTree, ?_, cutCoef_omit hcut cTree, ?_, ?_⟩
  · -- (1) Representation
    intro σ hσ
    set Sf := SCHeat.pinS T.S T.P T.lab σ with hSf_def
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ with hJ_def
    have hI : J ∈ indepSets (SCHeat.treeG (Fin (d + 1))) Sf := jOf_mem_indepSets_pinS hd hcut hσ
    obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    have hfib_pos : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then
        SCCutsPre.muC G d τ else 0) := by
      refine lt_of_lt_of_le hσ ?_
      have := Finset.single_le_sum (f := fun τ =>
        if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then SCCutsPre.muC G d τ else 0)
        (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ)
      simpa using this
    have hM_eq : SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w) σ =
        c0 + SCHeat.predObs T.S T.P T.lab (fun _ => lamc d) σ a0 w :=
      hM V G (fun _ => lamc d) (fun _ => (lamc_pos hd).le) x none T hcut
        (fun _ _ => lamc_pos hd) (fun _ h => by simp at h) c0 a0 w hwS σ hfib_pos
    have hR_eq : SCCutsPre.rowObs T c0 a0 w σ = c0 + SCHeat.linObs a0 w J := by
      unfold SCCutsPre.rowObs SCHeat.linObs SCCutsPre.occB SCHeat.ind
      rw [add_assoc]
      congr 1; congr 1
      · have hnil : ([] : List (Fin (d + 1))) ∈ J ↔ σ (T.lab []) = true := by
          simp [J, SCCutsPre.N.cut_markov_aux.jOf, hcut.root_mem]
        by_cases h : σ (T.lab []) = true <;> simp [hnil, h]
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : w k = 0
        · simp [hk]
        · have hkS : [k] ∈ T.S := hwS k hk
          have hmem : [k] ∈ J ↔ σ (T.lab [k]) = true := by
            simp [J, SCCutsPre.N.cut_markov_aux.jOf, hkS]
          by_cases h : σ (T.lab [k]) = true <;> simp [hmem, h]
    have hlin_half : ∀ K : Finset (List (Fin (d + 1))),
        SCHeat.linObs (a0 / 2) (fun k => w k / 2) K = (1 / 2) * SCHeat.linObs a0 w K := fun K => by
      unfold SCHeat.linObs
      simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]; ring
    have hhcE_half : SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs (a0 / 2) (fun k => w k / 2)) =
        (1 / 2) * SCHeat.hcE Sf (fun _ => lamc d) (SCHeat.linObs a0 w) := by
      unfold SCHeat.hcE
      simp only [hlin_half]
      have : ∑ I : SCHeat.Cfg Sf, SCHeat.wt Sf (fun _ => lamc d) I *
          (1 / 2 * SCHeat.linObs a0 w I.1) =
          (1 / 2) * ∑ I : SCHeat.Cfg Sf, SCHeat.wt Sf (fun _ => lamc d) I *
            SCHeat.linObs a0 w I.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
      rw [this, mul_div_assoc]
    have htree_id := (hcTree_spec Sf (hPT.heat T.lab σ)).1 ⟨J, hI⟩
    have hsum_eq : ∑ z : V, cutCoef T cTree z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ =
        ∑ u ∈ Sf, (2 * cTree Sf u (J.erase u)) * SCHeat.hD (fun _ => lamc d) u J := by
      rw [← Finset.sum_subset (subset_univ (Sf.image T.lab))
        (fun z _ hnot => by rw [cutCoef_zero_of_not_mem T cTree σ hnot, zero_mul])]
      rw [Finset.sum_image (s := Sf) (fun u hu v hv heq =>
        hcut.inj (mem_filter.1 hu).1 (mem_filter.1 hv).1 heq)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [cutCoef_lab hcut cTree σ hu, hD_eq_hbRes hd hcut hσ hu]
    rw [hR_eq, hM_eq, hsum_eq]
    unfold SCHeat.predObs
    rw [← hSf_def]
    have hmul2 : ∑ u ∈ Sf, (2 * cTree Sf u (J.erase u)) * SCHeat.hD (fun _ => lamc d) u J =
        2 * ∑ u ∈ Sf, cTree Sf u (J.erase u) * SCHeat.hD (fun _ => lamc d) u J := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hmul2, ← htree_id, hlin_half, hhcE_half]
    ring
  · -- (3) Total squared row norm `≤ 8 * C_H1`
    intro σ hσ
    set Sf := SCHeat.pinS T.S T.P T.lab σ
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ
    set M := Sf.sup List.length
    have hsum_eq : ∑ z : V, cutCoef T cTree z σ ^ 2 =
        ∑ u ∈ Sf, (2 * cTree Sf u (J.erase u)) ^ 2 := by
      rw [← Finset.sum_subset (subset_univ (Sf.image T.lab))
        (fun z _ hnot => by rw [cutCoef_zero_of_not_mem T cTree σ hnot, sq, zero_mul])]
      rw [Finset.sum_image (s := Sf) (fun u hu v hv heq =>
        hcut.inj (mem_filter.1 hu).1 (mem_filter.1 hv).1 heq)]
      exact Finset.sum_congr rfl fun u hu => by rw [cutCoef_lab hcut cTree σ hu]
    rw [hsum_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := range (M + 1))
      (fun u hu => mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)))]
    have hlev : ∀ l ∈ range (M + 1),
        ∑ u ∈ Sf.filter (fun u => u.length = l), (2 * cTree Sf u (J.erase u)) ^ 2 ≤
          4 * C_H1 * ((d : ℝ)⁻¹) ^ l := by
      intro l _
      have h1 := hlevel_bd σ hσ l
      have e : ∑ u ∈ Sf.filter (fun u => u.length = l), (2 * cTree Sf u (J.erase u)) ^ 2 =
          ((d : ℝ)⁻¹) ^ l * ∑ u ∈ SCHeat.level Sf l,
            (d : ℝ) ^ l * (2 * cTree Sf u (J.erase u)) ^ 2 := by
        unfold SCHeat.level
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow, one_mul]
      rw [e]
      calc ((d : ℝ)⁻¹) ^ l * ∑ u ∈ SCHeat.level Sf l,
              (d : ℝ) ^ l * (2 * cTree Sf u (J.erase u)) ^ 2
          ≤ ((d : ℝ)⁻¹) ^ l * (4 * C_H1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * C_H1 * ((d : ℝ)⁻¹) ^ l := by ring
    calc ∑ l ∈ range (M + 1), ∑ u ∈ Sf.filter (fun u => u.length = l),
            (2 * cTree Sf u (J.erase u)) ^ 2
        ≤ ∑ l ∈ range (M + 1), (4 * C_H1 * ((d : ℝ)⁻¹) ^ l) := Finset.sum_le_sum hlev
      _ = 4 * C_H1 * ∑ l ∈ range (M + 1), ((d : ℝ)⁻¹) ^ l := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * C_H1 * 2 := mul_le_mul_of_nonneg_left (geom_inv_d_sum_le hd _) (by positivity)
      _ = 8 * C_H1 := by ring
  · -- (4) Weighted Cauchy–Schwarz bound for the operator norm `‖|c|_R‖_{2→2}`
    intro Lmax hLmax σ hσ v
    set Sf := SCHeat.pinS T.S T.P T.lab σ
    set J := SCCutsPre.N.cut_markov_aux.jOf T σ
    have hsum_eq : ∑ z : V, |cutCoef T cTree z σ| * |v z| =
        ∑ u ∈ Sf, (Real.sqrt ((d : ℝ) ^ u.length) * |2 * cTree Sf u (J.erase u)|) *
          ((Real.sqrt ((d : ℝ) ^ u.length))⁻¹ * |v (T.lab u)|) := by
      rw [← Finset.sum_subset (subset_univ (Sf.image T.lab))
        (fun z _ hnot => by rw [cutCoef_zero_of_not_mem T cTree σ hnot, abs_zero, zero_mul])]
      rw [Finset.sum_image (s := Sf) (fun u hu v hv heq =>
        hcut.inj (mem_filter.1 hu).1 (mem_filter.1 hv).1 heq)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [cutCoef_lab hcut cTree σ hu]
      have hsq_pos : 0 < Real.sqrt ((d : ℝ) ^ u.length) := Real.sqrt_pos.2 (pow_pos hd0 _)
      field_simp [hsq_pos.ne']; exact mul_comm _ _
    rw [hsum_eq]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Sf
      (fun u => Real.sqrt ((d : ℝ) ^ u.length) * |2 * cTree Sf u (J.erase u)|)
      (fun u => (Real.sqrt ((d : ℝ) ^ u.length))⁻¹ * |v (T.lab u)|)
    have hA : ∑ u ∈ Sf, (Real.sqrt ((d : ℝ) ^ u.length) * |2 * cTree Sf u (J.erase u)|) ^ 2 ≤
        4 * C_H1 * ((Lmax : ℝ) + 1) := by
      have hsimp : ∑ u ∈ Sf, (Real.sqrt ((d : ℝ) ^ u.length) * |2 * cTree Sf u (J.erase u)|) ^ 2 =
          ∑ u ∈ Sf, (d : ℝ) ^ u.length * (2 * cTree Sf u (J.erase u)) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hd0.le _), sq_abs]
      rw [hsimp]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Sf) (g := List.length) (t := range (Lmax + 1))
        (fun u hu => mem_range.2 (Nat.lt_succ_of_le (hLmax u (mem_filter.1 hu).1)))]
      calc ∑ l ∈ range (Lmax + 1), ∑ u ∈ Sf.filter (fun u => u.length = l),
              (d : ℝ) ^ u.length * (2 * cTree Sf u (J.erase u)) ^ 2
          = ∑ l ∈ range (Lmax + 1), ∑ u ∈ SCHeat.level Sf l,
              (d : ℝ) ^ l * (2 * cTree Sf u (J.erase u)) ^ 2 := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u hu => ?_
            rw [(mem_filter.1 hu).2]
        _ ≤ ∑ _l ∈ range (Lmax + 1), (4 * C_H1) := Finset.sum_le_sum fun l _ => hlevel_bd σ hσ l
        _ = 4 * C_H1 * ((Lmax : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hB : ∑ u ∈ Sf, ((Real.sqrt ((d : ℝ) ^ u.length))⁻¹ * |v (T.lab u)|) ^ 2 ≤
        ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l x z) * v z ^ 2 := by
      have hsimp : ∑ u ∈ Sf, ((Real.sqrt ((d : ℝ) ^ u.length))⁻¹ * |v (T.lab u)|) ^ 2 =
          ∑ u ∈ Sf, ((d : ℝ)⁻¹) ^ u.length * v (T.lab u) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt (pow_nonneg hd0.le _), sq_abs, inv_pow]
      rw [hsimp]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Sf) (g := List.length) (t := range (Lmax + 1))
        (fun u hu => mem_range.2 (Nat.lt_succ_of_le (hLmax u (mem_filter.1 hu).1)))]
      have hswap : ∑ z : V, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l x z) * v z ^ 2 =
          ∑ l ∈ range (Lmax + 1), ∑ z : V, Walks.greenLen G d l x z * v z ^ 2 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := T.lab) (t := (univ : Finset V))
        (fun _ _ => mem_univ _)]
      refine Finset.sum_le_sum fun z _ => ?_
      have hcongr : ∑ u ∈ (Sf.filter (fun u => u.length = l)).filter (fun u => T.lab u = z),
            ((d : ℝ)⁻¹) ^ u.length * v (T.lab u) ^ 2 =
          (((Sf.filter (fun u => u.length = l)).filter (fun u => T.lab u = z)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l * v z ^ 2 := by
        rw [Finset.sum_congr rfl fun u hu => by
          rw [(mem_filter.1 (mem_filter.1 hu).1).2, (mem_filter.1 hu).2],
          Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hcongr]
      have hsub : (Sf.filter (fun u => u.length = l)).filter (fun u => T.lab u = z) ⊆
          T.S.filter (fun u => u.length = l ∧ T.lab u = z) := by
        intro u hu
        obtain ⟨hu1, hlab⟩ := mem_filter.1 hu
        obtain ⟨huSf, hlen⟩ := mem_filter.1 hu1
        exact mem_filter.2 ⟨(mem_filter.1 huSf).1, hlen, hlab⟩
      have hcardR : ((((Sf.filter (fun u => u.length = l)).filter (fun u => T.lab u = z)).card : ℝ)) ≤
          ((T.S.filter (fun u => u.length = l ∧ T.lab u = z)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hstep := (mul_le_mul_of_nonneg_right hcardR (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l)).trans
        (card_interior_le_greenLen hcut l z)
      exact mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    exact hCS.trans (mul_le_mul hA hB
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-! ### 3. Cut-level `(H12)` squared row-norm decay (`cuts.md:254-256`) -/

/-- Squared row norm of `flipDiff` on a balanced full cut decays like `d^{-Lmin}` (`cuts.md:256`). -/
private lemma cut_flipDiff_sq_sum_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hM : SCCutsPre.CutMarkovStmt d) {Kb : ℝ} (hKb : 1 ≤ Kb) {C_H0 : ℕ} {C_H C_H' : ℝ}
    (hCH : 0 ≤ C_H) (hCH' : 0 ≤ C_H')
    (hH12_2 : ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type) [DecidableEq Z]
      (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
      SCHeat.PinTree d (lamc d) S P lam → SCHeat.IsBalanced Kb S P →
      SCHeat.MultBound (d + 1) P lab →
      ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
        (∀ z : Z, |SCHeat.predObs S P lab lam (Function.update τ z true) a0 w -
            SCHeat.predObs S P lab lam (Function.update τ z false) a0 w| ≤
          ∑ γ ∈ P.filter (fun γ => lab γ = z),
            C_H * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0 γ) ∧
        (∀ l : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ l *
            ((d : ℝ) ^ l * (C_H * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0 γ)) ^ (2 : ℝ) ≤
          C_H'))
    {x : V} {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x none T)
    (hbal : SCHeat.IsBalanced Kb T.S T.P)
    (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ) (hw2 : |a0| + ∑ k, |w k| ≤ 2)
    (hwS : ∀ k, w k ≠ 0 → [k] ∈ T.S) (Lmin : ℕ) (hLmin : ∀ γ ∈ T.P, Lmin ≤ γ.length)
    (σ : V → Bool) :
    ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
        (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ ^ 2 ≤
      8 * ((d : ℝ) + 1) * C_H' * ((d : ℝ)⁻¹) ^ Lmin := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hPT : SCHeat.PinTree d (lamc d) T.S T.P (fun _ => lamc d) :=
    SCCutsPre.N.p9_norm_aux.isCut_pinTree (lamLo := lamc d) (lam := fun _ => lamc d)
      hdeg hcut (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have hmult : SCHeat.MultBound (d + 1) T.P T.lab :=
    SCCutsPre.N.p9_norm_aux.isCut_multBound hdeg hcut
  have hw_half : |a0 / 2| + ∑ k : Fin (d + 1), |w k / 2| ≤ 1 := by
    simp only [abs_div, abs_two, ← Finset.sum_div]; linarith
  obtain ⟨hgrad, hlev⟩ := hH12_2 (Fin (d + 1)) V T.S T.P T.lab (fun _ => lamc d)
    hPT hbal hmult (a0 / 2) (fun k => w k / 2) hw_half σ
  set t : List (Fin (d + 1)) → ℝ :=
    fun γ => C_H * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab (fun _ => lamc d) σ) C_H0 γ
  have ht0 : ∀ γ, 0 ≤ t γ := fun γ =>
    mul_nonneg hCH (SCRP.truncRoute_nonneg (SCHeat.msgW_nonneg _ _ _ _ _) _ _)
  obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hflip_le : ∀ z : V,
      |SCCutsPre.flipDiff (SCCutsPre.muC G d)
        (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ| ≤
      2 * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ := by
    intro z
    unfold SCCutsPre.flipDiff
    split_ifs with hfeas
    · obtain ⟨ht_pos, hf_pos⟩ := hfeas
      have hden : ∀ τ₀ : V → Bool, 0 < SCCutsPre.muC G d τ₀ →
          0 < ∑ τ, if ∀ y ∈ SCCutsPre.bdry d T, τ y = τ₀ y then SCCutsPre.muC G d τ else 0 := by
        intro τ₀ hpos
        refine lt_of_lt_of_le hpos ?_
        have := Finset.single_le_sum (f := fun τ =>
          if ∀ y ∈ SCCutsPre.bdry d T, τ y = τ₀ y then SCCutsPre.muC G d τ else 0)
          (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ τ₀)
        simpa using this
      have hMt := hM V G (fun _ => lamc d) (fun _ => (lamc_pos hd).le) x none T hcut
        (fun _ _ => lamc_pos hd) (fun _ h => by simp at h) c0 a0 w hwS
        (Function.update σ z true) (hden _ ht_pos)
      have hMf := hM V G (fun _ => lamc d) (fun _ => (lamc_pos hd).le) x none T hcut
        (fun _ _ => lamc_pos hd) (fun _ h => by simp at h) c0 a0 w hwS
        (Function.update σ z false) (hden _ hf_pos)
      unfold SCCutsPre.muC
      rw [hMt, hMf, add_sub_add_left_eq_sub,
        SCCutsPre.N.p9_norm_aux.predObs_scale_two _ _ _ _ (Function.update σ z true),
        SCCutsPre.N.p9_norm_aux.predObs_scale_two _ _ _ _ (Function.update σ z false),
        ← mul_sub, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hgrad z) (by norm_num)
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun γ _ => ht0 γ)
  have hsq_z : ∀ z : V,
      SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ ^ 2 ≤
        4 * ((d : ℝ) + 1) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2 := by
    intro z
    have h1 : SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ ^ 2 ≤
        (2 * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hflip_le z) 2
    have hcs : (∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ) ^ 2 ≤
        ((T.P.filter (fun γ => T.lab γ = z)).card : ℝ) *
          ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (T.P.filter (fun γ => T.lab γ = z))
        (fun _ => (1 : ℝ)) t
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hcard : ((T.P.filter (fun γ => T.lab γ = z)).card : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hmult z
    have hsum_nn : 0 ≤ ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ ^ 2
        ≤ 4 * (∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ) ^ 2 := by
          linarith [show (2 * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ) ^ 2 =
            4 * (∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ) ^ 2 by ring]
      _ ≤ 4 * (((T.P.filter (fun γ => T.lab γ = z)).card : ℝ) *
            ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 4 * (((d : ℝ) + 1) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hsum_nn) (by norm_num)
      _ = 4 * ((d : ℝ) + 1) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2 := by ring
  set M := max Lmin (T.P.sup List.length)
  have hlev_sq : ∀ l : ℕ, ∑ γ ∈ T.P.filter (fun γ => γ.length = l), t γ ^ 2 ≤
      C_H' * ((d : ℝ)⁻¹) ^ l := by
    intro l
    have hl := hlev l
    have e : ∑ γ ∈ T.P.filter (fun γ => γ.length = l), t γ ^ 2 =
        ((d : ℝ)⁻¹) ^ l * ∑ γ ∈ T.P.filter (fun γ => γ.length = l),
          ((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l * t γ) ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, inv_pow]
      have hne : ((d : ℝ) ^ l) ≠ 0 := pow_ne_zero l hd0.ne'
      field_simp [hne]; dsimp only [t]; rw [mul_pow]
    rw [e]
    calc ((d : ℝ)⁻¹) ^ l * ∑ γ ∈ T.P.filter (fun γ => γ.length = l),
            ((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l * t γ) ^ (2 : ℝ)
        ≤ ((d : ℝ)⁻¹) ^ l * C_H' := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = C_H' * ((d : ℝ)⁻¹) ^ l := by ring
  have hsum_P : ∑ γ ∈ T.P, t γ ^ 2 ≤ 2 * C_H' * ((d : ℝ)⁻¹) ^ Lmin := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Icc Lmin M)
      (fun γ hγ => mem_Icc.2 ⟨hLmin γ hγ, (Finset.le_sup (f := List.length) hγ).trans (le_max_right _ _)⟩)]
    have hgeom : ∑ l ∈ Icc Lmin M, ((d : ℝ)⁻¹) ^ l ≤ 2 * ((d : ℝ)⁻¹) ^ Lmin := by
      have hbij : ∑ l ∈ Icc Lmin M, ((d : ℝ)⁻¹) ^ l =
          ∑ j ∈ range (M - Lmin + 1), ((d : ℝ)⁻¹) ^ (Lmin + j) := by
        refine Finset.sum_bij (fun l _ => l - Lmin) ?_ ?_ ?_ ?_
        · intro l hl; obtain ⟨h1, h2⟩ := mem_Icc.1 hl; exact mem_range.2 (by omega)
        · intro l₁ h₁ l₂ h₂ heq
          have := (mem_Icc.1 h₁).1; have := (mem_Icc.1 h₂).1; omega
        · intro j hj
          have hj' := mem_range.1 hj
          have hLM : Lmin ≤ M := le_max_left _ _
          exact ⟨Lmin + j, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro l hl; rw [Nat.add_sub_cancel' (mem_Icc.1 hl).1]
      rw [hbij]
      have hfac : ∑ j ∈ range (M - Lmin + 1), ((d : ℝ)⁻¹) ^ (Lmin + j) =
          ((d : ℝ)⁻¹) ^ Lmin * ∑ j ∈ range (M - Lmin + 1), ((d : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
      rw [hfac, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (geom_inv_d_sum_le hd _) (by positivity)
    calc ∑ l ∈ Icc Lmin M, ∑ γ ∈ T.P.filter (fun γ => γ.length = l), t γ ^ 2
        ≤ ∑ l ∈ Icc Lmin M, (C_H' * ((d : ℝ)⁻¹) ^ l) := Finset.sum_le_sum fun l _ => hlev_sq l
      _ = C_H' * ∑ l ∈ Icc Lmin M, ((d : ℝ)⁻¹) ^ l := (Finset.mul_sum _ _ _).symm
      _ ≤ C_H' * (2 * ((d : ℝ)⁻¹) ^ Lmin) := mul_le_mul_of_nonneg_left hgeom hCH'
      _ = 2 * C_H' * ((d : ℝ)⁻¹) ^ Lmin := by ring
  calc ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T c0 a0 w)) z σ ^ 2
      ≤ ∑ z : V, 4 * ((d : ℝ) + 1) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z), t γ ^ 2 :=
        Finset.sum_le_sum fun z _ => hsq_z z
    _ = 4 * ((d : ℝ) + 1) * ∑ γ ∈ T.P, t γ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
    _ ≤ 4 * ((d : ℝ) + 1) * (2 * C_H' * ((d : ℝ)⁻¹) ^ Lmin) :=
        mul_le_mul_of_nonneg_left hsum_P (by positivity)
    _ = 8 * ((d : ℝ) + 1) * C_H' * ((d : ℝ)⁻¹) ^ Lmin := by ring

/-! ### 4. `(P1)` cut depth bounds and root-slot observable handling -/

/-- Every interior word of a cut with `DepthLe d none T m` satisfies `u.length + 1 ≤ m`. -/
private lemma length_add_one_le_of_depthLe {d : ℕ} (hd : 2 ≤ d)
    {T : SCCutsPre.Cut V d} {m : ℕ} (hdep : SCCutsPre.DepthLe d none T m)
    {u : List (Fin (d + 1))} (hu : u ∈ T.S) : u.length + 1 ≤ m := by
  let E := T.S.filter (fun v => u <+: v)
  have hE : E.Nonempty := ⟨u, mem_filter.2 ⟨hu, List.prefix_refl u⟩⟩
  obtain ⟨v, hvE, hvmax⟩ := Finset.exists_max_image E List.length hE
  obtain ⟨hvS, huv⟩ := mem_filter.1 hvE
  have huv_len : u.length ≤ v.length := huv.length_le
  by_cases hP : ∃ i : Fin (d + 1), v ++ [i] ∈ T.P
  · obtain ⟨i, hiP⟩ := hP
    have hle := hdep.1 (v ++ [i]) hiP
    simp at hle; omega
  · push Not at hP
    have hkid : SCCutsPre.kidCount d T v = 0 := by
      unfold SCCutsPre.kidCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hmem
      rcases Finset.mem_union.1 hmem with hiS | hiP
      · have hviE : v ++ [i] ∈ E := mem_filter.2 ⟨hiS, huv.trans (List.prefix_append v [i])⟩
        have hle := hvmax (v ++ [i]) hviE
        simp at hle
      · exact hP i hiP
    have hmiss : 0 < SCCutsPre.missing d none T v := by
      unfold SCCutsPre.missing SCCutsPre.slotCount
      rw [hkid]; split_ifs <;> omega
    have hle := hdep.2 v hvS hmiss
    omega

/-- In a `(P1)` full cut, every real leaf satisfies `n ≤ 2 * γ.length + C + 1`. -/
private lemma admCut_leaf_depth_lb {d K C : ℕ} (hd : 2 ≤ d) {x : V} {Vi : ℝ}
    {T : SCCutsPre.Cut V d} (hVi0 : 0 < Vi) (hVi1 : Vi ≤ 1)
    (hadm : SCCutsPre.IsAdmCut G d G K C x none (SCTransport.rIdx d Vi) Vi T) :
    ∀ γ ∈ T.P, SCTransport.rIdx d Vi ≤ 2 * γ.length + C + 1 := by
  set n := SCTransport.rIdx d Vi
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hVup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := SCCutsPre.N.rIdx_upper hd hVi0 hVi1
  have hCd : (C : ℝ) * (d : ℝ) < (d : ℝ) ^ (C + 2) := by
    have hnat : C < d ^ (C + 1) := by
      have h1 : C + 1 < 2 ^ (C + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (C + 1) ≤ d ^ (C + 1) := Nat.pow_le_pow_left hd (C + 1)
      omega
    have hnatR : (C : ℝ) < (d : ℝ) ^ (C + 1) := by exact_mod_cast hnat
    calc (C : ℝ) * (d : ℝ) < (d : ℝ) ^ (C + 1) * (d : ℝ) := mul_lt_mul_of_pos_right hnatR hd0
      _ = (d : ℝ) ^ (C + 2) := by rw [← pow_succ]
  intro γ hγ
  have hterm : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ SCCutsPre.leafMass d none T := by
    unfold SCCutsPre.leafMass
    have h1 : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
      Finset.single_le_sum (f := fun δ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * δ.length))
        (fun _ _ => by positivity) hγ
    have h2 : 0 ≤ ∑ δ ∈ T.S, (SCCutsPre.missing d none T δ : ℝ) *
        ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hlt : ((d : ℝ)⁻¹) ^ (2 * γ.length) < (d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n := by
    calc ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ SCCutsPre.leafMass d none T := hterm
      _ ≤ (C : ℝ) * Vi := hadm.mass
      _ ≤ (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hVup (Nat.cast_nonneg C)
      _ = ((C : ℝ) * (d : ℝ)) * ((d : ℝ)⁻¹) ^ n := by ring
      _ < (d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n := mul_lt_mul_of_pos_right hCd (by positivity)
  have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hd0 (2 * γ.length + n))
  have hL : (d : ℝ) ^ (2 * γ.length + n) * ((d : ℝ)⁻¹) ^ (2 * γ.length) = (d : ℝ) ^ n := by
    rw [pow_add, mul_comm ((d : ℝ) ^ (2 * γ.length)), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hd0.ne', one_pow, mul_one]
  have hR : (d : ℝ) ^ (2 * γ.length + n) * ((d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n) =
      (d : ℝ) ^ (2 * γ.length + C + 2) := by
    rw [pow_add, mul_comm ((d : ℝ) ^ (C + 2)), ← mul_assoc, mul_assoc ((d : ℝ) ^ (2 * γ.length)),
      ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, mul_one, ← pow_add, add_assoc]
  rw [hL, hR] at hmul
  have hnat_lt : n < 2 * γ.length + C + 2 := (pow_lt_pow_iff_right₀ hd1).1 hmul
  omega

/-- On a full cut, every neighbour `a` of the root `x` appears at a depth-1 slot `[k0]`. -/
private lemma cut_root_adj_slot {d : ℕ} {a x : V} {T : SCCutsPre.Cut V d}
    (hax : G.Adj a x) (hcut : SCCutsPre.IsCut G d x none T) :
    ∃ k0 : Fin (d + 1), [k0] ∈ T.S ∪ T.P ∧ T.lab [k0] = a := by
  have hxa : G.Adj (T.lab []) a := by rw [hcut.root_lab]; exact hax.symm
  rcases hcut.complete [] hcut.root_mem a hxa with ⟨h, _⟩ | ⟨_, h⟩ | ⟨k0, hk0, hlab0⟩
  · exact absurd rfl h
  · simp at h
  · exact ⟨k0, hk0, hlab0⟩

/-- When `a ∈ bdry d T`, `Mrow` splits off `s_{ax}(1 − σ_a)` on every positive-mass fibre. -/
private lemma mrow_eq_of_bdry {d : ℕ} {a x : V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x none T) (haB : a ∈ SCCutsPre.bdry d T)
    (σ : V → Bool)
    (hfib : 0 < ∑ τ, if ∀ z ∈ SCCutsPre.bdry d T, τ z = σ z then SCCutsPre.muC G d τ else 0) :
    SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ =
      SCCutsPre.sRow (SCCutsPre.muC G d) a x * (1 - SCCutsPre.occB a σ) +
        SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0) σ := by
  set μ := SCCutsPre.muC G d
  set s := SCCutsPre.sRow μ a x
  set B := SCCutsPre.bdry d T
  set D := ∑ τ, if ∀ z ∈ B, τ z = σ z then μ τ else 0
  unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
  have hnum : (∑ τ, if ∀ z ∈ B, τ z = σ z then μ τ * SCCutsPre.Yrow μ a x τ else 0) =
      s * (1 - SCCutsPre.occB a σ) * D +
        ∑ τ, if ∀ z ∈ B, τ z = σ z then μ τ * SCCutsPre.rowObs T 0 (-1) 0 τ else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · have ha : τ a = σ a := h a haB
      have hocc : SCCutsPre.occB a τ = SCCutsPre.occB a σ := by simp [SCCutsPre.occB, ha]
      unfold SCCutsPre.Yrow SCCutsPre.rowObs
      rw [hcut.root_lab, hocc]; simp [s]; ring
    · ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hfib.ne']

/-- When `a ∈ bdry d T`, `flipDiff` of `Mrow` differs from `rowObs 0 (-1) 0` by at most `1_{z=a}`. -/
private lemma flipDiff_mrow_le_of_bdry {d : ℕ} (hd : 2 ≤ d) {a x : V} {T : SCCutsPre.Cut V d}
    (hax : G.Adj a x) (hcut : SCCutsPre.IsCut G d x none T) (haB : a ∈ SCCutsPre.bdry d T)
    (z : V) (σ : V → Bool) :
    |SCCutsPre.flipDiff (SCCutsPre.muC G d) (SCCutsPre.Mrow (SCCutsPre.muC G d) a x T) z σ| ≤
      |SCCutsPre.flipDiff (SCCutsPre.muC G d)
        (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ| +
      (if z = a then 1 else 0) := by
  obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G hax
  by_cases hfeas : 0 < SCCutsPre.muC G d (Function.update σ z true) ∧
      0 < SCCutsPre.muC G d (Function.update σ z false)
  · simp only [SCCutsPre.flipDiff, if_pos hfeas]
    obtain ⟨ht_pos, hf_pos⟩ := hfeas
    have hden : ∀ τ₀ : V → Bool, 0 < SCCutsPre.muC G d τ₀ →
        0 < ∑ τ, if ∀ y ∈ SCCutsPre.bdry d T, τ y = τ₀ y then SCCutsPre.muC G d τ else 0 := by
      intro τ₀ hpos
      refine lt_of_lt_of_le hpos ?_
      have := Finset.single_le_sum (f := fun τ =>
        if ∀ y ∈ SCCutsPre.bdry d T, τ y = τ₀ y then SCCutsPre.muC G d τ else 0)
        (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ τ₀)
      simpa using this
    rw [mrow_eq_of_bdry hcut haB _ (hden _ ht_pos), mrow_eq_of_bdry hcut haB _ (hden _ hf_pos)]
    set dM := SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)
        (Function.update σ z true) -
      SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)
        (Function.update σ z false)
    set dS := SCCutsPre.sRow (SCCutsPre.muC G d) a x *
        (1 - SCCutsPre.occB a (Function.update σ z true)) -
      SCCutsPre.sRow (SCCutsPre.muC G d) a x *
        (1 - SCCutsPre.occB a (Function.update σ z false))
    have heq : (SCCutsPre.sRow (SCCutsPre.muC G d) a x *
          (1 - SCCutsPre.occB a (Function.update σ z true)) +
          SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)
            (Function.update σ z true)) -
        (SCCutsPre.sRow (SCCutsPre.muC G d) a x *
          (1 - SCCutsPre.occB a (Function.update σ z false)) +
          SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)
            (Function.update σ z false)) = dM + dS := by ring
    rw [heq]
    have hdS : |dS| ≤ if z = a then 1 else 0 := by
      by_cases hza : z = a
      · subst hza
        have : dS = -SCCutsPre.sRow (SCCutsPre.muC G d) z x := by
          simp [dS, SCCutsPre.occB]
        rw [this, abs_neg, abs_of_nonneg hs0, if_pos rfl]; exact hs1
      · have h1 : Function.update σ z true a = σ a := Function.update_of_ne (Ne.symm hza) _ _
        have h2 : Function.update σ z false a = σ a := Function.update_of_ne (Ne.symm hza) _ _
        have : dS = 0 := by simp [dS, SCCutsPre.occB, h1, h2]
        rw [this, abs_zero, if_neg hza]
    exact (abs_add_le dM dS).trans (add_le_add le_rfl hdS)
  · simp only [SCCutsPre.flipDiff, if_neg hfeas, abs_zero, zero_add]
    split_ifs <;> norm_num

/-- `d^{-s} ≤ d · exp(−(log d / 10) · R)` for `s = R / 10` (`cuts.md:256`). -/
private lemma inv_pow_ballRad_le_exp {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    ((d : ℝ)⁻¹) ^ (ballRad R) ≤ (d : ℝ) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  have hR_le : (R : ℝ) / 10 ≤ (ballRad R : ℝ) + 1 := by
    have hnat : R ≤ 10 * (R / 10) + 9 := by omega
    have hR : (R : ℝ) ≤ 10 * (ballRad R : ℝ) + 9 := by unfold ballRad; exact_mod_cast hnat
    linarith
  have h1 : ((d : ℝ)⁻¹) ^ (ballRad R) = Real.exp (-((ballRad R : ℝ) * Real.log d)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((d : ℝ)⁻¹) ^ (ballRad R)),
      Real.log_pow, Real.log_inv]; ring_nf
  have h2 : (d : ℝ) * Real.exp (-(Real.log d / 10 * (R : ℝ))) =
      Real.exp (Real.log d - Real.log d / 10 * (R : ℝ)) := by
    calc (d : ℝ) * Real.exp (-(Real.log d / 10 * (R : ℝ)))
        = Real.exp (Real.log d) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
          rw [Real.exp_log hd0]
      _ = Real.exp (Real.log d + -(Real.log d / 10 * (R : ℝ))) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log d - Real.log d / 10 * (R : ℝ)) := by ring_nf
  rw [h1, h2]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- `d^{-((R - (C + 1)) / 2)} ≤ d^{C + 2} · exp(−(log d / 10) · R)` (`cuts.md:256`). -/
private lemma inv_pow_cutMin_le_exp {d : ℕ} (hd : 2 ≤ d) (C R : ℕ) :
    ((d : ℝ)⁻¹) ^ ((R - (C + 1)) / 2) ≤
      (d : ℝ) ^ (C + 2) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set L := (R - (C + 1)) / 2
  have hnat : R ≤ 2 * L + (C + 2) := by omega
  have hR : (R : ℝ) ≤ 2 * (L : ℝ) + ((C + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  have h1 : ((d : ℝ)⁻¹) ^ L = Real.exp (-((L : ℝ) * Real.log d)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((d : ℝ)⁻¹) ^ L),
      Real.log_pow, Real.log_inv]; ring_nf
  have h2 : (d : ℝ) ^ (C + 2) * Real.exp (-(Real.log d / 10 * (R : ℝ))) =
      Real.exp (((C + 2 : ℕ) : ℝ) * Real.log d - Real.log d / 10 * (R : ℝ)) := by
    calc (d : ℝ) ^ (C + 2) * Real.exp (-(Real.log d / 10 * (R : ℝ)))
        = Real.exp (Real.log ((d : ℝ) ^ (C + 2))) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
          rw [Real.exp_log (pow_pos hd0 (C + 2))]
      _ = Real.exp (((C + 2 : ℕ) : ℝ) * Real.log d + -(Real.log d / 10 * (R : ℝ))) := by
          rw [Real.log_pow, ← Real.exp_add]
      _ = Real.exp (((C + 2 : ℕ) : ℝ) * Real.log d - Real.log d / 10 * (R : ℝ)) := by ring_nf
  rw [h1, h2]
  refine Real.exp_le_exp.2 ?_
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC0 : (0 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Squared row norm of `flipDiff (M0)` decays exponentially in `R` (`cuts.md:256`). -/
private lemma ball_flipDiff_sq_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hM : SCCutsPre.CutMarkovStmt d) {C_H0b : ℕ} {C_Hb C_H'b : ℝ}
    (hCHb : 0 ≤ C_Hb) (hCH'b : 0 ≤ C_H'b)
    (hH12_ball : ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type) [DecidableEq Z]
      (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
      SCHeat.PinTree d (lamc d) S P lam → SCHeat.IsBalanced 1 S P →
      SCHeat.MultBound (d + 1) P lab →
      ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
        (∀ z : Z, |SCHeat.predObs S P lab lam (Function.update τ z true) a0 w -
            SCHeat.predObs S P lab lam (Function.update τ z false) a0 w| ≤
          ∑ γ ∈ P.filter (fun γ => lab γ = z),
            C_Hb * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0b γ) ∧
        (∀ l : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ l *
            ((d : ℝ) ^ l * (C_Hb * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0b γ)) ^ (2 : ℝ) ≤
          C_H'b))
    (sl : Walks.SlotLabel G d) {a x : V} (hax : G.Adj a x) (R : ℕ)
    (hs2 : 2 ≤ ballRad R) (hFB : SCCutsPre.FullBall G d x (ballRad R)) (σ : V → Bool) :
    ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d a x (ballRad R)) z σ ^ 2 ≤
      (8 * ((d : ℝ) + 1) * C_H'b * (d : ℝ)) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
  set s := ballRad R
  set Tb := ballCut sl x s
  obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G hax
  set wb : Fin (d + 1) → ℝ :=
    fun j => if j = sl.slot x a then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0
  have hwb2 : |(-1 : ℝ)| + ∑ j, |wb j| ≤ 2 := by
    have hsum : ∑ j : Fin (d + 1), |wb j| = SCCutsPre.sRow (SCCutsPre.muC G d) a x := by
      rw [Finset.sum_eq_single (sl.slot x a)]
      · simp [wb, abs_of_nonneg hs0]
      · intro j _ hj; simp [wb, hj]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum, abs_neg, abs_one]; linarith
  have hwbS : ∀ j, wb j ≠ 0 → [j] ∈ Tb.S := by
    intro j hj
    have heq : j = sl.slot x a := by by_contra hne; exact hj (by simp [wb, hne])
    rw [heq]; exact (ballCut_adj_mem_S sl hax hs2).1
  have hM0_eq : M0 G d a x s =
      SCCutsPre.Mcut (SCCutsPre.muC G d) Tb
        (SCCutsPre.rowObs Tb (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) wb) := by
    funext τ; unfold SCCutsPre.Mcut M0
    rw [ballCut_bdry sl x s, ballCut_rowObs_eq (G := G) (d := d) sl hax hs2]
  rw [hM0_eq]
  have h1 := cut_flipDiff_sq_sum_le hd hdeg hM le_rfl hCHb hCH'b hH12_ball
    (ballCut_isCut sl (by omega : 1 ≤ s) hFB) (ballCut_isBalanced sl x)
    (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) wb hwb2 hwbS
    s (fun γ hγ => (ballCut_P_len sl x hγ).ge) σ
  have h2 := inv_pow_ballRad_le_exp hd R
  calc ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) Tb
            (SCCutsPre.rowObs Tb (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) wb)) z σ ^ 2
      ≤ 8 * ((d : ℝ) + 1) * C_H'b * ((d : ℝ)⁻¹) ^ s := h1
    _ ≤ 8 * ((d : ℝ) + 1) * C_H'b * ((d : ℝ) * Real.exp (-(Real.log d / 10 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (8 * ((d : ℝ) + 1) * C_H'b * (d : ℝ)) * Real.exp (-(Real.log d / 10 * (R : ℝ))) := by ring

/-- Squared row norm of `flipDiff (Mrow)` on a `(P1)` cut decays exponentially in `R` (`cuts.md:256`). -/
private lemma admCut_flipDiff_sq_le {d K C : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hM : SCCutsPre.CutMarkovStmt d) {C_H0c : ℕ} {C_Hc C_H'c : ℝ}
    (hCHc : 0 ≤ C_Hc) (hCH'c : 0 ≤ C_H'c)
    (hH12_cut : ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type) [DecidableEq Z]
      (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
      SCHeat.PinTree d (lamc d) S P lam → SCHeat.IsBalanced ((max K 1 : ℕ) : ℝ) S P →
      SCHeat.MultBound (d + 1) P lab →
      ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
        (∀ z : Z, |SCHeat.predObs S P lab lam (Function.update τ z true) a0 w -
            SCHeat.predObs S P lab lam (Function.update τ z false) a0 w| ≤
          ∑ γ ∈ P.filter (fun γ => lab γ = z),
            C_Hc * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0c γ) ∧
        (∀ l : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = l), ((d : ℝ)⁻¹) ^ l *
            ((d : ℝ) ^ l * (C_Hc * SCRP.truncRoute (SCHeat.msgW S P lab lam τ) C_H0c γ)) ^ (2 : ℝ) ≤
          C_H'c))
    {a x : V} (hax : G.Adj a x) {Vi : ℝ} (hVi0 : 0 < Vi) (hVi1 : Vi ≤ 1)
    {T : SCCutsPre.Cut V d} (hadm : SCCutsPre.IsAdmCut G d G K C x none (SCTransport.rIdx d Vi) Vi T)
    (R : ℕ) (hRle : R ≤ SCTransport.rIdx d Vi) (σ : V → Bool) :
    ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d) (SCCutsPre.Mrow (SCCutsPre.muC G d) a x T) z σ ^ 2 ≤
      (16 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) +
        2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4))) *
        Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog_pos : 0 < Real.log d := Real.log_pos hd1
  obtain ⟨k0, hk0_mem, hk0_lab⟩ := cut_root_adj_slot hax hadm.cut
  set Lmin := (R - (C + 1)) / 2
  have hLmin : ∀ γ ∈ T.P, Lmin ≤ γ.length := fun γ hγ => by
    have hlb := admCut_leaf_depth_lb hd hVi0 hVi1 hadm γ hγ
    omega
  have hbal_cut : SCHeat.IsBalanced ((max K 1 : ℕ) : ℝ) T.S T.P :=
    SCCutsPre.N.p9_norm_aux.isCut_isBalanced (SCCutsPre.isBal_mono hadm.bal (le_max_left K 1))
  have hexp_cut := inv_pow_cutMin_le_exp hd C R
  by_cases hk0S : [k0] ∈ T.S
  · obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G hax
    set w : Fin (d + 1) → ℝ :=
      fun j => if j = k0 then -SCCutsPre.sRow (SCCutsPre.muC G d) a x else 0
    have hw2 : |(-1 : ℝ)| + ∑ j, |w j| ≤ 2 := by
      have hsum : ∑ j : Fin (d + 1), |w j| = SCCutsPre.sRow (SCCutsPre.muC G d) a x := by
        rw [Finset.sum_eq_single k0]
        · simp [w, abs_of_nonneg hs0]
        · intro j _ hj; simp [w, hj]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum, abs_neg, abs_one]; linarith
    have hwS : ∀ j, w j ≠ 0 → [j] ∈ T.S := by
      intro j hj
      have heq : j = k0 := by by_contra hne; exact hj (by simp [w, hne])
      exact heq ▸ hk0S
    have hYeq : SCCutsPre.rowObs T (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) w =
        SCCutsPre.Yrow (SCCutsPre.muC G d) a x := by
      funext τ; unfold SCCutsPre.rowObs SCCutsPre.Yrow
      have hsum : ∑ j : Fin (d + 1), w j * SCCutsPre.occB (T.lab [j]) τ =
          -SCCutsPre.sRow (SCCutsPre.muC G d) a x * SCCutsPre.occB a τ := by
        rw [Finset.sum_eq_single k0]
        · simp [w, hk0_lab]
        · intro j _ hj; simp [w, hj]
        · intro h; exact absurd (mem_univ _) h
      rw [hadm.cut.root_lab, hsum]; ring
    have hcore := cut_flipDiff_sq_sum_le hd hdeg hM (by exact_mod_cast le_max_right K 1)
      hCHc hCH'c hH12_cut hadm.cut hbal_cut
      (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) w hw2 hwS Lmin hLmin σ
    have hMeq : SCCutsPre.Mrow (SCCutsPre.muC G d) a x T =
        SCCutsPre.Mcut (SCCutsPre.muC G d) T
          (SCCutsPre.rowObs T (SCCutsPre.sRow (SCCutsPre.muC G d) a x) (-1) w) := by
      unfold SCCutsPre.Mrow; rw [hYeq]
    rw [hMeq]
    calc _ ≤ 8 * ((d : ℝ) + 1) * C_H'c * ((d : ℝ)⁻¹) ^ Lmin := hcore
      _ ≤ 8 * ((d : ℝ) + 1) * C_H'c *
            ((d : ℝ) ^ (C + 2) * Real.exp (-(Real.log d / 10 * (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_cut (by positivity)
      _ ≤ (16 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) +
            2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4))) *
            Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
          have h1 : 0 ≤ 8 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) := by positivity
          have h2 : 0 ≤ 2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4)) := by positivity
          have h3 : 0 ≤ Real.exp (-(Real.log d / 10 * (R : ℝ))) := (Real.exp_pos _).le
          nlinarith
  · have hk0P : [k0] ∈ T.P := (mem_union.1 hk0_mem).resolve_left hk0S
    have haB : a ∈ SCCutsPre.bdry d T := mem_image.2 ⟨[k0], hk0P, hk0_lab⟩
    have hRC : R < C + 4 := by
      have hlb := admCut_leaf_depth_lb hd hVi0 hVi1 hadm [k0] hk0P
      simp at hlb; omega
    have hcore := cut_flipDiff_sq_sum_le hd hdeg hM (by exact_mod_cast le_max_right K 1)
      hCHc hCH'c hH12_cut hadm.cut hbal_cut 0 (-1) 0 (by simp) (fun _ h => absurd rfl h)
      Lmin hLmin σ
    have hcore_exp : ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ ^ 2 ≤
        8 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) *
          Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
      calc _ ≤ 8 * ((d : ℝ) + 1) * C_H'c * ((d : ℝ)⁻¹) ^ Lmin := hcore
        _ ≤ 8 * ((d : ℝ) + 1) * C_H'c *
              ((d : ℝ) ^ (C + 2) * Real.exp (-(Real.log d / 10 * (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_cut (by positivity)
        _ = _ := by ring
    have h2le : (2 : ℝ) ≤ 2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4)) *
        Real.exp (-(Real.log d / 10 * (R : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      have hRC_r : (R : ℝ) ≤ (C : ℝ) + 4 := by exact_mod_cast hRC.le
      have h1 : (1 : ℝ) ≤ Real.exp (Real.log d / 10 * ((C : ℝ) + 4) +
          -(Real.log d / 10 * (R : ℝ))) := by
        rw [Real.one_le_exp_iff]; nlinarith
      linarith
    have hpt : ∀ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mrow (SCCutsPre.muC G d) a x T) z σ ^ 2 ≤
        2 * SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ ^ 2 +
        2 * (if z = a then (1 : ℝ) else 0) := by
      intro z
      have hfl := flipDiff_mrow_le_of_bdry hd hax hadm.cut haB z σ
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hfl 2
      rw [sq_abs] at hsq
      have hif : (if z = a then (1 : ℝ) else 0) ^ 2 = if z = a then 1 else 0 := by
        split_ifs <;> norm_num
      have hsq' := sq_nonneg (|SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ| -
        (if z = a then (1 : ℝ) else 0))
      rw [← sq_abs (SCCutsPre.flipDiff (SCCutsPre.muC G d)
        (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ)]
      nlinarith [hsq, hif, hsq']
    have hsum_if : ∑ z : V, (if z = a then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hza; simp [hza]
      · intro h; exact absurd (mem_univ _) h
    calc ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (SCCutsPre.Mrow (SCCutsPre.muC G d) a x T) z σ ^ 2
        ≤ ∑ z : V, (2 * SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ ^ 2 +
            2 * (if z = a then (1 : ℝ) else 0)) := Finset.sum_le_sum fun z _ => hpt z
      _ = 2 * (∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (SCCutsPre.Mcut (SCCutsPre.muC G d) T (SCCutsPre.rowObs T 0 (-1) 0)) z σ ^ 2) + 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_if, mul_one]
      _ ≤ 2 * (8 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) *
            Real.exp (-(Real.log d / 10 * (R : ℝ)))) +
          2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4)) *
            Real.exp (-(Real.log d / 10 * (R : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hcore_exp (by norm_num)) h2le
      _ = (16 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) +
            2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4))) *
            Real.exp (-(Real.log d / 10 * (R : ℝ))) := by ring

/-- Bilinear bound for the single-edge indicator `1_{z = a_i}` on bounded-multiplicity rows. -/
private lemma adj_indicator_bilin_le {d m : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → V)
    (hadj : ∀ i, G.Adj (a i) (x i))
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ m)
    (Jk : Finset ι) (u : ι → ℝ) (v : V → ℝ) :
    ∑ i ∈ Jk, |u i| * |v (a i)| ≤
      Real.sqrt (((d : ℝ) + 1) * (m : ℝ)) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
        Real.sqrt (∑ z, v z ^ 2) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Jk (fun i => |u i|) (fun i => |v (a i)|)
  have hv_cnt : ∑ i ∈ Jk, v (a i) ^ 2 ≤ ((d : ℝ) + 1) * (m : ℝ) * ∑ z, v z ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := (univ : Finset V))
      (fun _ _ => mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hcongr : ∑ i ∈ Jk.filter (fun i => a i = z), v (a i) ^ 2 =
        ((Jk.filter (fun i => a i = z)).card : ℝ) * v z ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcard_a : (Jk.filter (fun i => a i = z)).card ≤ (d + 1) * m := by
      have hmaps : ∀ i ∈ Jk.filter (fun i => a i = z), x i ∈ G.neighborFinset z := by
        intro i hi
        rw [SimpleGraph.mem_neighborFinset, ← (mem_filter.1 hi).2]
        exact hadj i
      have hfib_card : (Jk.filter (fun i => a i = z)).card =
          ∑ w ∈ G.neighborFinset z, ((Jk.filter (fun i => a i = z)).filter
            (fun i => x i = w)).card := by
        rw [← Finset.card_biUnion (fun w₁ _ w₂ _ hne => Finset.disjoint_left.2 fun i h1 h2 =>
          hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))]
        congr 1; ext i; simp only [mem_biUnion, mem_filter]
        exact ⟨fun h => ⟨x i, hmaps i (mem_filter.2 h), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      rw [hfib_card]
      calc ∑ w ∈ G.neighborFinset z, ((Jk.filter (fun i => a i = z)).filter
              (fun i => x i = w)).card
          ≤ ∑ _w ∈ G.neighborFinset z, m := Finset.sum_le_sum fun w _ =>
            (Finset.card_le_card fun i hi =>
              mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩).trans (hmult w)
        _ = G.degree z * m := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (d + 1) * m := Nat.mul_le_mul_right m (hdeg z)
    exact_mod_cast hcard_a
  have hU_nn : 0 ≤ ∑ i ∈ Jk, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_nn : 0 ≤ ∑ z, v z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ i ∈ Jk, |u i| * |v (a i)|) ^ 2 ≤
      (Real.sqrt (((d : ℝ) + 1) * (m : ℝ)) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
        Real.sqrt (∑ z, v z ^ 2)) ^ 2 := by
    have hrhs : (Real.sqrt (((d : ℝ) + 1) * (m : ℝ)) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
        Real.sqrt (∑ z, v z ^ 2)) ^ 2 =
        (∑ i ∈ Jk, u i ^ 2) * (((d : ℝ) + 1) * (m : ℝ) * ∑ z, v z ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hU_nn,
        Real.sq_sqrt hV_nn]; ring
    rw [hrhs]
    have hCS' : (∑ i ∈ Jk, |u i| * |v (a i)|) ^ 2 ≤
        (∑ i ∈ Jk, u i ^ 2) * ∑ i ∈ Jk, v (a i) ^ 2 := by simpa only [sq_abs] using hCS
    exact hCS'.trans (mul_le_mul_of_nonneg_left hv_cnt hU_nn)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_sq (by positivity)] at h2

/-- Bilinear `2→2` norm bound from rowwise weighted `greenLen` control and column sums (`cuts.md:254`). -/
private lemma bilin_of_weighted_green {d C Lmax k : ℕ} {C_H1 C_col : ℝ}
    (hCH1 : 0 ≤ C_H1) (hCcol : 0 ≤ C_col)
    (hLmax_add : (Lmax : ℝ) + 1 ≤ ((3 + C : ℕ) : ℝ) * (2 : ℝ) ^ k)
    {ι : Type*} [DecidableEq ι] (Jk : Finset ι) (x : ι → V)
    (hcol_bd : ∀ z : V, ∑ i ∈ Jk, ∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (x i) z ≤ C_col)
    (cf : ι → V → ℝ) (u : ι → ℝ) (v : V → ℝ)
    (hcf : ∀ i ∈ Jk, (∑ z, |cf i z| * |v z|) ^ 2 ≤
      4 * C_H1 * ((Lmax : ℝ) + 1) *
        ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (x i) z) * v z ^ 2) :
    ∑ i ∈ Jk, ∑ z, |u i| * |cf i z| * |v z| ≤
      Real.sqrt (4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col) * Real.sqrt ((2 : ℝ) ^ k) *
        Real.sqrt (∑ i ∈ Jk, u i ^ 2) * Real.sqrt (∑ z, v z ^ 2) := by
  have hU_nn : 0 ≤ ∑ i ∈ Jk, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_nn : 0 ≤ ∑ z, v z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlhs_eq : ∑ i ∈ Jk, ∑ z, |u i| * |cf i z| * |v z| =
      ∑ i ∈ Jk, |u i| * ∑ z, |cf i z| * |v z| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [hlhs_eq]
  have hCS : (∑ i ∈ Jk, |u i| * ∑ z, |cf i z| * |v z|) ^ 2 ≤
      (∑ i ∈ Jk, u i ^ 2) * ∑ i ∈ Jk, (∑ z, |cf i z| * |v z|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Jk
      (fun i => |u i|) (fun i => ∑ z, |cf i z| * |v z|)
  have hsum_cf : ∑ i ∈ Jk, (∑ z, |cf i z| * |v z|) ^ 2 ≤
      4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col * (2 : ℝ) ^ k * ∑ z, v z ^ 2 := by
    calc ∑ i ∈ Jk, (∑ z, |cf i z| * |v z|) ^ 2
        ≤ ∑ i ∈ Jk, (4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (x i) z) * v z ^ 2) :=
          Finset.sum_le_sum hcf
      _ = 4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ i ∈ Jk, ∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (x i) z) * v z ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * C_H1 * ((Lmax : ℝ) + 1) * ∑ z, C_col * v z ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hcol_bd z) (sq_nonneg _))
            (by positivity)
      _ = 4 * C_H1 * ((Lmax : ℝ) + 1) * C_col * ∑ z, v z ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * C_H1 * (((3 + C : ℕ) : ℝ) * (2 : ℝ) ^ k) * C_col * ∑ z, v z ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLmax_add (by positivity)) hCcol) hV_nn
      _ = 4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col * (2 : ℝ) ^ k * ∑ z, v z ^ 2 := by ring
  have hsq : (∑ i ∈ Jk, |u i| * ∑ z, |cf i z| * |v z|) ^ 2 ≤
      (Real.sqrt (4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col) * Real.sqrt ((2 : ℝ) ^ k) *
        Real.sqrt (∑ i ∈ Jk, u i ^ 2) * Real.sqrt (∑ z, v z ^ 2)) ^ 2 := by
    have hrhs : (Real.sqrt (4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col) * Real.sqrt ((2 : ℝ) ^ k) *
        Real.sqrt (∑ i ∈ Jk, u i ^ 2) * Real.sqrt (∑ z, v z ^ 2)) ^ 2 =
        (∑ i ∈ Jk, u i ^ 2) * (4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col * (2 : ℝ) ^ k *
          ∑ z, v z ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt hU_nn, Real.sq_sqrt hV_nn]; ring
    rw [hrhs]
    exact hCS.trans (mul_le_mul_of_nonneg_left hsum_cf hU_nn)
  have hnn : 0 ≤ ∑ i ∈ Jk, |u i| * ∑ z, |cf i z| * |v z| :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfin := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at hfin

/-- Rowwise Cauchy–Schwarz combination of squared `c` and `ΔQ` norms (`cuts.md:256`). -/
private lemma row_cs_decay_le {d k : ℕ} {C_H1 A_cut A_ball : ℝ}
    (hCH1 : 0 ≤ C_H1) (hAcut : 0 ≤ A_cut) (hAball : 0 ≤ A_ball)
    (cb cc gm0 gmi : V → ℝ)
    (hcb : ∑ z, cb z ^ 2 ≤ 8 * C_H1) (hcc : ∑ z, cc z ^ 2 ≤ 8 * C_H1)
    (hgm0 : ∑ z, gm0 z ^ 2 ≤ A_ball * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k)))
    (hgmi : ∑ z, gmi z ^ 2 ≤ A_cut * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k))) :
    ∑ z, |cb z - cc z| * |gmi z - gm0 z| ≤
      (Real.sqrt (32 * C_H1) * Real.sqrt (2 * (A_cut + A_ball))) *
        Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k)) := by
  have hc_sq : ∑ z : V, (cb z - cc z) ^ 2 ≤ 32 * C_H1 := by
    calc ∑ z : V, (cb z - cc z) ^ 2
        ≤ ∑ z : V, (2 * cb z ^ 2 + 2 * cc z ^ 2) :=
          Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (cb z + cc z)]
      _ = 2 * (∑ z, cb z ^ 2) + 2 * (∑ z, cc z ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (8 * C_H1) + 2 * (8 * C_H1) :=
          add_le_add (mul_le_mul_of_nonneg_left hcb (by norm_num))
            (mul_le_mul_of_nonneg_left hcc (by norm_num))
      _ = 32 * C_H1 := by ring
  have hq_sq : ∑ z : V, (gmi z - gm0 z) ^ 2 ≤
      2 * (A_cut + A_ball) * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k)) := by
    calc ∑ z : V, (gmi z - gm0 z) ^ 2
        ≤ ∑ z : V, (2 * gmi z ^ 2 + 2 * gm0 z ^ 2) :=
          Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (gmi z + gm0 z)]
      _ = 2 * (∑ z, gmi z ^ 2) + 2 * (∑ z, gm0 z ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (A_cut * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k))) +
          2 * (A_ball * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k))) :=
          add_le_add (mul_le_mul_of_nonneg_left hgmi (by norm_num))
            (mul_le_mul_of_nonneg_left hgm0 (by norm_num))
      _ = 2 * (A_cut + A_ball) * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k)) := by ring
  have hCS : (∑ z : V, |cb z - cc z| * |gmi z - gm0 z|) ^ 2 ≤
      ((Real.sqrt (32 * C_H1) * Real.sqrt (2 * (A_cut + A_ball))) *
        Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k))) ^ 2 := by
    have h1 : (∑ z : V, |cb z - cc z| * |gmi z - gm0 z|) ^ 2 ≤
        (∑ z, (cb z - cc z) ^ 2) * ∑ z, (gmi z - gm0 z) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
        (fun z => |cb z - cc z|) (fun z => |gmi z - gm0 z|)
    have hrhs : ((Real.sqrt (32 * C_H1) * Real.sqrt (2 * (A_cut + A_ball))) *
        Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k))) ^ 2 =
        (32 * C_H1) * (2 * (A_cut + A_ball) * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        ← Real.exp_nat_mul]
      have : (2 : ℕ) * -(Real.log d / 20 * (2 : ℝ) ^ k) = -(Real.log d / 10 * (2 : ℝ) ^ k) := by
        push_cast; ring
      rw [this]; ring
    rw [hrhs]
    exact h1.trans (mul_le_mul hc_sq hq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hfin := Real.sqrt_le_sqrt hCS
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_sq (by positivity)] at hfin

end QGraphHelpers

/-! ### 5. Main theorem `q_graph_proof` -/

/-- **[Q-GRAPH]** (`SCCutsSparseNodes.lean:94`, `cuts.md:250-256`). -/
theorem q_graph_proof {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d)
    (hcol : SCCutsPre.P9ColStmt d) (hM : SCCutsPre.CutMarkovStmt d)
    (hprof : SCCutsPre.P1ProfileStmt d) (h9b : P9BallStmt d) :
    QGraphStmt d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog_pos : 0 < Real.log d := Real.log_pos hd1
  -- Rate `c₁ = log d / 20`, depending only on `d`
  refine ⟨Real.log d / 20, by positivity, ?_⟩
  intro K C m Kt hKt
  have hKt_pos : 0 < Kt := by linarith
  -- Extract constants from upstream hypotheses and root `SCHeat`
  obtain ⟨C₀, hP1prof⟩ := hprof K C
  obtain ⟨C_9, hC_9, HN⟩ := hN (lamc d) (lamc_pos hd) Kt hKt_pos C₀ m (max K 1) (le_max_right K 1)
  obtain ⟨C_9b, hC_9b, H9b⟩ := h9b Kt m hKt_pos
  obtain ⟨C_col, hC_col, Hcol⟩ := hcol Kt hKt_pos (2 + C) m
  obtain ⟨ρ₁, hρ₁, hH1_all⟩ := SCHeat.heat_H1 hd (lamc_pos hd)
  obtain ⟨C_H1, hC_H1, hH1_2⟩ := hH1_all 2 le_rfl hρ₁.le
  obtain ⟨ρ₂, hρ₂, hH12_all⟩ := SCHeat.heat_H12 hd (lamc_pos hd)
  obtain ⟨C_H0c, C_Hc, C_H'c, hCHc, hCH'c, hH12_cut⟩ :=
    hH12_all 2 le_rfl hρ₂.le ((max K 1 : ℕ) : ℝ) (by exact_mod_cast le_max_right K 1) (d + 1)
  obtain ⟨C_H0b, C_Hb, C_H'b, hCHb, hCH'b, hH12_ball⟩ :=
    hH12_all 2 le_rfl hρ₂.le 1 le_rfl (d + 1)
  -- Assemble group constants `C₁, C₂, C₃`
  set C_ext : ℝ := Real.sqrt (((d : ℝ) + 1) * (m : ℝ) * ((C : ℝ) + 4)) with hCext_def
  set C₁ : ℝ := C_9 + C_ext + 4 * C_9b with hC1_def
  set C₂ : ℝ := 2 * Real.sqrt (4 * C_H1 * ((3 + C : ℕ) : ℝ) * C_col) with hC2_def
  set A_ball : ℝ := 8 * ((d : ℝ) + 1) * C_H'b * (d : ℝ) with hAball_def
  set A_cut : ℝ := 16 * ((d : ℝ) + 1) * C_H'c * (d : ℝ) ^ (C + 2) +
    2 * Real.exp (Real.log d / 10 * ((C : ℝ) + 4)) with hAcut_def
  set C₃ : ℝ := Real.sqrt (32 * C_H1) * Real.sqrt (2 * (A_cut + A_ball)) with hC3_def
  refine ⟨C₁, C₂, C₃, by positivity, by positivity, by positivity, ?_⟩
  -- Main proof for fixed graph `G`, row family `F`, subset `J`
  intro V _ _ G _ hdeg A ι _ _ F hF J hJ
  classical
  obtain ⟨sl⟩ := Walks.exists_slotLabel G d hdeg
  -- For each row `i`, choose a depth-1 slot `kSlot i` labelled `F.a i` in `F.T i`
  have hkSlot_ex : ∀ i : ι, ∃ k0 : Fin (d + 1), [k0] ∈ (F.T i).S ∪ (F.T i).P ∧
      (F.T i).lab [k0] = F.a i := fun i => cut_root_adj_slot (hF.adj i) (hF.adm i).cut
  choose kSlot hkSlot_mem hkSlot_lab using hkSlot_ex
  let inS : ι → Prop := fun i => [kSlot i] ∈ (F.T i).S
  -- Build the unified `RowFam` for `F.T i` (`inS i`: `Yrow`; `¬ inS i`: `rowObs 0 (-1) 0`)
  let Fcut : SCCutsPre.RowFam V d ι :=
    { x := F.x
      pre := fun _ => none
      T := F.T
      n := F.n
      c0 := fun i => if inS i then SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) else 0
      a0 := fun _ => -1
      w := fun i j =>
        if inS i ∧ j = kSlot i then -SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) else 0 }
  have hVi_pos : ∀ i : ι, 0 < F.Vi i := fun i =>
    lt_of_lt_of_le (SCCutsPre.N.p8_aux.V0c_pos hd G hdeg (F.x i)) (hF.v0_le i)
  have hobs_cut : ∀ i : ι, |Fcut.a0 i| + ∑ j, |Fcut.w i j| ≤ 2 := by
    intro i
    obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G (hF.adj i)
    by_cases hiS : inS i
    · have hsum : ∑ j : Fin (d + 1), |Fcut.w i j| =
          SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) := by
        rw [Finset.sum_eq_single (kSlot i)]
        · simp [Fcut, hiS, abs_of_nonneg hs0]
        · intro j _ hj; simp [Fcut, hiS, hj]
        · intro h; exact absurd (mem_univ _) h
      change |(-1 : ℝ)| + ∑ j, |Fcut.w i j| ≤ 2
      rw [hsum, abs_neg, abs_one]; linarith
    · have hsum : ∑ j : Fin (d + 1), |Fcut.w i j| = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Fcut, hiS]
      change |(-1 : ℝ)| + ∑ j, |Fcut.w i j| ≤ 2
      rw [hsum, abs_neg, abs_one]; norm_num
  have hobs_int_cut : ∀ i j, Fcut.w i j ≠ 0 → [j] ∈ (F.T i).S := by
    intro i j hj
    by_contra hnot
    apply hj
    simp only [Fcut]
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hnot
    · rfl
  have hFcut_rowObs_inS : ∀ i, inS i →
      SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i) =
        SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) := by
    intro i hiS
    funext τ
    unfold SCCutsPre.rowObs SCCutsPre.Yrow
    have hsum : ∑ j : Fin (d + 1), Fcut.w i j * SCCutsPre.occB ((F.T i).lab [j]) τ =
        -SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) * SCCutsPre.occB (F.a i) τ := by
      rw [Finset.sum_eq_single (kSlot i)]
      · simp [Fcut, hiS, hkSlot_lab i]
      · intro j _ hj; simp [Fcut, hiS, hj]
      · intro h; exact absurd (mem_univ _) h
    rw [(hF.adm i).cut.root_lab, hsum]
    simp only [Fcut, if_pos hiS]
    ring
  have hFcut_rowObs_notInS : ∀ i, ¬ inS i →
      SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i) =
        SCCutsPre.rowObs (F.T i) 0 (-1) 0 := by
    intro i hnot
    funext τ
    unfold SCCutsPre.rowObs
    simp [Fcut, hnot]
  have ha_bdry_of_notInS : ∀ i, ¬ inS i → F.a i ∈ SCCutsPre.bdry d (F.T i) := by
    intro i hnot
    have hP : [kSlot i] ∈ (F.T i).P := (mem_union.1 (hkSlot_mem i)).resolve_left hnot
    exact mem_image.2 ⟨[kSlot i], hP, hkSlot_lab i⟩
  have hinS_of_n_ge : ∀ i, C + 4 ≤ F.n i → inS i := by
    intro i hge
    by_contra hnot
    have hP : [kSlot i] ∈ (F.T i).P := (mem_union.1 (hkSlot_mem i)).resolve_left hnot
    have hlb := admCut_leaf_depth_lb hd (hVi_pos i) (hF.le_one i) (hF.adm i) [kSlot i] hP
    change F.n i ≤ 2 * ([kSlot i] : List (Fin (d + 1))).length + C + 1 at hlb
    simp at hlb; omega
  -- Construct `(H1)` coefficients on every cut `F.T i`
  have hcCut_ex : ∀ i : ι, ∃ c : V → (V → Bool) → ℝ,
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i) σ -
          SCCutsPre.Mcut (SCCutsPre.muC G d) (F.T i)
            (SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i)) σ =
        ∑ z, c z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, c z (SCProb.flipAt σ z) = c z σ) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → ∑ z, c z σ ^ 2 ≤ 8 * C_H1) ∧
      (∀ (Lmax : ℕ), (∀ u ∈ (F.T i).S, u.length ≤ Lmax) → ∀ σ, 0 < SCCutsPre.muC G d σ →
        ∀ v : V → ℝ, (∑ z, |c z σ| * |v z|) ^ 2 ≤
          4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (F.x i) z) * v z ^ 2) :=
    fun i => cut_h1_data hd hdeg hM hC_H1 hH1_2 (hF.adm i).cut
      (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i) (hobs_cut i) (hobs_int_cut i)
  choose cCut hcCut_rep hcCut_omit hcCut_sq hcCut_w using hcCut_ex
  -- Construct `(H1)` coefficients on the full ball `ballCut sl (F.x i) (ballRad (F.R i))` for `i ∈ J`
  have hcBall_ex : ∀ i : ι, i ∈ J → ∃ c : V → (V → Bool) → ℝ,
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ -
          M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ =
        ∑ z, c z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, c z (SCProb.flipAt σ z) = c z σ) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → ∑ z, c z σ ^ 2 ≤ 8 * C_H1) ∧
      (∀ (Lmax : ℕ), ballRad (F.R i) ≤ Lmax → ∀ σ, 0 < SCCutsPre.muC G d σ →
        ∀ v : V → ℝ, (∑ z, |c z σ| * |v z|) ^ 2 ≤
          4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (F.x i) z) * v z ^ 2) := by
    intro i hi
    obtain ⟨-, hs2, hFB⟩ := hJ i hi
    set s := ballRad (F.R i)
    set Tb := ballCut sl (F.x i) s
    have hcut_b := ballCut_isCut sl (by omega : 1 ≤ s) hFB
    obtain ⟨hs0, hs1⟩ := SCCutsPre.N.p8_aux.sRow_mem hd G (hF.adj i)
    set wb : Fin (d + 1) → ℝ :=
      fun j => if j = sl.slot (F.x i) (F.a i) then
        -SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) else 0
    have hwb2 : |(-1 : ℝ)| + ∑ j, |wb j| ≤ 2 := by
      have hsum : ∑ j : Fin (d + 1), |wb j| =
          SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) := by
        rw [Finset.sum_eq_single (sl.slot (F.x i) (F.a i))]
        · simp [wb, abs_of_nonneg hs0]
        · intro j _ hj; simp [wb, hj]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum, abs_neg, abs_one]; linarith
    have hwbS : ∀ j, wb j ≠ 0 → [j] ∈ Tb.S := by
      intro j hj
      have heq : j = sl.slot (F.x i) (F.a i) := by
        by_contra hne; exact hj (by simp [wb, hne])
      rw [heq]; exact (ballCut_adj_mem_S sl (hF.adj i) hs2).1
    obtain ⟨cb, hcb_rep, hcb_omit, hcb_sq, hcb_w⟩ :=
      cut_h1_data hd hdeg hM hC_H1 hH1_2 hcut_b
        (SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i)) (-1) wb hwb2 hwbS
    refine ⟨cb, fun σ hσ => ?_, hcb_omit, hcb_sq, fun Lmax hL σ hσ v =>
      hcb_w Lmax (fun u hu => (ballCut_S_len sl (F.x i) hu).trans hL) σ hσ v⟩
    have hY := ballCut_rowObs_eq (G := G) (d := d) sl (hF.adj i) hs2
    have hM0_eq : SCCutsPre.Mcut (SCCutsPre.muC G d) Tb
        (SCCutsPre.rowObs Tb (SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i)) (-1) wb) σ =
        M0 G d (F.a i) (F.x i) s σ := by
      unfold SCCutsPre.Mcut M0
      rw [ballCut_bdry sl (F.x i) s, hY]
    rw [← hM0_eq, ← congrFun hY σ]
    exact hcb_rep σ hσ
  let cBall : ι → V → (V → Bool) → ℝ := fun i =>
    if hi : i ∈ J then Classical.choose (hcBall_ex i hi) else fun _ _ => 0
  have hcBall_spec : ∀ i (hi : i ∈ J),
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ -
          M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ =
        ∑ z, cBall i z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, cBall i z (SCProb.flipAt σ z) = cBall i z σ) ∧
      (∀ σ, 0 < SCCutsPre.muC G d σ → ∑ z, cBall i z σ ^ 2 ≤ 8 * C_H1) ∧
      (∀ (Lmax : ℕ), ballRad (F.R i) ≤ Lmax → ∀ σ, 0 < SCCutsPre.muC G d σ →
        ∀ v : V → ℝ, (∑ z, |cBall i z σ| * |v z|) ^ 2 ≤
          4 * C_H1 * ((Lmax : ℝ) + 1) *
            ∑ z, (∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (F.x i) z) * v z ^ 2) := by
    intro i hi; simp only [cBall, dif_pos hi]; exact Classical.choose_spec (hcBall_ex i hi)
  -- The combined coefficient `c i z σ = cBall i z σ - cCut i z σ` (zero outside `J`)
  let c : ι → V → (V → Bool) → ℝ := fun i z σ => if i ∈ J then cBall i z σ - cCut i z σ else 0
  -- Useful `Fcut` `RowsOK` and `BallRowsOK` certificates
  have hLamOK : SCCutsPre.LamOK d (lamc d) (fun _ : V => lamc d) :=
    fun _ => Or.inr ⟨le_rfl, le_rfl⟩
  have hRowsCut : SCCutsPre.RowsOK G d (lamc d) (fun _ : V => lamc d) A (max K 1) C₀ m Fcut :=
    { cut := fun i => (hF.adm i).cut
      bal := fun i => SCCutsPre.isBal_mono (hF.adm i).bal (le_max_left K 1)
      prof := fun i => hP1prof V G G (F.x i) none (F.Vi i) (F.T i)
        (hVi_pos i) (hF.le_one i) (hF.adm i)
      root_mem := hF.root_mem
      mult_le := hF.mult_le
      obs_le := hobs_cut
      obs_int := hobs_int_cut
      lam_int := fun _ _ _ => ⟨le_rfl, le_rfl⟩
      pre_vac := fun _ _ h => by simp [Fcut] at h }
  let Bball : BallRows V ι := { a := F.a, x := F.x, s := fun i => ballRad (F.R i) }
  have hBallOK : BallRowsOK G d Kt A m Bball J := by
    refine ⟨fun i hi => ?_, fun z => ?_⟩
    · obtain ⟨hret, hs2, hFB⟩ := hJ i hi
      refine ⟨hF.adj i, hF.root_mem i, hs2, hFB, ?_⟩
      have hspos : ballRad (F.R i) ≠ 0 := by omega
      have hdy_le : SCCutsPre.dyScale (ballRad (F.R i)) ≤ F.R i :=
        (Nat.pow_log_le_self 2 hspos).trans (by unfold ballRad; omega)
      have hdy_pos : (0 : ℝ) < (SCCutsPre.dyScale (ballRad (F.R i)) : ℝ) := by
        unfold SCCutsPre.dyScale; positivity
      have hR_pos : (0 : ℝ) < (F.R i : ℝ) := by
        unfold CutRows.R SCCutsPre.dyScale; positivity
      have hle : 1 / (F.R i : ℝ) ≤ 1 / (SCCutsPre.dyScale (ballRad (F.R i)) : ℝ) :=
        one_div_le_one_div_of_le hdy_pos (by exact_mod_cast hdy_le)
      intro hmem
      exact hret (SCTransport.q2r_Hset_anti hd G hdeg (by positivity) hle A hmem)
    · exact (Finset.card_le_card fun i hi =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩).trans (hF.mult_le z)
  -- Helper: when `J_k` is nonempty, `20 ≤ 2 ^ k` and every `i ∈ J_k` has `2^k ≤ F.n i < 2 * 2^k`
  have hgroup_props : ∀ (k : ℕ) {i : ι}, i ∈ J.filter (fun i => Nat.log 2 (F.n i) = k) →
      20 ≤ 2 ^ k ∧ 2 ^ k ≤ F.n i ∧ F.n i < 2 * 2 ^ k ∧ F.R i = 2 ^ k := by
    intro k i hi
    obtain ⟨hiJ, hlog_i⟩ := mem_filter.1 hi
    have hRi : F.R i = 2 ^ k := by unfold CutRows.R SCCutsPre.dyScale; rw [hlog_i]
    have hs2 : 2 ≤ ballRad (2 ^ k) := hRi ▸ (hJ i hiJ).2.1
    have h20 : 20 ≤ 2 ^ k := by unfold ballRad at hs2; omega
    have hn_ne : F.n i ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hlog_i; rw [← hlog_i] at h20; simp at h20
    have hlo : 2 ^ k ≤ F.n i := hlog_i ▸ Nat.pow_log_le_self 2 hn_ne
    have hhi : F.n i < 2 * 2 ^ k := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (F.n i)
      rw [hlog_i, pow_succ'] at hlt; exact hlt
    exact ⟨h20, hlo, hhi, hRi⟩
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: `(H1)` representation of `Qi`
    intro i hi σ hσ
    obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    have hcut_diff : SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ - Mi G d F i σ =
        ∑ z, cCut i z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ := by
      by_cases hiS : inS i
      · have h1 := hcCut_rep i σ hσ
        rw [hFcut_rowObs_inS i hiS] at h1
        exact h1
      · have hfib : 0 < ∑ τ, if ∀ z ∈ SCCutsPre.bdry d (F.T i), τ z = σ z then
            SCCutsPre.muC G d τ else 0 := by
          refine lt_of_lt_of_le hσ ?_
          have := Finset.single_le_sum (f := fun τ =>
            if ∀ z ∈ SCCutsPre.bdry d (F.T i), τ z = σ z then SCCutsPre.muC G d τ else 0)
            (fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]) (mem_univ σ)
          simpa using this
        have hM_sp := mrow_eq_of_bdry (hF.adm i).cut (ha_bdry_of_notInS i hiS) σ hfib
        have h1 := hcCut_rep i σ hσ
        rw [hFcut_rowObs_notInS i hiS] at h1
        have hY_sp : SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ =
            SCCutsPre.sRow (SCCutsPre.muC G d) (F.a i) (F.x i) * (1 - SCCutsPre.occB (F.a i) σ) +
              SCCutsPre.rowObs (F.T i) 0 (-1) 0 σ := by
          unfold SCCutsPre.Yrow SCCutsPre.rowObs
          rw [(hF.adm i).cut.root_lab]; simp; ring
        unfold Mi
        rw [hY_sp, hM_sp, add_sub_add_left_eq_sub]
        exact h1
    have hball_diff := (hcBall_spec i hi).1 σ hσ
    have hQ : Qi G d F i σ =
        (SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ -
          M0 G d (F.a i) (F.x i) (ballRad (F.R i)) σ) -
        (SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i) σ - Mi G d F i σ) := by
      unfold Qi; ring
    rw [hQ, hball_diff, hcut_diff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [c, if_pos hi, sub_mul]
  · -- Conjunct 2: omission property `c i z (flipAt σ z) = c i z σ`
    intro i z σ
    by_cases hi : i ∈ J
    · simp only [c, if_pos hi, (hcBall_spec i hi).2.1 z σ, hcCut_omit i z σ]
    · simp only [c, if_neg hi]
  · -- Conjunct 3: `‖Γ^Q_k‖_{2→2} ≤ C₁ / √(2^k)`
    intro σ hσ k u v
    set Jk := J.filter (fun i => Nat.log 2 (F.n i) = k) with hJk_def
    set R := 2 ^ k with hR_def
    have hU0 : 0 ≤ Real.sqrt (∑ i ∈ Jk, u i ^ 2) := Real.sqrt_nonneg _
    have hV0 : 0 ≤ Real.sqrt (∑ z, v z ^ 2) := Real.sqrt_nonneg _
    rcases Jk.eq_empty_or_nonempty with hEmp | ⟨i₀, hi₀⟩
    · rw [hEmp, Finset.sum_empty]; positivity
    obtain ⟨h20, -, -, -⟩ := hgroup_props k hi₀
    have hR_pos : 1 ≤ R := by omega
    have hRk_cast : ((R : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp [hR_def]
    -- Pointwise triangle inequality on `flipDiff (Qi)`
    have htri : ∀ i ∈ Jk, ∀ z,
        |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| ≤
          SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ +
          (if ¬ inS i ∧ z = F.a i then 1 else 0) +
          |SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| := by
      intro i _ z
      have hsub : SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ =
          SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ -
          SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ := by
        unfold SCCutsPre.flipDiff Qi
        split_ifs <;> ring
      have h1 : |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| ≤
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ| +
          |SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| := by
        rw [hsub]; exact abs_sub _ _
      have h2 : |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ| ≤
          SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ +
          (if ¬ inS i ∧ z = F.a i then 1 else 0) := by
        by_cases hiS : inS i
        · have hGam : SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ =
              |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ| := by
            change |SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (SCCutsPre.Mcut (SCCutsPre.muC G d) (F.T i)
                  (SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i))) z σ| =
              |SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (SCCutsPre.Mcut (SCCutsPre.muC G d) (F.T i)
                  (SCCutsPre.Yrow (SCCutsPre.muC G d) (F.a i) (F.x i))) z σ|
            rw [hFcut_rowObs_inS i hiS]
          rw [hGam, if_neg (by tauto), add_zero]
        · have hGam : SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ =
              |SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (SCCutsPre.Mcut (SCCutsPre.muC G d) (F.T i) (SCCutsPre.rowObs (F.T i) 0 (-1) 0))
                z σ| := by
            change |SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (SCCutsPre.Mcut (SCCutsPre.muC G d) (F.T i)
                  (SCCutsPre.rowObs (F.T i) (Fcut.c0 i) (Fcut.a0 i) (Fcut.w i))) z σ| = _
            rw [hFcut_rowObs_notInS i hiS]
          rw [hGam]
          have hfl := flipDiff_mrow_le_of_bdry hd (hF.adj i) (hF.adm i).cut
            (ha_bdry_of_notInS i hiS) z σ
          refine hfl.trans (add_le_add le_rfl ?_)
          by_cases hza : z = F.a i <;> simp [hiS, hza]
      linarith
    -- Part 3a: cut `Gam` piece via `HN`
    have h3a : ∑ i ∈ Jk, ∑ z, |u i| *
          SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ * |v z| ≤
        C_9 / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2) := by
      let uk : ι → ℝ := fun i => if i ∈ Jk then u i else 0
      have hsub_grp : Jk ⊆ SCCutsPre.grp G d Kt A Fcut R := by
        intro i hi
        obtain ⟨-, hlo, hhi, hRi⟩ := hgroup_props k hi
        have hret := (hJ i (mem_filter.1 hi).1).1
        unfold SCCutsPre.Retained at hret
        rw [hRi] at hret
        exact mem_filter.2 ⟨mem_univ _, hlo, hhi, hret⟩
      have hlhs : ∑ i ∈ Jk, ∑ z, |u i| *
            SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ * |v z| =
          ∑ i ∈ SCCutsPre.grp G d Kt A Fcut R, ∑ z, |uk i| *
            SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ * |v z| := by
        rw [← Finset.sum_subset hsub_grp (fun i _ hnot =>
          Finset.sum_eq_zero fun z _ => by simp [uk, hnot])]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun z _ => by simp [uk, hi]
      have huk_sq : ∑ i ∈ SCCutsPre.grp G d Kt A Fcut R, uk i ^ 2 = ∑ i ∈ Jk, u i ^ 2 := by
        rw [← Finset.sum_subset hsub_grp (fun i _ hnot => by simp [uk, hnot])]
        exact Finset.sum_congr rfl fun i hi => by simp [uk, hi]
      rw [hlhs, ← hRk_cast, ← huk_sq]
      exact HN V G hdeg A (fun _ => lamc d) hLamOK ι Fcut hRowsCut R hR_pos σ uk v
    -- Part 3b: small-scale `¬ inS` correction
    have h3b : ∑ i ∈ Jk, ∑ z, |u i| * (if ¬ inS i ∧ z = F.a i then (1 : ℝ) else 0) * |v z| ≤
        C_ext / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2) := by
      by_cases hRC : R < C + 4
      · have hinner : ∀ i ∈ Jk, ∑ z : V,
            |u i| * (if ¬ inS i ∧ z = F.a i then (1 : ℝ) else 0) * |v z| ≤ |u i| * |v (F.a i)| := by
          intro i _
          by_cases hiS : inS i
          · simp [hiS]; positivity
          · rw [Finset.sum_eq_single (F.a i)]
            · simp [hiS]
            · intro z _ hza; simp [hza]
            · intro h; exact absurd (mem_univ _) h
        have hsqrt_le := adj_indicator_bilin_le hdeg F.a F.x hF.adj hF.mult_le Jk u v
        have hR_div : Real.sqrt (((d : ℝ) + 1) * (m : ℝ)) ≤ C_ext / Real.sqrt ((2 : ℝ) ^ k) := by
          have hsq2_pos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.2 (by positivity)
          rw [le_div_iff₀ hsq2_pos, hCext_def, ← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have hRC_r : (2 : ℝ) ^ k ≤ (C : ℝ) + 4 := by
            rw [← hRk_cast]; exact_mod_cast hRC.le
          exact mul_le_mul_of_nonneg_left hRC_r (by positivity)
        calc ∑ i ∈ Jk, ∑ z, |u i| * (if ¬ inS i ∧ z = F.a i then (1 : ℝ) else 0) * |v z|
            ≤ ∑ i ∈ Jk, |u i| * |v (F.a i)| := Finset.sum_le_sum hinner
          _ ≤ Real.sqrt (((d : ℝ) + 1) * (m : ℝ)) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
                Real.sqrt (∑ z, v z ^ 2) := hsqrt_le
          _ ≤ C_ext / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
                Real.sqrt (∑ z, v z ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_div hU0) hV0
      · have hall_inS : ∀ i ∈ Jk, inS i := fun i hi =>
          hinS_of_n_ge i ((Nat.le_of_not_lt hRC).trans (hgroup_props k hi).2.1)
        have hz : ∑ i ∈ Jk, ∑ z, |u i| * (if ¬ inS i ∧ z = F.a i then (1 : ℝ) else 0) * |v z| = 0 :=
          Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun z _ => by simp [hall_inS i hi]
        rw [hz]; positivity
    -- Part 3c: ball `M0` piece via `H9b`
    have h3c : ∑ i ∈ Jk, ∑ z, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| * |v z| ≤
        4 * C_9b / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
          Real.sqrt (∑ z, v z ^ 2) := by
      set sk := ballRad R with hsk_def
      have hsk2 : 2 ≤ sk := by unfold ballRad at *; omega
      have hsk1 : 1 ≤ sk := by omega
      set Jsk := J.filter (fun i => sk ≤ Bball.s i ∧ Bball.s i < 2 * sk)
      have hsub_sk : Jk ⊆ Jsk := by
        intro i hi
        have hRi := (hgroup_props k hi).2.2.2
        have hBsi : Bball.s i = sk := by simp only [Bball, hRi, hsk_def, hR_def]
        exact mem_filter.2 ⟨(mem_filter.1 hi).1, by rw [hBsi]; omega⟩
      let uk : ι → ℝ := fun i => if i ∈ Jk then u i else 0
      have hlhs : ∑ i ∈ Jk, ∑ z, |u i| *
            |SCCutsPre.flipDiff (SCCutsPre.muC G d)
              (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| * |v z| =
          ∑ i ∈ Jsk, ∑ z, |uk i| *
            |SCCutsPre.flipDiff (SCCutsPre.muC G d)
              (M0 G d (Bball.a i) (Bball.x i) (Bball.s i)) z σ| * |v z| := by
        rw [← Finset.sum_subset hsub_sk (fun i _ hnot =>
          Finset.sum_eq_zero fun z _ => by simp [uk, hnot])]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun z _ => by simp [uk, hi, Bball]
      have huk_sq : ∑ i ∈ Jsk, uk i ^ 2 = ∑ i ∈ Jk, u i ^ 2 := by
        rw [← Finset.sum_subset hsub_sk (fun i _ hnot => by simp [uk, hnot])]
        exact Finset.sum_congr rfl fun i hi => by simp [uk, hi]
      have hbd := H9b V G hdeg A ι Bball J hBallOK sk hsk1 σ uk v
      rw [← hlhs, huk_sq] at hbd
      have hsqrt_cmp : C_9b / Real.sqrt (sk : ℝ) ≤ 4 * C_9b / Real.sqrt ((2 : ℝ) ^ k) := by
        have hsk_pos : 0 < Real.sqrt (sk : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hsk1)
        have h2k_pos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.2 (by positivity)
        rw [div_le_div_iff₀ hsk_pos h2k_pos]
        have hle16 : (2 : ℝ) ^ k ≤ 16 * (sk : ℝ) := by
          rw [← hRk_cast]
          have : R ≤ 16 * sk := by unfold ballRad at hsk_def; omega
          exact_mod_cast this
        have hsq : Real.sqrt ((2 : ℝ) ^ k) ≤ 4 * Real.sqrt (sk : ℝ) := by
          calc Real.sqrt ((2 : ℝ) ^ k) ≤ Real.sqrt (16 * (sk : ℝ)) := Real.sqrt_le_sqrt hle16
            _ = Real.sqrt 16 * Real.sqrt (sk : ℝ) := Real.sqrt_mul (by norm_num) _
            _ = 4 * Real.sqrt (sk : ℝ) := by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        nlinarith
      exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_cmp hU0) hV0)
    -- Combine 3a, 3b, 3c
    calc ∑ i ∈ Jk, ∑ z, |u i| *
            |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| * |v z|
        ≤ ∑ i ∈ Jk, ∑ z, |u i| *
            (SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ +
              (if ¬ inS i ∧ z = F.a i then 1 else 0) +
              |SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ|) * |v z| :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htri i hi z) (abs_nonneg _))
              (abs_nonneg _)
      _ = (∑ i ∈ Jk, ∑ z, |u i| *
            SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) Fcut i z σ * |v z|) +
          (∑ i ∈ Jk, ∑ z, |u i| * (if ¬ inS i ∧ z = F.a i then (1 : ℝ) else 0) * |v z|) +
          (∑ i ∈ Jk, ∑ z, |u i| * |SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| * |v z|) := by
          simp only [add_mul, mul_add, Finset.sum_add_distrib]
      _ ≤ C_9 / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2) +
          C_ext / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2) +
          4 * C_9b / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2) := add_le_add (add_le_add h3a h3b) h3c
      _ = C₁ / Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2) := by rw [hC1_def]; ring
  · -- Conjunct 4: `‖|c|_k‖_{2→2} ≤ C₂ * √(2^k)`
    intro σ hσ k u v
    set Jk := J.filter (fun i => Nat.log 2 (F.n i) = k) with hJk_def
    set R := 2 ^ k with hR_def
    have hR1 : 1 ≤ R := Nat.one_le_two_pow
    have hRk_cast : ((R : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp [hR_def]
    rcases Jk.eq_empty_or_nonempty with hEmp | ⟨i₀, hi₀⟩
    · rw [hEmp, Finset.sum_empty]; positivity
    set Lmax := (2 + C) * R with hLmax_def
    have hLmax_add : (Lmax : ℝ) + 1 ≤ ((3 + C : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have hnat : (2 + C) * R + 1 ≤ (3 + C) * R := by
        have : 1 ≤ R := hR1; nlinarith
      have hr : (((2 + C) * R + 1 : ℕ) : ℝ) ≤ (((3 + C) * R : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hLmax_def]
      simpa [hRk_cast] using hr
    -- Shared helper for both `cBall` and `cCut`
    have hcol_bd : ∀ z : V, ∑ i ∈ Jk, ∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (F.x i) z ≤
        C_col := by
      intro z
      have hsub : Jk ⊆ univ.filter (fun i => F.x i ∉ SCTransport.Hset G d Kt (1 / (R : ℝ)) A) := by
        intro i hi
        have hret := (hJ i (mem_filter.1 hi).1).1
        unfold SCCutsPre.Retained at hret
        rw [(hgroup_props k hi).2.2.2] at hret
        exact mem_filter.2 ⟨mem_univ _, hret⟩
      have hnn : ∀ i : ι, 0 ≤ ∑ l ∈ range (Lmax + 1), Walks.greenLen G d l (F.x i) z := fun i =>
        Finset.sum_nonneg fun l _ => by
          unfold Walks.greenLen; exact Finset.sum_nonneg fun _ _ => by positivity
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i).trans
        (Hcol V G hdeg A ι F.x hF.root_mem hF.mult_le R hR1 z)
    have hBall_bd := bilin_of_weighted_green hC_H1 hC_col hLmax_add Jk F.x hcol_bd
      (fun i z => cBall i z σ) u v (fun i hi => by
        have hiJ : i ∈ J := (mem_filter.1 hi).1
        have hRi := (hgroup_props k hi).2.2.2
        refine (hcBall_spec i hiJ).2.2.2 Lmax ?_ σ hσ v
        rw [hRi, hLmax_def]; unfold ballRad
        have : R ≤ (2 + C) * R := Nat.le_mul_of_pos_left R (by omega)
        omega)
    have hCut_bd := bilin_of_weighted_green hC_H1 hC_col hLmax_add Jk F.x hcol_bd
      (fun i z => cCut i z σ) u v (fun i hi => by
        have hhi := (hgroup_props k hi).2.2.1
        refine hcCut_w i Lmax (fun u hu => ?_) σ hσ v
        have hdep := length_add_one_le_of_depthLe hd (hF.adm i).depth hu
        have hC_le : C ≤ C * R := Nat.le_mul_of_pos_right C hR1
        rw [hLmax_def, add_mul]; omega)
    calc ∑ i ∈ Jk, ∑ z, |u i| * |c i z σ| * |v z|
        ≤ ∑ i ∈ Jk, ∑ z, |u i| * (|cBall i z σ| + |cCut i z σ|) * |v z| := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z _ => ?_
          have hiJ : i ∈ J := (mem_filter.1 hi).1
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
          simp only [c, if_pos hiJ]; exact abs_sub _ _
      _ = (∑ i ∈ Jk, ∑ z, |u i| * |cBall i z σ| * |v z|) +
          (∑ i ∈ Jk, ∑ z, |u i| * |cCut i z σ| * |v z|) := by
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hBall_bd hCut_bd
      _ = C₂ * Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ i ∈ Jk, u i ^ 2) *
            Real.sqrt (∑ z, v z ^ 2) := by rw [hC2_def]; ring
  · -- Conjunct 5: `∑_{i ∈ J_k} ∑_z |c i z σ| * |Δ_z Q_i| ≤ C₃ * J_k.card * exp(−(log d / 20) * 2^k)`
    intro σ hσ k
    set Jk := J.filter (fun i => Nat.log 2 (F.n i) = k) with hJk_def
    set R := 2 ^ k with hR_def
    have hRk_cast : ((R : ℕ) : ℝ) = (2 : ℝ) ^ k := by simp [hR_def]
    have hrow : ∀ i ∈ Jk,
        ∑ z, |c i z σ| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| ≤
          C₃ * Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k)) := by
      intro i hi
      have hiJ : i ∈ J := (mem_filter.1 hi).1
      obtain ⟨h20, hlo, -, hRi⟩ := hgroup_props k hi
      -- Squared row norm of `flipDiff (M0_i)` via `ball_flipDiff_sq_le`
      have hM0_sq : ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d)
            (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ ^ 2 ≤
          A_ball * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k)) := by
        obtain ⟨-, hs2, hFB⟩ := hJ i hiJ
        rw [hRi] at hs2 hFB ⊢
        have hbd := ball_flipDiff_sq_le hd hdeg hM hCHb hCH'b hH12_ball sl (hF.adj i) R hs2 hFB σ
        rwa [hRk_cast] at hbd
      -- Squared row norm of `flipDiff (Mi_i)` via `admCut_flipDiff_sq_le`
      have hMi_sq : ∑ z : V, SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ ^ 2 ≤
          A_cut * Real.exp (-(Real.log d / 10 * (2 : ℝ) ^ k)) := by
        have hbd := admCut_flipDiff_sq_le hd hdeg hM hCHc hCH'c hH12_cut (hF.adj i)
          (hVi_pos i) (hF.le_one i) (hF.adm i) R hlo σ
        rw [hRk_cast] at hbd
        exact hbd
      have hcongr : ∑ z : V, |c i z σ| *
            |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ| =
          ∑ z : V, |cBall i z σ - cCut i z σ| *
            |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ -
              SCCutsPre.flipDiff (SCCutsPre.muC G d)
                (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ| := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hsub : SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ =
            SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ -
            SCCutsPre.flipDiff (SCCutsPre.muC G d)
              (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ := by
          unfold SCCutsPre.flipDiff Qi; split_ifs <;> ring
        simp only [c, if_pos hiJ, hsub]
      rw [hcongr]
      exact row_cs_decay_le hC_H1 (by positivity) (by positivity)
        (fun z => cBall i z σ) (fun z => cCut i z σ)
        (fun z => SCCutsPre.flipDiff (SCCutsPre.muC G d)
          (M0 G d (F.a i) (F.x i) (ballRad (F.R i))) z σ)
        (fun z => SCCutsPre.flipDiff (SCCutsPre.muC G d) (Mi G d F i) z σ)
        ((hcBall_spec i hiJ).2.2.1 σ hσ) (hcCut_sq i σ hσ) hM0_sq hMi_sq
    calc ∑ i ∈ Jk, ∑ z, |c i z σ| * |SCCutsPre.flipDiff (SCCutsPre.muC G d) (Qi G d F i) z σ|
        ≤ ∑ _i ∈ Jk, (C₃ * Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k))) :=
          Finset.sum_le_sum hrow
      _ = C₃ * (Jk.card : ℝ) * Real.exp (-(Real.log d / 20 * (2 : ℝ) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The proof has the verbatim frozen type of `N.q_graph` (`SCCutsSparseNodes.lean:94`). -/
example {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) (hprof : SCCutsPre.P1ProfileStmt d) (h9b : P9BallStmt d) :
    QGraphStmt d = type_of% (q_graph_proof hd hN hcol hM hprof h9b) := rfl

end CritFPTAS.SCCutsSparse.N
