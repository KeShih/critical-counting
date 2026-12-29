import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.WalksPaths
import CritFPTAS.snprobFinal

/-!
# CUTS-SPARSE node [P9-BALL]: proof of `p9_ball_proof` (`cuts.md:111`, `SCCutsSparseNodes.lean:64`)

Proves `CritFPTAS.SCCutsSparse.N.p9_ball_proof` (verbatim type of frozen `N.p9_ball`) by realizing
each full ball of radius `s ≥ 2` as a full cut `ballCut` (`pre = none`) with all leaves at depth
`s`, `missing = 0`, `IsBal 1`, `LeafProfile 2 s`, `bdry = SCLarge.sphere`, and `rowObs = Yrow`,
then applying `SCCutsPre.P9NormStmt` on the two dyadic sub-scales covering `[R, 2R)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `0 ≤ s_{ax} ≤ 1` in the critical hard-core law (`cuts.md:9`). -/
private lemma sRow_mem_muC {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCCutsPre.muC G d) a x ∧
      SCCutsPre.sRow (SCCutsPre.muC G d) a x ≤ 1 := by
  set μ := SCProb.hcMu G (fun _ => lamc d)
  have hlam : ∀ _ : V, 0 < lamc d := fun _ => lamc_pos hd
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun v => (hlam v).le)
  have hocc0 : ∀ (z : V) τ, 0 ≤ SCCutsPre.occB z τ := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) τ, SCCutsPre.occB z τ ≤ 1 := fun z τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ0 τ).lt_or_eq with hp | h0
    · have hI : IsIndep G (SCProb.occSet τ) :=
        (SCProb.hcMu_pos_iff G (fun _ => lamc d) hlam τ).1 hp
      have hnb : ¬ (τ a = true ∧ τ x = true) := by
        rintro ⟨ha, hx⟩
        exact hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have hox : SCCutsPre.occB x τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ0 τ]
    · have hμz : μ τ = 0 := h0.symm
      rw [hμz]; simp; exact hμ0 τ
  have hτ0 : 0 < μ (fun _ => false) := by
    rw [SCProb.hcMu_pos_iff G (fun _ => lamc d) hlam]
    intro u hu; simp [SCProb.occSet] at hu
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    refine Finset.sum_lt_sum (fun τ _ => by nlinarith [hμ0 τ, hocc1 a τ])
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    simpa [SCCutsPre.occB] using hτ0
  have hden : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by linarith
  have hnum : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc0 x τ)
  unfold SCCutsPre.sRow SCCutsPre.muC
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

/-! ### Slot-word encoding of simple paths on a full ball -/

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

/-- On a full ball of radius `s`, any neighbour of the end of a path of length `≤ s` is either its
parent or extends it to a simple path. -/
private lemma fullBall_adj_dichotomy {d s : ℕ} {x z : V} {p : List V}
    (hFB : SCCutsPre.FullBall G d x s) (hp : p ∈ Walks.pfrom G x) (hlen : p.length ≤ s)
    (hadj : G.Adj (p.getLastD x) z) :
    (2 ≤ p.length ∧ z = p.dropLast.getLastD x) ∨ p ++ [z] ∈ Walks.pfrom G x := by
  by_cases hz : z ∈ p
  · left
    obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hp
    have hpne : p ≠ [] := Walks.ne_nil_of_head hhead
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hz
    set q := l₁ ++ [z] with hq_def
    have hpq : p = q ++ l₂ := by simpa [hq_def, List.append_assoc] using hsplit
    have hqne : q ≠ [] := by simp [hq_def]
    have hq_head : q.head? = some x := by
      rw [hpq, List.head?_append_of_ne_nil _ hqne] at hhead; exact hhead
    have hnd_sp := hnd; rw [hpq] at hnd_sp
    obtain ⟨hq_nd, hl2_nd, hdisj⟩ := List.nodup_append.1 hnd_sp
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
    have hplen2 : 2 ≤ p.length := by
      rw [hpq, hl2_eq, hq_def]; simp
    have hdl : p.dropLast = q := by
      rw [← heq]; simp
    exact ⟨hplen2, by rw [hdl, hq_last]⟩
  · exact Or.inr (mem_pfrom_append hp hadj hz)

/-! ### The full-ball cut `ballCut` -/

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

private lemma ballCut_missing_zero {d s : ℕ} (sl : Walks.SlotLabel G d) {x : V}
    (hs : 1 ≤ s) (hFB : SCCutsPre.FullBall G d x s) :
    ∀ γ ∈ (ballCut sl x s).S, SCCutsPre.missing d none (ballCut sl x s) γ = 0 := by
  set T := ballCut sl x s
  intro γ hS
  simp only [T, ballCut, mem_image, mem_filter] at hS
  obtain ⟨p, ⟨hp, hle⟩, rfl⟩ := hS
  obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hp
  have hpne : p ≠ [] := Walks.ne_nil_of_head hhead
  set u := p.getLastD x with hu_def
  have hu_last : p.getLast hpne = u := by
    rw [hu_def, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne]; rfl
  have hdeg_u : G.degree u = d + 1 := hFB.1 p hp hle
  unfold SCCutsPre.missing SCCutsPre.slotCount SCCutsPre.kidCount
  apply Nat.sub_eq_zero_of_le
  by_cases hnil : pathWord sl p = []
  · rw [if_pos ⟨hnil, rfl⟩]
    have hp1 : p.length = 1 := by
      have h1 := pathWord_length sl p; rw [hnil, List.length_nil] at h1
      have hpos : 1 ≤ p.length := List.length_pos_iff.2 hpne
      omega
    have hpeq : p = [x] := by
      match p, hhead, hp1 with
      | [y], h, _ => simp at h; rw [h]
    have hux : u = x := by simp [hu_def, hpeq]
    have hmaps : ∀ z ∈ G.neighborFinset u,
        sl.slot u z ∈ univ.filter (fun i : Fin (d + 1) => pathWord sl p ++ [i] ∈ T.S ∪ T.P) := by
      intro z hz
      have hadj : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).1 hz
      have hne : z ≠ x := (G.ne_of_adj (hux ▸ hadj)).symm
      have hmem : p ++ [z] ∈ Walks.pfrom G x :=
        mem_pfrom_append hp hadj (by rw [hpeq]; simpa using hne)
      refine mem_filter.2 ⟨mem_univ _, (ballCut_mem_union sl x s).2 ⟨p ++ [z], hmem, ?_, ?_⟩⟩
      · rw [List.length_append, List.length_singleton, hp1]; omega
      · rw [pathWord_concat sl p z hpne, hu_last]
    have hinj : Set.InjOn (sl.slot u) (G.neighborFinset u : Set V) := fun z₁ hz₁ z₂ hz₂ heq =>
      sl.inj ((SimpleGraph.mem_neighborFinset G u z₁).1 hz₁)
        ((SimpleGraph.mem_neighborFinset G u z₂).1 hz₂) heq
    calc d + 1 = (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]
      _ ≤ (univ.filter (fun i : Fin (d + 1) => pathWord sl p ++ [i] ∈ T.S ∪ T.P)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
  · rw [if_neg (by simp [hnil])]
    have hp2 : 2 ≤ p.length := by
      have h1 := pathWord_length sl p
      have hne0 : (pathWord sl p).length ≠ 0 := fun h => hnil (List.eq_nil_of_length_eq_zero h)
      omega
    obtain ⟨-, hadj_par⟩ := mem_pfrom_dropLast hp hp2
    set w := p.dropLast.getLastD x
    have hw_mem : w ∈ G.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset G u w).2 hadj_par.symm
    have hmaps : ∀ z ∈ (G.neighborFinset u).erase w,
        sl.slot u z ∈ univ.filter (fun i : Fin (d + 1) => pathWord sl p ++ [i] ∈ T.S ∪ T.P) := by
      intro z hz
      obtain ⟨hzw, hadj'⟩ := mem_erase.1 hz
      have hadj : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).1 hadj'
      have hmem : p ++ [z] ∈ Walks.pfrom G x := by
        rcases fullBall_adj_dichotomy hFB hp hle hadj with ⟨-, rfl⟩ | hmem
        · exact absurd rfl hzw
        · exact hmem
      refine mem_filter.2 ⟨mem_univ _, (ballCut_mem_union sl x s).2 ⟨p ++ [z], hmem, ?_, ?_⟩⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [pathWord_concat sl p z hpne, hu_last]
    have hinj : Set.InjOn (sl.slot u) (((G.neighborFinset u).erase w : Finset V) : Set V) := by
      intro z₁ hz₁ z₂ hz₂ heq
      exact sl.inj ((SimpleGraph.mem_neighborFinset G u z₁).1 (mem_erase.1 hz₁).2)
        ((SimpleGraph.mem_neighborFinset G u z₂).1 (mem_erase.1 hz₂).2) heq
    calc d = ((G.neighborFinset u).erase w).card := by
          rw [card_erase_of_mem hw_mem, SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]; omega
      _ ≤ (univ.filter (fun i : Fin (d + 1) => pathWord sl p ++ [i] ∈ T.S ∪ T.P)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj

private lemma ballCut_isBal {d s : ℕ} (sl : Walks.SlotLabel G d) {x : V}
    (hs : 1 ≤ s) (hFB : SCCutsPre.FullBall G d x s) :
    SCCutsPre.IsBal d none 1 (ballCut sl x s) := by
  have hmiss := ballCut_missing_zero sl hs hFB
  have hlenP : ∀ γ ∈ (ballCut sl x s).P, γ.length = s := by
    intro γ hγ
    simp only [ballCut, mem_image, mem_filter] at hγ
    obtain ⟨p, ⟨_, hlen⟩, rfl⟩ := hγ
    rw [pathWord_length]; omega
  intro v _ a ha b hb
  have hval : ∀ c ∈ SCCutsPre.relDepths d none (ballCut sl x s) v, c = s - v.length := by
    intro c hc
    unfold SCCutsPre.relDepths at hc
    rcases mem_union.1 hc with h1 | h2
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.1 h1
      rw [hlenP γ (mem_filter.1 hγ).1]
    · obtain ⟨γ, hγ, -⟩ := mem_image.1 h2
      obtain ⟨hγS, -, hpos⟩ := mem_filter.1 hγ
      exact absurd (hmiss γ hγS) hpos.ne'
  rw [hval a ha, hval b hb, one_mul]

private lemma ballCut_leafProfile {d s : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) {x : V} (hs : 1 ≤ s) (hFB : SCCutsPre.FullBall G d x s) :
    SCCutsPre.LeafProfile d none (ballCut sl x s) 2 s := by
  set T := ballCut sl x s
  have hmiss := ballCut_missing_zero sl hs hFB
  have hlenP : ∀ γ ∈ T.P, γ.length = s := by
    intro γ hγ
    simp only [T, ballCut, mem_image, mem_filter] at hγ
    obtain ⟨p, ⟨_, hlen⟩, rfl⟩ := hγ
    rw [pathWord_length]; omega
  refine ⟨⟨fun γ hγ => by rw [hlenP γ hγ]; omega,
    fun γ hγ hm => absurd (hmiss γ hγ) hm.ne'⟩, fun k => ?_⟩
  have hsumS : ∑ γ ∈ T.S.filter (fun γ => γ.length + 1 = k),
      (SCCutsPre.missing d none T γ : ℝ) = 0 :=
    Finset.sum_eq_zero fun γ hγ => by rw [hmiss γ (mem_filter.1 hγ).1, Nat.cast_zero]
  unfold SCCutsPre.levelMass
  rw [hsumS, add_zero]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hks : k = s
  · subst hks
    simp only [sub_self, zpow_zero, mul_one]
    have hfilt : T.P.filter (fun γ => γ.length = k) = T.P :=
      Finset.filter_true_of_mem fun γ hγ => hlenP γ hγ
    rw [hfilt]
    -- bound `T.P.card` via `Walks.survLen_le_one`
    have hcard1 : T.P.card ≤ ((Walks.pfrom G x).filter (fun p => p.length = k + 1)).card :=
      Finset.card_image_le
    have hmaps : ∀ p ∈ (Walks.pfrom G x).filter (fun p => p.length = k + 1),
        p.reverse ∈ (Walks.liveSet G x).filter (fun l => l.length = k + 1) := by
      intro p hp
      obtain ⟨hpf, hlen⟩ := mem_filter.1 hp
      obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hpf
      refine mem_filter.2 ⟨(Walks.mem_liveSet G).2 ⟨?_, List.nodup_reverse.2 hnd,
        List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)⟩, by simpa using hlen⟩
      rw [List.getLast?_reverse]; exact hhead
    have hcard2 : ((Walks.pfrom G x).filter (fun p => p.length = k + 1)).card ≤
        ((Walks.liveSet G x).filter (fun l => l.length = k + 1)).card :=
      Finset.card_le_card_of_injOn List.reverse hmaps
        (fun _ _ _ _ h => List.reverse_injective h)
    have hsurv := Walks.survLen_le_one (G := G) (by omega : 1 ≤ d) hdeg x (k + 1)
    have heq_surv : Walks.survLen G d x (k + 1) =
        (((Walks.liveSet G x).filter (fun l => l.length = k + 1)).card : ℝ) *
          (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (k - 1)) := by
      unfold Walks.survLen
      have hcongr : ∀ l ∈ (Walks.liveSet G x).filter (fun l => l.length = k + 1),
          Walks.liveWt d l = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (k - 1) := by
        intro l hl
        have hlen : l.length = k + 1 := (mem_filter.1 hl).2
        unfold Walks.liveWt
        rw [hlen, if_neg (by omega)]
        rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [heq_surv] at hsurv
    have hpow : ((d : ℝ)⁻¹) ^ k = ((d : ℝ)⁻¹) ^ (k - 1) * (d : ℝ)⁻¹ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hcardR : (T.P.card : ℝ) ≤
        (((Walks.liveSet G x).filter (fun l => l.length = k + 1)).card : ℝ) := by
      exact_mod_cast hcard1.trans hcard2
    have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hfac : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ (2 : ℝ) := by
      rw [mul_inv_le_iff₀ hd0]
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc (T.P.card : ℝ) * ((d : ℝ)⁻¹) ^ k
        ≤ (((Walks.liveSet G x).filter (fun l => l.length = k + 1)).card : ℝ) *
            ((d : ℝ)⁻¹) ^ k := mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = ((((Walks.liveSet G x).filter (fun l => l.length = k + 1)).card : ℝ) *
            (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (k - 1))) * (((d : ℝ) + 1) * (d : ℝ)⁻¹) := by
          rw [hpow]; field_simp [hdp1_pos.ne']
      _ ≤ 1 * ((2 : ℕ) : ℝ) := mul_le_mul hsurv (by simpa using hfac) (by positivity) zero_le_one
      _ = ((2 : ℕ) : ℝ) := one_mul _
  · have hemp : T.P.filter (fun γ => γ.length = k) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun γ hγ h => hks (h.symm.trans (hlenP γ hγ))
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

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

end Helpers

/-- **[P9-BALL]** (`SCCutsSparseNodes.lean:64`, `cuts.md:111`). -/
theorem p9_ball_proof {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) : P9BallStmt d := by
  intro Kt m hKt
  obtain ⟨C₀, hC₀, HN⟩ := hN (lamc d) (lamc_pos hd) Kt hKt 2 m 1 le_rfl
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ B J hOK R hR σ u v
  classical
  obtain ⟨sl⟩ := Walks.exists_slotLabel G d hdeg
  -- Build the `RowFam` on the subtype `↥J`
  let F : SCCutsPre.RowFam V d ↥J :=
    { x := fun i => B.x i.1
      pre := fun _ => none
      T := fun i => ballCut sl (B.x i.1) (B.s i.1)
      n := fun i => B.s i.1
      c0 := fun i => SCCutsPre.sRow (SCCutsPre.muC G d) (B.a i.1) (B.x i.1)
      a0 := fun _ => -1
      w := fun i k =>
        if k = sl.slot (B.x i.1) (B.a i.1) then
          -SCCutsPre.sRow (SCCutsPre.muC G d) (B.a i.1) (B.x i.1)
        else 0 }
  have hLamOK : SCCutsPre.LamOK d (lamc d) (fun _ : V => lamc d) :=
    fun _ => Or.inr ⟨le_rfl, le_rfl⟩
  have hRows : SCCutsPre.RowsOK G d (lamc d) (fun _ : V => lamc d) A 1 2 m F :=
    { cut := fun i => by
        obtain ⟨-, -, hs2, hFB, -⟩ := hOK.1 i.1 i.2
        exact ballCut_isCut sl (by omega) hFB
      bal := fun i => by
        obtain ⟨-, -, hs2, hFB, -⟩ := hOK.1 i.1 i.2
        exact ballCut_isBal sl (by omega) hFB
      prof := fun i => by
        obtain ⟨-, -, hs2, hFB, -⟩ := hOK.1 i.1 i.2
        exact ballCut_leafProfile hd hdeg sl (by omega) hFB
      root_mem := fun i => (hOK.1 i.1 i.2).2.1
      mult_le := fun z => by
        have hcard : (univ.filter (fun i : ↥J => F.x i = z)).card ≤
            (J.filter (fun i => B.x i = z)).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun i hi => mem_filter.2 ⟨i.2, (mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
        exact hcard.trans (hOK.2 z)
      obs_le := fun i => by
        obtain ⟨hax, -, -, -, -⟩ := hOK.1 i.1 i.2
        obtain ⟨hs0, hs1⟩ := sRow_mem_muC (G := G) hd hax
        change |(-1 : ℝ)| + ∑ k : Fin (d + 1),
          |(if k = sl.slot (B.x i.1) (B.a i.1) then
            -SCCutsPre.sRow (SCCutsPre.muC G d) (B.a i.1) (B.x i.1) else 0)| ≤ 2
        rw [Finset.sum_eq_single (sl.slot (B.x i.1) (B.a i.1))]
        · rw [if_pos rfl, abs_neg, abs_neg, abs_one, abs_of_nonneg hs0]; linarith
        · intro k _ hk; rw [if_neg hk, abs_zero]
        · intro h; exact absurd (mem_univ _) h
      obs_int := fun i k hk => by
        obtain ⟨hax, -, hs2, -, -⟩ := hOK.1 i.1 i.2
        have hk' : k = sl.slot (B.x i.1) (B.a i.1) := by
          by_contra hne
          exact hk (by simp [F, hne])
        rw [hk']
        exact (ballCut_adj_mem_S sl hax hs2).1
      lam_int := fun _ _ _ => ⟨le_rfl, le_rfl⟩
      pre_vac := fun _ _ h => by simp [F] at h }
  -- `Gam` matches `|flipDiff (muC G d) (M0 ...)|`
  have hGam : ∀ (i : ↥J) (y : V),
      SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) F i y σ =
        |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i.1) (B.x i.1) (B.s i.1)) y σ| := by
    intro i y
    obtain ⟨hax, -, hs2, -, -⟩ := hOK.1 i.1 i.2
    unfold SCCutsPre.Gam
    have hM_eq : SCCutsPre.Mcut (SCProb.hcMu G (fun _ => lamc d)) (F.T i)
        (SCCutsPre.rowObs (F.T i) (F.c0 i) (F.a0 i) (F.w i)) =
        M0 G d (B.a i.1) (B.x i.1) (B.s i.1) := by
      funext τ
      unfold SCCutsPre.Mcut M0 SCCutsPre.muC
      rw [ballCut_bdry sl (B.x i.1) (B.s i.1), ballCut_rowObs_eq sl hax hs2]
      rfl
    rw [hM_eq]; rfl
  -- Split `I_R` by the two dyadic scales `R₀ = 2^k` and `R₁ = 2^(k+1)` covering `[R, 2R)`
  set IR := J.filter (fun i => R ≤ B.s i ∧ B.s i < 2 * R) with hIR_def
  set k := Nat.log 2 R with hk_def
  set R₀ := 2 ^ k with hR0_def
  set R₁ := 2 ^ (k + 1) with hR1_def
  have hR0_pos : 1 ≤ R₀ := Nat.one_le_two_pow
  have hR1_pos : 1 ≤ R₁ := Nat.one_le_two_pow
  have hR0_le : R₀ ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hR_lt : R < R₁ := Nat.lt_pow_succ_log_self (by norm_num) R
  have hR1_eq : R₁ = 2 * R₀ := by rw [hR1_def, hR0_def, pow_succ']
  set I₀ := IR.filter (fun i => SCCutsPre.dyScale (B.s i) = R₀) with hI0_def
  set I₁ := IR.filter (fun i => SCCutsPre.dyScale (B.s i) = R₁) with hI1_def
  -- Helper: apply `HN` on a subset `I' ⊆ IR` whose elements all have `dyScale (B.s i) = r`
  have hpart : ∀ (r : ℕ) (hr : 1 ≤ r) (I' : Finset ι), I' ⊆ IR →
      (∀ i ∈ I', SCCutsPre.dyScale (B.s i) = r) →
      ∑ i ∈ I', ∑ y, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| * |v y| ≤
        C₀ / Real.sqrt r * Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) := by
    intro r hr I' hsub hdy
    set ur : ↥J → ℝ := fun i => if i.1 ∈ I' then u i.1 else 0
    have hmem_grp : ∀ i : ↥J, i.1 ∈ I' → i ∈ SCCutsPre.grp G d Kt A F r := by
      intro i hi
      have hiIR : i.1 ∈ IR := hsub hi
      have hspos : B.s i.1 ≠ 0 := by
        have := (mem_filter.1 hiIR).2.1; omega
      have hdy_eq : 2 ^ Nat.log 2 (B.s i.1) = r := hdy i.1 hi
      have hlo : r ≤ B.s i.1 := hdy_eq ▸ Nat.pow_log_le_self 2 hspos
      have hhi : B.s i.1 < 2 * r := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (B.s i.1)
        rw [pow_succ', hdy_eq] at hlt; exact hlt
      have hret : B.x i.1 ∉ SCTransport.Hset G d Kt (1 / (r : ℝ)) A := by
        have := (hOK.1 i.1 i.2).2.2.2.2
        unfold SCCutsPre.Retained at this
        rwa [hdy i.1 hi] at this
      exact mem_filter.2 ⟨mem_univ _, hlo, hhi, hret⟩
    have hlhs : ∑ i ∈ I', ∑ y, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| * |v y| =
        ∑ i ∈ SCCutsPre.grp G d Kt A F r, ∑ y,
          |ur i| * SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) F i y σ * |v y| := by
      have hfilt : ∑ i ∈ SCCutsPre.grp G d Kt A F r, ∑ y,
            |ur i| * SCCutsPre.Gam d (SCProb.hcMu G (fun _ => lamc d)) F i y σ * |v y| =
          ∑ i ∈ (SCCutsPre.grp G d Kt A F r).filter (fun i : ↥J => i.1 ∈ I'), ∑ y,
            |u i.1| *
              |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i.1) (B.x i.1) (B.s i.1)) y σ| *
              |v y| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 ∈ I'
        · rw [if_pos hi]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [ur, if_pos hi, hGam]
        · rw [if_neg hi]
          exact Finset.sum_eq_zero fun y _ => by simp [ur, hi]
      rw [hfilt]
      refine (Finset.sum_bij (fun (i : ↥J) _ => i.1) ?_ ?_ ?_ ?_).symm
      · intro i hi; exact (mem_filter.1 hi).2
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        have hiJ : i ∈ J := (mem_filter.1 (hsub hi)).1
        exact ⟨⟨i, hiJ⟩, mem_filter.2 ⟨hmem_grp ⟨i, hiJ⟩ hi, hi⟩, rfl⟩
      · intro i _; rfl
    have hnorm : ∑ i ∈ SCCutsPre.grp G d Kt A F r, ur i ^ 2 ≤ ∑ i ∈ IR, u i ^ 2 := by
      have heq : ∑ i ∈ SCCutsPre.grp G d Kt A F r, ur i ^ 2 = ∑ i ∈ I', u i ^ 2 := by
        have h1 : ∑ i ∈ SCCutsPre.grp G d Kt A F r, ur i ^ 2 =
            ∑ i ∈ (SCCutsPre.grp G d Kt A F r).filter (fun i : ↥J => i.1 ∈ I'), u i.1 ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.1 ∈ I'
          · simp [ur, hi]
          · simp [ur, hi]
        rw [h1]
        refine Finset.sum_bij (fun (i : ↥J) _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact (mem_filter.1 hi).2
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi
          have hiJ : i ∈ J := (mem_filter.1 (hsub hi)).1
          exact ⟨⟨i, hiJ⟩, mem_filter.2 ⟨hmem_grp ⟨i, hiJ⟩ hi, hi⟩, rfl⟩
        · intro i _; rfl
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hbd := HN V G hdeg A (fun _ => lamc d) hLamOK ↥J F hRows r hr σ ur v
    rw [hlhs]
    refine hbd.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (by positivity)) (Real.sqrt_nonneg _)
  have hcov : IR = I₀ ∪ I₁ := by
    ext i
    simp only [hI0_def, hI1_def, mem_union, mem_filter]
    constructor
    · intro hi
      have ⟨hge, hlt⟩ := (mem_filter.1 hi).2
      have hge_k : k ≤ Nat.log 2 (B.s i) :=
        Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
      have hlt_k2 : Nat.log 2 (B.s i) < k + 2 := by
        refine Nat.log_lt_of_lt_pow (by omega) ?_
        have : 2 ^ (k + 2) = 2 * R₁ := by rw [hR1_def, pow_succ']
        omega
      have hcases : Nat.log 2 (B.s i) = k ∨ Nat.log 2 (B.s i) = k + 1 := by omega
      rcases hcases with h | h
      · exact Or.inl ⟨hi, by unfold SCCutsPre.dyScale; rw [h]⟩
      · exact Or.inr ⟨hi, by unfold SCCutsPre.dyScale; rw [h]⟩
    · rintro (⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi
  have hdisj : Disjoint I₀ I₁ := Finset.disjoint_left.2 fun i h0 h1 => by
    have e0 := (mem_filter.1 h0).2
    have e1 := (mem_filter.1 h1).2
    omega
  have hS0 := hpart R₀ hR0_pos I₀ (filter_subset _ _) (fun i hi => (mem_filter.1 hi).2)
  have hS1 := hpart R₁ hR1_pos I₁ (filter_subset _ _) (fun i hi => (mem_filter.1 hi).2)
  have hR_pos : (0 : ℝ) < Real.sqrt R := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < R))
  have hR0_rpos : (0 : ℝ) < Real.sqrt R₀ := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < R₀))
  have hR1_rpos : (0 : ℝ) < Real.sqrt R₁ := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < R₁))
  have hinv0 : C₀ / Real.sqrt R₀ ≤ 2 * C₀ / Real.sqrt R := by
    have hle : Real.sqrt R ≤ 2 * Real.sqrt R₀ := by
      have h1 : (R : ℝ) ≤ 4 * (R₀ : ℝ) := by exact_mod_cast (by omega : R ≤ 4 * R₀)
      calc Real.sqrt R ≤ Real.sqrt (4 * (R₀ : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt R₀ := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt R₀ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [div_le_div_iff₀ hR0_rpos hR_pos]
    nlinarith
  have hinv1 : C₀ / Real.sqrt R₁ ≤ C₀ / Real.sqrt R := by
    have hle : Real.sqrt R ≤ Real.sqrt R₁ :=
      Real.sqrt_le_sqrt (by exact_mod_cast hR_lt.le)
    rw [div_le_div_iff₀ hR1_rpos hR_pos]
    nlinarith
  have hU := Real.sqrt_nonneg (∑ i ∈ IR, u i ^ 2)
  have hV := Real.sqrt_nonneg (∑ y, v y ^ 2)
  calc ∑ i ∈ IR, ∑ y, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| * |v y|
      = (∑ i ∈ I₀, ∑ y, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| * |v y|) +
        (∑ i ∈ I₁, ∑ y, |u i| *
          |SCCutsPre.flipDiff (SCCutsPre.muC G d) (M0 G d (B.a i) (B.x i) (B.s i)) y σ| * |v y|) := by
          rw [hcov, Finset.sum_union hdisj]
    _ ≤ C₀ / Real.sqrt R₀ * Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) +
        C₀ / Real.sqrt R₁ * Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) :=
          add_le_add hS0 hS1
    _ = (C₀ / Real.sqrt R₀ + C₀ / Real.sqrt R₁) *
          Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) := by ring
    _ ≤ (2 * C₀ / Real.sqrt R + C₀ / Real.sqrt R) *
          Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add hinv0 hinv1) hU) hV
    _ = 3 * C₀ / Real.sqrt R *
          Real.sqrt (∑ i ∈ IR, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) := by ring

/-- The proof has the verbatim frozen type of `N.p9_ball`. -/
example {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d) (hM : SCCutsPre.CutMarkovStmt d) :
    P9BallStmt d = type_of% (p9_ball_proof hd hN hM) := rfl

end CritFPTAS.SCCutsSparse.N
