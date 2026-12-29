import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCObsN_o4_q

/-!
# SIB-MAJ node `arm_prefix` ([ARM-PREFIX]): proof

Frozen statement: `SCClkSibMajNodes.lean:78` (`N.arm_prefix`), conclusion `ArmPrefixStmt d` (`SCClkSibMajDefs.lean:1914`); sources: `paper/parts/pathpairs.tex:106-181`, `proof/clocks.md:382-405`.
Reused: `armRedT_fst`, `armWt_nonneg`, `rdOrd_isSlotOrder`, `rdM_valid`, `rd_gridT_nonneg`, `SCClock.ClockData.recordProb_nonneg`, `SCClock.ClockData.mem_avail`, `SCObs.N.o4_q_minkowski`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Stack invariants of `redStepT`, `armTagSeq`, and `armRedT` -/

section stack

variable {V : Type} [DecidableEq V]

private lemma redStepT_getLast (w : List (V × ℕ)) (y a : V × ℕ) (h : w.getLast? = some a) :
    (redStepT w y).getLast? = some a := by
  match w, h with
  | [], h => simp at h
  | [b], h => simpa [redStepT] using h
  | b :: u :: rest, h =>
    simp only [redStepT]
    split_ifs
    · simpa [List.getLast?_cons_cons] using h
    · simpa [List.getLast?_cons_cons] using h

private lemma foldl_redStepT_getLast : ∀ (L w : List (V × ℕ)) (a : V × ℕ),
    w.getLast? = some a → (L.foldl redStepT w).getLast? = some a
  | [], _, _, h => h
  | y :: L, w, a, h => foldl_redStepT_getLast L (redStepT w y) a (redStepT_getLast w y a h)

private lemma armRedT_getLast (x : V) (ps : List (List (Finset V × V))) :
    (armRedT x ps).getLast? = some (x, 0) :=
  foldl_redStepT_getLast (armTagSeq 0 ps) [(x, 0)] (x, 0) rfl

private lemma redStepT_dropLast_mem {w : List (V × ℕ)} {y : V × ℕ} {P : V × ℕ → Prop}
    (hw : ∀ e ∈ w.dropLast, P e) (hy : P y) :
    ∀ e ∈ (redStepT w y).dropLast, P e := by
  match w with
  | [] => simp [redStepT]
  | [b] =>
    intro e he
    simp only [redStepT, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b []),
      List.dropLast_singleton, List.mem_singleton] at he
    exact he ▸ hy
  | b :: u :: rest =>
    simp only [redStepT]
    split_ifs
    · intro e he
      exact hw e (by simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u rest)]; exact List.mem_cons_of_mem b he)
    · intro e he
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b (u :: rest)), List.mem_cons] at he
      rcases he with rfl | he
      · exact hy
      · exact hw e he

private lemma foldl_redStepT_dropLast_mem {P : V × ℕ → Prop} :
    ∀ (L w : List (V × ℕ)), (∀ e ∈ w.dropLast, P e) → (∀ e ∈ L, P e) →
      ∀ e ∈ (L.foldl redStepT w).dropLast, P e
  | [], _, hw, _ => hw
  | y :: L, w, hw, hL =>
    foldl_redStepT_dropLast_mem L (redStepT w y)
      (redStepT_dropLast_mem hw (hL y List.mem_cons_self))
      (fun e he => hL e (List.mem_cons_of_mem y he))

private lemma redStepT_pairwise {w : List (V × ℕ)} {y : V × ℕ}
    (hw : (w.map Prod.snd).Pairwise (· ≥ ·)) (hle : ∀ a ∈ w, a.2 ≤ y.2) :
    ((redStepT w y).map Prod.snd).Pairwise (· ≥ ·) ∧
      ∀ a ∈ redStepT w y, a.2 ≤ y.2 := by
  match w with
  | [] => simp [redStepT]
  | [b] =>
    refine ⟨?_, fun a ha => ?_⟩
    · simp [redStepT, hle b List.mem_cons_self]
    · simp only [redStepT, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | h
      · exact le_rfl
      · exact h ▸ hle b List.mem_cons_self
  | b :: u :: rest =>
    simp only [redStepT]
    split_ifs
    · refine ⟨(List.pairwise_cons.mp hw).2, fun a ha => hle a (List.mem_cons_of_mem b ha)⟩
    · refine ⟨?_, fun a ha => ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun t ht => ?_, hw⟩
        rw [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hle a ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact hle a ha

private lemma foldl_redStepT_pairwise : ∀ (L w : List (V × ℕ)),
    (w.map Prod.snd).Pairwise (· ≥ ·) →
    (L.map Prod.snd).Pairwise (· ≤ ·) →
    (∀ a ∈ w, ∀ b ∈ L, a.2 ≤ b.2) →
    ((L.foldl redStepT w).map Prod.snd).Pairwise (· ≥ ·)
  | [], _, hw, _, _ => hw
  | y :: L, w, hw, hL, hle => by
    rw [List.map_cons, List.pairwise_cons] at hL
    have ⟨hw', hmax⟩ := redStepT_pairwise hw (fun a ha => hle a ha y List.mem_cons_self)
    refine foldl_redStepT_pairwise L (redStepT w y) hw' hL.2 (fun a ha b hb => ?_)
    have hyb : y.2 ≤ b.2 := hL.1 b.2 (List.mem_map_of_mem hb)
    exact (hmax a ha).trans hyb

private lemma redStepT_countP_le (p : V × ℕ → Bool) (w : List (V × ℕ)) (y : V × ℕ) :
    (redStepT w y).countP p ≤ w.countP p + if p y then 1 else 0 := by
  match w with
  | [] => simp [redStepT]
  | [b] => simp only [redStepT, List.countP_cons, List.countP_nil]; split_ifs <;> omega
  | b :: u :: rest =>
    simp only [redStepT]
    by_cases h : y.1 = u.1
    · simp only [h, ↓reduceIte, List.countP_cons]; split_ifs <;> omega
    · simp only [h, ↓reduceIte, List.countP_cons]; split_ifs <;> omega

private lemma foldl_redStepT_countP_le (p : V × ℕ → Bool) : ∀ (L w : List (V × ℕ)),
    (L.foldl redStepT w).countP p ≤ w.countP p + L.countP p
  | [], _ => by simp
  | y :: L, w => by
    have h1 := foldl_redStepT_countP_le p L (redStepT w y)
    have h2 := redStepT_countP_le p w y
    simp only [List.foldl_cons, List.countP_cons]
    split_ifs at h2 ⊢ <;> omega

private lemma redStepT_length_le (w : List (V × ℕ)) (y : V × ℕ) :
    (redStepT w y).length ≤ w.length + 1 := by
  match w with
  | [] => simp [redStepT]
  | [_] => simp [redStepT]
  | _ :: _ :: _ => simp only [redStepT]; split_ifs <;> simp

private lemma foldl_redStepT_length_le : ∀ (L w : List (V × ℕ)),
    (L.foldl redStepT w).length ≤ w.length + L.length
  | [], _ => by simp
  | y :: L, w => by
    have h1 := foldl_redStepT_length_le L (redStepT w y)
    have h2 := redStepT_length_le w y
    simp only [List.foldl_cons, List.length_cons]
    omega

private lemma armTagSeq_mem_bounds : ∀ (q₀ : ℕ) (ps : List (List (Finset V × V))) (e : V × ℕ),
    e ∈ armTagSeq q₀ ps → q₀ + 1 ≤ e.2 ∧ e.2 ≤ q₀ + ps.length
  | _, [], _, h => by simp [armTagSeq] at h
  | q₀, Γ :: ps, e, h => by
    simp only [armTagSeq, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, -, rfl⟩ | h
    · simp
    · have ih := armTagSeq_mem_bounds (q₀ + 1) ps e h
      simp only [List.length_cons]; omega

private lemma armTagSeq_pairwise : ∀ (q₀ : ℕ) (ps : List (List (Finset V × V))),
    ((armTagSeq q₀ ps).map Prod.snd).Pairwise (· ≤ ·)
  | _, [] => by simp [armTagSeq]
  | q₀, Γ :: ps => by
    simp only [armTagSeq, List.map_append, List.map_map, List.pairwise_append]
    refine ⟨?_, armTagSeq_pairwise (q₀ + 1) ps, fun a ha b hb => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => le_rfl)
    · rw [List.mem_map] at ha hb
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨e, he, rfl⟩ := hb
      have := (armTagSeq_mem_bounds (q₀ + 1) ps e he).1
      dsimp; omega

private lemma armTagSeq_length : ∀ (q₀ : ℕ) (ps : List (List (Finset V × V))),
    (armTagSeq q₀ ps).length = (ps.map List.length).sum
  | _, [] => rfl
  | q₀, Γ :: ps => by
    simp [armTagSeq, armTagSeq_length (q₀ + 1) ps]

private lemma armTagSeq_countP_lt (q₀ : ℕ) (ps : List (List (Finset V × V))) (t : ℕ)
    (ht : t < q₀ + 1) : (armTagSeq q₀ ps).countP (fun e => decide (e.2 = t)) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  have := (armTagSeq_mem_bounds q₀ ps e he).1
  simp only [decide_eq_true_eq]; omega

private lemma armTagSeq_countP : ∀ (q₀ : ℕ) (ps : List (List (Finset V × V))) (q : ℕ),
    (hq : q < ps.length) →
      (armTagSeq q₀ ps).countP (fun e => decide (e.2 = q₀ + q + 1)) = ps[q].length
  | _, [], _, hq => by simp at hq
  | q₀, Γ :: ps, 0, _ => by
    simp only [armTagSeq, List.countP_append, List.countP_map, Nat.add_zero]
    have h1 : (Γ.countP ((fun e : V × ℕ => decide (e.2 = q₀ + 1)) ∘ fun e => (e.2, q₀ + 1))) =
        Γ.length := by
      rw [List.countP_eq_length]
      intro a _; simp
    have h2 : (armTagSeq (q₀ + 1) ps).countP (fun e => decide (e.2 = q₀ + 1)) = 0 :=
      armTagSeq_countP_lt (q₀ + 1) ps (q₀ + 1) (by omega)
    simp [h1, h2]
  | q₀, Γ :: ps, q + 1, hq => by
    simp only [armTagSeq, List.countP_append, List.countP_map]
    have h1 : (Γ.countP ((fun e : V × ℕ => decide (e.2 = q₀ + (q + 1) + 1)) ∘
        fun e => (e.2, q₀ + 1))) = 0 := by
      rw [List.countP_eq_zero]
      intro a _; simp only [Function.comp_apply, decide_eq_true_eq]; omega
    have hq' : q < ps.length := by simpa using hq
    have h2 := armTagSeq_countP (q₀ + 1) ps q hq'
    have heq : q₀ + (q + 1) + 1 = (q₀ + 1) + q + 1 := by omega
    rw [h1, Nat.zero_add, heq, h2]
    rfl

private lemma armRedT_dropLast_bounds (x : V) (ps : List (List (Finset V × V))) :
    ∀ e ∈ (armRedT x ps).dropLast, 1 ≤ e.2 ∧ e.2 ≤ ps.length :=
  foldl_redStepT_dropLast_mem (armTagSeq 0 ps) [(x, 0)]
    (by simp) (fun e he => by simpa using armTagSeq_mem_bounds 0 ps e he)

private lemma armRedT_pairwise (x : V) (ps : List (List (Finset V × V))) :
    ((armRedT x ps).map Prod.snd).Pairwise (· ≥ ·) :=
  foldl_redStepT_pairwise (armTagSeq 0 ps) [(x, 0)] (by simp) (armTagSeq_pairwise 0 ps)
    (fun a ha b hb => by
      simp only [List.mem_singleton] at ha
      subst ha
      have := (armTagSeq_mem_bounds 0 ps b hb).1
      omega)

private lemma armRedT_countP_le (x : V) (ps : List (List (Finset V × V))) (q : ℕ)
    (hq : q < ps.length) :
    (armRedT x ps).countP (fun e => decide (e.2 = q + 1)) ≤ ps[q].length := by
  have h := foldl_redStepT_countP_le (fun e : V × ℕ => decide (e.2 = q + 1))
    (armTagSeq 0 ps) [(x, 0)]
  have h0 : ([(x, 0)] : List (V × ℕ)).countP (fun e => decide (e.2 = q + 1)) = 0 := by simp
  have h1 := armTagSeq_countP 0 ps q hq
  simp only [Nat.zero_add] at h1
  unfold armRedT
  omega

private lemma armRedT_length_le (x : V) (ps : List (List (Finset V × V))) :
    (armRedT x ps).length ≤ 1 + (ps.map List.length).sum := by
  have h := foldl_redStepT_length_le (armTagSeq 0 ps) [(x, 0)]
  rw [armTagSeq_length] at h
  simpa [armRedT] using h

end stack

/-! ## §2. `armPaths` walk properties and `RetOK` -/

section retok

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma opathsN_chain_and_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} (z : V) :
    ∀ (n : ℕ) (R : Finset V) (x₀ : V) (Γ : List (Finset V × V)),
      R ⊆ T → x₀ ∈ R → Γ ∈ SCGen.opathsN ord n R x₀ z →
        (∀ y ∈ x₀ :: Γ.map Prod.snd, y ∈ T) ∧
          (x₀ :: Γ.map Prod.snd).IsChain (restr G T).Adj ∧
          pieceEnd x₀ Γ = z
  | 0, _, _, _, _, _, h => by simp [SCGen.opathsN] at h
  | n + 1, R, x₀, Γ, hRT, hx₀, h => by
    change Γ ∈ (if x₀ = z then [[]] else (SCGen.kids (R.erase x₀) (ord R x₀)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    by_cases hxz : x₀ = z
    · subst hxz
      rw [if_pos rfl, List.mem_singleton] at h
      subst h
      exact ⟨fun y hy => by simp only [List.map_nil, List.mem_singleton] at hy; exact hy ▸ hRT hx₀,
        List.isChain_singleton x₀, rfl⟩
    · rw [if_neg hxz, List.mem_flatMap] at h
      obtain ⟨p, hp, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      have hpk := SCGen.mem_kids hp
      have hpR : p.1 ⊆ R := hpk.1.trans (erase_subset x₀ R)
      have hp2 : p.2 ∈ R ∧ p.2 ≠ x₀ ∧ G.Adj x₀ p.2 := ((hord R x₀).2 p.2).1 hpk.2
      have hpp : p.2 ∈ p.1 := by
        refine SCGen.kids_root_mem (fun y hy => ?_) (hord R x₀).1 hp
        rw [(hord R x₀).2] at hy
        exact mem_erase.2 ⟨hy.2.1, hy.1⟩
      obtain ⟨hmem, hch, hend⟩ :=
        opathsN_chain_and_mem hord z n p.1 p.2 γ (hpR.trans hRT) hpp hγ
      have hadj : (restr G T).Adj x₀ p.2 := ⟨hp2.2.2, hRT hx₀, hRT hp2.1⟩
      refine ⟨fun y hy => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hRT hx₀
        · exact hmem y hy
      · rw [List.map_cons, List.isChain_cons_cons]
        exact ⟨hadj, hch⟩
      · unfold pieceEnd at hend ⊢
        simp only [List.map_cons, List.getLastD_cons]
        exact hend

private lemma isChain_append_pieceEnd {R : V → V → Prop} :
    ∀ (x₀ : V) (l₁ l₂ : List V),
      (x₀ :: l₁).IsChain R → (l₁.getLastD x₀ :: l₂).IsChain R → (x₀ :: (l₁ ++ l₂)).IsChain R
  | x₀, [], l₂, _, h2 => by simpa using h2
  | x₀, a :: l₁, l₂, h1, h2 => by
    rw [List.isChain_cons_cons] at h1
    simp only [List.cons_append, List.isChain_cons_cons]
    refine ⟨h1.1, isChain_append_pieceEnd a l₁ l₂ h1.2 ?_⟩
    cases l₁ with
    | nil => simpa [List.getLastD] using h2
    | cons b t => simpa [List.getLastD] using h2

private lemma armPaths_props {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} :
    ∀ (L : List (DescCfg V × ℕ)), L ≠ [] →
      (∀ q ∈ L, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) →
      ∀ (x z : V) (ps : List (List (Finset V × V))), ps ∈ armPaths L x z →
        ps.map List.length = L.map Prod.snd ∧
        (∀ y ∈ armVerts x ps, y ∈ T) ∧
        (armVerts x ps).IsChain (restr G T).Adj
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [q], _, hL, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hx
    · rw [List.mem_flatMap] at hps
      obtain ⟨y, -, hy⟩ := hps
      rw [List.mem_flatMap] at hy
      obtain ⟨Γ, hΓ, hrest⟩ := hy
      rw [List.mem_filter] at hΓ
      rw [List.mem_map] at hrest
      obtain ⟨ps', hps', rfl⟩ := hrest
      split_ifs at hps' with hyz
      · subst hyz
        rw [List.mem_singleton] at hps'
        subst hps'
        obtain ⟨hqT, hqo⟩ := hL q List.mem_cons_self
        obtain ⟨hmem, hch, -⟩ := opathsN_chain_and_mem hqo y _ q.1.T x Γ hqT hx hΓ.1
        have hlen : Γ.length = q.2 := by simpa using hΓ.2
        refine ⟨by simp [hlen], ?_, ?_⟩
        · simpa [armVerts] using hmem
        · simpa [armVerts] using hch
      · simp at hps'
    · simp at hps
  | q₁ :: q₂ :: L, _, hL, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hx
    · rw [List.mem_flatMap] at hps
      obtain ⟨y, -, hy⟩ := hps
      rw [List.mem_flatMap] at hy
      obtain ⟨Γ, hΓ, hrest⟩ := hy
      rw [List.mem_filter] at hΓ
      rw [List.mem_map] at hrest
      obtain ⟨ps', hps', rfl⟩ := hrest
      obtain ⟨hqT, hqo⟩ := hL q₁ List.mem_cons_self
      obtain ⟨hmem₁, hch₁, hend₁⟩ := opathsN_chain_and_mem hqo y _ q₁.1.T x Γ hqT hx hΓ.1
      obtain ⟨hlens₂, hmem₂, hch₂⟩ := armPaths_props (q₂ :: L) (List.cons_ne_nil _ _)
        (fun q hq => hL q (List.mem_cons_of_mem q₁ hq)) y z ps' hps'
      have hlen₁ : Γ.length = q₁.2 := by simpa using hΓ.2
      refine ⟨by simp [hlen₁, hlens₂], ?_, ?_⟩
      · intro v hv
        simp only [armVerts, List.flatMap_cons, List.mem_cons, List.mem_append] at hv
        rcases hv with h | hv | hv
        · exact h ▸ hmem₁ x List.mem_cons_self
        · exact hmem₁ v (List.mem_cons_of_mem x hv)
        · exact hmem₂ v (List.mem_cons_of_mem y hv)
      · simp only [armVerts, List.flatMap_cons]
        refine isChain_append_pieceEnd x (Γ.map Prod.snd) _ hch₁ ?_
        unfold pieceEnd at hend₁
        rw [hend₁]
        exact hch₂
    · simp at hps

private lemma redStep_head (w : List V) (y : V) : (redStep w y).head? = some y := by
  match w with
  | [] => rfl
  | [_] => rfl
  | _ :: u :: _ => simp only [redStep]; split_ifs with h <;> simp [h]

private lemma redStep_mem {w : List V} {y v : V} (h : v ∈ redStep w y) : v = y ∨ v ∈ w := by
  match w with
  | [] => simpa [redStep] using h
  | [a] => simpa [redStep] using h
  | a :: u :: rest =>
    simp only [redStep] at h
    split_ifs at h
    · exact Or.inr (List.mem_cons_of_mem a h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h

private lemma foldl_redStep_mem : ∀ (q w : List V) {v : V}, v ∈ q.foldl redStep w → v ∈ w ∨ v ∈ q
  | [], _, _, h => Or.inl h
  | y :: q, w, v, h => by
    rcases foldl_redStep_mem q (redStep w y) h with h' | h'
    · rcases redStep_mem h' with rfl | hw
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hw
    · exact Or.inr (List.mem_cons_of_mem y h')

private lemma redStep_chain {R : V → V → Prop} (hsym : ∀ a b, R a b → R b a)
    {w : List V} {a y : V} (hh : w.head? = some a) (hc : w.IsChain R) (hay : R a y) :
    (redStep w y).IsChain R := by
  match w, hh with
  | [], hh => simp at hh
  | [b], hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp [redStep, hsym _ _ hay]
  | b :: u :: rest, hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [redStep]
    split_ifs
    · exact (List.isChain_cons_cons.mp hc).2
    · rw [List.isChain_cons_cons]
      exact ⟨hsym _ _ hay, hc⟩

private lemma foldl_redStep_chain {R : V → V → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ (q w : List V) (a : V), w.head? = some a → w.IsChain R → (a :: q).IsChain R →
      (q.foldl redStep w).IsChain R
  | [], _, _, _, hw, _ => hw
  | y :: q, w, a, hh, hw, hq => by
    rw [List.isChain_cons_cons] at hq
    exact foldl_redStep_chain hsym q (redStep w y) y (redStep_head w y)
      (redStep_chain hsym hh hw hq.1) hq.2

private lemma armChain_props {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V}
    {b : V → ℝ} {δ : ℝ} {j : ℕ} {σ : List (ℕ × ℕ)} {r : List (Finset V)} {m : ℕ} :
    ∀ q ∈ armChain G T b δ j σ r m, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord ∧ q.1.b = b := by
  intro q hq
  unfold armChain rdnLCh at hq
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with ⟨s, -, rfl⟩ | rfl
  · refine ⟨fun v hv => (SCClock.ClockData.mem_avail.mp hv).1, rdOrd_isSlotOrder G, rfl⟩
  · refine ⟨fun v hv => (SCClock.ClockData.mem_avail.mp hv).1, rdOrd_isSlotOrder G, rfl⟩

private lemma armRedT_retOK {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V}
    {b : V → ℝ} {δ : ℝ} {d j C₁ D D' : ℕ} {σ : List (ℕ × ℕ)} {r : List (Finset V)}
    {m S : ℕ} (hS : armLen σ m ≤ S) {i x z : V} {ps : List (List (Finset V × V))}
    (hps : ps ∈ armPaths (armChain G T b δ j σ r m) x z)
    (hgood : ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps) :
    RetOK G T d i S D D' C₁ σ x (armRedT x ps) ∧
      retMain σ (armRedT x ps) ≤ m ∧
      (∀ q : Fin σ.length,
        (armRedT x ps).countP (fun e => decide (e.2 = q.1 + 1)) ≤ σ[q.1].2) := by
  have hne : armChain G T b δ j σ r m ≠ [] := by unfold armChain; simp
  obtain ⟨hlens, hmem, hchain⟩ := armPaths_props (armChain G T b δ j σ r m) hne
    (fun q hq => ⟨(armChain_props q hq).1, (armChain_props q hq).2.1⟩) x z ps hps
  have hmapL : (armChain G T b δ j σ r m).map Prod.snd = σ.map Prod.snd ++ [m] := by
    simp [armChain, rdnLCh]
  rw [hmapL] at hlens
  have hps_len : ps.length = σ.length + 1 := by
    have := congrArg List.length hlens
    simp at this
    exact this
  have hsum : (ps.map List.length).sum = (σ.map Prod.snd).sum + m := by
    rw [hlens]; simp
  have hfst : (armRedT x ps).map Prod.fst = redPath (armVerts x ps) := armRedT_fst x ps
  refine ⟨⟨armRedT_getLast x ps, ?_, armRedT_pairwise x ps, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    have := armRedT_dropLast_bounds x ps e he
    omega
  · rw [hfst]
    have h := hgood.2 (armVerts x ps).length (by simp [armVerts]) le_rfl
    simpa [List.take_length] using h
  · rw [hfst]
    exact foldl_redStep_chain (fun a b h => h.symm) _ [x] x rfl (List.isChain_singleton x) hchain
  · rw [List.length_map]
    have h1 := armRedT_length_le x ps
    rw [hsum] at h1
    unfold armLen at hS
    omega
  · rw [hfst]
    intro y hy
    rcases foldl_redStep_mem _ [x] hy with h | h
    · simp only [List.mem_singleton] at h
      exact h ▸ hmem x List.mem_cons_self
    · exact hmem y (List.mem_cons_of_mem x h)
  · unfold retMain
    rw [← List.countP_eq_length_filter]
    have hq : σ.length < ps.length := by omega
    have hc := armRedT_countP_le x ps σ.length hq
    have hget : ps[σ.length].length = m := by
      have := congrArg (fun l : List ℕ => l[σ.length]?) hlens
      simp only [List.getElem?_map, List.getElem?_eq_getElem hq, Option.map_some] at this
      rw [List.getElem?_append_right (by simp)] at this
      simpa using this
    omega
  · intro q
    have hq : q.1 < ps.length := by omega
    have hc := armRedT_countP_le x ps q.1 hq
    have hget : ps[q.1].length = σ[q.1].2 := by
      have := congrArg (fun l : List ℕ => l[q.1]?) hlens
      simp only [List.getElem?_map, List.getElem?_eq_getElem hq, Option.map_some] at this
      rw [List.getElem?_append_left (by simp)] at this
      simp only [List.getElem?_map, List.getElem?_eq_getElem q.2, Option.map_some,
        Option.some.injEq] at this
      exact this
    omega

end retok

/-! ## §3. Canonical enumeration of tagged reduced paths and sum partition -/

section enum

variable {V : Type} [DecidableEq V]

private lemma split_head_eq (m : ℕ) : ∀ l : List ℕ,
    ∃ n l₂, l = List.replicate n m ++ l₂ ∧ ∀ b rest, l₂ = b :: rest → b ≠ m
  | [] => ⟨0, [], rfl, fun _ _ h => by simp at h⟩
  | a :: l =>
    if h : a = m then
      let ⟨n, l₂, hl, hne⟩ := split_head_eq m l
      ⟨n + 1, l₂, by simp [h, hl, List.replicate_succ], hne⟩
    else
      ⟨0, a :: l, rfl, fun _ _ heq => by cases heq; exact h⟩

private lemma desc_list_eq_flatMap_replicate : ∀ (K : ℕ) (l : List ℕ),
    l.Pairwise (· ≥ ·) → (∀ a ∈ l, 1 ≤ a ∧ a ≤ K) →
      l = (List.range K).reverse.flatMap (fun q => List.replicate (l.count (q + 1)) (q + 1))
  | 0, l, _, hmem => by
    cases l with
    | nil => simp
    | cons a _ =>
      have := hmem a List.mem_cons_self
      omega
  | K + 1, l, hpw, hmem => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    obtain ⟨n, l₂, hsplit, hne⟩ := split_head_eq (K + 1) l
    have hl₂_pw : l₂.Pairwise (· ≥ ·) := by
      rw [hsplit, List.pairwise_append] at hpw
      exact hpw.2.1
    have hl₂_mem : ∀ a ∈ l₂, 1 ≤ a ∧ a ≤ K := by
      cases hl₂ : l₂ with
      | nil => intro a ha; simp at ha
      | cons b rest =>
        have hb_ne : b ≠ K + 1 := hne b rest hl₂
        have hb_bnd : 1 ≤ b ∧ b ≤ K + 1 := hmem b (by rw [hsplit, hl₂]; simp)
        rw [hl₂, List.pairwise_cons] at hl₂_pw
        intro a ha
        have ha_bnd : 1 ≤ a ∧ a ≤ K + 1 :=
          hmem a (by rw [hsplit, hl₂]; exact List.mem_append_right _ ha)
        rcases List.mem_cons.mp ha with rfl | ha'
        · omega
        · have := hl₂_pw.1 a ha'
          omega
    have hcnt_top : l.count (K + 1) = n := by
      rw [hsplit, List.count_append, List.count_replicate_self]
      have h0 : l₂.count (K + 1) = 0 := List.count_eq_zero.mpr fun h => by
        have := (hl₂_mem (K + 1) h).2; omega
      omega
    have hcnt_low : ∀ q ∈ (List.range K).reverse, l.count (q + 1) = l₂.count (q + 1) := by
      intro q hq
      rw [List.mem_reverse, List.mem_range] at hq
      rw [hsplit, List.count_append]
      have h0 : (List.replicate n (K + 1)).count (q + 1) = 0 := List.count_eq_zero.mpr fun h => by
        have := (List.mem_replicate.mp h).2; omega
      omega
    have ih := desc_list_eq_flatMap_replicate K l₂ hl₂_pw hl₂_mem
    calc l = List.replicate n (K + 1) ++ l₂ := hsplit
      _ = List.replicate (l.count (K + 1)) (K + 1) ++
            (List.range K).reverse.flatMap (fun q => List.replicate (l₂.count (q + 1)) (q + 1)) := by
          rw [hcnt_top, ← ih]
      _ = List.replicate (l.count (K + 1)) (K + 1) ++
            (List.range K).reverse.flatMap (fun q => List.replicate (l.count (q + 1)) (q + 1)) := by
          congr 1
          exact List.flatMap_congr fun q hq => by rw [hcnt_low q hq]

private abbrev TagIdx (σ : List (ℕ × ℕ)) : Type :=
  (q : Fin σ.length) → Fin (σ[q.1].2 + 1)

private def mkTags (σ : List (ℕ × ℕ)) (h : ℕ) (c : TagIdx σ) : List ℕ :=
  List.replicate (h - ∑ q : Fin σ.length, (c q : ℕ)) (σ.length + 1) ++
    (List.finRange σ.length).reverse.flatMap (fun q => List.replicate (c q : ℕ) (q.1 + 1)) ++
    [0]

private def mkTagged (σ : List (ℕ × ℕ)) (ρ : List V) (c : TagIdx σ) : List (V × ℕ) :=
  ρ.zip (mkTags σ (ρ.length - 1) c)

private lemma mkTags_length (σ : List (ℕ × ℕ)) (h : ℕ) (c : TagIdx σ)
    (hle : ∑ q : Fin σ.length, (c q : ℕ) ≤ h) :
    (mkTags σ h c).length = h + 1 := by
  unfold mkTags
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_flatMap]
  have hsum : ((List.finRange σ.length).reverse.map (fun q => (c q : ℕ))).sum =
      ∑ q : Fin σ.length, (c q : ℕ) := by
    rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  rw [hsum]
  omega

private lemma mkTagged_map_fst (σ : List (ℕ × ℕ)) (ρ : List V) (hρ : ρ ≠ []) (c : TagIdx σ)
    (hle : ∑ q : Fin σ.length, (c q : ℕ) ≤ ρ.length - 1) :
    (mkTagged σ ρ c).map Prod.fst = ρ := by
  unfold mkTagged
  have hlen : (mkTags σ (ρ.length - 1) c).length = ρ.length := by
    rw [mkTags_length σ (ρ.length - 1) c hle]
    have := List.length_pos_iff.mpr hρ
    omega
  exact List.map_fst_zip (by omega)

private lemma list_zip_map_fst_snd : ∀ (l : List (V × ℕ)),
    (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | (a, b) :: l => by simp [list_zip_map_fst_snd l]

private lemma card_tagIdx (σ : List (ℕ × ℕ)) :
    Fintype.card (TagIdx σ) = (σ.map (fun q => q.2 + 1)).prod := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_def]
  have h : (List.finRange σ.length).map (fun q => σ[q.1].2 + 1) = σ.map (fun q => q.2 + 1) := by
    refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
    simp
  rw [h]

private lemma exists_mkTagged_of_props (σ : List (ℕ × ℕ)) (ρ : List V) (x : V)
    (ρT : List (V × ℕ)) (hfst : ρT.map Prod.fst = ρ)
    (hlast : ρT.getLast? = some (x, 0))
    (hbnd : ∀ e ∈ ρT.dropLast, 1 ≤ e.2 ∧ e.2 ≤ σ.length + 1)
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hcnt : ∀ q : Fin σ.length, ρT.countP (fun e => decide (e.2 = q.1 + 1)) ≤ σ[q.1].2) :
    ∃ c : TagIdx σ, (∑ q : Fin σ.length, (c q : ℕ) ≤ ρ.length - 1) ∧
      mkTagged σ ρ c = ρT := by
  have hne : ρT ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  have hlast_eq : ρT.getLast hne = (x, 0) := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  have hsplit : ρT.dropLast ++ [(x, 0)] = ρT := by
    rw [← hlast_eq]; exact List.dropLast_append_getLast hne
  set l := ρT.dropLast.map Prod.snd
  have hl_split : l ++ [0] = ρT.map Prod.snd := by
    have := congrArg (List.map Prod.snd) hsplit
    simpa [l] using this
  have hl_pw : l.Pairwise (· ≥ ·) := by
    rw [← hl_split, List.pairwise_append] at hpw
    exact hpw.1
  have hl_mem : ∀ a ∈ l, 1 ≤ a ∧ a ≤ σ.length + 1 := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨e, he, rfl⟩ := ha
    exact hbnd e he
  have hl_eq := desc_list_eq_flatMap_replicate (σ.length + 1) l hl_pw hl_mem
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.flatMap_cons] at hl_eq
  have hcnt_eq : ∀ q : Fin σ.length, l.count (q.1 + 1) =
      ρT.countP (fun e => decide (e.2 = q.1 + 1)) := by
    intro q
    have h1 : (ρT.map Prod.snd).count (q.1 + 1) = l.count (q.1 + 1) := by
      rw [← hl_split, List.count_append]
      have : ([0] : List ℕ).count (q.1 + 1) = 0 := by simp
      omega
    rw [← h1, List.count_eq_countP, List.countP_map]
    rfl
  let c : TagIdx σ := fun q => ⟨l.count (q.1 + 1), by
    have := hcnt q; rw [← hcnt_eq q] at this; omega⟩
  have hfin_eq : (List.range σ.length).reverse.flatMap
        (fun q => List.replicate (l.count (q + 1)) (q + 1)) =
      (List.finRange σ.length).reverse.flatMap
        (fun q => List.replicate (c q : ℕ) (q.1 + 1)) := by
    have hr : (List.range σ.length).reverse = (List.finRange σ.length).reverse.map Fin.val := by
      rw [List.map_reverse]
      congr 1
      refine List.ext_getElem (by simp) fun n hn1 hn2 => by simp
    rw [hr, List.flatMap_map]
  rw [hfin_eq] at hl_eq
  have hl_len : l.length = ρ.length - 1 := by
    rw [← hfst, List.length_map]
    simp
  have hlen_eq := congrArg List.length hl_eq
  simp only [List.length_append, List.length_replicate, List.length_flatMap] at hlen_eq
  have hsum : ((List.finRange σ.length).reverse.map (fun q => (c q : ℕ))).sum =
      ∑ q : Fin σ.length, (c q : ℕ) := by
    rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  rw [hsum, hl_len] at hlen_eq
  refine ⟨c, by omega, ?_⟩
  have htop : l.count (σ.length + 1) = ρ.length - 1 - ∑ q : Fin σ.length, (c q : ℕ) := by omega
  have htags : mkTags σ (ρ.length - 1) c = ρT.map Prod.snd := by
    rw [← hl_split]
    unfold mkTags
    rw [← htop, ← hl_eq]
  unfold mkTagged
  rw [htags, ← hfst, list_zip_map_fst_snd]

open Classical in
private lemma list_filter_sum_partition {α β : Type*} (w : α → ℝ) (f : α → β)
    (P : α → Prop) (S : Finset β) :
    ∀ as : List α, (∀ a ∈ as, P a → f a ∈ S) →
      ((as.filter (fun a => P a)).map w).sum =
        ∑ b ∈ S, ((as.filter (fun a => P a ∧ f a = b)).map w).sum
  | [], _ => by simp
  | a :: as, h => by
    have ih := list_filter_sum_partition w f P S as (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hPa : P a
    · have hfa : f a ∈ S := h a List.mem_cons_self hPa
      have hstep : ∀ b ∈ S,
          (((a :: as).filter (fun x => P x ∧ f x = b)).map w).sum =
            (if f a = b then w a else 0) +
              ((as.filter (fun x => P x ∧ f x = b)).map w).sum := by
        intro b _
        by_cases hfb : f a = b
        · simp [hPa, hfb]
        · simp [hPa, hfb]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        Finset.sum_ite_eq S (f a) (fun _ => w a), if_pos hfa, ← ih]
      simp [hPa]
    · have hstep : ∀ b ∈ S,
          (((a :: as).filter (fun x => P x ∧ f x = b)).map w).sum =
            ((as.filter (fun x => P x ∧ f x = b)).map w).sum := by
        intro b _
        have hnp : ¬ (P a ∧ f a = b) := fun hx => hPa hx.1
        simp [hnp]
      rw [Finset.sum_congr rfl hstep, ← ih]
      simp [hPa]

end enum

/-! ## §4. Algebraic helpers and the proof of `arm_prefix_proof` -/

section algebra

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma presY_retList_sq (d : ℕ) (M : SCClock.ClockData V) (i : V)
    (ρT : List (V × ℕ)) (kt : ℕ → ℕ) (r : List (Finset V)) :
    presY d M (retList 1 i ρT) kt r ^ 2 = presY d M (retList 2 i ρT) kt r := by
  unfold presY
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp [retList, presOcc, presK]

private lemma armFac_nonneg {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    0 ≤ armFac C D₁ σ := by
  unfold armFac
  refine mul_nonneg (pow_nonneg hC _) (List.prod_nonneg fun x hx => ?_)
  rw [List.mem_map] at hx
  obtain ⟨q, -, rfl⟩ := hx
  positivity

private lemma armFac_mul_prod (C₁ C₂ : ℝ) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    armFac C₁ D₁ σ * C₂ ^ (σ.length + 1) * (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) =
      armFac (C₁ * C₂) (D₁ + 1) σ := by
  unfold armFac
  have hprod : (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
        (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) =
      (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod := by
    induction σ with
    | nil => simp
    | cons q σ ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc (((q.2 : ℝ) + 1) ^ D₁ * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod) *
              (((q.2 : ℝ) + 1) * (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ))
          = ((q.2 : ℝ) + 1) ^ (D₁ + 1) *
              ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
                (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ)) := by rw [pow_succ]; ring
        _ = ((q.2 : ℝ) + 1) ^ (D₁ + 1) *
              (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod := by rw [ih]
  calc C₁ ^ (σ.length + 1) * (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
          C₂ ^ (σ.length + 1) * (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ)
      = (C₁ * C₂) ^ (σ.length + 1) *
          ((σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod *
            (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ)) := by rw [mul_pow]; ring
    _ = (C₁ * C₂) ^ (σ.length + 1) *
          (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod := by rw [hprod]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_eq hx n, pow_succ]

private lemma armSumK_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (P : List (List (Finset V × V)) → Prop) (L : List (DescCfg V × ℕ))
    (hL : ∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) (x z : V) :
    0 ≤ armSumK G d P L x z := by
  classical
  unfold armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  exact armWt_nonneg G d L hL ps

end algebra

/-- [ARM-PREFIX] pathpairs.tex §`armcancel` (triangle inequality over interval records; the
fixed-length prefix bound of "Stopping at the first violation"). -/
theorem arm_prefix_proof {d : ℕ} (hd : 2 ≤ d) (H_ret : ArmRetStmt d) (H_closed : ArmClosedStmt d) :
    ArmPrefixStmt d := by
  obtain ⟨c_r, hc_r, C₁₀_r, h_ret⟩ := H_ret
  obtain ⟨c_c, D₁_c, hc_c, C₁₀_c, h_closed⟩ := H_closed
  refine ⟨min c_c (c_r / 2), D₁_c + 1, lt_min hc_c (by linarith), max C₁₀_r C₁₀_c, ?_⟩
  intro C₁ hC₁
  obtain ⟨D₀_r, h_ret⟩ := h_ret C₁ (le_of_max_le_left hC₁)
  obtain ⟨D₀_c, h_closed⟩ := h_closed C₁ (le_of_max_le_right hC₁)
  refine ⟨max D₀_r D₀_c, ?_⟩
  intro D hD
  obtain ⟨D'₀_r, h_ret⟩ := h_ret D (le_of_max_le_left hD)
  obtain ⟨D'₀_c, h_closed⟩ := h_closed D (le_of_max_le_right hD)
  refine ⟨max D'₀_r D'₀_c, ?_⟩
  intro D' hD'
  obtain ⟨s₀_r, C_r, hs₀_r, hC_r, h_ret⟩ := h_ret D' (le_of_max_le_left hD')
  obtain ⟨C_c, hC_c, h_closed⟩ := h_closed D' (le_of_max_le_right hD')
  set c := min c_c (c_r / 2)
  set C := C_c * Real.sqrt C_r
  refine ⟨min s₀_r 1, C, lt_min hs₀_r one_pos, mul_nonneg hC_c (Real.sqrt_nonneg _), ?_⟩
  intro δ hδ0 hδs
  have hδr : δ ≤ s₀_r := le_trans hδs (min_le_left _ _)
  have hδ1 : δ ≤ 1 := le_trans hδs (min_le_right _ _)
  intro V _ _ G _ hdeg T b hadm hbpos i
  obtain ⟨j₀_r, h_ret⟩ := h_ret δ hδ0 hδr V G hdeg T b hadm hbpos i
  obtain ⟨j₀_c, h_closed⟩ := h_closed δ hδ0 hδ1 V G hdeg T b hadm hbpos i
  refine ⟨max j₀_r j₀_c, ?_⟩
  intro j hj k hk σ hσ m S hS x z ρ
  have hj_r : j₀_r ≤ j := le_of_max_le_left hj
  have hj_c : j₀_c ≤ j := le_of_max_le_right hj
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hadm.1 v).1
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hP0 : ∀ r, 0 ≤ (rdM G T b δ j).recordProb r := SCClock.ClockData.recordProb_nonneg hM
  have htk0 : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := rd_gridT_nonneg hδ0.le j k
  -- Handle empty `ρ`: no arm has empty reduced path.
  by_cases hρ : ρ = []
  · have hzero : ∀ r ∈ (rdM G T b δ j).recs k,
        armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
            redPath (armVerts x ps) = ρ) (armChain G T b δ j σ r m) x z = 0 := by
      intro r _
      unfold armSumK
      rw [List.filter_eq_nil_iff.mpr, List.map_nil, List.sum_nil]
      intro ps _ h
      have h' := @of_decide_eq_true _ (Classical.propDecidable _) h
      have h1 := armRedT_getLast x ps
      have hne : armRedT x ps ≠ [] := by intro he; rw [he] at h1; simp at h1
      have h2 : (armRedT x ps).map Prod.fst = [] := by rw [armRedT_fst, h'.2, hρ]
      exact hne (List.map_eq_nil_iff.mp h2)
    calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
            armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
              redPath (armVerts x ps) = ρ) (armChain G T b δ j σ r m) x z ^ 2
        = 0 := Finset.sum_eq_zero fun r hr => by rw [hzero r hr]; ring
      _ ≤ _ := sq_nonneg _
  -- Nonempty `ρ`: enumerate valid tagged reduced paths `T_valid` over `ρ`.
  classical
  let IdxLe : Finset (TagIdx σ) :=
    Finset.univ.filter (fun c => ∑ q : Fin σ.length, (c q : ℕ) ≤ ρ.length - 1)
  let T_all : Finset (List (V × ℕ)) := IdxLe.image (mkTagged σ ρ)
  let T_valid : Finset (List (V × ℕ)) :=
    T_all.filter (fun ρT => RetOK G T d i S D D' C₁ σ x ρT ∧ retMain σ ρT ≤ m)
  have hT_card : T_valid.card ≤ (σ.map (fun q => q.2 + 1)).prod := by
    calc T_valid.card ≤ T_all.card := Finset.card_filter_le _ _
      _ ≤ IdxLe.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (TagIdx σ)).card := Finset.card_filter_le _ _
      _ = (σ.map (fun q => q.2 + 1)).prod := by rw [Finset.card_univ, card_tagIdx]
  have hT_fst : ∀ ρT ∈ T_valid, ρT.map Prod.fst = ρ := by
    intro ρT hρT
    have hmem := (Finset.mem_filter.mp hρT).1
    rw [Finset.mem_image] at hmem
    obtain ⟨ct, hct, rfl⟩ := hmem
    exact mkTagged_map_fst σ ρ hρ ct (Finset.mem_filter.mp hct).2
  have hT_len : ∀ ρT ∈ T_valid, ρT.length = ρ.length := fun ρT hρT => by
    have := congrArg List.length (hT_fst ρT hρT)
    simpa using this
  -- Partition `armSumK` across `ρT ∈ T_valid` for each record `r`.
  let F : List (V × ℕ) → List (Finset V) → ℝ := fun ρT r =>
    armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
        armRedT x ps = ρT) (armChain G T b δ j σ r m) x z
  have hpart : ∀ r ∈ (rdM G T b δ j).recs k,
      armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
          redPath (armVerts x ps) = ρ) (armChain G T b δ j σ r m) x z =
        ∑ ρT ∈ T_valid, F ρT r := by
    intro r _
    have hmemT : ∀ ps ∈ armPaths (armChain G T b δ j σ r m) x z,
        (ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧ redPath (armVerts x ps) = ρ) →
          armRedT x ps ∈ T_valid := by
      intro ps hps ⟨hgood, hred⟩
      obtain ⟨hOK, hmain, hcnt⟩ := armRedT_retOK hS hps hgood
      have hfst : (armRedT x ps).map Prod.fst = ρ := by rw [armRedT_fst, hred]
      obtain ⟨ct, hct_le, hct_eq⟩ :=
        exists_mkTagged_of_props σ ρ x (armRedT x ps) hfst hOK.1 hOK.2.1 hOK.2.2.1 hcnt
      refine Finset.mem_filter.mpr ⟨?_, hOK, hmain⟩
      rw [Finset.mem_image]
      exact ⟨ct, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct_le⟩, hct_eq⟩
    unfold armSumK
    rw [list_filter_sum_partition (armWt G d _) (armRedT x) _ T_valid _ hmemT]
    refine Finset.sum_congr rfl fun ρT hρT => ?_
    unfold F armSumK
    congr 2
    refine List.filter_congr fun ps _ => ?_
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨⟨hg, _⟩, heq⟩; exact ⟨hg, heq⟩
    · rintro ⟨hg, heq⟩
      refine ⟨⟨hg, ?_⟩, heq⟩
      rw [← armRedT_fst, heq, hT_fst ρT hρT]
  -- Bound each `ρT ∈ T_valid` in L²(recs k) via `H_closed` and `H_ret`.
  have hS2 : 2 ≤ S := by unfold armLen at hS; omega
  have hsingle : ∀ ρT ∈ T_valid,
      Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * F ρT r ^ 2) ≤
        armFac C D₁_c σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
          ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by
    intro ρT hρT
    obtain ⟨hOK, hmain⟩ := (Finset.mem_filter.mp hρT).2
    set t_k := SCClock.gridT (epsJ δ (j + 1)) k
    set m₁ := retMain σ ρT
    set A := armFac C_c D₁_c σ * Real.exp (-(c_c * t_k * ((m : ℝ) - (m₁ : ℝ)))) *
      ((d : ℝ)⁻¹) ^ (ρ.length - 1)
    have hA0 : 0 ≤ A := by
      refine mul_nonneg (mul_nonneg (armFac_nonneg hC_c D₁_c σ) (Real.exp_pos _).le) (by positivity)
    have hcl : ∀ r ∈ (rdM G T b δ j).recs k,
        F ρT r ^ 2 ≤ A ^ 2 * presY d (rdM G T b δ j) (retList 2 i ρT) (retKt σ k i ρT) r := by
      intro r hr
      have hF0 : 0 ≤ F ρT r :=
        armSumK_nonneg _ _ (fun q hq v => by rw [(armChain_props q hq).2.2]; exact hb0 v) x z
      have h1 := h_closed j hj_c k hk σ hσ m S hS r hr x z ρT
      rw [hT_len ρT hρT] at h1
      have hsq : F ρT r ^ 2 ≤
          (A * presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r) ^ 2 :=
        pow_le_pow_left₀ hF0 h1 2
      rw [mul_pow, presY_retList_sq] at hsq
      exact hsq
    have hret := h_ret j hj_r k hk σ hσ S hS2 x ρT hOK
    have hL2 : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * F ρT r ^ 2 ≤
        A ^ 2 * (C_r ^ (σ.length + 1) * Real.exp (-(c_r * t_k * (m₁ : ℝ)))) := by
      calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * F ρT r ^ 2
          ≤ ∑ r ∈ (rdM G T b δ j).recs k,
              (rdM G T b δ j).recordProb r *
                (A ^ 2 * presY d (rdM G T b δ j) (retList 2 i ρT) (retKt σ k i ρT) r) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hcl r hr) (hP0 r)
        _ = A ^ 2 * ∑ r ∈ (rdM G T b δ j).recs k,
              (rdM G T b δ j).recordProb r *
                presY d (rdM G T b δ j) (retList 2 i ρT) (retKt σ k i ρT) r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ A ^ 2 * (C_r ^ (σ.length + 1) * Real.exp (-(c_r * t_k * (m₁ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hret (sq_nonneg A)
    have hsqrt_exp : Real.sqrt (Real.exp (-(c_r * t_k * (m₁ : ℝ)))) =
        Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ))) := by
      have he : Real.exp (-(c_r * t_k * (m₁ : ℝ))) =
          Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ))) * Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hexp_le : Real.exp (-(c_c * t_k * ((m : ℝ) - (m₁ : ℝ)))) *
          Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ))) ≤
        Real.exp (-(c * t_k * (m : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm_diff : (0 : ℝ) ≤ (m : ℝ) - (m₁ : ℝ) := by
        have : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmain
        linarith
      have hc1 : c ≤ c_c := min_le_left _ _
      have hc2 : c ≤ c_r / 2 := min_le_right _ _
      have h1 : c * t_k * ((m : ℝ) - (m₁ : ℝ)) ≤ c_c * t_k * ((m : ℝ) - (m₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 htk0) hm_diff
      have h2 : c * t_k * (m₁ : ℝ) ≤ (c_r / 2) * t_k * (m₁ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 htk0) (Nat.cast_nonneg m₁)
      linarith
    have hfac_eq : armFac C_c D₁_c σ * Real.sqrt C_r ^ (σ.length + 1) = armFac C D₁_c σ := by
      unfold armFac
      simp only [C, mul_pow]
      ring
    calc Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * F ρT r ^ 2)
        ≤ Real.sqrt (A ^ 2 * (C_r ^ (σ.length + 1) * Real.exp (-(c_r * t_k * (m₁ : ℝ))))) :=
          Real.sqrt_le_sqrt hL2
      _ = A * (Real.sqrt C_r ^ (σ.length + 1) * Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ)))) := by
          rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0,
            Real.sqrt_mul (pow_nonneg hC_r _), sqrt_pow_eq hC_r, hsqrt_exp]
      _ = (armFac C_c D₁_c σ * Real.sqrt C_r ^ (σ.length + 1)) *
            (Real.exp (-(c_c * t_k * ((m : ℝ) - (m₁ : ℝ)))) *
              Real.exp (-((c_r / 2) * t_k * (m₁ : ℝ)))) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by simp only [A]; ring
      _ ≤ armFac C D₁_c σ * Real.exp (-(c * t_k * (m : ℝ))) * ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by
          rw [hfac_eq]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (armFac_nonneg (mul_nonneg hC_c (Real.sqrt_nonneg _)) D₁_c σ))
            (by positivity)
  -- Apply weighted Minkowski over `T_valid` and bound the cardinality `T_valid.card`.
  set B : ℝ := armFac C D₁_c σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
    ((d : ℝ)⁻¹) ^ (ρ.length - 1)
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (armFac_nonneg (mul_nonneg hC_c (Real.sqrt_nonneg _)) D₁_c σ)
      (Real.exp_pos _).le) (by positivity)
  have hmink : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        (∑ ρT ∈ T_valid, F ρT r) ^ 2 ≤
      (∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * F ρT r ^ 2)) ^ 2 := by
    have h1 := SCObs.N.o4_q_minkowski ((rdM G T b δ j).recs k) T_valid
      (fun ρT r => Real.sqrt ((rdM G T b δ j).recordProb r) * F ρT r)
    have hlhs : ∑ r ∈ (rdM G T b δ j).recs k,
          (∑ ρT ∈ T_valid, Real.sqrt ((rdM G T b δ j).recordProb r) * F ρT r) ^ 2 =
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          (∑ ρT ∈ T_valid, F ρT r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (hP0 r)]
    have hrhs : ∀ ρT ∈ T_valid,
        ∑ r ∈ (rdM G T b δ j).recs k,
          (Real.sqrt ((rdM G T b δ j).recordProb r) * F ρT r) ^ 2 =
        ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * F ρT r ^ 2 := by
      intro ρT _
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, Real.sq_sqrt (hP0 r)]
    rw [hlhs] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun ρT hρT => by rw [hrhs ρT hρT]
  have hsum_le : ∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * F ρT r ^ 2) ≤
      armFac C (D₁_c + 1) σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
        ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by
    have h1 : ∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
          (rdM G T b δ j).recordProb r * F ρT r ^ 2) ≤
        (T_valid.card : ℝ) * B := by
      calc ∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
              (rdM G T b δ j).recordProb r * F ρT r ^ 2)
          ≤ ∑ _ρT ∈ T_valid, B := Finset.sum_le_sum fun ρT hρT => hsingle ρT hρT
        _ = (T_valid.card : ℝ) * B := by simp
    have hcardR : (T_valid.card : ℝ) ≤ (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) := by
      exact_mod_cast hT_card
    have hprod_eq : (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) * armFac C D₁_c σ =
        armFac C (D₁_c + 1) σ := by
      have := armFac_mul_prod C 1 D₁_c σ
      simp only [one_pow, mul_one] at this
      linarith
    calc ∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
            (rdM G T b δ j).recordProb r * F ρT r ^ 2)
        ≤ (T_valid.card : ℝ) * B := h1
      _ ≤ (((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right hcardR hB0
      _ = ((((σ.map (fun q => q.2 + 1)).prod : ℕ) : ℝ) * armFac C D₁_c σ) *
            Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by simp only [B]; ring
      _ = armFac C (D₁_c + 1) σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
            ((d : ℝ)⁻¹) ^ (ρ.length - 1) := by rw [hprod_eq]
  have hsum_nn : 0 ≤ ∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
      (rdM G T b δ j).recordProb r * F ρT r ^ 2) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
            redPath (armVerts x ps) = ρ) (armChain G T b δ j σ r m) x z ^ 2
      = ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          (∑ ρT ∈ T_valid, F ρT r) ^ 2 :=
        Finset.sum_congr rfl fun r hr => by rw [hpart r hr]
    _ ≤ (∑ ρT ∈ T_valid, Real.sqrt (∑ r ∈ (rdM G T b δ j).recs k,
          (rdM G T b δ j).recordProb r * F ρT r ^ 2)) ^ 2 := hmink
    _ ≤ (armFac C (D₁_c + 1) σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) *
          ((d : ℝ)⁻¹) ^ (ρ.length - 1)) ^ 2 :=
        pow_le_pow_left₀ hsum_nn hsum_le 2

end N
end SM
end SCClkSib
end CritFPTAS
