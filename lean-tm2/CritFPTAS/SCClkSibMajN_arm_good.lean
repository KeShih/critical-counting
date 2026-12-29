import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCObsN_o4_q

/-!
# SIB-MAJ node `arm_good` ([ARM-GOOD]): proof

Frozen statement: `SCClkSibMajNodes.lean:82` (`N.arm_good`), conclusion `ArmGoodStmt d`
(`SCClkSibMajDefs.lean:1931`), input `H_pre : ArmPrefixStmt d` (`SCClkSibMajDefs.lean:1914`).
Sources: `paper/parts/pathpairs.tex:106-167` (Lemma `arm`, (armgood)); `proof/clocks.md:382-405`.

Route: a good arm's reduced path is a simple path `i → z` of `restr G T` (`ag_good_path`), of
length within `L = Σ l_j` of the main length `m` (`redFold_simple` on the main piece). Split the
good arm sum by reduced path, apply PREFIX to each piece, Minkowski over `(m, ρ)`
(`SCObs.N.o4_q_minkowski`), and count: each path is hit by at most `2L+1` main lengths `m`.
Reused: `redFold_simple`, `armWt_nonneg`, `rdOrd_isSlotOrder`, `rd_gridT_le`, `rd_gridT_nonneg`,
`rdM_valid`, `SCClock.ClockData.recordProb_nonneg`, Mathlib `Walk.ofSupport`, `IsPath.length_lt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. The reduced path: head, last vertex, length, chains -/

section red

variable {V : Type} [DecidableEq V]

private lemma ag_redStep_head (l : List V) (y : V) : (redStep l y).head? = some y := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: u :: rest =>
    simp only [redStep]
    split_ifs with h
    · simp [h]
    · simp

private lemma ag_foldl_head : ∀ (q w : List V) (a : V), w.head? = some a →
    (q.foldl redStep w).head? = (a :: q).getLast?
  | [], w, a, h => by simpa using h
  | y :: q, w, a, h => by
    rw [List.foldl_cons, ag_foldl_head q _ y (ag_redStep_head w y)]
    simp [List.getLast?_cons]

private lemma ag_redStep_length (l : List V) (y : V) : (redStep l y).length ≤ l.length + 1 := by
  match l with
  | [] => simp [redStep]
  | [_] => simp [redStep]
  | x :: u :: rest =>
    simp only [redStep]
    split_ifs <;> simp

private lemma ag_foldl_length : ∀ (q w : List V), (q.foldl redStep w).length ≤ w.length + q.length
  | [], w => by simp
  | y :: q, w => by
    rw [List.foldl_cons]
    have h1 := ag_foldl_length q (redStep w y)
    have h2 := ag_redStep_length w y
    simp only [List.length_cons]
    omega

private lemma ag_redStep_getLast (l : List V) (y a : V) (h : l.getLast? = some a) :
    (redStep l y).getLast? = some a := by
  match l, h with
  | [], h => simp at h
  | [x], h => simpa [redStep] using h
  | x :: u :: rest, h =>
    simp only [redStep]
    split_ifs
    · simpa [List.getLast?_cons_cons] using h
    · simpa [List.getLast?_cons_cons] using h

private lemma ag_foldl_getLast : ∀ (q w : List V) (a : V), w.getLast? = some a →
    (q.foldl redStep w).getLast? = some a
  | [], w, a, h => h
  | y :: q, w, a, h => by
    rw [List.foldl_cons]
    exact ag_foldl_getLast q _ a (ag_redStep_getLast w y a h)

private lemma ag_redStep_chain {R : V → V → Prop} (hR : ∀ a b, R a b → R b a) (l : List V)
    (y : V) (hl : l.IsChain R) (hy : ∀ a ∈ l.head?, R a y) : (redStep l y).IsChain R := by
  match l with
  | [] => simp [redStep]
  | [x] =>
    simp only [redStep, List.isChain_cons_cons]
    exact ⟨hR _ _ (hy x rfl), List.isChain_singleton x⟩
  | x :: u :: rest =>
    simp only [redStep]
    split_ifs
    · exact hl.tail
    · rw [List.isChain_cons_cons]
      exact ⟨hR _ _ (hy x rfl), hl⟩

private lemma ag_foldl_chain {R : V → V → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ (q w : List V) (a : V), w.head? = some a → w.IsChain R → (a :: q).IsChain R →
      (q.foldl redStep w).IsChain R
  | [], w, a, _, hw, _ => hw
  | y :: q, w, a, ha, hw, hq => by
    rw [List.isChain_cons_cons] at hq
    rw [List.foldl_cons]
    refine ag_foldl_chain hR q _ y (ag_redStep_head w y) (ag_redStep_chain hR w y hw ?_) hq.2
    intro b hb
    rw [ha, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact hq.1

end red

/-! ## §2. Arm path data: chains, end vertex, piece lengths -/

section arm

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma ag_armPieces_append : ∀ (x : V) (pre : List (List (Finset V × V)))
    (Γ : List (Finset V × V)),
    armPieces x (pre ++ [Γ]) = armPieces x pre ++ [armEnd x pre :: Γ.map Prod.snd]
  | x, [], Γ => rfl
  | x, Γ' :: pre, Γ => by
    simp only [List.cons_append, armPieces, armEnd, ag_armPieces_append (pieceEnd x Γ') pre Γ]

private lemma ag_armVerts_getLast : ∀ (x : V) (ps : List (List (Finset V × V))),
    (armVerts x ps).getLast? = some (armEnd x ps)
  | x, [] => rfl
  | x, Γ :: ps => by
    have ih := ag_armVerts_getLast (pieceEnd x Γ) ps
    simp only [armVerts, armEnd] at ih ⊢
    rw [← ih]
    simp only [List.flatMap_cons]
    rw [List.getLast?_cons, List.getLast?_cons, List.getLast?_append]
    rcases (ps.flatMap (fun Γ => Γ.map Prod.snd)).getLast? with _ | a <;>
      simp [pieceEnd, List.getLastD_eq_getLast?]

private lemma ag_opath_chain {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (x : V) (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R x z →
      x ∈ R → (x :: Γ.map Prod.snd).IsChain (restr G R).Adj ∧
        (x :: Γ.map Prod.snd).getLast? = some z := by
  intro n
  induction n with
  | zero => intro R x Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R x Γ h hx
    change Γ ∈ (if x = z then [[]] else (SCGen.kids (R.erase x) (ord R x)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    by_cases hxz : x = z
    · subst hxz
      rw [if_pos rfl, List.mem_singleton] at h
      subst h
      exact ⟨List.isChain_singleton x, rfl⟩
    · rw [if_neg hxz, List.mem_flatMap] at h
      obtain ⟨p, hp, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      have hpk := SCGen.mem_kids hp
      have hpR : p.1 ⊆ R := hpk.1.trans (erase_subset x R)
      have hord' := (hord R x).2 p.2
      have hp2 : p.2 ∈ R ∧ p.2 ≠ x ∧ G.Adj x p.2 := hord'.1 hpk.2
      have hpp : p.2 ∈ p.1 := by
        refine SCGen.kids_root_mem (fun y hy => ?_) (hord R x).1 hp
        rw [(hord R x).2] at hy
        exact mem_erase.2 ⟨hy.2.1, hy.1⟩
      obtain ⟨hc, hl⟩ := ih p.1 p.2 γ hγ hpp
      have hadj : (restr G R).Adj x p.2 := ⟨hp2.2.2, hx, hp2.1⟩
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons]
        rw [List.isChain_cons_cons]
        exact ⟨hadj, hc.imp (fun a b hab => sib_restr_mono hpR hab)⟩
      · simpa [List.getLast?_cons_cons] using hl

private lemma ag_armPaths_chain (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    ∀ (L : List (DescCfg V × ℕ)), (∀ q ∈ L, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) →
      ∀ (x z : V) (ps : List (List (Finset V × V))), ps ∈ armPaths L x z →
        (armVerts x ps).IsChain (restr G T).Adj ∧ armEnd x ps = z ∧
          ps.map List.length = L.map Prod.snd
  | [], _, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hxz
    · subst hxz
      rw [List.mem_singleton] at hps
      subst hps
      exact ⟨List.isChain_singleton x, rfl, rfl⟩
    · simp at hps
  | q :: L, hL, x, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hx
    · rw [List.mem_flatMap] at hps
      obtain ⟨y, -, hy⟩ := hps
      rw [List.mem_flatMap] at hy
      obtain ⟨Γ, hΓ, hrest⟩ := hy
      rw [List.mem_filter] at hΓ
      rw [List.mem_map] at hrest
      obtain ⟨ps', hps', rfl⟩ := hrest
      obtain ⟨hqT, hqo⟩ := hL q List.mem_cons_self
      obtain ⟨hc1, hl1⟩ := ag_opath_chain hqo y _ _ x Γ hΓ.1 hx
      obtain ⟨hc2, he2, hlen2⟩ := ag_armPaths_chain G T L
        (fun q' hq' => hL q' (List.mem_cons_of_mem q hq')) y z ps' hps'
      have hend : pieceEnd x Γ = y := by
        rw [List.getLast?_cons] at hl1
        simpa [pieceEnd] using hl1
      have hlen : Γ.length = q.2 := by simpa using hΓ.2
      refine ⟨?_, ?_, ?_⟩
      · have e : armVerts x (Γ :: ps') = (x :: Γ.map Prod.snd) ++
            ps'.flatMap (fun Γ => Γ.map Prod.snd) := by
          simp [armVerts]
        rw [e, List.isChain_append]
        simp only [armVerts] at hc2
        refine ⟨hc1.imp (fun a b hab => sib_restr_mono hqT hab), hc2.tail, ?_⟩
        intro a ha b hb
        rw [hl1, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact List.isChain_cons.1 hc2 |>.1 b hb
      · simp only [armEnd, hend, he2]
      · simp [hlen, hlen2]
    · simp at hps

end arm

/-! ## §3. A good arm's reduced path is a simple path of length `m ± L` -/

section goodpath

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma ag_armChain_cfg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (δ : ℝ) (j : ℕ) (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    ∀ q ∈ armChain G T b δ j σ r m, (q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord) ∧ q.1.b = b := by
  intro q hq
  have key : ∀ r' : List (Finset V), ((rdKappa G T b δ j (rdOrd G) r').T ⊆ T ∧
      SCGen.IsSlotOrder G (rdKappa G T b δ j (rdOrd G) r').ord) ∧
      (rdKappa G T b δ j (rdOrd G) r').b = b :=
    fun r' => ⟨⟨fun x hx => (SCClock.ClockData.mem_avail.1 hx).1, rdOrd_isSlotOrder G⟩, rfl⟩
  simp only [armChain, rdnLCh, List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with ⟨q', -, rfl⟩ | rfl
  · exact key _
  · exact key _

private lemma ag_armChain_len (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (δ : ℝ) (j : ℕ) (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) :
    (armChain G T b δ j σ r m).map Prod.snd = σ.map Prod.snd ++ [m] := by
  simp [armChain, rdnLCh, Function.comp_def]

/-- The reduced path of good arm path data: a simple path `i → z` in `restr G T` (reversed) whose
length is within `L = Σ l_j` of the main length `m` (pathpairs.tex:143-150). -/
private lemma ag_good_path (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (δ : ℝ) (j : ℕ) (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ)
    (pass : V → Prop) (R : ℕ) (i z : V) (ps : List (List (Finset V × V)))
    (hps : ps ∈ armPaths (armChain G T b δ j σ r m) i z) (hg : ArmGood G pass R i ps) :
    ∃ p : (restr G T).Path i z, redPath (armVerts i ps) = p.1.support.reverse ∧
      m ≤ p.1.length + (σ.map Prod.snd).sum ∧ p.1.length ≤ m + (σ.map Prod.snd).sum := by
  have hcfg := ag_armChain_cfg G T b δ j σ r m
  obtain ⟨hchain, hend, hlens⟩ := ag_armPaths_chain G T _ (fun q hq => (hcfg q hq).1) i z ps hps
  rw [ag_armChain_len] at hlens
  -- the reduced path
  set ρ := redPath (armVerts i ps) with hρ
  have hρdef : ρ = (ps.flatMap (fun Γ => Γ.map Prod.snd)).foldl redStep [i] := rfl
  have hsymm : ∀ a b, (restr G T).Adj a b → (restr G T).Adj b a := fun a b h => h.symm
  have hρc : ρ.IsChain (restr G T).Adj :=
    ag_foldl_chain hsymm _ [i] i rfl (List.isChain_singleton i) hchain
  have hρhead : ρ.head? = some z := by
    rw [hρdef, ag_foldl_head _ [i] i rfl]
    have := ag_armVerts_getLast i ps
    rw [hend] at this
    exact this
  have hρlast : ρ.getLast? = some i := ag_foldl_getLast _ [i] i rfl
  have hρnd : ρ.Nodup := by
    have h := hg.2 (armVerts i ps).length (by simp [armVerts]) le_rfl
    rw [List.take_length] at h
    exact h.1
  -- the path
  set l := ρ.reverse with hl
  have hne : l ≠ [] := by
    intro h
    rw [hl, List.reverse_eq_nil_iff] at h
    rw [h] at hρhead
    simp at hρhead
  have hlc : l.IsChain (restr G T).Adj := by
    rw [hl, List.isChain_reverse]
    exact hρc.imp (fun a b h => h.symm)
  have hlh : l.head hne = i := by
    have : l.head? = some i := by rw [hl, List.head?_reverse]; exact hρlast
    rw [List.head?_eq_some_head hne] at this
    exact Option.some.inj this
  have hll : l.getLast hne = z := by
    have : l.getLast? = some z := by rw [hl, List.getLast?_reverse]; exact hρhead
    rw [List.getLast?_eq_some_getLast hne] at this
    exact Option.some.inj this
  let w : (restr G T).Walk i z := (Walk.ofSupport l hne hlc).copy hlh hll
  have hws : w.support = l := by simp [w]
  have hwp : w.IsPath := Walk.IsPath.mk' (by rw [hws, hl]; exact List.nodup_reverse.2 hρnd)
  have hwl : w.length = ρ.length - 1 := by simp [w, hl]
  refine ⟨⟨w, hwp⟩, by simp [hws, hl], ?_⟩
  simp only [hwl]
  -- the length window, from `redFold_simple` on the main piece
  have hps0 : ps ≠ [] := by
    intro h; rw [h] at hlens; simp at hlens
  obtain ⟨pre, Γ, rfl⟩ : ∃ pre Γ, ps = pre ++ [Γ] :=
    ⟨ps.dropLast, ps.getLast hps0, (List.dropLast_append_getLast hps0).symm⟩
  rw [List.map_append, List.map_singleton] at hlens
  obtain ⟨hpre, hΓ⟩ := List.append_inj' hlens rfl
  rw [List.singleton_inj] at hΓ
  set Ls := (σ.map Prod.snd).sum
  set u := redPath (armVerts i pre) with hu
  have hulen : u.length ≤ 1 + Ls := by
    have h1 := ag_foldl_length (pre.flatMap (fun Γ => Γ.map Prod.snd)) [i]
    have h2 : (pre.flatMap (fun Γ => Γ.map Prod.snd)).length = Ls := by
      rw [List.length_flatMap]
      have e : (pre.map fun a => (a.map Prod.snd).length) = pre.map List.length := by simp
      rw [e, hpre]
    rw [hu]
    simp only [redPath, armVerts]
    simp only [List.length_singleton] at h1
    omega
  have huh : u.head? = some (armEnd i pre) := by
    rw [hu]
    simp only [redPath, armVerts]
    rw [ag_foldl_head _ [i] i rfl]
    exact ag_armVerts_getLast i pre
  have hmain : (armEnd i pre :: Γ.map Prod.snd).Nodup := by
    have h := hg.1 (armEnd i pre :: Γ.map Prod.snd) (by
      rw [ag_armPieces_append]; simp)
    exact h.1
  obtain ⟨c, hc1, hc2, -, hc4⟩ := redFold_simple (Γ.map Prod.snd) u (armEnd i pre) huh hmain
  have hρeq : ρ = (Γ.map Prod.snd).foldl redStep u := by
    rw [hρ, hu]
    simp [redPath, armVerts, List.flatMap_append, List.foldl_append]
  have hρlen : ρ.length = ((Γ.map Prod.snd).length - c) + (u.length - c) := by
    rw [hρeq, hc4]
    simp
  rw [List.length_map] at hρlen hc1
  rw [hρlen]
  omega

end goodpath

/-! ## §4. Sum lemmas: splitting a filtered list sum, weighted Minkowski, the prefix factor -/

section sums

/-- A filtered list sum with nonnegative weights is at most the sum of finer filtered sums, when
every kept item is kept by some finer filter. -/
private lemma ag_list_le {α ι : Type*} (l : List α) (w : α → ℝ) (hw : ∀ a ∈ l, 0 ≤ w a)
    (P : α → Bool) (F : Finset ι) (Q : ι → α → Bool)
    (h : ∀ a ∈ l, P a = true → ∃ p ∈ F, Q p a = true) :
    ((l.filter P).map w).sum ≤ ∑ p ∈ F, ((l.filter (Q p)).map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun a' ha' => hw a' (List.mem_cons_of_mem a ha'))
      (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))
    have e : ∀ R : α → Bool, ((List.filter R (a :: l)).map w).sum =
        (if R a = true then w a else 0) + ((l.filter R).map w).sum := by
      intro R
      by_cases hR : R a = true <;> simp [hR]
    rw [e P]
    simp_rw [e]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ih'
    have hwa := hw a List.mem_cons_self
    have hnn : ∀ p ∈ F, 0 ≤ (if Q p a = true then w a else 0) := fun p _ => by
      split_ifs
      · exact hwa
      · exact le_rfl
    by_cases hP : P a = true
    · obtain ⟨p, hp, hq⟩ := h a List.mem_cons_self hP
      rw [if_pos hP]
      calc w a = (if Q p a = true then w a else 0) := by rw [if_pos hq]
        _ ≤ _ := Finset.single_le_sum hnn hp
    · rw [if_neg hP]
      exact Finset.sum_nonneg hnn

/-- Minkowski in the record-weighted second moment, from `SCObs.N.o4_q_minkowski`. -/
private lemma ag_wmink {ι ρ : Type*} (R : Finset ρ) (π : ρ → ℝ) (hπ : ∀ r ∈ R, 0 ≤ π r)
    (A : Finset ι) (X : ι → ρ → ℝ) (Bd : ι → ℝ) (hB : ∀ a ∈ A, 0 ≤ Bd a)
    (hX : ∀ a ∈ A, ∑ r ∈ R, π r * X a r ^ 2 ≤ Bd a ^ 2) :
    ∑ r ∈ R, π r * (∑ a ∈ A, X a r) ^ 2 ≤ (∑ a ∈ A, Bd a) ^ 2 := by
  have h1 := SCObs.N.o4_q_minkowski R A (fun a r => √(π r) * X a r)
  have e1 : ∑ r ∈ R, π r * (∑ a ∈ A, X a r) ^ 2 = ∑ r ∈ R, (∑ a ∈ A, √(π r) * X a r) ^ 2 := by
    refine sum_congr rfl fun r hr => ?_
    rw [← mul_sum, mul_pow, Real.sq_sqrt (hπ r hr)]
  rw [e1]
  refine h1.trans ?_
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum fun a ha => ?_) 2
  have e2 : ∑ r ∈ R, (√(π r) * X a r) ^ 2 = ∑ r ∈ R, π r * X a r ^ 2 :=
    sum_congr rfl fun r hr => by rw [mul_pow, Real.sq_sqrt (hπ r hr)]
  rw [e2]
  calc √(∑ r ∈ R, π r * X a r ^ 2) ≤ √(Bd a ^ 2) := Real.sqrt_le_sqrt (hX a ha)
    _ = Bd a := Real.sqrt_sq (hB a ha)

private lemma ag_one_add_sum_le_prod : ∀ σ : List (ℕ × ℕ),
    1 + (((σ.map Prod.snd).sum : ℕ) : ℝ) ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod
  | [] => by simp
  | q :: σ => by
    have ih := ag_one_add_sum_le_prod σ
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add]
    have h0 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ (((σ.map Prod.snd).sum : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 1 ≤ (σ.map (fun q => (q.2 : ℝ) + 1)).prod := by linarith
    nlinarith

private lemma ag_armFac_nonneg {C : ℝ} (hC : 0 ≤ C) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    0 ≤ armFac C D₁ σ := by
  unfold armFac
  refine mul_nonneg (pow_nonneg hC _) (List.prod_nonneg fun x hx => ?_)
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  positivity

/-- The multiplicity `2L+1` and the factor `E ≥ 1` are absorbed into `armFac` with `D₁+1`. -/
private lemma ag_armFac_le {C E : ℝ} (hC : 0 ≤ C) (hE : 1 ≤ E) (D₁ : ℕ) (σ : List (ℕ × ℕ)) :
    armFac C D₁ σ * E * (2 * (((σ.map Prod.snd).sum : ℕ) : ℝ) + 1) ≤
      armFac (2 * E * C) (D₁ + 1) σ := by
  unfold armFac
  set P := (σ.map (fun q => ((q.2 : ℝ) + 1) ^ D₁)).prod
  set Q := (σ.map (fun q => (q.2 : ℝ) + 1)).prod
  have hP : 0 ≤ P := List.prod_nonneg fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hQ := ag_one_add_sum_le_prod σ
  have hPQ : (σ.map (fun q => ((q.2 : ℝ) + 1) ^ (D₁ + 1))).prod = P * Q := by
    rw [← List.prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun q _ => pow_succ _ _)
  rw [hPQ, mul_pow, mul_pow]
  have hCn : 0 ≤ C ^ (σ.length + 1) := pow_nonneg hC _
  have h2E : 2 * E ≤ (2 * E) ^ (σ.length + 1) := le_self_pow₀ (by linarith) (by omega)
  have hL : 2 * (((σ.map Prod.snd).sum : ℕ) : ℝ) + 1 ≤ 2 * Q := by
    have : (0 : ℝ) ≤ (((σ.map Prod.snd).sum : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  calc C ^ (σ.length + 1) * P * E * (2 * (((σ.map Prod.snd).sum : ℕ) : ℝ) + 1)
      ≤ C ^ (σ.length + 1) * P * E * (2 * Q) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (2 * E) * (C ^ (σ.length + 1) * (P * Q)) := by ring
    _ ≤ (2 * E) ^ (σ.length + 1) * (C ^ (σ.length + 1) * (P * Q)) :=
        mul_le_mul_of_nonneg_right h2E (by
          have : 0 ≤ Q := by
            have : (0 : ℝ) ≤ (((σ.map Prod.snd).sum : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          positivity)
    _ = (2 : ℝ) ^ (σ.length + 1) * E ^ (σ.length + 1) * C ^ (σ.length + 1) * (P * Q) := by
        rw [mul_pow]; ring

end sums

/-! ## §5. The node theorem -/

/-- **[ARM-GOOD]** (pathpairs.tex:106-167, Lemma `arm` (armgood)) from ARM-PREFIX. -/
theorem arm_good_proof {d : ℕ} (hd : 2 ≤ d) (H_pre : ArmPrefixStmt d) : ArmGoodStmt d := by
  obtain ⟨c, D₁, hc, C₁₀, hpre⟩ := H_pre
  refine ⟨c, D₁ + 1, hc, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hpre⟩ := hpre C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hpre⟩ := hpre D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  obtain ⟨s₀, C, hs₀, hC, hpre⟩ := hpre D' hD'
  have hE : 1 ≤ Real.exp (c * s₀) := Real.one_le_exp (by positivity)
  refine ⟨s₀, 2 * Real.exp (c * s₀) * C, hs₀, by positivity, ?_⟩
  intro δ hδ hδs V _ _ G _ hdeg T b hadm hbT i
  obtain ⟨j₀, hpre⟩ := hpre δ hδ hδs V G hdeg T b hadm hbT i
  refine ⟨j₀, fun j hj k hk σ hσ s keep z => ?_⟩
  set Bm := (range (Fintype.card V + 1)).filter (fun m => dyScale m = s) with hBm
  set Ls := (σ.map Prod.snd).sum with hLs
  set S := armSz σ s with hS
  have ht0 : 0 ≤ SCClock.gridT (epsJ δ (j + 1)) k := rd_gridT_nonneg hδ.le j k
  have htδ : SCClock.gridT (epsJ δ (j + 1)) k ≤ δ := rd_gridT_le hδ.le j k hk
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hadm.1 v).1
  have hMv : (rdM G T b δ j).Valid := rdM_valid hb0 hδ.le j
  have hπ : ∀ r ∈ (rdM G T b δ j).recs k, 0 ≤ (rdM G T b δ j).recordProb r :=
    fun r _ => SCClock.ClockData.recordProb_nonneg hMv r
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  -- the dyadic block
  have hblk : ∀ m ∈ Bm, s ≤ m + 1 ∧ m < 2 * s := by
    intro m hm
    have hms : dyScale m = s := (mem_filter.1 hm).2
    rw [← hms]
    unfold dyScale
    constructor
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · have := Nat.pow_log_le_self 2 h0.ne'
        omega
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
      rw [pow_succ] at this
      omega
  -- reduced paths, pieces and their bounds
  let W : ℕ → Finset ((restr G T).Path i z) := fun m =>
    univ.filter (fun p => m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls)
  let Y : ℕ → (restr G T).Path i z → List (Finset V) → ℝ := fun m p r =>
    armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) i ps ∧
      redPath (armVerts i ps) = p.1.support.reverse) (armChain G T b δ j σ r m) i z
  let g : (restr G T).Path i z → ℝ := fun p => ((d : ℝ)⁻¹) ^ p.1.length
  let K : ℕ → (restr G T).Path i z → ℝ := fun m p =>
    armFac C D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) * g p
  have hwt : ∀ (r : List (Finset V)) (m : ℕ) (ps : List (List (Finset V × V))),
      0 ≤ armWt G d (armChain G T b δ j σ r m) ps := fun r m ps =>
    armWt_nonneg G d _ (fun q hq v => by
      rw [(ag_armChain_cfg G T b δ j σ r m q hq).2]; exact hb0 v) ps
  -- (A) pointwise split of the good arm sum by reduced path
  have hA : ∀ r ∈ (rdM G T b δ j).recs k, ∀ m ∈ Bm,
      armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i z ≤ ∑ p ∈ W m, Y m p r := by
    intro r hr m hm
    have hms : dyScale m = s := (mem_filter.1 hm).2
    unfold armGoodOne
    rw [hms]
    unfold armSumK
    refine (ag_list_le (armPaths (armChain G T b δ j σ r m) i z)
      (armWt G d (armChain G T b δ j σ r m)) (fun ps _ => hwt r m ps) _ (W m)
      (fun p ps => @decide (ArmGood G (armPass G T d i S D D') (armR C₁ S) i ps ∧
        redPath (armVerts i ps) = p.1.support.reverse) (Classical.propDecidable _)) ?_).trans
      (le_of_eq rfl)
    intro ps hps hP
    replace hP := @of_decide_eq_true _ (Classical.propDecidable _) hP
    obtain ⟨p, hpe, hp1, hp2⟩ := ag_good_path G T b δ j σ r m _ _ i z ps hps hP.2
    exact ⟨p, mem_filter.2 ⟨mem_univ _, hp1, hp2⟩,
      @decide_eq_true _ (Classical.propDecidable _) ⟨hP.2, hpe⟩⟩
  -- (B) PREFIX for every piece
  have hB : ∀ m ∈ Bm, ∀ p ∈ W m,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r * Y m p r ^ 2 ≤ K m p ^ 2 := by
    intro m hm p hp
    have hlen : armLen σ m ≤ S := by
      have := (hblk m hm).2
      simp only [armLen, hS, armSz]
      omega
    have h := hpre j hj k hk σ hσ m S hlen i z p.1.support.reverse
    have e : p.1.support.reverse.length - 1 = p.1.length := by simp
    rw [e] at h
    exact h
  have hK0 : ∀ m p, 0 ≤ K m p := fun m p =>
    mul_nonneg (mul_nonneg (ag_armFac_nonneg hC D₁ σ) (Real.exp_pos _).le) (pow_nonneg hd0 _)
  -- (C) Minkowski over `ρ`, then over `m`
  have hC1 : ∀ m ∈ Bm, ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      (∑ p ∈ W m, Y m p r) ^ 2 ≤ (∑ p ∈ W m, K m p) ^ 2 := fun m hm =>
    ag_wmink _ _ hπ (W m) (Y m) (K m) (fun p _ => hK0 m p) (hB m hm)
  have hC2 : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      (∑ m ∈ Bm, ∑ p ∈ W m, Y m p r) ^ 2 ≤ (∑ m ∈ Bm, ∑ p ∈ W m, K m p) ^ 2 :=
    ag_wmink _ _ hπ Bm (fun m r => ∑ p ∈ W m, Y m p r) (fun m => ∑ p ∈ W m, K m p)
      (fun m _ => sum_nonneg fun p _ => hK0 m p) hC1
  -- (D) the left side
  have hD : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      (∑ m ∈ Bm, armGoodOne G T b δ d j C₁ D D' (keep m) σ m r i z) ^ 2 ≤
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      (∑ m ∈ Bm, ∑ p ∈ W m, Y m p r) ^ 2 := by
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hπ r hr)
    refine pow_le_pow_left₀ (sum_nonneg fun m _ => ?_) (sum_le_sum fun m hm => hA r hr m hm) 2
    unfold armGoodOne armSumK
    exact List.sum_nonneg fun x hx => by
      obtain ⟨ps, -, rfl⟩ := List.mem_map.1 hx
      exact hwt r m ps
  -- (E) the counting of main lengths per reduced path
  have hg0 : ∀ p, 0 ≤ g p := fun p => pow_nonneg hd0 _
  have hGI : armGreenI G T d s Ls i z = ∑ p : (restr G T).Path i z,
      if p.1.length ∈ (range (Fintype.card V)).filter
        (fun h => s ≤ h + (Ls + 1) ∧ h ≤ 2 * s + (Ls + 1)) then g p else 0 := by
    unfold armGreenI Walks.greenLen
    calc _ = ∑ h ∈ (range (Fintype.card V)).filter
            (fun h => s ≤ h + (Ls + 1) ∧ h ≤ 2 * s + (Ls + 1)),
            ∑ p : (restr G T).Path i z, if p.1.length = h then g p else 0 := by
          refine sum_congr rfl fun h _ => ?_
          rw [Finset.sum_filter]
      _ = _ := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [Finset.sum_ite_eq]
  have hcount : ∑ m ∈ Bm, ∑ p ∈ W m, g p ≤ (2 * (Ls : ℝ) + 1) * armGreenI G T d s Ls i z := by
    rw [hGI, Finset.mul_sum]
    calc ∑ m ∈ Bm, ∑ p ∈ W m, g p
        = ∑ m ∈ Bm, ∑ p : (restr G T).Path i z,
            if (m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls) then g p else 0 := by
          refine sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ p : (restr G T).Path i z, ∑ m ∈ Bm,
            if (m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls) then g p else 0 := Finset.sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases hne : (Bm.filter (fun m => m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls)).Nonempty
          · obtain ⟨m, hm⟩ := hne
            rw [mem_filter] at hm
            obtain ⟨hs1, hs2⟩ := hblk m hm.1
            have hlt := p.2.length_lt
            have hmem : p.1.length ∈ (range (Fintype.card V)).filter
                (fun h => s ≤ h + (Ls + 1) ∧ h ≤ 2 * s + (Ls + 1)) := by
              rw [mem_filter, mem_range]
              omega
            rw [if_pos hmem]
            refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
            have hsub : Bm.filter (fun m => m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls) ⊆
                Icc (p.1.length - Ls) (p.1.length + Ls) := by
              intro m' hm'
              rw [mem_filter] at hm'
              rw [mem_Icc]
              omega
            have h1 := card_le_card hsub
            rw [Nat.card_Icc] at h1
            have h2 : (Bm.filter (fun m => m ≤ p.1.length + Ls ∧ p.1.length ≤ m + Ls)).card ≤
                2 * Ls + 1 := by omega
            exact_mod_cast h2
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, card_empty, Nat.cast_zero, zero_mul]
            refine mul_nonneg (by positivity) ?_
            split_ifs
            · exact hg0 p
            · exact le_rfl
  -- (F) the exponential factor and the final constant
  set A₀ := armFac C D₁ σ * Real.exp (c * s₀) *
    Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) with hA₀
  have hK : ∀ m ∈ Bm, ∀ p ∈ W m, K m p ≤ A₀ * g p := by
    intro m hm p _
    have hs1 : (s : ℝ) ≤ m + 1 := by exact_mod_cast (hblk m hm).1
    have hct : 0 ≤ c * SCClock.gridT (epsJ δ (j + 1)) k := mul_nonneg hc.le ht0
    have e1 : c * SCClock.gridT (epsJ δ (j + 1)) k * s ≤
        c * SCClock.gridT (epsJ δ (j + 1)) k * m + c * SCClock.gridT (epsJ δ (j + 1)) k := by
      have := mul_le_mul_of_nonneg_left hs1 hct
      linarith
    have e2 : c * SCClock.gridT (epsJ δ (j + 1)) k ≤ c * s₀ :=
      mul_le_mul_of_nonneg_left (htδ.trans hδs) hc.le
    have hexp : Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) ≤
        Real.exp (c * s₀) * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hF := ag_armFac_nonneg hC D₁ σ
    calc K m p = armFac C D₁ σ * Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * m)) * g p :=
          rfl
      _ ≤ armFac C D₁ σ * (Real.exp (c * s₀) *
            Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s))) * g p := by
          gcongr
      _ = A₀ * g p := by rw [hA₀]; ring
  have hA0 : 0 ≤ A₀ := by
    have := ag_armFac_nonneg hC D₁ σ
    positivity
  have hGI0 : 0 ≤ armGreenI G T d s Ls i z := by
    rw [hGI]
    exact sum_nonneg fun p _ => by
      split_ifs
      · exact hg0 p
      · exact le_rfl
  have hfin : ∑ m ∈ Bm, ∑ p ∈ W m, K m p ≤
      armFac (2 * Real.exp (c * s₀) * C) (D₁ + 1) σ *
        Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) * armGreenI G T d s Ls i z := by
    calc ∑ m ∈ Bm, ∑ p ∈ W m, K m p ≤ ∑ m ∈ Bm, ∑ p ∈ W m, A₀ * g p :=
          sum_le_sum fun m hm => sum_le_sum fun p hp => hK m hm p hp
      _ = A₀ * ∑ m ∈ Bm, ∑ p ∈ W m, g p := by rw [mul_sum]; simp_rw [mul_sum]
      _ ≤ A₀ * ((2 * (Ls : ℝ) + 1) * armGreenI G T d s Ls i z) :=
          mul_le_mul_of_nonneg_left hcount hA0
      _ = (armFac C D₁ σ * Real.exp (c * s₀) * (2 * (Ls : ℝ) + 1)) *
            (Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
              armGreenI G T d s Ls i z) := by rw [hA₀]; ring
      _ ≤ armFac (2 * Real.exp (c * s₀) * C) (D₁ + 1) σ *
            (Real.exp (-(c * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
              armGreenI G T d s Ls i z) :=
          mul_le_mul_of_nonneg_right (ag_armFac_le hC hE D₁ σ)
            (mul_nonneg (Real.exp_pos _).le hGI0)
      _ = _ := by ring
  calc _ ≤ _ := hD
    _ ≤ _ := hC2
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun m _ => sum_nonneg fun p _ => hK0 m p) hfin 2

end N
end SM
end SCClkSib
end CritFPTAS
