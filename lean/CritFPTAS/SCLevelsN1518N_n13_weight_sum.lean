import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b quick node `n13_weight_sum` (`levels.md:207`)

Proves `N13WeightSumStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n13_weight_sum_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518

section Helpers

private theorem sum_exp_neg_le_two_n13 (S : Finset ℕ) : ∑ R ∈ S, Real.exp (-(R : ℝ)) ≤ 2 := by
  by_cases hne : S.Nonempty
  · set M := S.sup id + 1
    have hsub : S ⊆ range M := fun R hR =>
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hR))
    have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hq1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ); norm_num; linarith
    calc ∑ R ∈ S, Real.exp (-(R : ℝ))
        ≤ ∑ R ∈ range M, Real.exp (-(R : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      _ = ∑ R ∈ range M, (Real.exp (-1)) ^ R :=
          sum_congr rfl fun R _ => by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ∑ R ∈ range M, (1 / 2 : ℝ) ^ R :=
          sum_le_sum fun R _ => pow_le_pow_left₀ hq0 hq1 R
      _ ≤ 2 := by
          have := Probe3LEVELS.geom_partial_le (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) M
          norm_num at this; exact this
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]; norm_num

/-- Cardinality bound on the graph ball `{w : edist u w ≤ h}` in a graph of max degree `≤ d + 1`. -/
private theorem card_ball_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (u : V) :
    ∀ h : ℕ, ((univ : Finset V).filter (fun w => G.edist u w ≤ (h : ℕ∞))).card ≤ (d + 2) ^ h
  | 0 => by
    have hsub : (univ : Finset V).filter (fun w => G.edist u w ≤ (0 : ℕ∞)) ⊆ {u} := by
      intro w hw
      have hed : G.edist u w = 0 := le_antisymm (mem_filter.1 hw).2 bot_le
      rw [SimpleGraph.edist_eq_zero_iff] at hed
      exact mem_singleton.2 hed.symm
    exact (card_le_card hsub).trans (by simp)
  | h + 1 => by
    set B := (univ : Finset V).filter (fun w => G.edist u w ≤ (h : ℕ∞))
    have hwalk : ∀ (w : V) (q : G.Walk w u), q.length ≤ h + 1 →
        w ∈ B ∪ B.biUnion (fun x => G.neighborFinset x) := by
      intro w q hqlen
      cases q with
      | nil =>
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simp⟩)
      | @cons _ x _ hwx q' =>
        have hq' : q'.length ≤ h := by
          rw [SimpleGraph.Walk.length_cons] at hqlen; omega
        have hxB : x ∈ B := by
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have hed := SimpleGraph.edist_le q'.reverse
          rw [SimpleGraph.Walk.length_reverse] at hed
          exact hed.trans (by exact_mod_cast hq')
        exact mem_union_right _
          (mem_biUnion.2 ⟨x, hxB, (SimpleGraph.mem_neighborFinset G x w).2 hwx.symm⟩)
    have hsub : (univ : Finset V).filter (fun w => G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞)) ⊆
        B ∪ B.biUnion (fun x => G.neighborFinset x) := by
      intro w hw
      have hed : G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞) := (mem_filter.1 hw).2
      have hne : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.reverse.length ≤ h + 1 := by
        rw [SimpleGraph.Walk.length_reverse]
        have : (p.length : ℕ∞) ≤ ((h + 1 : ℕ) : ℕ∞) := hp ▸ hed
        exact_mod_cast this
      exact hwalk w p.reverse hplen
    have hbiU : (B.biUnion (fun x => G.neighborFinset x)).card ≤ B.card * (d + 1) := by
      calc (B.biUnion (fun x => G.neighborFinset x)).card
          ≤ ∑ x ∈ B, (G.neighborFinset x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ B, (d + 1) := sum_le_sum fun x _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x
        _ = B.card * (d + 1) := by simp
    calc ((univ : Finset V).filter (fun w => G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞))).card
        ≤ (B ∪ B.biUnion (fun x => G.neighborFinset x)).card := card_le_card hsub
      _ ≤ B.card + (B.biUnion (fun x => G.neighborFinset x)).card := card_union_le _ _
      _ ≤ B.card + B.card * (d + 1) := Nat.add_le_add_left hbiU _
      _ = B.card * (d + 2) := by ring
      _ ≤ (d + 2) ^ h * (d + 2) := Nat.mul_le_mul_right (d + 2) (card_ball_le G hdeg u h)
      _ = (d + 2) ^ (h + 1) := by rw [pow_succ]

/-- Degree bound for the proximity graph `(L.prox G P.K0 l)` from `LabLevelOK`. -/
private theorem prox_degree_le {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ] [DecidableEq Λ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (P : LabGeom) (C2t l : ℕ) (Zc : ℝ) (L : LabLevel V d Λ) (hLok : LabLevelOK G d P C2t l Zc L)
    [DecidableRel (L.prox G P.K0 l).Adj] (α : Λ) :
    (L.prox G P.K0 l).degree α ≤ P.Mctr * (d + 2) ^ (P.K0 * l) := by
  classical
  set B := (univ : Finset V).filter (fun u => G.edist (L.ctr α) u ≤ ((P.K0 * l : ℕ) : ℕ∞))
  have hsub : (L.prox G P.K0 l).neighborFinset α ⊆
      B.biUnion (fun u => (univ : Finset Λ).filter (fun β =>
        L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u)) := by
    intro β hβ
    have hadj : (L.prox G P.K0 l).Adj α β := (SimpleGraph.mem_neighborFinset _ _ _).1 hβ
    refine mem_biUnion.2 ⟨L.ctr β, mem_filter.2 ⟨mem_univ _, hadj.2.2.2.2⟩,
      mem_filter.2 ⟨mem_univ _, hadj.2.1.symm, hadj.2.2.1.symm, hadj.2.2.2.1.symm, rfl⟩⟩
  calc (L.prox G P.K0 l).degree α = ((L.prox G P.K0 l).neighborFinset α).card :=
        (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ (B.biUnion (fun u => (univ : Finset Λ).filter (fun β =>
          L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ B, ((univ : Finset Λ).filter (fun β =>
          L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u)).card :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ B, P.Mctr := sum_le_sum fun u _ => hLok.2.2.2.2.2.2.2.1 _ _ _ u
    _ = B.card * P.Mctr := by simp
    _ ≤ (d + 2) ^ (P.K0 * l) * P.Mctr := Nat.mul_le_mul_right _ (card_ball_le G hdeg (L.ctr α) _)
    _ = P.Mctr * (d + 2) ^ (P.K0 * l) := by ring

end Helpers

/-- **Node 7 (`n13_weight_sum`) proved** (`levels.md:207`): spanning-tree weight sum for `(N13)`. -/
theorem n13_weight_sum_proof {d : ℕ} (hd : 2 ≤ d) : N13WeightSumStmt d := by
  classical
  intro hTour P C2t hP
  have hMctr : 1 ≤ P.Mctr := hP.2.2.2.2.2.1
  have hc0 : 0 < P.c0 := hP.2.2.2.2.2.2.2.2.1
  have hCcnt : 0 ≤ P.Ccnt := hP.2.2.2.2.2.2.2.2.2.2.1
  have hbcnt : 0 ≤ P.bcnt := hP.2.2.2.2.2.2.2.2.2.2.2.1
  have hc0Cstar : 2 ≤ P.c0 * (P.Cstar : ℝ) := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set cR : ℝ := min 1 (P.c0 / 2) with hcRdef
  have hcR : 0 < cR := lt_min one_pos (by positivity)
  have hcR1 : cR ≤ 1 := min_le_left _ _
  have hcR2 : cR ≤ P.c0 / 2 := min_le_right _ _
  set Cdeg : ℝ := Real.log (4 * ((P.Mctr : ℝ) + 1)) + (P.K0 : ℝ) * Real.log ((d : ℝ) + 2)
    with hCdegdef
  have hMr : (1 : ℝ) ≤ (P.Mctr : ℝ) := by exact_mod_cast hMctr
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hCdeg : 0 ≤ Cdeg := by
    have h1 : 0 ≤ Real.log (4 * ((P.Mctr : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  set A : ℝ := 2 * Cdeg + (P.bcnt + 1) / cR + 2 with hAdef
  set CW : ℝ := 16 * (P.nList : ℝ) * P.Ccnt with hCWdef
  refine ⟨A, CW, by positivity, by positivity, ?_⟩
  intro V _ _ G _ hdeg N1 r hN1 Zc hZc Λ _ _ Ls hLs
  -- Fiber the sum over `l : Fin (r + 1)`
  have hfib_l : ∑ S : RecItem G d P N1 r Λ Ls, Real.exp (-(A * recLev S * recItemSz S)) =
      ∑ l : Fin (r + 1), ∑ S ∈ (univ : Finset (RecItem G d P N1 r Λ Ls)).filter (fun S => S.1.1 = l),
        Real.exp (-(A * recLev S * recItemSz S)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : RecItem G d P N1 r Λ Ls => S.1.1)
      (fun _ _ => mem_univ _)]
  rw [hfib_l]
  have hlev_bd : ∀ l : Fin (r + 1),
      ∑ S ∈ (univ : Finset (RecItem G d P N1 r Λ Ls)).filter (fun S => S.1.1 = l),
          Real.exp (-(A * recLev S * recItemSz S)) ≤
        8 * (P.nList : ℝ) * P.Ccnt * Zc * Real.exp (-(l.val : ℝ)) := by
    intro l
    by_cases hlN : N1 ≤ l.val
    · have hl1 : 1 ≤ l.val := le_trans hN1 hlN
      have hlpos : (0 : ℝ) < (l.val : ℝ) := by exact_mod_cast (by omega : 0 < l.val)
      have hLok := hLs l.val hlN
      set L := Ls l.val
      set H := L.prox G P.K0 l.val
      set Δ := P.Mctr * (d + 2) ^ (P.K0 * l.val)
      have hdegH : ∀ α : Λ l.val, H.degree α ≤ Δ := prox_degree_le G hdeg P C2t l.val Zc L hLok
      -- Upper bound on `(4 * (Δ + 1)) ^ (2 * n)`
      have h4Δ : 4 * ((Δ : ℝ) + 1) ≤ Real.exp (Cdeg * (l.val : ℝ)) := by
        have hpow1 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ (P.K0 * l.val) :=
          one_le_pow₀ (by linarith)
        have hstep1 : 4 * ((Δ : ℝ) + 1) ≤ 4 * ((P.Mctr : ℝ) + 1) * ((d : ℝ) + 2) ^ (P.K0 * l.val) := by
          have hΔr : (Δ : ℝ) = (P.Mctr : ℝ) * ((d : ℝ) + 2) ^ (P.K0 * l.val) := by
            dsimp [Δ]; push_cast; ring
          rw [hΔr]; nlinarith
        have hM4 : 0 < 4 * ((P.Mctr : ℝ) + 1) := by positivity
        have hd2 : 0 < (d : ℝ) + 2 := by positivity
        have hexp_eq : 4 * ((P.Mctr : ℝ) + 1) * ((d : ℝ) + 2) ^ (P.K0 * l.val) =
            Real.exp (Real.log (4 * ((P.Mctr : ℝ) + 1)) +
              (P.K0 : ℝ) * Real.log ((d : ℝ) + 2) * (l.val : ℝ)) := by
          rw [Real.exp_add, Real.exp_log hM4,
            show (P.K0 : ℝ) * Real.log ((d : ℝ) + 2) * (l.val : ℝ) =
              ((P.K0 * l.val : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hd2]
        rw [hexp_eq] at hstep1
        refine hstep1.trans (Real.exp_le_exp.2 ?_)
        have hlogM0 : 0 ≤ Real.log (4 * ((P.Mctr : ℝ) + 1)) := Real.log_nonneg (by linarith)
        have hl1r : (1 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hl1
        rw [hCdegdef]; nlinarith
      -- Lower bound `cR * slab α ≤ l * n` whenever `mR α ≤ n`
      have hslab_le : ∀ (α : Λ l.val) (n : ℕ), L.mR P.c0 l.val α ≤ n →
          cR * (L.slab α : ℝ) ≤ (l.val : ℝ) * (n : ℝ) := by
        intro α n hmR
        have hn1 : 1 ≤ n := le_trans (L.one_le_mR P.c0 l.val α) hmR
        cases hsh : L.sh α
        · -- regular: `Cstar * l ≤ slab α`
          have hCsl : P.Cstar * l.val ≤ L.slab α := hLok.2.2.2.2.2.1 α hsh
          have hx2 : 2 ≤ P.c0 * (L.slab α : ℝ) / (l.val : ℝ) := by
            rw [le_div_iff₀ hlpos]
            have hCslr : (P.Cstar : ℝ) * (l.val : ℝ) ≤ (L.slab α : ℝ) := by exact_mod_cast hCsl
            nlinarith
          have hfloor : P.c0 * (L.slab α : ℝ) / (l.val : ℝ) / 2 ≤
              (⌊P.c0 * (L.slab α : ℝ) / (l.val : ℝ)⌋₊ : ℝ) := by
            have := Nat.sub_one_lt_floor (P.c0 * (L.slab α : ℝ) / (l.val : ℝ))
            linarith
          have hmR_eq : L.mR P.c0 l.val α = max 1 ⌊P.c0 * (L.slab α : ℝ) / (l.val : ℝ)⌋₊ := by
            unfold LabLevel.mR threshM; simp [hsh]
          have hfn : (⌊P.c0 * (L.slab α : ℝ) / (l.val : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) (hmR_eq ▸ hmR)
          have hprod : (P.c0 / 2) * (L.slab α : ℝ) ≤ (l.val : ℝ) * (n : ℝ) := by
            have h1 : P.c0 * (L.slab α : ℝ) / (l.val : ℝ) / 2 ≤ (n : ℝ) := hfloor.trans hfn
            have h2 : (P.c0 / 2) * (L.slab α : ℝ) / (l.val : ℝ) ≤ (n : ℝ) := by
              have : (P.c0 / 2) * (L.slab α : ℝ) / (l.val : ℝ) =
                  P.c0 * (L.slab α : ℝ) / (l.val : ℝ) / 2 := by ring
              rw [this]; exact h1
            have := (div_le_iff₀ hlpos).1 h2
            linarith
          exact (mul_le_mul_of_nonneg_right hcR2 (Nat.cast_nonneg _)).trans hprod
        · -- short: `slab α = l`
          have hseq : L.slab α = l.val := hLok.2.2.2.2.1 α hsh
          rw [hseq]
          have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith
      -- Bound each `S` in the `l`-fiber by summing over `α ∈ S.1.2`
      set fib := (univ : Finset (RecItem G d P N1 r Λ Ls)).filter (fun S => S.1.1 = l)
      set Nmax := Fintype.card (Λ l.val)
      have hterm_le : ∀ S ∈ fib, ∀ α : Λ l.val,
          (hEq : S.1.1 = l) → α ∈ hEq ▸ S.1.2 →
          Real.exp (-(A * recLev S * recItemSz S)) ≤
            Real.exp (-(2 * Cdeg * (l.val : ℝ) * (S.1.2.card : ℝ))) *
              Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
              Real.exp (-(l.val : ℝ)) * Real.exp (-(S.1.2.card : ℝ)) := by
        intro S _ α hEq hαS
        cases S with
        | mk p hp =>
          cases p with
          | mk l' C =>
            dsimp at hEq hαS hp
            cases hEq
            have hn1 : 1 ≤ C.card := Finset.card_pos.2 ⟨α, hαS⟩
            have hslab := hslab_le α C.card (hp.2.2 α hαS)
            have hln : (l.val : ℝ) + (C.card : ℝ) ≤ 2 * (l.val : ℝ) * (C.card : ℝ) := by
              have hl1r : (1 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hl1
              have hn1r : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hn1
              nlinarith
            have hbc : (P.bcnt + 1) * (L.slab α : ℝ) ≤
                ((P.bcnt + 1) / cR) * ((l.val : ℝ) * (C.card : ℝ)) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
              have h1 := mul_le_mul_of_nonneg_left hslab (by linarith : 0 ≤ P.bcnt + 1)
              calc (P.bcnt + 1) * (L.slab α : ℝ) * cR
                  = (P.bcnt + 1) * (cR * (L.slab α : ℝ)) := by ring
                _ ≤ (P.bcnt + 1) * ((l.val : ℝ) * (C.card : ℝ)) := h1
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.2
            unfold recLev recItemSz
            dsimp
            rw [hAdef]
            have hsplitA : (2 * Cdeg + (P.bcnt + 1) / cR + 2) * (l.val : ℝ) * (C.card : ℝ) =
                2 * Cdeg * (l.val : ℝ) * (C.card : ℝ) +
                  ((P.bcnt + 1) / cR) * ((l.val : ℝ) * (C.card : ℝ)) +
                  2 * (l.val : ℝ) * (C.card : ℝ) := by ring
            linarith
      -- Map `fib` injectively into `C : Finset (Λ l.val)`
      let toC : RecItem G d P N1 r Λ Ls → Finset (Λ l.val) := fun S =>
        if h : S.1.1 = l then h ▸ S.1.2 else ∅
      have htoC_inj : Set.InjOn toC fib := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : S₁.1.1 = l := (mem_filter.1 hS₁).2
        have h2 : S₂.1.1 = l := (mem_filter.1 hS₂).2
        cases S₁ with | mk p₁ hp₁ => cases p₁ with | mk l₁ C₁ =>
        cases S₂ with | mk p₂ hp₂ => cases p₂ with | mk l₂ C₂ =>
        dsimp at h1 h2
        subst h1; subst h2
        dsimp [toC] at heq
        simp only at heq
        subst heq; rfl
      have hstep1 : ∑ S ∈ fib, Real.exp (-(A * recLev S * recItemSz S)) ≤
          ∑ α : Λ l.val, ∑ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n),
            ∑ _C ∈ (univ : Finset (Finset (Λ l.val))).filter
                (fun C => isConn H C ∧ α ∈ C ∧ C.card = n),
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) := by
        -- First bound each `S ∈ fib` by `∑ α ∈ toC S, bound(α, (toC S).card)`
        have hS1 : ∀ S ∈ fib, Real.exp (-(A * recLev S * recItemSz S)) ≤
            ∑ α ∈ toC S, Real.exp (-(2 * Cdeg * (l.val : ℝ) * ((toC S).card : ℝ))) *
              Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
              Real.exp (-(l.val : ℝ)) * Real.exp (-((toC S).card : ℝ)) := by
          intro S hS
          have hEq : S.1.1 = l := (mem_filter.1 hS).2
          have hne : (toC S).Nonempty := by
            cases S with | mk p hp => cases p with | mk l' C =>
            dsimp at hEq hp; subst hEq; simpa [toC] using hp.2.1.1
          obtain ⟨α₀, hα₀⟩ := hne
          have hα₀' : α₀ ∈ hEq ▸ S.1.2 := by simpa [toC, hEq] using hα₀
          have hcard : (toC S).card = S.1.2.card := by
            cases S with | mk p hp => cases p with | mk l' C =>
            dsimp at hEq; subst hEq; simp [toC]
          have hle := hterm_le S hS α₀ hEq hα₀'
          rw [← hcard] at hle
          exact hle.trans (single_le_sum
            (f := fun α => Real.exp (-(2 * Cdeg * (l.val : ℝ) * ((toC S).card : ℝ))) *
              Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
              Real.exp (-(l.val : ℝ)) * Real.exp (-((toC S).card : ℝ)))
            (fun _ _ => by positivity) hα₀)
        have h1 : ∑ S ∈ fib, Real.exp (-(A * recLev S * recItemSz S)) ≤
            ∑ C ∈ fib.image toC, ∑ α ∈ C,
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) := by
          rw [Finset.sum_image (fun x hx y hy hxy => htoC_inj hx hy hxy)]
          exact sum_le_sum hS1
        refine h1.trans ?_
        -- Swap `C` and `α`, then fiber `C` by `C.card`
        have hswap : ∑ C ∈ fib.image toC, ∑ α ∈ C,
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) =
            ∑ α : Λ l.val, ∑ C ∈ (fib.image toC).filter (fun C => α ∈ C),
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) := by
          have h1 : ∀ C : Finset (Λ l.val), ∑ α ∈ C,
                Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                  Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                  Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) =
              ∑ α : Λ l.val, if α ∈ C then
                Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                  Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                  Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) else 0 := fun C => by
            rw [← sum_filter]; congr 1; ext α; simp
          simp_rw [h1]
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_filter]
        rw [hswap]
        refine sum_le_sum fun α _ => ?_
        have hmaps : ∀ C ∈ (fib.image toC).filter (fun C => α ∈ C),
            C.card ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n) := by
          intro C hC
          have hαC : α ∈ C := (mem_filter.1 hC).2
          rw [mem_filter, mem_range]
          exact ⟨Nat.lt_succ_of_le (Finset.card_le_univ C), Finset.card_pos.2 ⟨α, hαC⟩⟩
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
        refine sum_le_sum fun n _ => ?_
        have hsubC : ((fib.image toC).filter (fun C => α ∈ C)).filter (fun C => C.card = n) ⊆
            (univ : Finset (Finset (Λ l.val))).filter (fun C => isConn H C ∧ α ∈ C ∧ C.card = n) := by
          intro C hC
          obtain ⟨hC1, hCcard⟩ := mem_filter.1 hC
          obtain ⟨hCimg, hαC⟩ := mem_filter.1 hC1
          obtain ⟨S, hSfib, rfl⟩ := mem_image.1 hCimg
          have hEq : S.1.1 = l := (mem_filter.1 hSfib).2
          have hconn : isConn H (toC S) := by
            cases S with | mk p hp => cases p with | mk l' C' =>
            dsimp at hEq hp; subst hEq; simpa [toC, H, L] using hp.2.1
          exact mem_filter.2 ⟨mem_univ _, hconn, hαC, hCcard⟩
        have hrew : ∀ C ∈ ((fib.image toC).filter (fun C => α ∈ C)).filter (fun C => C.card = n),
            Real.exp (-(2 * Cdeg * (l.val : ℝ) * (C.card : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(C.card : ℝ)) =
            Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) := fun C hC => by
          rw [(mem_filter.1 hC).2]
        rw [sum_congr rfl hrew]
        exact sum_le_sum_of_subset_of_nonneg hsubC fun _ _ _ => by positivity
      -- Bound the inner sums over `C` and `n`
      have hstep2 : ∀ α : Λ l.val,
          ∑ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n),
            ∑ _C ∈ (univ : Finset (Finset (Λ l.val))).filter
                (fun C => isConn H C ∧ α ∈ C ∧ C.card = n),
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) ≤
          2 * Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ)) := by
        intro α
        have hn_bd : ∀ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n),
            ∑ _C ∈ (univ : Finset (Finset (Λ l.val))).filter
                (fun C => isConn H C ∧ α ∈ C ∧ C.card = n),
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) ≤
            Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
              Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) := by
          intro n hn
          have hn1 : 1 ≤ n := (mem_filter.1 hn).2
          rw [sum_const, nsmul_eq_mul]
          have hcnt : (((univ : Finset (Finset (Λ l.val))).filter
              (fun C => isConn H C ∧ α ∈ C ∧ C.card = n)).card : ℝ) ≤
              Real.exp (2 * Cdeg * (l.val : ℝ) * (n : ℝ)) := by
            calc (((univ : Finset (Finset (Λ l.val))).filter
                    (fun C => isConn H C ∧ α ∈ C ∧ C.card = n)).card : ℝ)
                ≤ (4 * ((Δ : ℝ) + 1)) ^ (2 * n) := hTour.1 H Δ hdegH α n hn1
              _ ≤ (Real.exp (Cdeg * (l.val : ℝ))) ^ (2 * n) :=
                  pow_le_pow_left₀ (by positivity) h4Δ (2 * n)
              _ = Real.exp (2 * Cdeg * (l.val : ℝ) * (n : ℝ)) := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hcancel : Real.exp (2 * Cdeg * (l.val : ℝ) * (n : ℝ)) *
              Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) = 1 := by
            rw [← Real.exp_add]; simp
          calc (((univ : Finset (Finset (Λ l.val))).filter
                  (fun C => isConn H C ∧ α ∈ C ∧ C.card = n)).card : ℝ) *
                (Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                  Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                  Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)))
              ≤ Real.exp (2 * Cdeg * (l.val : ℝ) * (n : ℝ)) *
                  (Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ))) *
                    Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                    Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ))) :=
                mul_le_mul_of_nonneg_right hcnt (by positivity)
            _ = (Real.exp (2 * Cdeg * (l.val : ℝ) * (n : ℝ)) *
                  Real.exp (-(2 * Cdeg * (l.val : ℝ) * (n : ℝ)))) *
                  (Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                    Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ))) := by ring
            _ = _ := by rw [hcancel, one_mul]
        calc ∑ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n), _
            ≤ ∑ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n),
                Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) *
                  Real.exp (-(l.val : ℝ)) * Real.exp (-(n : ℝ)) := sum_le_sum hn_bd
          _ = (Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ))) *
                ∑ n ∈ (range (Nmax + 1)).filter (fun n => 1 ≤ n), Real.exp (-(n : ℝ)) := by
              rw [mul_sum]
          _ ≤ (Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ))) * 2 :=
              mul_le_mul_of_nonneg_left (sum_exp_neg_le_two_n13 _) (by positivity)
          _ = 2 * Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ)) := by ring
      -- Now sum over `α : Λ l.val` by `(j, R, b)` using candidate counts
      have hstep3 : ∑ α : Λ l.val,
            2 * Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ)) ≤
          8 * (P.nList : ℝ) * P.Ccnt * Zc * Real.exp (-(l.val : ℝ)) := by
        have hpart : ∑ α : Λ l.val, Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) =
            ∑ j ∈ range P.nList, ∑ R ∈ L.slabs,
              ((L.slabCnt j R : ℕ) : ℝ) * Real.exp (-(P.bcnt + 1) * (R : ℝ)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := L.lst)
            (fun α _ => mem_range.2 (hLok.2.1 α))]
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := L.slab)
            (fun α _ => mem_image_of_mem _ (mem_univ α))]
          refine sum_congr rfl fun R _ => ?_
          have hfeq : ((univ : Finset (Λ l.val)).filter (fun α => L.lst α = j)).filter
              (fun α => L.slab α = R) =
              (univ : Finset (Λ l.val)).filter (fun α => L.lst α = j ∧ L.slab α = R) := by
            ext α; simp
          rw [sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2], sum_const, nsmul_eq_mul, hfeq]
          rfl
        have hcnt : ∀ j R, ((L.slabCnt j R : ℕ) : ℝ) ≤ 2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc := by
          intro j R
          have hsplit : (univ.filter (fun α : Λ l.val => L.lst α = j ∧ L.slab α = R)) =
              (univ.filter (fun α : Λ l.val => L.lst α = j ∧ L.slab α = R ∧ L.sh α = true)) ∪
              (univ.filter (fun α : Λ l.val => L.lst α = j ∧ L.slab α = R ∧ L.sh α = false)) := by
            ext α; simp only [mem_filter, mem_union, mem_univ, true_and]
            cases L.sh α <;> simp
          have hle : ((L.slabCnt j R : ℕ) : ℝ) ≤
              ((univ.filter (fun α : Λ l.val => L.lst α = j ∧ L.slab α = R ∧ L.sh α = true)).card : ℝ) +
              ((univ.filter (fun α : Λ l.val => L.lst α = j ∧ L.slab α = R ∧ L.sh α = false)).card : ℝ) := by
            unfold LabLevel.slabCnt; rw [hsplit]; exact_mod_cast card_union_le _ _
          have h1 := hLok.2.2.2.2.2.2.2.2.2 j R true
          have h2 := hLok.2.2.2.2.2.2.2.2.2 j R false
          linarith
        have hsum_α : ∑ α : Λ l.val, Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) ≤
            4 * (P.nList : ℝ) * P.Ccnt * Zc := by
          rw [hpart]
          calc ∑ j ∈ range P.nList, ∑ R ∈ L.slabs,
                  ((L.slabCnt j R : ℕ) : ℝ) * Real.exp (-(P.bcnt + 1) * (R : ℝ))
              ≤ ∑ j ∈ range P.nList, ∑ R ∈ L.slabs,
                  (2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc) * Real.exp (-(P.bcnt + 1) * (R : ℝ)) :=
                sum_le_sum fun j _ => sum_le_sum fun R _ =>
                  mul_le_mul_of_nonneg_right (hcnt j R) (Real.exp_pos _).le
            _ = ∑ _j ∈ range P.nList, (2 * P.Ccnt * Zc * ∑ R ∈ L.slabs, Real.exp (-(R : ℝ))) := by
                refine sum_congr rfl fun j _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun R _ => ?_
                have : Real.exp (P.bcnt * R) * Real.exp (-(P.bcnt + 1) * R) = Real.exp (-(R : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc (2 * P.Ccnt * Real.exp (P.bcnt * R) * Zc) * Real.exp (-(P.bcnt + 1) * R)
                    = 2 * P.Ccnt * Zc * (Real.exp (P.bcnt * R) * Real.exp (-(P.bcnt + 1) * R)) := by ring
                  _ = _ := by rw [this]
            _ ≤ ∑ _j ∈ range P.nList, (2 * P.Ccnt * Zc * 2) :=
                sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (sum_exp_neg_le_two_n13 _)
                  (mul_nonneg (mul_nonneg (by norm_num) hCcnt) (by linarith))
            _ = 4 * (P.nList : ℝ) * P.Ccnt * Zc := by
                rw [sum_const, card_range, nsmul_eq_mul]; ring
        have hrew : ∑ α : Λ l.val, 2 * Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ)) * Real.exp (-(l.val : ℝ)) =
            2 * (∑ α : Λ l.val, Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ))) * Real.exp (-(l.val : ℝ)) := by
          rw [mul_sum, sum_mul]
        rw [hrew]
        have hfin : 2 * (∑ α : Λ l.val, Real.exp (-(P.bcnt + 1) * (L.slab α : ℝ))) * Real.exp (-(l.val : ℝ)) ≤
            2 * (4 * (P.nList : ℝ) * P.Ccnt * Zc) * Real.exp (-(l.val : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_α (by norm_num : (0 : ℝ) ≤ 2))
            (Real.exp_pos (-(l.val : ℝ))).le
        linarith
      exact hstep1.trans ((sum_le_sum fun α _ => hstep2 α).trans hstep3)
    · -- `l.val < N1`: the fiber is empty
      have hempty : (univ : Finset (RecItem G d P N1 r Λ Ls)).filter (fun S => S.1.1 = l) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ hEq
        exact hlN (hEq ▸ S.2.1)
      rw [hempty, sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCcnt)
        (by linarith)) (Real.exp_pos _).le
  -- Sum over `l : Fin (r + 1)`
  calc ∑ l : Fin (r + 1), ∑ S ∈ (univ : Finset (RecItem G d P N1 r Λ Ls)).filter (fun S => S.1.1 = l),
          Real.exp (-(A * recLev S * recItemSz S))
      ≤ ∑ l : Fin (r + 1), 8 * (P.nList : ℝ) * P.Ccnt * Zc * Real.exp (-(l.val : ℝ)) :=
        sum_le_sum fun l _ => hlev_bd l
    _ = 8 * (P.nList : ℝ) * P.Ccnt * Zc * ∑ l ∈ range (r + 1), Real.exp (-(l : ℝ)) := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => Real.exp (-(k : ℝ))) (r + 1)]
    _ ≤ 8 * (P.nList : ℝ) * P.Ccnt * Zc * 2 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_le_two_n13 _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCcnt) (by linarith))
    _ = CW * Zc := by rw [hCWdef]; ring

end CritFPTAS.SCLevelsN1518.N
