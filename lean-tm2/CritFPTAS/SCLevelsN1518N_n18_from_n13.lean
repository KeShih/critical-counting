import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b quick node `n18_from_n13` (`levels.md:259–263`)

Proves `N18FromN13Stmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n18_from_n13_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCLevels

private theorem mR_eq_of_compOf_n18 {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {mR : Λ → ℕ} (hmR : ∀ α β, H.Adj α β → mR α = mR β)
    {S : Finset Λ} {α β : Λ} (hα : α ∈ S) (hβ : β ∈ compOf H S α) : mR β = mR α := by
  obtain ⟨_, hreach⟩ := (mem_compOf_iff hα).1 hβ
  obtain ⟨p⟩ := hreach
  suffices h : ∀ {u v : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk u v → mR v.1 = mR u.1 from h p
  intro u v q
  induction q with
  | nil => rfl
  | @cons x y z hxy _ ih => exact ih.trans (hmR x.1 y.1 hxy).symm

/-- **Node 10 (`n18_from_n13`) proved** (`levels.md:259–263`): derives `LVN18Stmt d` from
`LVN13Stmt d` and root `SCLevels.n18_count_of_record`. -/
theorem n18_from_n13_proof {d : ℕ} (hd : 2 ≤ d) : N18FromN13Stmt d := by
  classical
  intro h13 rc P C2t m_lab hm_lab hP hTree
  obtain ⟨δmax, hδmax, h13'⟩ := h13 P C2t hP hTree
  refine ⟨δmax, hδmax, fun δ hδ hδle => ?_⟩
  obtain ⟨r0, C13, hr0, hC13, h13''⟩ := h13' δ hδ hδle
  set C18 : ℝ := max (max ((m_lab : ℝ) * C13) ((b2N13 d : ℝ) * δ)) 1 with hC18def
  have hC18_pos : 0 < C18 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC18_1 : (m_lab : ℝ) * C13 ≤ C18 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC18_2 : (b2N13 d : ℝ) * δ ≤ C18 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨r0, C18, hr0, hC18_pos, ?_⟩
  intro N1 hN1 V _ _ G _ hdeg v t hbb rp hRec ν hν hν1 hac m₁ o₁ r
  set J := winLongRows rp m₁ o₁ with hJdef
  obtain ⟨Λ, _, _, Ls, lab, hLabOK, hLow, _, hEllRet, _, hLabMult⟩ := hRec m₁ o₁
  have hZ1 : 1 ≤ zN5 G d (bbList v t) := zN5_ge_one G hd hdeg _
  have hK0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC G d) :=
    SCProb.kl_nonneg_of_le ν _ hν (muC_nonneg G hd) hac (by rw [muC_sum G hd, hν1])
  -- Rewrite the filtered card as a sum of indicators over `{i // i ∈ J}`
  have hcard_eq : ∀ σ,
      ((((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
          ellC rp i σ ≤ r ∧ r < rp.F.R i)).card : ℕ) : ℝ) =
        ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (ellC rp i.1 σ ≤ r ∧ r < rp.F.R i.1) := by
    intro σ
    rw [Finset.sum_coe_sort J (fun i => Probe3LEVELS.ind (ellC rp i σ ≤ r ∧ r < rp.F.R i))]
    have hfilt : (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
        ellC rp i σ ≤ r ∧ r < rp.F.R i) =
        J.filter (fun i => ellC rp i σ ≤ r ∧ r < rp.F.R i) := by
      ext i
      rw [hJdef, winLongRows, mem_filter, mem_filter, mem_filter]
      tauto
    rw [hfilt, ← Finset.sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : ellC rp i σ ≤ r ∧ r < rp.F.R i <;> simp [Probe3LEVELS.ind, h]
  simp_rw [hcard_eq]
  by_cases hr : N1 ≤ r
  · -- High levels `r ≥ N1`: apply `n18_count_of_record` + `LVN13Stmt`
    let gate : {i // i ∈ J} → (V → Bool) → Prop := fun i σ => ellC rp i.1 σ ≤ r ∧ r < rp.F.R i.1
    let Rec := recSet G P N1 r δ Λ Ls
    let sel : Finset (RecItem G d P N1 r Λ Ls) → {i // i ∈ J} → Prop :=
      fun q i => ∃ S ∈ q, ∃ (k : Fin 3) (hR : S.1.1.val < rp.F.R i.1),
        lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2
    have hsel : ∀ σ (i : {i // i ∈ J}), gate i σ → sel (Rec σ) i := by
      intro σ i ⟨hell, hR⟩
      obtain ⟨l, hN1l, hlr, k, hret⟩ := hEllRet r hr σ i hR hell
      set α := lab l ⟨(i, k), lt_of_le_of_lt hlr hR⟩
      set H := (Ls l).prox G P.K0 l
      set mR := (Ls l).mR P.c0 l
      set mSet := markedSet (Real.exp (-δ * l)) ((Ls l).S G) σ
      set C := compOf H mSet α
      have hαm : α ∈ mSet := mem_filter.2 ⟨mem_univ _, hret.1⟩
      have hmRall : ∀ β ∈ C, mR β ≤ C.card := fun β hβ => by
        dsimp [mR]
        rw [mR_eq_of_compOf_n18 (fun _ _ h => (Ls l).mR_eq_of_prox G P.K0 l P.c0 h) hαm hβ]
        exact hret.2
      let S : RecItem G d P N1 r Λ Ls :=
        ⟨⟨⟨l, Nat.lt_succ_of_le hlr⟩, C⟩, hN1l, isConn_compOf hαm, hmRall⟩
      have hSmem : S ∈ Rec σ := by
        unfold Rec recSet
        rw [mem_filter]
        exact ⟨mem_univ _, α, mem_compOf_self hαm, rfl⟩
      exact ⟨S, hSmem, k, lt_of_le_of_lt hlr hR, mem_compOf_self hαm⟩
    have hsz : ∀ q : Finset (RecItem G d P N1 r Λ Ls),
        ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i) ≤ (m_lab : ℝ) * recSz q := by
      intro q
      have h1 : ∀ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i) ≤
          ∑ S ∈ q, ∑ k : Fin 3,
            Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2) := by
        intro i
        by_cases hs : sel q i
        · obtain ⟨S, hSq, k, hR, hk⟩ := hs
          rw [Probe3LEVELS.ind_true ⟨S, hSq, k, hR, hk⟩]
          calc (1 : ℝ) = Probe3LEVELS.ind (∃ hR' : S.1.1.val < rp.F.R i.1,
                  lab S.1.1.val ⟨(i, k), hR'⟩ ∈ S.1.2) := (Probe3LEVELS.ind_true ⟨hR, hk⟩).symm
            _ ≤ ∑ k' : Fin 3, Probe3LEVELS.ind (∃ hR' : S.1.1.val < rp.F.R i.1,
                  lab S.1.1.val ⟨(i, k'), hR'⟩ ∈ S.1.2) :=
                single_le_sum (f := fun k' : Fin 3 => Probe3LEVELS.ind
                  (∃ hR' : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k'), hR'⟩ ∈ S.1.2))
                  (fun _ _ => Probe3LEVELS.ind_nonneg _) (mem_univ k)
            _ ≤ ∑ S' ∈ q, ∑ k' : Fin 3, Probe3LEVELS.ind (∃ hR' : S'.1.1.val < rp.F.R i.1,
                  lab S'.1.1.val ⟨(i, k'), hR'⟩ ∈ S'.1.2) :=
                single_le_sum (f := fun S' => ∑ k' : Fin 3, Probe3LEVELS.ind
                  (∃ hR' : S'.1.1.val < rp.F.R i.1, lab S'.1.1.val ⟨(i, k'), hR'⟩ ∈ S'.1.2))
                  (fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _) hSq
        · rw [Probe3LEVELS.ind_false hs]
          exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Probe3LEVELS.ind_nonneg _
      calc ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (sel q i)
          ≤ ∑ i : {i // i ∈ J}, ∑ S ∈ q, ∑ k : Fin 3,
              Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R i.1, lab S.1.1.val ⟨(i, k), hR⟩ ∈ S.1.2) :=
            sum_le_sum fun i _ => h1 i
        _ = ∑ S ∈ q, ∑ x : {i // i ∈ J} × Fin 3,
              Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) := by
            rw [sum_comm]
            exact sum_congr rfl fun S _ =>
              (Fintype.sum_prod_type (fun x : {i // i ∈ J} × Fin 3 =>
                Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2))).symm
        _ ≤ ∑ S ∈ q, (m_lab : ℝ) * recItemSz S := by
            refine sum_le_sum fun S _ => ?_
            let Act := {x : {i // i ∈ J} × Fin 3 // S.1.1.val < rp.F.R x.1.1}
            have hact : ∑ x : {i // i ∈ J} × Fin 3,
                  Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1, lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) =
                ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) := by
              symm
              have hfilt : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
                  ∑ x ∈ (univ : Finset ({i // i ∈ J} × Fin 3)).filter
                    (fun x => S.1.1.val < rp.F.R x.1.1),
                    Probe3LEVELS.ind (∃ hR : S.1.1.val < rp.F.R x.1.1,
                      lab S.1.1.val ⟨x, hR⟩ ∈ S.1.2) := by
                refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
                · intro y _; exact mem_filter.2 ⟨mem_univ _, y.2⟩
                · intro y₁ _ y₂ _ h; exact Subtype.ext h
                · intro x hx; exact ⟨⟨x, (mem_filter.1 hx).2⟩, mem_univ _, rfl⟩
                · intro y _; congr 1; exact propext ⟨fun h => ⟨y.2, h⟩, fun ⟨_, h⟩ => h⟩
              rw [hfilt, sum_filter]
              refine sum_congr rfl fun x _ => ?_
              by_cases hR : S.1.1.val < rp.F.R x.1.1
              · rw [if_pos hR]
              · rw [if_neg hR, Probe3LEVELS.ind_false (fun ⟨hR', _⟩ => hR hR')]
            rw [hact]
            have hfib : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
                ∑ α ∈ S.1.2, (((univ : Finset Act).filter (fun y => lab S.1.1.val y = α)).card : ℝ) := by
              have hleft : ∑ y : Act, Probe3LEVELS.ind (lab S.1.1.val y ∈ S.1.2) =
                  ∑ y ∈ (univ : Finset Act).filter (fun y => lab S.1.1.val y ∈ S.1.2), (1 : ℝ) := by
                rw [sum_filter]
                refine sum_congr rfl fun y _ => ?_
                by_cases h : lab S.1.1.val y ∈ S.1.2 <;> simp [Probe3LEVELS.ind, h]
              rw [hleft, ← Finset.sum_fiberwise_of_maps_to (g := lab S.1.1.val)
                (fun y hy => (mem_filter.1 hy).2)]
              refine sum_congr rfl fun α hα => ?_
              have hfeq : ((univ : Finset Act).filter (fun y => lab S.1.1.val y ∈ S.1.2)).filter
                  (fun y => lab S.1.1.val y = α) =
                  (univ : Finset Act).filter (fun y => lab S.1.1.val y = α) := by
                ext y; simp only [mem_filter, mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ hα, h⟩⟩
              rw [hfeq, sum_const, nsmul_eq_mul, mul_one]
            rw [hfib]
            calc ∑ α ∈ S.1.2, (((univ : Finset Act).filter (fun y => lab S.1.1.val y = α)).card : ℝ)
                ≤ ∑ _α ∈ S.1.2, (m_lab : ℝ) :=
                  sum_le_sum fun α _ => by exact_mod_cast hLabMult S.1.1.val S.2.1 α
              _ = (m_lab : ℝ) * recItemSz S := by
                  unfold recItemSz; rw [sum_const, nsmul_eq_mul, mul_comm]
        _ = (m_lab : ℝ) * recSz q := by unfold recSz; rw [mul_sum]
    have hrec := h13'' N1 hN1 V G hdeg (zN5 G d (bbList v t)) hZ1 Λ Ls hLabOK r hr ν hν hν1 hac
    have hcnt := n18_count_of_record ν hν hν1 gate Rec sel recSz (Nat.cast_nonneg m_lab) hsel hsz hrec
    have hexp : Real.exp ((b2N13 d : ℝ) * δ * r) ≤ Real.exp (C18 * r) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC18_2 (Nat.cast_nonneg r))
    have hZK : 0 ≤ zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d) := by linarith
    calc ∑ σ, ν σ * ∑ i : {i // i ∈ J}, Probe3LEVELS.ind (gate i σ)
        ≤ (m_lab : ℝ) * (C13 * Real.exp ((b2N13 d : ℝ) * δ * r) *
            (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d))) := hcnt
      _ = ((m_lab : ℝ) * C13) * Real.exp ((b2N13 d : ℝ) * δ * r) *
            (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d)) := by ring
      _ ≤ C18 * Real.exp (C18 * r) *
            (zN5 G d (bbList v t) + SCProb.kl ν (SCCutsPre.muC G d)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hC18_1 hexp (Real.exp_pos _).le hC18_pos.le) hZK
  · -- Low levels `r < N1`: the filtered set is empty by `hLow`
    have hrlt : r < N1 := Nat.lt_of_not_ge hr
    have hzero : ∑ σ, ν σ * ∑ i : {i // i ∈ J},
        Probe3LEVELS.ind (ellC rp i.1 σ ≤ r ∧ r < rp.F.R i.1) = 0 := by
      refine sum_eq_zero fun σ _ => ?_
      have hinner : ∑ i : {i // i ∈ J},
          Probe3LEVELS.ind (ellC rp i.1 σ ≤ r ∧ r < rp.F.R i.1) = 0 := by
        refine sum_eq_zero fun i _ => Probe3LEVELS.ind_false fun ⟨hell, hR⟩ => ?_
        exact absurd hell (not_le.2 (hLow i.1 i.2 σ r hrlt hR))
      rw [hinner, mul_zero]
    rw [hzero]
    exact mul_nonneg (mul_nonneg hC18_pos.le (Real.exp_pos _).le) (by linarith)

end CritFPTAS.SCLevelsN1518.N
