import CritFPTAS.SCLevelsStmts

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

lemma path_support_mem_pfrom {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (p : G.Path x y) : p.1.support ∈ Walks.pfrom G x := by
  refine Walks.mem_pfrom.2 ⟨?_, p.2.support_nodup, p.1.isChain_adj_support⟩
  cases p.1 <;> rfl

lemma walk_support_getLastD {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support.getLastD x = y := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast p.support_ne_nil]
  exact p.getLast_support

lemma fullBall_acyclic {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) {A L : ℕ}
    (hAL : A < L) (hU : ∀ γ ∈ Walks.pfrom G x, ∀ γ' ∈ Walks.pfrom G x,
      γ.length ≤ L + 1 → γ'.length ≤ L + 1 →
      γ.getLastD x = γ'.getLastD x → γ = γ') :
    (G.induce (SC.Phi.Geo3.ballLv G x A)).IsAcyclic := by
  classical
  have reach_of_ball : ∀ {z : V}, z ∈ SC.Phi.Geo3.ballLv G x A → G.Reachable x z := by
    intro z hz
    apply G.reachable_of_edist_ne_top
    change G.edist x z ≤ (A : ℕ∞) at hz
    intro htop
    have hn : ¬ (⊤ : ℕ∞) ≤ (A : ℕ∞) := by simp
    exact hn (htop ▸ hz)
  have dist_le_of_ball : ∀ {z : V}, z ∈ SC.Phi.Geo3.ballLv G x A → G.dist x z ≤ A := by
    intro z hz
    have hr := reach_of_ball hz
    have hle : (G.dist x z : ℕ∞) ≤ (A : ℕ∞) := by
      rw [hr.coe_dist_eq_edist]
      exact hz
    exact_mod_cast hle
  have predecessor : ∀ {w u : V}, w ∈ SC.Phi.Geo3.ballLv G x A →
      u ∈ SC.Phi.Geo3.ballLv G x A → G.Adj u w → G.dist x u ≤ G.dist x w →
      ∀ (pw : G.Path x w), pw.1.length = G.dist x w → u = pw.1.penultimate := by
    intro w u hw hu hadj hdist pw hpwLen
    obtain ⟨pu, hpuPath, hpuLen⟩ := (reach_of_ball hu).exists_path_of_dist
    have hwL := dist_le_of_ball hw
    have hnotmem : w ∉ pu.support := by
      intro hmem
      have hne : w ≠ u := hadj.ne.symm
      have htk : (pu.takeUntil w hmem).length = G.dist x w :=
        SimpleGraph.length_eq_dist_of_subwalk hpuLen (SimpleGraph.Walk.isSubwalk_takeUntil pu hmem)
      have hlt := SimpleGraph.Walk.length_takeUntil_lt_length hmem hne
      rw [htk, hpuLen] at hlt
      exact (not_lt_of_ge hdist) hlt
    have hconcatPath : (pu.concat hadj).IsPath := hpuPath.concat hnotmem hadj
    have hpwMem := path_support_mem_pfrom pw
    have hconcatMem : (pu.concat hadj).support ∈ Walks.pfrom G x := by
      refine Walks.mem_pfrom.2 ⟨?_, hconcatPath.support_nodup, (pu.concat hadj).isChain_adj_support⟩
      simp only [Walk.support_concat]
      rw [List.head?_append_of_ne_nil _ pu.support_ne_nil]
      cases pu <;> rfl
    have hpwShort : pw.1.support.length ≤ L + 1 := by
      rw [Walk.length_support pw.1]
      omega
    have hconcatShort : (pu.concat hadj).support.length ≤ L + 1 := by
      simp only [Walk.support_concat, List.length_append, List.length_singleton,
        Walk.length_support, hpuLen]
      omega
    have heqSupport := hU pw.1.support hpwMem (pu.concat hadj).support hconcatMem
      hpwShort hconcatShort (by rw [walk_support_getLastD, walk_support_getLastD])
    have heq : pw.1 = pu.concat hadj := Walk.ext_support heqSupport
    calc
      u = (pu.concat hadj).penultimate := by simp
      _ = pw.1.penultimate := by rw [← heq]
  intro u c hc
  let C := c.map (SimpleGraph.Embedding.induce _).toHom
  have hC : C.IsCycle := by
    dsimp [C]
    exact hc.map (SimpleGraph.Embedding.induce (G := G) _).injective
  have hCmem : ∀ z ∈ C.support, z ∈ SC.Phi.Geo3.ballLv G x A := by
    intro z hz
    have hs : C.support = c.support.map (SimpleGraph.Embedding.induce (G := G) _).toHom := by
      dsimp [C]
      apply Walk.support_map
    rw [hs] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact z'.property
  have hne : C.support.toFinset.Nonempty :=
    ⟨C.getVert 0, List.mem_toFinset.2 (C.getVert_mem_support 0)⟩
  obtain ⟨w, hw, hwmax⟩ := exists_max_image C.support.toFinset (G.dist x) hne
  have hwC : w ∈ C.support := List.mem_toFinset.1 hw
  let D := C.rotate w hwC
  have hD : D.IsCycle := hC.rotate hwC
  have hDne : ¬D.Nil := hD.not_nil
  have hsndC : D.snd ∈ C.support := by
    apply (C.mem_support_rotate_iff w hwC).1
    exact List.mem_of_mem_tail (D.snd_mem_tail_support hDne)
  have hpenC : D.penultimate ∈ C.support := by
    apply (C.mem_support_rotate_iff w hwC).1
    exact D.getVert_mem_support (D.length - 1)
  obtain ⟨pw, hpwPath, hpwLen⟩ := (reach_of_ball (hCmem w hwC)).exists_path_of_dist
  have hsnd := predecessor (hCmem w hwC) (hCmem D.snd hsndC) (D.adj_snd hDne).symm
    (hwmax D.snd (List.mem_toFinset.2 hsndC)) ⟨pw, hpwPath⟩ hpwLen
  have hpen := predecessor (hCmem w hwC) (hCmem D.penultimate hpenC) (D.adj_penultimate hDne)
    (hwmax D.penultimate (List.mem_toFinset.2 hpenC)) ⟨pw, hpwPath⟩ hpwLen
  exact hD.snd_ne_penultimate (hsnd.trans hpen.symm)

/-- **[CAP-RET]** (`LEVELS-VERDICT.md:265`; `LVCapRetStmt`). -/
theorem capret_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : P4Iface d) : LVCapRetStmt d := by
  classical
  obtain ⟨C, h₀, hC, H4⟩ := hP4
  refine ⟨10 + h₀, ?_⟩
  intro V _ _ G _ hdeg c x a hcx hcycle Cm hCm
  let h := 5 * (a + 2) + h₀
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlb : ((d : ℝ)⁻¹) ^ h < SCCutsPre.V0c G d x := by
    by_contra hn
    have hle : SCCutsPre.V0c G d x ≤ ((d : ℝ)⁻¹) ^ h := le_of_not_gt hn
    have hfull := (H4 V G hdeg).2.2 x h (by dsimp [h]; omega) hle
    have hsub : SC.Phi.Geo3.ballLv G c a ⊆ SC.Phi.Geo3.ballLv G x (a + 1) := by
      intro u hu
      change G.edist c u ≤ (a : ℕ∞) at hu
      change G.edist x u ≤ ((a + 1 : ℕ) : ℕ∞)
      calc
        G.edist x u ≤ G.edist x c + G.edist c u := G.edist_triangle
        _ ≤ (1 : ℕ∞) + (a : ℕ∞) :=
          add_le_add ((G.edist_eq_one_iff_adj.2 hcx.symm).le) hu
        _ = ((a + 1 : ℕ) : ℕ∞) := by simp [add_comm]
    have hAcyc := fullBall_acyclic x (A := a + 1) (L := h / 5)
      (by dsimp [h]; omega) hfull.2
    exact hcycle (hAcyc.embedding (G.induceHomOfLE hsub))
  have hpow : (0 : ℝ) < ((d : ℝ)⁻¹) ^ h := by positivity
  have hVx : 0 < SCCutsPre.V0c G d x := hpow.trans hlb
  have hinv : 1 / SCCutsPre.V0c G d x < (d : ℝ) ^ h := by
    simpa [one_div, inv_pow] using one_div_lt_one_div_of_lt hpow hlb
  have hlog : Real.logb d (1 / SCCutsPre.V0c G d x) < (h : ℝ) := by
    have hlt := Real.logb_lt_logb hd1 (by positivity) hinv
    simpa [Real.logb_pow, Real.logb_self_eq_one hd1] using hlt
  have hr : SCTransport.rIdx d (SCCutsPre.V0c G d x) ≤ h := by
    unfold SCTransport.rIdx
    exact Nat.ceil_le.2 hlog.le
  have h5 : 5 ≤ Cm := by omega
  exact hr.trans (calc
    h = (10 + h₀) + 5 * a := by dsimp [h]; omega
    _ ≤ Cm + Cm * a := Nat.add_le_add hCm (Nat.mul_le_mul_right a h5)
    _ = Cm * (1 + a) := by ring)

end CritFPTAS.SCLevels.N

#print axioms CritFPTAS.SCLevels.N.capret_proof
