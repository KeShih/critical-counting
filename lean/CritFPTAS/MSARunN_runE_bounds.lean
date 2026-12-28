import CritFPTAS.MSARunDefs
import CritFPTAS.MSAN_eta_inj
import CritFPTAS.MSAN_repZhat_eq

/-! RUN-M T8 transports the two run bounds in `MSA.BoundsK` (MSADefs.lean:397). -/

namespace CritFPTAS.MSARun

open CritFPTAS.KEnum
open CritFPTAS.MSA (MSAConsts)

variable {d : ℕ}

-- The abbreviations in MSARunNodes.lean:92–112 are local to the frozen interface.
section Objects

variable (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  (n : ℕ) (ε : ℚ)

private abbrev tabsR : ℕ → PublicTable V d := fun t => (MSA.runTabs MSATab.tabQ K V P n ε t).tab

private abbrev sEsR : (t : ℕ) → SuppEnum (tabsR K V P n ε t) :=
  fun t => (MSA.runTabs MSATab.tabQ K V P n ε t).enum

private abbrev itR : ℕ → LPair V d n :=
  MSA.repIterE (CompC.compressQS K.p) LOPerc.lmoPerc (ContactAsm.contactQE K.hd K.tab K.p) V P
    (tabsR K V P n ε) (sEsR K V P n ε) n (K.c.R d n ε) (K.c.gamma d n ε) (K.c.etaLT d n ε)
    (K.c.etaCT d n ε)

private abbrev conR (j t : ℕ) : ObjRepT V d × ObjRepT V d :=
  ContactAsm.contactQE K.hd K.tab K.p V P (tabsR K V P n ε) (sEsR K V P n ε) n
    (scalePairL (K.c.R d n ε) (itR K V P n ε j)) t (K.c.etaLT d n ε)

private abbrev linR (j : ℕ) : LPair V d n :=
  MSA.linPairE (ContactAsm.contactQE K.hd K.tab K.p) LOPerc.lmoPerc V P (tabsR K V P n ε)
    (sEsR K V P n ε) (scalePairL (K.c.R d n ε) (itR K V P n ε j)) (K.c.etaLT d n ε)

end Objects

/-- Bounds for the run with explicit enumerations (MSARunNodes.lean:329). -/
theorem runE_bounds_proof (K : MSAConsts d) (hB : MSA.BoundsK MSATab.tabQ K) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ), 1 ≤ N →
      K.c.steps d (Fintype.card V) (epsN N) ≤ (Fintype.card V + N + 2) ^ D ∧
      ∀ j : ℕ,
        (itR K V P (Fintype.card V) (epsN N) j).1.size +
            (itR K V P (Fintype.card V) (epsN N) j).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
        ∀ t : Fin (Fintype.card V),
          ((itR K V P (Fintype.card V) (epsN N) j).1 t).gauge ≤ 1 ∧
          ((itR K V P (Fintype.card V) (epsN N) j).2 t).gauge ≤ 1 ∧
          (conR K V P (Fintype.card V) (epsN N) j t).1.size +
              (conR K V P (Fintype.card V) (epsN N) j t).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
          ((linR K V P (Fintype.card V) (epsN N) j).1 t).size +
              ((linR K V P (Fintype.card V) (epsN N) j).2 t).size ≤
            (Fintype.card V + N + 2) ^ D ∧
          (conR K V P (Fintype.card V) (epsN N) j t).1.EndpointLE
            (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ) ∧
          (conR K V P (Fintype.card V) (epsN N) j t).2.EndpointLE
            (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ) := by
  obtain ⟨hKop, hKb, ⟨D, hD⟩, ⟨E, hE⟩, -⟩ := hB
  refine ⟨max D E, ?_⟩
  intro V _ _ P N hN
  let n := Fintype.card V
  let ε := epsN N
  let Dp := DampQ.dampQ V P n
  have hε : 0 < ε := epsN_pos hN
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (show (1 : ℚ) ≤ N by exact_mod_cast hN)
  have htabs : MSA.tabsH MSATab.tabQ K.tp P Dp n (K.c.s d n ε : ℝ) = tabsR K V P n ε :=
    funext fun t => MSA.tabsH_cast MSATab.tabQ K.tp P Dp n _ t
  have hI : MSA.selI MSATab.tabQ K V P (tabsR K V P n ε) (K.c.etaLT d n ε) = sEsR K V P n ε :=
    MSA.N.selI_run (@MSA.N.eta_inj) MSATab.tabQ K hKop hKb V P ε hε hε1
  have hC (t : ℕ) : MSA.selC MSATab.tabQ K V P (tabsR K V P n ε t) t (K.c.etaCT d n ε) =
      sEsR K V P n ε t :=
    MSA.N.selC_run (@MSA.N.eta_inj) MSATab.tabQ K hKop hKb V P ε hε hε1 t
  dsimp only [n, ε] at htabs hI hC
  -- The step identity from MSAN_repZhat_eq.lean:96 is needed here at every iteration.
  have hiter : runT K.c (MSA.tabsH MSATab.tabQ K.tp) (MSA.compressP MSATab.tabQ K)
      LOPerc.lmoPerc (MSA.contactP MSATab.tabQ K) V P Dp N =
      itR K V P (Fintype.card V) (epsN N) := by
    unfold runT itR
    beta_reduce
    rw [htabs]
    funext j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [repIterT, MSA.repIterE]
      rw [ih]
      unfold repStepT MSA.repStepE compressPairT MSA.compressPairE linPairT MSA.linPairE
      simp only [MSA.contactP, MSA.compressP, hI, hC]
  obtain ⟨_, hdamp⟩ := DampQ.dampSpecT_dampQ K.hd
  have hs := (hdamp V P n (Finset.card_le_univ _)).1
  obtain ⟨hsteps, hsize⟩ := hD V P Dp N hN hs
  have hbase : 1 ≤ n + N + 2 := by omega
  have hp := Nat.pow_le_pow_right hbase (le_max_left D E)
  have he : (((n + N + 2) ^ E : ℕ) : ℝ) ≤ (((n + N + 2) ^ max D E : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right hbase (le_max_right D E))
  refine ⟨hsteps.trans hp, ?_⟩
  intro j
  obtain ⟨hit, hlevels⟩ := hsize j
  rw [hiter] at hit
  refine ⟨hit.trans hp, ?_⟩
  have hg : GoodPairL (itR K V P n ε j) := by
    cases j with
    | zero => exact goodPairL_zero
    | succ j =>
      have hc (u : ℕ) (m : MixRepT V d) :=
        CompC.compressWith_adm (CITN.citN K.p) K.p.kc V P (tabsR K V P n ε u)
          (sEsR K V P n ε u) u m (K.c.etaCT d n ε)
      exact ⟨fun u => hc u _, fun u => hc u _⟩
  intro t
  have hsz := hlevels t
  have hend := hE V P Dp N hN hs j t
  rw [hiter] at hsz hend
  beta_reduce at hsz hend
  rw [htabs] at hsz hend
  simp only [linPairT, MSA.contactP, hI] at hsz hend
  exact ⟨(hg.1 t).2, (hg.2 t).2, hsz.1.trans hp, hsz.2.trans hp,
    SpecV3N.runEndpointBoundT_v3_endpointLE_mono hend.1 (Nat.cast_nonneg _) he,
    SpecV3N.runEndpointBoundT_v3_endpointLE_mono hend.2 (Nat.cast_nonneg _) he⟩

#print axioms runE_bounds_proof

end CritFPTAS.MSARun
