import CritFPTAS.SCShortDefs

/-!
# Proof of `nat_walk_root` (`SCShortN_nat_walk_root`, sorry-free)

Source: `proof/shortening.md:32–34`, `G9-VERDICT` S2–S3.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

private lemma initNatRunAux_ge {V : Type*} [DecidableEq V] (v : ℕ → V) :
    ∀ (m i : ℕ) (A : List V),
      (∀ k < m, A[k]? = some (v (i + k))) → m ≤ initNatRunAux v i A
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, i, [], h => by
      have := h 0 (Nat.zero_lt_succ m)
      simp at this
  | m + 1, i, x :: xs, h => by
      have h0 : x = v i := Option.some.inj (by simpa using h 0 (Nat.zero_lt_succ m))
      have htail : ∀ k < m, xs[k]? = some (v ((i + 1) + k)) := by
        intro k hk
        have hk' := h (k + 1) (Nat.succ_lt_succ hk)
        have hadd : i + (k + 1) = (i + 1) + k := by omega
        simpa [hadd] using hk'
      have ih := initNatRunAux_ge v m (i + 1) xs htail
      simp [initNatRunAux, h0]
      omega

private lemma bbSeg_length {V : Type*} (v : ℕ → V) (i o : ℕ) :
    (bbSeg v i o).length = (if i ≤ o then o - i else i - o) + 1 := by
  unfold bbSeg
  split_ifs <;> simp

private lemma bbSeg_getElem?_fwd {V : Type*} (v : ℕ → V) {i o k : ℕ}
    (hio : i ≤ o) (hk : k ≤ o - i) :
    (bbSeg v i o)[k]? = some (v (i + k)) := by
  unfold bbSeg
  simp only [hio, if_true, List.getElem?_map, List.getElem?_range (by omega : k < o - i + 1),
    Option.map_some]

private lemma bbSeg_getElem?_bwd {V : Type*} (v : ℕ → V) {i o k : ℕ}
    (hoi : o < i) (hk : k ≤ i - o) :
    (bbSeg v i o)[k]? = some (v (i - k)) := by
  unfold bbSeg
  have hnot : ¬ i ≤ o := by omega
  simp only [hnot, if_false, List.getElem?_map, List.getElem?_range (by omega : k < i - o + 1),
    Option.map_some]

/-- Proof of node `nat_walk_root` (`proof/shortening.md:32`). -/
theorem nat_walk_root_proof (n : ℕ) :
    CancelJoinStmt → Z1WitFreeStmt n → NatWalkRootStmt n := by
  intro hCJ hWF L b B Bbuf δ ω lam hn hL hB hlam hlam1 V _ G v geo hgeo i o T0 R Ostar mult θ
    hθ hmult y wy g offBackbone hRR dy hdy
  obtain ⟨arm, harm_eq, harm_wk, harm_nd, harm_hd, harm_len, harm_fwd, harm_lt, hreach,
    hoff, hD4, hK4⟩ := hRR.harm
  obtain ⟨hkwk, hkhd, hklt, hklen_ed, hknd⟩ := hgeo wy (v o) hreach
  have hklen_sub : (geo wy (v o)).length - 1 = dy := by
    rw [hdy] at hklen_ed
    exact_mod_cast hklen_ed
  have hklen : (geo wy (v o)).length = dy + 1 := by
    have hkne : (geo wy (v o)).length ≠ 0 :=
      fun h0 => hkwk.1 (List.eq_nil_of_length_eq_zero h0)
    omega
  have hcj := hCJ G arm (geo wy (v o)) (v i) wy (v o)
    harm_wk harm_nd harm_hd harm_lt hkwk hknd hkhd hklt
  obtain ⟨hjA, hjK, hlen_eq, _, _, _, hpref, _, _⟩ := hcj
  set j := (cancelJoin arm (geo wy (v o))).1
  set W := (cancelJoin arm (geo wy (v o))).2
  set lag := if i ≤ o then o - i else i - o
  have hio_of_nat : W = bbSeg v i o → j < y.length + 1 → i < o ∧ arm[1]? = some (v (i + 1)) := by
    intro hnat hjlt
    have h1lt : 1 + j < arm.length := by omega
    have hW1 : W[1]? = arm[1]? := hpref 1 h1lt
    rw [hnat] at hW1
    by_cases hio : i ≤ o
    · have hlt : i < o := lt_of_le_of_ne hio hRR.ho_ne.symm
      have hbb1 : (bbSeg v i o)[1]? = some (v (i + 1)) := bbSeg_getElem?_fwd v hio (by omega)
      exact ⟨hlt, by rw [← hW1, hbb1]⟩
    · have hoi : o < i := by omega
      have hbb1 : (bbSeg v i o)[1]? = some (v (i - 1)) := bbSeg_getElem?_bwd v hoi (by omega)
      exfalso
      exact harm_fwd (by omega) (by rw [← hW1, hbb1])
  refine ⟨W = bbSeg v i o, j, initNatRun v i arm, lag, ?_⟩
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro hclose
    exact hWF L b B Bbuf δ ω lam hn hL hB hlam hlam1 G v geo i o T0 R Ostar mult θ
      hθ hmult y wy g offBackbone hRR arm harm_eq harm_wk harm_nd harm_hd harm_len harm_fwd
      harm_lt dy hdy hclose
  · intro hnat
    have hlag_eq : lag + 2 * j = y.length + 1 + dy := by
      have hWlen : W.length = lag + 1 := by rw [hnat]; exact bbSeg_length v i o
      change W.length + 2 * j = arm.length + (geo wy (v o)).length - 1 at hlen_eq
      omega
    refine ⟨?_, hlag_eq⟩
    by_cases hjlt : j < y.length + 1
    · obtain ⟨hio, _⟩ := hio_of_nat hnat hjlt
      have hrun : arm.length - j ≤ initNatRunAux v i arm := by
        apply initNatRunAux_ge v (arm.length - j) i arm
        intro k hk
        have hkj : k + j < arm.length := by omega
        have hWk : W[k]? = arm[k]? := hpref k hkj
        rw [hnat] at hWk
        have hklag : k ≤ o - i := by
          have : lag = o - i := if_pos (le_of_lt hio)
          have hWlen : W.length = lag + 1 := by rw [hnat]; exact bbSeg_length v i o
          have : k < W.length := by
            have : W.length + 2 * j = arm.length + (geo wy (v o)).length - 1 := hlen_eq
            omega
          omega
        rw [← hWk, bbSeg_getElem?_fwd v (le_of_lt hio) hklag]
      unfold initNatRun
      omega
    · omega
  · intro hnat hjlt hoffB
    obtain ⟨_, harm1⟩ := hio_of_nat hnat hjlt
    exact (hoff hoffB).1 harm1
  · intro hnat hjlt hnoff
    obtain ⟨hio, _⟩ := hio_of_nat hnat hjlt
    have hlag_oi : lag = o - i := if_pos (le_of_lt hio)
    rw [hlag_oi]
    exact hD4 hnoff hio
  · intro hnoff
    have h4 := hK4 hnoff
    push_cast at h4 ⊢
    exact h4

end CritFPTAS.SCShort
