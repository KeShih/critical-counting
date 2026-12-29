import CritFPTAS.SCCutsPreStmts
import CritFPTAS.scclkrowsN_bFail_le
import CritFPTAS.SCTransportN_sop_splice

/-!
# CUTS-PRE node [P4-FAIL] `p4_fail`: proof (the frozen type `P4FailStmt`)

Source (cuts.md:34): "the probability `b_j(x)` of a first failure through step `j` is at most
`C Σ_{l<j} G_l(D+m)(x)`". Frozen statement `P4FailStmt` (`SCCutsPreStmts.lean:223`, v1 sha256
`f6a23d61…`); template `SCCutsPreNodes.lean:107` (`theorem p4_fail {d : ℕ} (hd : 2 ≤ d) :
P4FailStmt d`). No `may_assume` inputs.

## Proof (constant `C = 2`, for every `d ≥ 1`)

`b_j(x) = Walks.failProb G d j x = Σ_{live l from x, |l| ≤ j} Pr(P = l)` (`Walks.sum_disp_len`, the
law of the stopping time). The display law splits by failure type (`SCClkRows.NP.bFail_le_disp_le`):
a display `l` with head `v` stops at a missing slot or at a step back to an earlier neighbour
`u ∈ backs l` of `v` other than its predecessor, so `Pr(P = l) ≤ d^{-(|l|-1)} m(v) + |backs l| d^{-|l|}`.

* *Missing slots* (`live_green_succ`): a live prefix from `x` with head `y` and `|l| ≤ h+1` is a
  simple path `y → x` of length `|l| - 1 ≤ h`, so `Σ_{|l| ≤ h+1} d^{-(|l|-1)} f(head l) ≤
  Σ_y G_{≤h}(x,y) f(y)` for `f ≥ 0`.
* *Back steps* (`backs_succ`): a pair `(l, u)` with `l = v :: p :: A ++ u :: B`, `u ∈ backs l`, is
  the image of (the live prefix `u :: B` from `x` ending at the first occurrence of the repeated
  vertex `u`, the oriented cycle `(v :: p :: A).reverse` through `u`), with
  `d^{-|l|} = d^{-(|u::B|-1)} d^{-(|A|+3)}`; the oriented cycles through `u` weigh `2 D(u)`
  (`Walks.cycD_eq`; `cycleSum` and `Walks.cycD` have the same body).

Hence `b_{h+1}(x) ≤ 2 Σ_y G_{≤h}(x,y)(m(y) + D(y)) = 2 Σ_{l<h+1} Σ_y G_l(x,y)(D(y) + m(y))`
(`SCTransport.SPLAux.greenLe_eq_sum_greenLen`; `SCGreen.missFrac` and `SCGen.degDefect` have the
same body), and `b_0(x) = 0` (`Walks.survLen_one`).

The two helper lemmas are the root lemmas `SCClkRows.NP.bFail_le_live_green` and
`SCClkRows.NP.bFail_le_backs` (scclkrows node [BFAIL], `scclkrowsN_bFail_le.lean`) adapted to the
sharper length cutoff: those lemmas bound `Σ_{|l| ≤ h}` by `G_{≤h}`, while the frozen statement
needs `Σ_{|l| ≤ h+1}` against `G_{≤h} = Σ_{l<h+1} G_l` (a prefix with `h+1` vertices has `h` steps).
The proofs are copied with the filter `|l| ≤ h` replaced by `|l| ≤ h+1`.

Reused (root, exact names): `Walks.sum_disp_len`, `Walks.failProb_eq`, `Walks.survLen_one`,
`Walks.disp`, `Walks.liveSet`, `Walks.mem_liveSet`, `Walks.live_ne_nil`, `Walks.wd`,
`Walks.wd_nonneg`, `Walks.pl`, `Walks.gw`, `Walks.headD_eq_iff`, `Walks.backs`,
`Walks.mem_backs_iff`, `Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_surj`,
`Walks.OC`, `Walks.mem_OC`, `Walks.cw`, `Walks.cycD_eq`, `Walks.cycD_nonneg`,
`SCGreen.greenLe_eq_gw`, `SCGreen.greenLe_symm`, `SCGreen.greenLe_nonneg`,
`SCGreen.missFrac_nonneg`, `SCClkRows.NP.bFail_le_disp_le`, `SCClkRows.NP.bFail_le_cycleSum_eq`,
`SCTransport.SPLAux.greenLe_eq_sum_greenLen`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p4_fail_aux

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **Live prefixes against `G_{≤h}`, sharp cutoff** (adapted from
`SCClkRows.NP.bFail_le_live_green`): `Σ_{live l from x, |l| ≤ h+1} d^{-(|l|-1)} f(head l) ≤
Σ_y G_{≤h}(x,y) f(y)` for `f ≥ 0` (a live prefix with `h+1` vertices is a simple path of length
`h`). -/
theorem live_green_succ (x : V) (h : ℕ) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1), Walks.wd d l * f (l.headD x) ≤
      ∑ y, SCGreen.greenLe G d h x y * f y := by
  rw [← Finset.sum_fiberwise ((Walks.liveSet G x).filter (fun l => l.length ≤ h + 1))
    (fun l => l.headD x) (fun l => Walks.wd d l * f (l.headD x))]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [SCGreen.greenLe_symm, SCGreen.greenLe_eq_gw, Walks.gw, Finset.sum_mul]
  calc ∑ l ∈ ((Walks.liveSet G x).filter (fun l => l.length ≤ h + 1)).filter
          (fun l => l.headD x = y), Walks.wd d l * f (l.headD x)
      = ∑ l ∈ ((Walks.liveSet G x).filter (fun l => l.length ≤ h + 1)).filter
          (fun l => l.headD x = y), Walks.wd d l * f y :=
        Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
    _ ≤ ∑ l ∈ (Walks.pl G y x).filter (fun l => l.length - 1 ≤ h), Walks.wd d l * f y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun l _ _ => mul_nonneg (Walks.wd_nonneg d l) (hf y)
        intro l hl
        simp only [Finset.mem_filter] at hl
        obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hl
        have hne := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hl1)
        rw [Finset.mem_filter, Walks.pl, Finset.mem_filter]
        exact ⟨⟨hl1, (Walks.headD_eq_iff hne).1 hl3⟩, by omega⟩

/-- **Back steps close oriented cycles, sharp cutoff** (adapted from
`SCClkRows.NP.bFail_le_backs`): `Σ_{live l from x, |l| ≤ h+1} |backs l| d^{-|l|} ≤
Σ_y G_{≤h}(x,y) · 2D(y)`. The repeated vertex `u` is charged at its first occurrence. -/
theorem backs_succ (x : V) (h : ℕ) :
    ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1),
        ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length ≤
      ∑ y, SCGreen.greenLe G d h x y * (2 * cycleSum G d y) := by
  have e1 : ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1),
        ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length =
      ∑ p ∈ Walks.dp ((Walks.liveSet G x).filter (fun l => l.length ≤ h + 1)) (Walks.backs G),
        ((d : ℝ)⁻¹) ^ p.1.length := by
    rw [Walks.sum_dp]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ τ ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1),
        Walks.wd d τ * (2 * cycleSum G d (τ.headD x)) =
      ∑ q ∈ Walks.dp ((Walks.liveSet G x).filter (fun l => l.length ≤ h + 1))
          (fun τ => Walks.OC G (τ.headD x)), Walks.wd d q.1 * Walks.cw d q.2 := by
    rw [Walks.sum_dp]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only
    rw [← Finset.mul_sum, SCClkRows.NP.bFail_le_cycleSum_eq, Walks.cycD_eq]
    ring
  rw [e1]
  refine le_trans ?_ (live_green_succ x h (fun y => 2 * cycleSum G d y)
    (fun y => mul_nonneg (by norm_num) (Walks.cycD_nonneg d y)))
  rw [e2]
  refine Walks.sum_le_of_surj (fun q => (q.2.reverse ++ q.1, q.1.headD x))
    (fun p => by positivity) ?_ ?_
  · -- every pair `(l, u)` with `u ∈ backs l` comes from a prefix and an oriented cycle
    rintro ⟨l, u⟩ hp
    rw [Walks.mem_dp] at hp
    obtain ⟨hl, hu⟩ := hp
    dsimp only at hl hu
    rw [Finset.mem_filter, Walks.mem_liveSet] at hl
    obtain ⟨hlive, hlen⟩ := hl
    obtain ⟨v, p, r, rfl, hvu, hur⟩ := Walks.mem_backs_iff.1 hu
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hur
    have heq : v :: p :: (A ++ u :: B) = (v :: p :: A) ++ (u :: B) := by simp
    obtain ⟨hlast, hnd, hch⟩ := hlive
    rw [heq] at hlast hnd hch
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
    rw [List.isChain_append] at hch
    obtain ⟨hch1, hch2, hch3⟩ := hch
    have hu1 : u ∉ v :: p :: A := fun hm => hdisj u hm u (by simp) rfl
    refine ⟨(u :: B, (v :: p :: A).reverse), ?_, ?_⟩
    · rw [Walks.mem_dp]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, Walks.mem_liveSet]
        refine ⟨⟨?_, hnd2, hch2⟩, ?_⟩
        · rw [List.getLast?_append] at hlast
          simpa using hlast
        · simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
      · rw [List.headD_cons, Walks.mem_OC]
        refine ⟨by simp, ?_, List.isChain_reverse.2 (hch1.imp fun _ _ h => h.symm), ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨by rwa [List.mem_reverse], List.nodup_reverse.2 hnd1⟩
        · intro c hc
          rw [List.head?_reverse] at hc
          exact (hch3 c hc u (by simp)).symm
        · intro c hc
          rw [List.getLast?_reverse] at hc
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc
          exact hvu
    · simp
  · -- the weights match: `d^{-|l|} = d^{-(|τ|-1)} d^{-(|s|+1)}`
    rintro ⟨τ, s⟩ hq
    rw [Walks.mem_dp] at hq
    obtain ⟨hτ, -⟩ := hq
    dsimp only at hτ ⊢
    rw [Finset.mem_filter, Walks.mem_liveSet] at hτ
    have hne := Walks.live_ne_nil hτ.1
    have h1 : 1 ≤ τ.length := List.length_pos_iff.2 hne
    simp only [Walks.wd, Walks.cw, List.length_append, List.length_reverse]
    rw [← pow_add]
    exact le_of_eq (congrArg _ (by omega))

/-- **First failure by step `h+1`** (cuts.md:34), with `C = 2`, for every `d ≥ 1`:
`b_{h+1}(x) ≤ 2 Σ_y G_{≤h}(x,y)(m(y) + D(y))`. -/
theorem failProb_succ_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) :
    Walks.failProb G d (h + 1) x ≤
      2 * ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y) := by
  have hm := live_green_succ (G := G) (d := d) x h (SCGreen.missFrac G d)
    (SCGreen.missFrac_nonneg G d hdeg)
  have hb := backs_succ (G := G) (d := d) x h
  have hsplit : Walks.failProb G d (h + 1) x ≤
      ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1),
          Walks.wd d l * SCGreen.missFrac G d (l.headD x) +
        ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h + 1),
          ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length := by
    rw [← Walks.sum_disp_len, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l hl =>
      SCClkRows.NP.bFail_le_disp_le hd ((Walks.mem_liveSet G).1 (Finset.mem_filter.1 hl).1)
  refine hsplit.trans ((add_le_add hm hb).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hg := SCGreen.greenLe_nonneg G d h x y
  have hmy := SCGreen.missFrac_nonneg G d hdeg y
  nlinarith [mul_nonneg hg hmy]

/-- `b_0(x) = 0`: the walk has not moved. -/
theorem failProb_zero (x : V) : Walks.failProb G d 0 x = 0 := by
  rw [Walks.failProb_eq, Walks.survLen_one, sub_self]

/-- `G_{≤h}(m + D) = Σ_{l<h+1} G_l(D + m)` (`SCGreen.missFrac` and `SCGen.degDefect` have the same
body). -/
theorem greenLe_form (h : ℕ) (x : V) :
    ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y) =
      ∑ l ∈ range (h + 1), ∑ y, Walks.greenLen G d l x y *
        (cycleSum G d y + SCGen.degDefect G d y) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [SCTransport.SPLAux.greenLe_eq_sum_greenLen, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_comm]
  rfl

end aux

end p4_fail_aux

/-- **[P4-FAIL]** (cuts.md:34: "the probability `b_j(x)` of a first failure through step `j` is at
most `C Σ_{l<j} G_l(D+m)(x)`"). Signature verbatim from the frozen template
(`SCCutsPreNodes.lean:107`), `C = 2`. -/
theorem p4_fail_proof {d : ℕ} (hd : 2 ≤ d) : P4FailStmt d := by
  refine ⟨2, by norm_num, fun V _ _ G _ hdeg j x => ?_⟩
  rcases j with _ | h
  · rw [p4_fail_aux.failProb_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  · rw [← p4_fail_aux.greenLe_form]
    exact p4_fail_aux.failProb_succ_le (by omega) hdeg h x

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p4_fail_proof
