import CritFPTAS.ScaleL2Short

/-!
# Lemma 2 (round 6): the geometric nodes of the clean / unclean decomposition

Source: `proof/scale.md` §4 lines 105–124, §3 lines 71–74. Design: `HYPM-design.md`, "Round 6
handoff". **Status (end of round 6, prover round 2): all six nodes are proved**:
`l2_split` (`ScaleL2Split.l2_split_proof`), `l2_endpt` (`ScaleL2Endpt.l2_endpt_proof`),
`l2_hlow` (`ScaleL2HlowB.l2_hlow_proof`), `l2_late_geo` (`ScaleL2Green.l2_late_geo_proof`),
`l2_indep` (`ScaleL2Indep.l2_indep_proof`) and `l2_short` (`ScaleL2Short.l2_short_proof`), so
`scale_lemma2` has no `sorry`.

Notation at a far launch: `w` (time `t`, state `st`, launch vertex `v = st.cur`),
`FullR Nf w`, regular ball of radius `n = Nf/3` (`en_ball`), letter `ℓ` selecting slot
`a = ℓ.1 ℓ.2` (child `ext w ℓ`), marked trees `inner st a B` (all roots other than `a`), target
slot `b ≠ a` with target `z` (`Xat st [b] z`). "`b` later in `ℓ`" is `ℓ.2 < ℓ.1.symm b` (`z` is
still present after the launch); "`b` earlier" is `ℓ.1.symm b < ℓ.2` (`z` erased at the launch).

* `l2_split` (L2-CLEAN/UNCLEAN split): before the first entry `z` cannot be reached (`z ∈ inner 0`);
  from an entry row (depth `B` of some tree) the depth in `b`'s tree drops by at most one per move
  (`en_nbr`), so there is no arrival at offsets `< B`; offset `B` is `atW … B`, offsets `≥ B+1`
  are `lateW … (B+1)`.
* `l2_endpt` (L2-ENDPT, occupancy): the rows reached at `z` exactly `B` moves after an entry are
  endpoint rows: one failed slot (towards `v`), the other `d-1` children with full subtrees of
  depth `B-2` (`near_fixed_point`), so `√p ≤ (1+η)√p_e` for `B` large.
* `l2_indep` (L2-INDEP): the clean value does not depend on which other roots were erased at the
  launch (twin coupling with the roots other than `a, b` out of sight; `en_twin_*` generalised to
  a set of excluded root slots).
* `l2_short` (L2-SHORT, the sharp step): with `z` erased at the launch, the clean value of reaching
  the depth-one vertex `y` after `B - 1` moves is **exactly** `d` times the clean value of reaching
  `z` after `B` moves when `z` is present. Proof plan (handoff): twin coupling up to depth
  `r' + 2` (`r' = max(R, M+1)`) from `z`, then the explicit `zTrunc` recursion on a regular tree with
  one obstruction at inward distance `δ` (`E(0,·) = q`, `E(M+1,0) = 1/(1+λq^{d-1})`,
  `E(M+1,δ+1) = 1/(1+λq^{d-1}E(M,δ))`): the inward `l`-factor depends only on `δ`, it is `1` for
  `δ ≥ R`, and each inward move has nominal probability exactly `1/d`. **Trap**: the two bottom
  views are isomorphic but not equal as `BallView`s, so `lW_agree` does not apply.
* `l2_hlow` (L2-H): `H ≥ (1 - qr) ·` the clean endpoint values (`endpoint_absorb`: exact absorption
  `1 - qr` at the clean endpoints, labelled by the launch; `l = 1` at the far launch row).
* `l2_late_geo` (L2-UNCLEAN, geometry): from an entry, a first arrival at `z` at an offset `≥ B+1`
  follows a simple path of length `≥ n - B - 1` (after a move away from `z` the walk keeps moving
  away inside the ball — the slots of a vertex entered from its parent are its children — and
  the depth is 1-Lipschitz), whose nominal probability is at most `greenTail` of `G[S]`
  (each move selects a fixed slot with probability `1/d`), `≤ C/(n-B-1)` by `green_tail_bound`.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {d : ℕ}

/-- **L2-SPLIT.** The `L`-weighted first arrival at `z` from the child splits into the clean part
(exactly `B` moves after the first entry, terminal `√p`) and the late part. -/
theorem l2_split (hd : 2 ≤ d) (R M B Nf : ℕ) (hB1 : 1 ≤ B) (hN : 2 * B + 4 ≤ Nf / 3)
    {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) (ℓ : Letter d) (b : Fin d)
    (hb : b ≠ ℓ.1 ℓ.2) {z : V} (hz : P.slots st.cur st.pred b = some z) :
    P.arrWeight hd ((P.toTree hd).lFac R M) z P.S.card (t + 1) (ext w ℓ) ≤
      P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b + P.lateL B ((P.toTree hd).lFac R M) w ℓ b := by
  exact P.l2_split_proof hd R M B Nf hB1 hN w st hst hfar ℓ b hb hz

/-- **L2-ENDPT.** At the clean endpoints `√p ≤ (1+η)√p_e` once `B` is large. -/
theorem l2_endpt (hd : 2 ≤ d) : ∀ η : ℝ, 0 < η → ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ (R M Nf : ℕ),
    2 * B + 4 ≤ Nf / 3 → ∀ {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
      (w : Word d t) (st : WalkState V), P.run w = some st → (P.toTree hd).FullR Nf w →
        ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 →
          P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b ≤
            (1 + η) * Real.sqrt (l2pe d) * P.cleanL hd R M B (fun _ _ => 1) w ℓ b := by
  exact l2_endpt_proof hd

/-- **L2-INDEP.** The clean value `C_uz` does not depend on the set erased at the launch. -/
theorem l2_indep (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w)
    (ℓ₁ ℓ₂ : Letter d) (b : Fin d) (ha : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2) (hb : b ≠ ℓ₁.1 ℓ₁.2)
    (h₁ : ℓ₁.2 < ℓ₁.1.symm b) (h₂ : ℓ₂.2 < ℓ₂.1.symm b) :
    P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b = P.cleanL hd R M B (fun _ _ => 1) w ℓ₂ b := by
  exact l2_indep_proof hd R M B Nf hR hB hN P w st hst hfar ℓ₁ ℓ₂ b ha hb h₁ h₂

/-- **L2-SHORT** (the exact shorter-route identity `d · C_uz`). -/
theorem l2_short (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w)
    (ℓ₁ ℓ₂ : Letter d) (b : Fin d) (ha : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2) (hb : b ≠ ℓ₁.1 ℓ₁.2)
    (h₁ : ℓ₁.2 < ℓ₁.1.symm b) (h₂ : ℓ₂.1.symm b < ℓ₂.2) :
    P.cleanE hd R M B (fun _ _ => 1) w ℓ₂ b = (d : ℝ) * P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b := by
  exact l2_short_proof hd R M B Nf hR hB hN P w st hst hfar ℓ₁ ℓ₂ b ha hb h₁ h₂

/-- **L2-H.** The new absorption dominates `1 - qr` times the clean endpoint values. -/
theorem l2_hlow (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) :
    (1 - qd d * l2r d) * avgL (fun ℓ : Letter d => ∑ b : Fin d,
      (if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then P.cleanL hd R M B (fun _ _ => 1) w ℓ b
        else P.cleanE hd R M B (fun _ _ => 1) w ℓ b)) ≤ P.HPot hd R M t w := by
  exact l2_hlow_proof hd R M B Nf hR hB hN P w st hst hfar

/-- **L2-UNCLEAN, geometry.** The nominal probability of a late arrival is `O(1/(n - B))` times
the first-entry probability. -/
theorem l2_late_geo (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B Nf : ℕ), 1 ≤ B → 2 * B + 4 ≤ Nf / 3 →
    ∀ {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
      (st : WalkState V), P.run w = some st → (P.toTree hd).FullR Nf w →
        ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 →
          P.lateL B (fun _ _ _ => 1) w ℓ b ≤
            C / ((Nf / 3 - B - 1 : ℕ) : ℝ) *
              P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ) := by
  exact l2_late_geo_proof hd

end DirectedProblem

end CritFPTAS
