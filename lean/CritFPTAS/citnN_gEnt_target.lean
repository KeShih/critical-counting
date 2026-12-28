import CritFPTAS.citnDefsNodes

/-!
# citn node `gEnt_target` (Node CN-F2: Proposition 11 for the Gram of the centres)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.gEnt_target` (v1); its
type is `P_gEnt_target` (`citnDefsNodes.lean`).  Proved here as `N.gEnt_target`, assuming the two
frozen sub-nodes of `may_assume`: CN-F0 `cinst_target` (`P_cinst_target`) and CN-F0b `crun_live`
(`P_crun_live`), taken as explicit hypotheses.

Source (§5.1 Stage 1): "`G̃_s[i,k] ← ENGINE-A(two counters; integrand K₀(q,W_i)K₀(q,W_k)/B²)·B²`".

## Proof

`cinst_target` at the specification `cs = ⟨J, c.D, c'.D, [], none⟩`, tracker cap `K = 0`, final
weight `ygFin θ B J c.u.toDart c'.u.toDart` turns the target into `Σ_q lm q · unary(q) ·
ygFin(state(q))` along the run `cRun`; multiply by `B²` (`Finset.mul_sum`).  Term by term
(`gEnt_target_term`):
- on a dead word `lm q = 0`, both sides vanish;
- on a live word (end state `st`) `crun_live` gives the walk component `.dart st.pred st.cur`
  (so `w.toDart = some (st.pred, st.cur) = I14.endDart q`), the counters `a = min(nCnt q c.D, J+1)`,
  `b = min(nCnt q c'.D, J+1)`, and — the tracker list is empty and no vertex is avoided, so all
  premises of its last clause are trivial — unary product `1`.  Cases on `c.u`, `c'.u`: a dead
  record has `toDart = none` (so `isSome` fails and `ygFin = 0`) and `yC = 0`; for two dart
  records `(p, v)`, `(p', v')` the `ygFin` condition `some δ = some (p,v) ∧ some (p,v) = some (p',v')
  ∧ a ≤ J ∧ b ≤ J` is exactly the conjunction of the two `yC` conditions, `a = nCnt q c.D`,
  `b = nCnt q c'.D` in that case (`omega`), and `B² · (1+θ)^{a+b}/B² = (1+θ)^a (1+θ)^b` (`hB`).

## Reuse

Hypotheses `P_cinst_target`, `P_crun_live` (frozen sub-nodes, `citnDefsNodes.lean`); the proof
pattern of the sibling node `citnN_ghat_target.lean` (`ghat_target_term`); core/Mathlib
`Option.isSome_iff_exists`, `Finset.mul_sum`, `Finset.sum_congr`, `Rat.cast_*` (via `push_cast`),
`field_simp`.  New: `ygFin_eq` (definitional unfolding of `ygFin` on an explicit state, `rfl`); it
is used instead of `simp only [ygFin, WSt.toDart]`, which rewrites the `if` condition by `dsimp`
but leaves its `Decidable` instance stated for the old condition, so that `rw [if_pos _]` then
fails to match.
-/

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum

/-- The final weight `ygFin` on an explicit automaton state (definitional unfolding, stated so that
its `if` keeps the condition in terms of `WSt.toDart`). -/
theorem ygFin_eq {V : Type} [DecidableEq V] (θ B : ℚ) (J : ℕ) (δi δk : Option (Option V × V))
    (w : WSt V) (a b : Fin (J + 2)) (t : Fin (0 + 2)) :
    ygFin θ B J δi δk (w, a, b, t) =
      if w.toDart = δi ∧ δi = δk ∧ δi.isSome ∧ a.val ≤ J ∧ b.val ≤ J then
        (1 + θ) ^ (a.val + b.val) / B ^ 2 else 0 := rfl

/-- **One word of the centre Gram target** (CN-F2, term by term): along the run of the counter
automaton of `⟨J, c.D, c'.D, [], none⟩` (tracker cap `0`), `B² · lm · unary · ygFin` is the integrand
`lm · yC c · yC c'`. -/
theorem gEnt_target_term (H_crun_live : P_crun_live) {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (P : DirectedProblem V d) (θ B : ℚ) (hB : B ≠ 0) (J : ℕ) {s : ℕ}
    (c c' : HRec V d) (q : Word d s) :
    (B : ℝ) ^ 2 * (lm P q * ((cRun P ⟨J, c.D, c'.D, [], none⟩ 0 q).2.2 : ℝ) *
        (ygFin θ B J c.u.toDart c'.u.toDart (cRun P ⟨J, c.D, c'.D, [], none⟩ 0 q).1 : ℝ)) =
      lm P q * yC P θ J c q * yC P θ J c' q := by
  by_cases hl : P.live q
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨h1, h2, h3, -, h5⟩ := H_crun_live P ⟨J, c.D, c'.D, [], none⟩ 0 q st hst
    have hw : (cRun P ⟨J, c.D, c'.D, [], none⟩ 0 q).2.2 = 1 :=
      ((h5 (by simp) (by simp) (by simp)).2 ⟨by simp, by simp⟩).1
    have he : I14.endDart P q = some (st.pred, st.cur) := by simp [I14.endDart, hst]
    have hB2 : (B : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.2 hB)
    rw [hw]
    generalize (cRun P ⟨J, c.D, c'.D, [], none⟩ 0 q).1 = u at h1 h2 h3 ⊢
    rcases u with ⟨w, a, b, t⟩
    simp only at h1 h2 h3
    subst h1
    rcases hcu : c.u with _ | ⟨p, v⟩ <;> rcases hcu' : c'.u with _ | ⟨p', v'⟩
    · simp [ygFin, yC, hcu, hcu', WSt.toDart]
    · simp [ygFin, yC, hcu, hcu', WSt.toDart]
    · simp [ygFin, yC, hcu, hcu', WSt.toDart]
    · rw [ygFin_eq]
      unfold yC
      rw [hcu, hcu', he]
      by_cases hA : (WSt.dart st.pred st.cur).toDart = (WSt.dart p v).toDart ∧
          (WSt.dart p v).toDart = (WSt.dart p' v').toDart ∧ ((WSt.dart p v).toDart).isSome = true ∧
          a.val ≤ J ∧ b.val ≤ J
      · rw [if_pos hA]
        obtain ⟨hd1, hd2, -, haJ, hbJ⟩ := hA
        change some (st.pred, st.cur) = some (p, v) at hd1
        change some (p, v) = some (p', v') at hd2
        have hn1 : nCnt P q c.D ≤ J := by omega
        have hn2 : nCnt P q c'.D ≤ J := by omega
        have ha : a.val = nCnt P q c.D := by rw [h2]; omega
        have hb : b.val = nCnt P q c'.D := by rw [h3]; omega
        simp only
        rw [if_pos ⟨hd1, hn1⟩, if_pos ⟨hd1.trans hd2, hn2⟩, ha, hb]
        push_cast
        field_simp
        ring
      · rw [if_neg hA]
        simp only
        by_cases hc1 : some (st.pred, st.cur) = some (p, v) ∧ nCnt P q c.D ≤ J
        · by_cases hc2 : some (st.pred, st.cur) = some (p', v') ∧ nCnt P q c'.D ≤ J
          · exact absurd ⟨hc1.1, hc1.1.symm.trans hc2.1, rfl, by omega, by omega⟩ hA
          · rw [if_neg hc2]; simp
        · rw [if_neg hc1]; simp
  · have h0 : lm P q = 0 := by simp [lm, hl]
    rw [h0]
    simp

/-- **Node CN-F2 (Proposition 11 for the Gram of the centres)**, from CN-F0 (`cinst_target`) and
CN-F0b (`crun_live`).  Source (§5.1 Stage 1): "`G̃_s[i,k] ← ENGINE-A(two counters; integrand
K₀(q,W_i)K₀(q,W_k)/B²)·B²`". -/
theorem gEnt_target (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live) :
    P_gEnt_target := by
  intro V _ _ d hd P θ B hB J s c c'
  rw [H_cinst_target hd P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => gEnt_target_term H_crun_live P θ B hB J c c' q

section Verbatim

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The frozen statement `CritFPTAS.CITN.gEnt_target` (`CITNNodes.lean:169`, v1), restated
verbatim with the assumed frozen sub-nodes `cinst_target` (`P_cinst_target`) and `crun_live`
(`P_crun_live`) as explicit hypotheses. -/
theorem gEnt_target_proof (H_cinst_target : P_cinst_target) (H_crun_live : P_crun_live)
    (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (hB : B ≠ 0) (J s : ℕ)
    (c c' : HRec V d) :
    (B : ℝ) ^ 2 * (target (cInst P ⟨J, c.D, c'.D, [], none⟩ 0 s
        (ygFin θ B J c.u.toDart c'.u.toDart)) [cStart P J 0] : ℝ) =
      ∑ q : Word d s, lm P q * yC P θ J c q * yC P θ J c' q :=
  gEnt_target H_cinst_target H_crun_live hd P θ B hB J s c c'

end Verbatim

end CritFPTAS.CITN.N
