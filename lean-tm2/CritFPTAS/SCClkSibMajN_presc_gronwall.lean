import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCArmsN_geo_cnt
import CritFPTAS.SCObsBasic

/-!
# SIB-MAJ node `presc_gronwall` ([PRESC], (C17)): proof

Frozen statement: `SCClkSibMajNodes.lean:57` (`N.presc_gronwall`), conclusion `PrescStmt d`
(`SCClkSibMajDefs.lean:1707`), inputs `PrescDriftExpStmt`, `PrescTruncStmt`, `PrescBulkStmt`,
`PrescTreeSignStmt`.
Sources: `proof/clocks.md:307-331` (C24, §6.3); `paper/parts/prescribed.tex:127-162`.
Reused: `SCObs.gronwall_rec_lt`, `SCClock.ClockData.{sum_recs_succ,sum_transProb,sum_recordProb,
recordProb_nonneg,transProb_nonneg,transProb_eq,annSet_valid,announce_two_le,transProb_single_bounds,
disjoint_of_transProb_ne_zero,postE_eq_hcE,avail_insert,actK_zero,actK_succ,actK_nonneg,
actK_eq_exp,length_of_mem_recs,unannOcc_le_card}`, `SCClock.{gridT_bounds,hcE_occ_mul,
hcE_disc_sub_le,sum_hcOcc_le_card,hcOcc_eq,Zw_pos}`, `SCGen.{occf_eq_hcOcc,covf_eq_hcCov,
occf_of_notMem}`, `SCClkRows.NP.{rd_occf_mem,rd_occf_congr,rd_occ_lower}`,
`SCClkRows.restr_le`, `SCArms.N.geo_cnt_ball_card`, `List.finite_length_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Elementary graph, `presM`, `recPre`, and `presY` helpers -/

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pg_rdA_pos {T : Finset V} {b : V → ℝ} (hb : ∀ x ∈ T, 0 < b x) (v : V) :
    0 < rdA T b v := by
  unfold rdA
  split_ifs with h
  · exact hb v h
  · exact one_pos

private lemma pg_presM_valid (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (presM G T b ε).Valid :=
  ⟨fun v => (pg_rdA_pos hb v).le, hε0, hε1⟩

private lemma pg_restr_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :
    (restr G T).degree v ≤ G.degree v := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  rw [SimpleGraph.mem_neighborFinset] at hu ⊢
  exact restr_le G T hu

private lemma pg_mem_of_restr_walk {G : SimpleGraph V} {T : Finset V} {u v : V}
    (p : (restr G T).Walk u v) (hu : u ∈ T) : v ∈ T := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih hadj.2.2

private lemma pg_mem_of_restr_edist_le (G : SimpleGraph V) (T : Finset V) {u v : V} {D : ℕ}
    (hu : u ∈ T) (h : (restr G T).edist u v ≤ (D : ℕ∞)) : v ∈ T := by
  have hne : (restr G T).edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top D) h
  obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  exact pg_mem_of_restr_walk p hu

private lemma pg_card_pivots_in_ball {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) {S : ℕ} {L : PresList V}
    (hgeom : PrescGeom d G T S L) (y : V) (r : ℕ) :
    ((range L.N).filter (fun n => (restr G T).edist (L.x n) y ≤ (r : ℕ∞))).card ≤ 3 * d ^ r := by
  classical
  have hdegR : ∀ v, (restr G T).degree v ≤ d + 1 := fun v =>
    (pg_restr_degree_le G T v).trans (hdeg v)
  refine le_trans ?_ (SCArms.N.geo_cnt_ball_card hd hdegR y r)
  refine Finset.card_le_card_of_injOn L.x (fun n hn => ?_) (fun n₁ hn₁ n₂ hn₂ heq => ?_)
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
    simp only [SCArms.N.geo_cnt_ball, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    rw [SimpleGraph.edist_comm]
    exact hn.2
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn₁ hn₂
    exact hgeom.2.2.2.1 n₁ hn₁.1 n₂ hn₂.1 heq

private lemma pg_presN_le_card {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    {S : ℕ} {L : PresList V} (hgeom : PrescGeom d G T S L) : L.N ≤ T.card := by
  have h := Finset.card_le_card_of_injOn (s := range L.N) (t := T) L.x
    (fun n hn => hgeom.2.2.1 n (Finset.mem_range.mp hn))
    (fun n₁ hn₁ n₂ hn₂ heq =>
      hgeom.2.2.2.1 n₁ (Finset.mem_range.mp hn₁) n₂ (Finset.mem_range.mp hn₂) heq)
  simpa using h

private lemma pg_presOcc_nonneg {M : SCClock.ClockData V} (hM : M.Valid) (L : PresList V)
    (n : ℕ) (A : Finset V) (k : ℕ) : 0 ≤ presOcc M L n A k :=
  (rd_occf_mem M.G (SCClock.ClockData.actK_nonneg hM k) _ _).1

private lemma pg_presOcc_le_one {M : SCClock.ClockData V} (hM : M.Valid) (L : PresList V)
    (n : ℕ) (A : Finset V) (k : ℕ) : presOcc M L n A k ≤ 1 :=
  (rd_occf_mem M.G (SCClock.ClockData.actK_nonneg hM k) _ _).2

private lemma pg_presY_nonneg {d : ℕ} {M : SCClock.ClockData V} (hM : M.Valid) (L : PresList V)
    (kt : ℕ → ℕ) (r : List (Finset V)) : 0 ≤ presY d M L kt r := by
  unfold presY
  exact Finset.prod_nonneg fun n _ =>
    pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _

private lemma pg_presY_le_pow {d : ℕ} {M : SCClock.ClockData V} (hM : M.Valid) {L : PresList V}
    (hex : ∀ n < L.N, L.ex n = 2) (kt : ℕ → ℕ) (r : List (Finset V)) :
    presY d M L kt r ≤ ((d : ℝ) ^ 2) ^ L.N := by
  unfold presY
  calc ∏ n ∈ range L.N,
        ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (min r.length (kt n))))
          (min r.length (kt n))) ^ L.ex n
      ≤ ∏ _n ∈ range L.N, ((d : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun n _ =>
          pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _)
          fun n hn => ?_
        rw [hex n (Finset.mem_range.mp hn)]
        have h1 : (d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (min r.length (kt n))))
            (min r.length (kt n)) ≤ d := by
          nlinarith [pg_presOcc_le_one hM L n (SCClock.annSet (recPre r (min r.length (kt n))))
            (min r.length (kt n)), Nat.cast_nonneg (α := ℝ) d]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) h1 2
    _ = ((d : ℝ) ^ 2) ^ L.N := by simp

private lemma pg_recPre_cons_of_le (N : Finset V) (r : List (Finset V)) {q : ℕ}
    (hq : q ≤ r.length) : recPre (N :: r) q = recPre r q := by
  unfold recPre
  have hsub : (N :: r).length - q = (r.length - q) + 1 := by simp; omega
  rw [hsub, List.drop_succ_cons]

private lemma pg_recPre_self (r : List (Finset V)) : recPre r r.length = r := by
  simp [recPre]

private lemma pg_presY_cons_eq_of_le (d : ℕ) (M : SCClock.ClockData V) (L : PresList V)
    (kt : ℕ → ℕ) (N : Finset V) (r : List (Finset V)) (hkt : ∀ n < L.N, kt n ≤ r.length) :
    presY d M L kt (N :: r) = presY d M L kt r := by
  unfold presY
  refine Finset.prod_congr rfl fun n hn => ?_
  have hle : kt n ≤ r.length := hkt n (Finset.mem_range.mp hn)
  have hle' : kt n ≤ (N :: r).length := by simp; omega
  rw [min_eq_right hle, min_eq_right hle', pg_recPre_cons_of_le N r hle]

/-- Expectation of `presY` does not change after all observation steps have passed. -/
private lemma pg_expect_presY_eq_of_le (d : ℕ) {M : SCClock.ClockData V} (hM : M.Valid)
    (L : PresList V) (kt : ℕ → ℕ) {K₀ K : ℕ} (hK : K₀ ≤ K) (hkt : ∀ n < L.N, kt n ≤ K₀) :
    ∑ r ∈ M.recs K, M.recordProb r * presY d M L kt r =
      ∑ r ∈ M.recs K₀, M.recordProb r * presY d M L kt r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, SCClock.ClockData.sum_recs_succ hM (K₀ + m)]
    have hstep : ∀ r ∈ M.recs (K₀ + m),
        M.recordProb r * ∑ N ∈ M.B.powerset, M.transProb (SCClock.annSet r) (K₀ + m) N *
            presY d M L kt (N :: r) =
          M.recordProb r * presY d M L kt r := by
      intro r hr
      by_cases h0 : M.recordProb r = 0
      · simp [h0]
      · have hlen : r.length = K₀ + m := SCClock.ClockData.length_of_mem_recs hr
        have hA := (SCClock.ClockData.annSet_valid hM h0).1
        have heq : ∀ N ∈ M.B.powerset,
            M.transProb (SCClock.annSet r) (K₀ + m) N * presY d M L kt (N :: r) =
              M.transProb (SCClock.annSet r) (K₀ + m) N * presY d M L kt r := fun N _ => by
          rw [pg_presY_cons_eq_of_le d M L kt N r (fun n hn => by
            rw [hlen]; exact (hkt n hn).trans (Nat.le_add_right _ _))]
        rw [Finset.sum_congr rfl heq, ← Finset.sum_mul,
          SCClock.ClockData.sum_transProb hM hA (K₀ + m), one_mul]
    rw [Finset.sum_congr rfl hstep, ih]

private lemma pg_actK_pos {M : SCClock.ClockData V} (ha : ∀ v, 0 < M.a v) {ε : ℝ}
    (hε : M.ε = ε) (hε1 : ε < 1) (k : ℕ) (v : V) : 0 < M.actK k v := by
  unfold SCClock.ClockData.actK
  split_ifs
  · exact mul_pos (ha v) (pow_pos (by linarith) k)
  · exact ha v

private lemma pg_occf_pos_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → ℝ}
    (ha : ∀ v, 0 < a v) {K : Finset V} {v : V} (hv : v ∈ K) : 0 < SCGen.occf G a K v := by
  rw [SCGen.occf_eq_hcOcc, SCClock.hcOcc_eq (fun u => (ha u).le) hv]
  exact div_pos (mul_pos (ha v) (SCClock.Zw_pos (fun u => (ha u).le) _))
    (SCClock.Zw_pos (fun u => (ha u).le) _)

private lemma pg_presK_mono (M : SCClock.ClockData V) (L : PresList V) (n : ℕ)
    {A B : Finset V} (hAB : A ⊆ B) : presK M L n B ⊆ presK M L n A := by
  have hav : M.avail B ⊆ M.avail A := fun u hu => by
    rw [SCClock.ClockData.mem_avail] at hu ⊢
    exact ⟨hu.1, fun h => hu.2.1 (hAB h), fun v hv => hu.2.2 v (hAB hv)⟩
  unfold presK
  cases L.u n with
  | none => exact hav
  | some y => exact Finset.erase_subset_erase y hav

private lemma pg_presK_subset_avail (M : SCClock.ClockData V) (L : PresList V) (n : ℕ)
    (A : Finset V) : presK M L n A ⊆ M.avail A := by
  unfold presK
  cases L.u n with
  | none => exact Finset.Subset.rfl
  | some y => exact Finset.erase_subset y _

/-- Once `presY` hits zero, it stays zero on every extension `N :: r`. -/
private lemma pg_presY_cons_eq_zero {d : ℕ} (hd : 2 ≤ d) {M : SCClock.ClockData V}
    (ha : ∀ v, 0 < M.a v) (hε1 : M.ε < 1) {L : PresList V} (hex : ∀ n < L.N, 1 ≤ L.ex n)
    (kt : ℕ → ℕ) (N : Finset V) (r : List (Finset V)) (h0 : presY d M L kt r = 0) :
    presY d M L kt (N :: r) = 0 := by
  unfold presY at h0 ⊢
  rw [Finset.prod_eq_zero_iff] at h0 ⊢
  obtain ⟨n, hn, hfac⟩ := h0
  refine ⟨n, hn, ?_⟩
  have hnN : n < L.N := Finset.mem_range.mp hn
  have hex0 : L.ex n ≠ 0 := by have := hex n hnN; omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hocc0 : presOcc M L n (SCClock.annSet (recPre r (min r.length (kt n))))
      (min r.length (kt n)) = 0 := by
    have := eq_zero_of_pow_eq_zero hfac
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd0
    · exact h
  by_cases hk : kt n ≤ r.length
  · have hk' : kt n ≤ (N :: r).length := by simp; omega
    rw [min_eq_right hk', pg_recPre_cons_of_le N r hk]
    rw [min_eq_right hk] at hocc0
    rw [hocc0, mul_zero, zero_pow hex0]
  · have hlt : r.length < kt n := Nat.lt_of_not_ge hk
    have hle' : (N :: r).length ≤ kt n := by simp; omega
    rw [min_eq_left hlt.le, pg_recPre_self] at hocc0
    have hnot : L.x n ∉ presK M L n (SCClock.annSet r) := by
      intro hmem
      have hpos := pg_occf_pos_of_mem (G := M.G)
        (pg_actK_pos ha rfl hε1 r.length) hmem
      exact hpos.ne' hocc0
    have hnot' : L.x n ∉ presK M L n (SCClock.annSet (N :: r)) := fun h =>
      hnot (pg_presK_mono M L n Finset.subset_union_left h)
    rw [min_eq_left hle', pg_recPre_self]
    have hocc0' : presOcc M L n (SCClock.annSet (N :: r)) (N :: r).length = 0 :=
      SCGen.occf_of_notMem _ hnot'
    rw [hocc0', mul_zero, zero_pow hex0]

/-- Positive `presY r` implies every active pivot lies in its cavity set. -/
private lemma pg_mem_presK_of_presY_ne_zero {d : ℕ} {M : SCClock.ClockData V} {L : PresList V}
    (hex : ∀ n < L.N, 1 ≤ L.ex n) (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hlen : r.length = k)
    (hpos : presY d M L kt r ≠ 0) :
    ∀ n ∈ presAct L kt k, L.x n ∈ presK M L n (SCClock.annSet r) := by
  intro n hn
  simp only [presAct, Finset.mem_filter, Finset.mem_range] at hn
  by_contra hnot
  apply hpos
  unfold presY
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hn.1) ?_
  have hle : r.length ≤ kt n := by omega
  rw [min_eq_left hle, pg_recPre_self]
  have h0 : presOcc M L n (SCClock.annSet r) r.length = 0 := SCGen.occf_of_notMem _ hnot
  have hex0 : L.ex n ≠ 0 := by have := hex n hn.1; omega
  rw [h0, mul_zero, zero_pow hex0]

/-- Initial value bound `Y_0 ≤ exp(2 d C_0)` from initial neutrality (prescribed.tex §`priorannouncements`). -/
private lemma pg_presY_nil_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} {b : V → ℝ} (hb : ∀ x ∈ T, 0 < b x) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : PresList V} {C₀ : ℝ} (hex : ∀ n < L.N, L.ex n = 2) (hneut : PrescNeutral d G T b C₀ L)
    (kt : ℕ → ℕ) :
    presY d (presM G T b ε) L kt [] ≤ Real.exp (2 * (d : ℝ) * C₀) := by
  set M := presM G T b ε
  have hM := pg_presM_valid G hb hε0 hε1
  have hd0 : (0 : ℝ) < d := by positivity
  have hocc_eq : ∀ n, presOcc M L n (SCClock.annSet (recPre [] (min ([] : List (Finset V)).length (kt n))))
      (min ([] : List (Finset V)).length (kt n)) = presOcc0 G T b L n := by
    intro n
    simp only [List.length_nil, Nat.zero_min, recPre, List.drop_nil, SCClock.annSet]
    unfold presOcc presOcc0 presK
    rw [SCClock.ClockData.actK_zero, SCClock.ClockData.avail_empty]
    change SCGen.occf G (rdA T b) (match L.u n with | some y => T.erase y | none => T) (L.x n) =
      SCGen.occf G b (match L.u n with | some y => T.erase y | none => T) (L.x n)
    refine rd_occf_congr G (fun v hv => ?_) (L.x n)
    have hvT : v ∈ T := by
      cases h : L.u n with
      | none => simpa [h] using hv
      | some y => rw [h] at hv; exact Finset.mem_of_mem_erase hv
    simp [rdA, hvT]
  unfold presY
  calc ∏ n ∈ range L.N, ((d : ℝ) * presOcc M L n
        (SCClock.annSet (recPre [] (min ([] : List (Finset V)).length (kt n))))
        (min ([] : List (Finset V)).length (kt n))) ^ L.ex n
      ≤ ∏ n ∈ range L.N, Real.exp (2 * (d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|) := by
        refine Finset.prod_le_prod₀ (fun n _ =>
          pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _)
          fun n hn => ?_
        rw [hocc_eq n, hex n (Finset.mem_range.mp hn)]
        have hp0 : 0 ≤ presOcc0 G T b L n := by
          rw [← hocc_eq n]; exact pg_presOcc_nonneg hM L n _ _
        have h1 : (d : ℝ) * presOcc0 G T b L n ≤
            Real.exp ((d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|) := by
          have e : (d : ℝ) * presOcc0 G T b L n = 1 + (d : ℝ) * (presOcc0 G T b L n - 1 / (d : ℝ)) := by
            field_simp; ring
          rw [e]
          have hle : (d : ℝ) * (presOcc0 G T b L n - 1 / (d : ℝ)) ≤
              (d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hd0.le
          have hexp := Real.add_one_le_exp ((d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|)
          linarith
        calc ((d : ℝ) * presOcc0 G T b L n) ^ 2
            ≤ Real.exp ((d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hd0.le hp0) h1 2
          _ = Real.exp (2 * (d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|) := by
              rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ = Real.exp (∑ n ∈ range L.N, 2 * (d : ℝ) * |presOcc0 G T b L n - 1 / (d : ℝ)|) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * (d : ℝ) * ∑ n ∈ range L.N, |presOcc0 G T b L n - 1 / (d : ℝ)|) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (2 * (d : ℝ) * C₀) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hneut (by positivity))

end helpers

/-! ## §2. Uniform `H_exp` constant via canonicalization of `PresList` -/

section unif_exp

variable {V : Type} [Fintype V] [DecidableEq V]

private def pg_mkPresList (v₀ : V) (ℓ : List (V × Option V)) : PresList V where
  N := ℓ.length
  x n := (ℓ.getD n (v₀, none)).1
  u n := (ℓ.getD n (v₀, none)).2
  start _ := false
  ex _ := 2

private lemma pg_presY_congr (d : ℕ) (M : SCClock.ClockData V) {L₁ L₂ : PresList V}
    (hN : L₁.N = L₂.N) (hx : ∀ n < L₁.N, L₁.x n = L₂.x n) (hu : ∀ n < L₁.N, L₁.u n = L₂.u n)
    (hex : ∀ n < L₁.N, L₁.ex n = L₂.ex n) (kt : ℕ → ℕ) (r : List (Finset V)) :
    presY d M L₁ kt r = presY d M L₂ kt r := by
  unfold presY
  rw [hN]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp hn
  unfold presOcc presK
  rw [hx n hn1, hu n hn1, hex n hn1]

private lemma pg_presDrift_congr (M : SCClock.ClockData V) {L₁ L₂ : PresList V}
    (hN : L₁.N = L₂.N) (hx : ∀ n < L₁.N, L₁.x n = L₂.x n) (hu : ∀ n < L₁.N, L₁.u n = L₂.u n)
    (hex : ∀ n < L₁.N, L₁.ex n = L₂.ex n) (kt : ℕ → ℕ) (R : Option ℕ) (A : Finset V) (k : ℕ) :
    presDrift M L₁ kt R A k = presDrift M L₂ kt R A k := by
  have hact : presAct L₁ kt k = presAct L₂ kt k := by unfold presAct; rw [hN]
  have hK : ∀ n < L₁.N, presK M L₁ n A = presK M L₂ n A := fun n hn => by
    unfold presK; rw [hu n hn]
  have hU : ∀ n < L₁.N, ∀ z, presU M L₁ n A k z = presU M L₂ n A k z := fun n hn z => by
    unfold presU presOcc presPv; rw [hK n hn, hx n hn]
  have hUR : ∀ n < L₁.N, ∀ z, presUR M L₁ R n A k z = presUR M L₂ R n A k z := fun n hn z => by
    unfold presUR
    cases R with
    | none => exact hU n hn z
    | some r => simp only [hx n hn, hU n hn z]
  unfold presDrift presTerm
  refine Finset.sum_congr rfl fun z _ => ?_
  have hJ : presJ M L₁ kt R A k z = presJ M L₂ kt R A k z := by
    unfold presJ
    have hiff : (∃ n ∈ presAct L₁ kt k, (restr M.G M.S).edist (L₁.x n) z ≤ 1) ↔
        (∃ n ∈ presAct L₂ kt k, (restr M.G M.S).edist (L₂.x n) z ≤ 1) := by
      rw [hact]
      constructor <;> rintro ⟨n, hn, hd⟩
      · have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        exact ⟨n, hn, by rwa [← hx n hn1]⟩
      · have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        exact ⟨n, hn, by rwa [hx n hn1]⟩
    by_cases h1 : ∃ n ∈ presAct L₁ kt k, (restr M.G M.S).edist (L₁.x n) z ≤ 1
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), hact]
      refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      rw [hUR n hn1 z, hex n hn1]
  rw [hJ, hact]
  congr 1
  · congr 1; congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hex n hn1, hUR n hn1 z]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n < L₁.N := by rw [hN]; exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    unfold presPv
    rw [hex n hn1, hK n hn1, hUR n hn1 z]

/-- Uniform `O(ε²)` generator constant `K₀` over all admissible pivot lists on `(G, T, b)`
(design report §2 decision 5). -/
private lemma pg_exists_unif_K0 {d : ℕ} (H_exp : PrescDriftExpStmt d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x)
    (v₀ : V) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (S : ℕ) (L : PresList V), PrescGeom d G T S L → PrescSeg G T L →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (kt : ℕ → ℕ) (k : ℕ),
        SCClock.gridT ε k ≤ 1 → ∀ r ∈ (presM G T b ε).recs k, (presM G T b ε).recordProb r ≠ 0 →
          |∑ N ∈ T.powerset, (presM G T b ε).transProb (SCClock.annSet r) k N *
                presY d (presM G T b ε) L kt (N :: r) -
              presY d (presM G T b ε) L kt r *
                (1 + ε * presDrift (presM G T b ε) L kt none (SCClock.annSet r) k)| ≤
            ε ^ 2 * K₀ * presY d (presM G T b ε) L kt r := by
  classical
  let allL : Finset (List (V × Option V)) :=
    (List.finite_length_le (α := V × Option V) T.card).toFinset
  let goodP : List (V × Option V) → Prop := fun ℓ =>
    ∀ n < (pg_mkPresList v₀ ℓ).N,
      (pg_mkPresList v₀ ℓ).x n ∈ T ∧ 1 ≤ (pg_mkPresList v₀ ℓ).ex n ∧
        ∀ y, (pg_mkPresList v₀ ℓ).u n = some y → G.Adj y ((pg_mkPresList v₀ ℓ).x n)
  let goodL : Finset (List (V × Option V)) := allL.filter goodP
  let Kof : List (V × Option V) → ℝ := fun ℓ =>
    if h : goodP ℓ then
      Classical.choose (H_exp V G T b hb (pg_mkPresList v₀ ℓ) h)
    else 0
  have hKof_nonneg : ∀ ℓ, 0 ≤ Kof ℓ := fun ℓ => by
    dsimp only [Kof]
    split_ifs with h
    · exact (Classical.choose_spec (H_exp V G T b hb (pg_mkPresList v₀ ℓ) h)).1
    · exact le_rfl
  refine ⟨∑ ℓ ∈ goodL, Kof ℓ, Finset.sum_nonneg fun ℓ _ => hKof_nonneg ℓ, ?_⟩
  intro S L hgeom hseg ε hε0 hεhalf kt k htk r hr hprob
  let ℓ : List (V × Option V) := (List.range L.N).map (fun n => (L.x n, L.u n))
  let L' := pg_mkPresList v₀ ℓ
  have hN : L'.N = L.N := by simp [L', pg_mkPresList, ℓ]
  have hget : ∀ n < L.N, ℓ.getD n (v₀, none) = (L.x n, L.u n) := by
    intro n hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
    simp
  have hx : ∀ n < L'.N, L'.x n = L.x n := fun n hn => by
    rw [hN] at hn
    dsimp only [L', pg_mkPresList]
    rw [hget n hn]
  have hu : ∀ n < L'.N, L'.u n = L.u n := fun n hn => by
    rw [hN] at hn
    dsimp only [L', pg_mkPresList]
    rw [hget n hn]
  have hex : ∀ n < L'.N, L'.ex n = L.ex n := fun n hn => by
    rw [hN] at hn
    dsimp only [L', pg_mkPresList]
    exact (hseg.2 n hn).1.symm
  have hgood : goodP ℓ := by
    change ∀ n < L'.N, L'.x n ∈ T ∧ 1 ≤ L'.ex n ∧ ∀ y, L'.u n = some y → G.Adj y (L'.x n)
    intro n hn
    have hnL : n < L.N := by rwa [← hN]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx n hn]; exact hgeom.2.2.1 n hnL
    · rw [hex n hn, (hseg.2 n hnL).1]; omega
    · intro y hy
      rw [hu n hn] at hy
      rw [hx n hn]
      cases hs : L.start n with
      | false =>
        have ⟨_, hu_eq, hadj⟩ := (hseg.2 n hnL).2.1 hs
        rw [hu_eq] at hy
        injection hy with hy'
        subst hy'
        exact restr_le G T hadj
      | true =>
        obtain ⟨y', hu_eq, hadj⟩ := (hseg.2 n hnL).2.2 hs
        rw [hu_eq] at hy
        injection hy with hy'
        subst hy'
        exact restr_le G T hadj
  have hmem : ℓ ∈ goodL := by
    rw [Finset.mem_filter]
    refine ⟨?_, hgood⟩
    rw [Set.Finite.mem_toFinset]
    change ℓ.length ≤ T.card
    rw [show ℓ.length = L.N by simp [ℓ]]
    exact pg_presN_le_card G T hgeom
  have hspec := (Classical.choose_spec (H_exp V G T b hb L' hgood)).2 ε hε0 hεhalf kt k htk r hr hprob
  have hYeq : ∀ r', presY d (presM G T b ε) L' kt r' = presY d (presM G T b ε) L kt r' :=
    fun r' => pg_presY_congr d _ hN hx hu hex kt r'
  have hDeq : presDrift (presM G T b ε) L' kt none (SCClock.annSet r) k =
      presDrift (presM G T b ε) L kt none (SCClock.annSet r) k :=
    pg_presDrift_congr _ hN hx hu hex kt none (SCClock.annSet r) k
  simp_rw [hYeq] at hspec
  rw [hDeq] at hspec
  refine hspec.trans ?_
  have hle : Classical.choose (H_exp V G T b hb L' hgood) ≤ ∑ ℓ' ∈ goodL, Kof ℓ' := by
    have h1 : Classical.choose (H_exp V G T b hb L' hgood) = Kof ℓ := by
      dsimp only [Kof]; rw [dif_pos hgood]
    rw [h1]
    exact Finset.single_le_sum (fun ℓ' _ => hKof_nonneg ℓ') hmem
  have hM := pg_presM_valid G hb hε0.le (by linarith)
  have hY0 := pg_presY_nonneg (d := d) hM L kt r
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (sq_nonneg ε)) hY0

end unif_exp

/-! ## §3. Truncated drift decomposition and non-bulk counting (C24) -/

section drift_bound

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pg_presTerm_eq_zero_of_far (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    {R : ℕ} (hR : 1 ≤ R) (A : Finset V) (k : ℕ) (z : V)
    (hfar : ∀ n ∈ presAct L kt k, ¬ ((restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞))) :
    presTerm M L kt (some R) A k z = 0 := by
  have hUR0 : ∀ n ∈ presAct L kt k, presUR M L (some R) n A k z = 0 := fun n hn => by
    simp only [presUR, if_neg (hfar n hn)]
  have hnot1 : ¬ ∃ n ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z ≤ 1 := by
    rintro ⟨n, hn, h1⟩
    exact hfar n hn (h1.trans (by exact_mod_cast hR))
  have hJ1 : presJ M L kt (some R) A k z = 1 := by
    unfold presJ
    rw [if_neg hnot1]
    exact Finset.prod_eq_one fun n hn => by rw [hUR0 n hn, add_zero, one_pow]
  unfold presTerm
  rw [hJ1, sub_self]
  have hs1 : ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presUR M L (some R) n A k z = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hUR0 n hn, mul_zero]
  have hs2 : ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
      presUR M L (some R) n A k z = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hUR0 n hn, mul_zero]
  rw [hs1, hs2, sub_zero, mul_zero, add_zero]

private lemma pg_presNearest_unique (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    (R k : ℕ) (z : V) {n₁ n₂ : ℕ}
    (h1 : presNearest M L kt R k z n₁) (h2 : presNearest M L kt R k z n₂) : n₁ = n₂ := by
  have c1 := h1.2.2 n₂ h2.1
  have c2 := h2.2.2 n₁ h1.1
  rcases c1 with hlt | ⟨heq, hle1⟩
  · rcases c2 with hlt2 | ⟨heq2, _⟩
    · exact absurd (lt_trans hlt hlt2) (lt_irrefl _)
    · exact absurd hlt (by rw [heq2]; exact lt_irrefl _)
  · rcases c2 with hlt2 | ⟨_, hle2⟩
    · exact absurd hlt2 (by rw [heq]; exact lt_irrefl _)
    · omega

private lemma pg_exists_presNearest (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    (R k : ℕ) (z : V)
    (hex : ∃ n ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞)) :
    ∃ n, presNearest M L kt R k z n := by
  classical
  let H := restr M.G M.S
  let S := (presAct L kt k).filter (fun n => H.edist (L.x n) z ≤ (R : ℕ∞))
  have hSne : S.Nonempty := by
    obtain ⟨n, hn, hd⟩ := hex
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hd⟩⟩
  let Dset := S.image (fun n => H.edist (L.x n) z)
  have hDne : Dset.Nonempty := hSne.image _
  let dmin := Dset.min' hDne
  have hdmin_mem : dmin ∈ Dset := Finset.min'_mem Dset hDne
  let Tset := S.filter (fun n => H.edist (L.x n) z = dmin)
  have hTne : Tset.Nonempty := by
    obtain ⟨n, hnS, hnd⟩ := Finset.mem_image.mp hdmin_mem
    exact ⟨n, Finset.mem_filter.mpr ⟨hnS, hnd⟩⟩
  let n₀ := Tset.min' hTne
  have hn₀T : n₀ ∈ Tset := Finset.min'_mem Tset hTne
  have hn₀S : n₀ ∈ S := (Finset.mem_filter.mp hn₀T).1
  have hn₀d : H.edist (L.x n₀) z = dmin := (Finset.mem_filter.mp hn₀T).2
  refine ⟨n₀, (Finset.mem_filter.mp hn₀S).1, (Finset.mem_filter.mp hn₀S).2, fun n' hn' => ?_⟩
  by_cases hn'S : n' ∈ S
  · have hle : dmin ≤ H.edist (L.x n') z :=
      Finset.min'_le Dset _ (Finset.mem_image_of_mem _ hn'S)
    rw [hn₀d]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, Finset.min'_le Tset n' ?_⟩
      exact Finset.mem_filter.mpr ⟨hn'S, heq.symm⟩
  · left
    have hgt : (R : ℕ∞) < H.edist (L.x n') z := by
      have : ¬ (H.edist (L.x n') z ≤ (R : ℕ∞)) := fun h =>
        hn'S (Finset.mem_filter.mpr ⟨hn', h⟩)
      exact lt_of_not_ge this
    exact lt_of_le_of_lt (Finset.mem_filter.mp hn₀S).2 hgt

/-- Exact decomposition of the `R`-truncated drift into assigned pivot sums (clocks.md §6.2). -/
private lemma pg_presDrift_some_eq_sum_assigned (M : SCClock.ClockData V) (L : PresList V)
    (kt : ℕ → ℕ) {R : ℕ} (hR : 1 ≤ R) (A : Finset V) (k : ℕ) :
    presDrift M L kt (some R) A k = ∑ n ∈ presAct L kt k, presAssigned M L kt R A k n := by
  classical
  unfold presAssigned presDrift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hex : ∃ n ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞)
  · obtain ⟨n₀, hn₀⟩ := pg_exists_presNearest M L kt R k z hex
    rw [Finset.sum_eq_single n₀]
    · rw [if_pos hn₀]
    · intro n _ hne
      rw [if_neg (fun h => hne (pg_presNearest_unique M L kt R k z h hn₀))]
    · intro hnot
      exact absurd hn₀.1 hnot
  · push Not at hex
    rw [pg_presTerm_eq_zero_of_far M L kt hR A k z (fun n hn h => absurd h (not_le.mpr (hex n hn)))]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg (fun h => not_le.mpr (hex n h.1) h.2.1)]

/-- `kt` is constant on an interval `[a, b]` containing no segment starts above `a`. -/
private lemma pg_kt_const_on_interval {L : PresList V} {kt : ℕ → ℕ} (hkt : KtSeg L kt)
    {a b : ℕ} (hb : b < L.N) (hno : ∀ s, a < s → s ≤ b → L.start s = false) :
    ∀ n, a ≤ n → n ≤ b → kt n = kt a := by
  intro n han hnb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le han
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hkt (a + m + 1) (by omega) (hno (a + m + 1) (by omega) (by omega))
    simp only [Nat.add_sub_cancel] at hstep
    rw [← Nat.add_assoc, hstep, ih (by omega) (by omega)]

/-- Active pivots outside the four exceptional sets are bulk (prescribed.tex §`priorannouncements`). -/
private lemma pg_isBulk_of_not_exc {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (S f₀ : ℕ) (C₀ : ℝ) (L : PresList V) (F : Finset V)
    (hhyp : PrescHyp d G T b S f₀ C₀ L F) (ε : ℝ) (kt : ℕ → ℕ) (hkt : KtSeg L kt)
    (R D : ℕ) (hD : D ≤ 8 * presR0 d S) (h2R : 2 * R + 2 < 8 * presR0 d S)
    (A : Finset V) (k n : ℕ) (hn : n ∈ presAct L kt k)
    (hav : L.x n ∈ (presM G T b ε).avail A)
    (hlo : 2 * R + 2 ≤ n) (hhi : n + 2 * R + 2 < L.N)
    (hnostart : ∀ s < L.N, L.start s = true → ¬ (n - (2 * R + 2) < s ∧ s ≤ n + (2 * R + 2)))
    (hnoF : ∀ y ∈ F, ¬ ((restr G T).edist (L.x n) y ≤ (D : ℕ∞)))
    (hnoA : ∀ y ∈ A, ¬ ((restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞))) :
    IsBulk (presM G T b ε) L kt d R D A k n := by
  obtain ⟨hgeom, hseg, hdef, _⟩ := hhyp
  have hstart_false : ∀ s, n - (2 * R + 2) < s → s ≤ n + (2 * R + 2) → L.start s = false := by
    intro s hs1 hs2
    cases h : L.start s with
    | false => rfl
    | true => exact absurd ⟨hs1, hs2⟩ (hnostart s (by omega) h)
  have hkt_win : ∀ n', n - (2 * R + 2) ≤ n' → n' ≤ n + (2 * R + 2) →
      kt n' = kt (n - (2 * R + 2)) :=
    pg_kt_const_on_interval hkt (by omega) hstart_false
  have hktn : kt n = kt (n - (2 * R + 2)) := hkt_win n (by omega) (by omega)
  refine ⟨hn, hav, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n' h1 h2
    exact ⟨(hkt_win n' (by omega) h2).trans hktn.symm, (hseg.2 n' (by omega)).1⟩
  · intro n' h1 h2
    have hsf := hstart_false n' (by omega) h2
    have ⟨_, hu, hadj⟩ := (hseg.2 n' (by omega)).2.1 hsf
    exact ⟨hsf, hu, hadj⟩
  · intro n₁ n₂ _ h1 _ h2 heq
    exact hgeom.2.2.2.1 n₁ (by omega) n₂ (by omega) heq
  · intro n' hn' hfar
    have hn'N : n' < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn').1
    have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hsep := hgeom.2.2.2.2.2 n hnN n' hn'N
    have hmin : 2 * R + 2 < min (n - n' + (n' - n)) (8 * presR0 d S) := by
      rw [lt_min_iff]; omega
    exact lt_of_lt_of_le (by exact_mod_cast hmin) hsep
  · have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    intro y c hc
    obtain ⟨w, hw, hgt⟩ := hgeom.2.2.2.2.1 n hnN y c hc
    exact ⟨w, hw, lt_of_le_of_lt (by exact_mod_cast hD) hgt⟩
  · intro y hy
    have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hyF : y ∉ F := fun h => hnoF y h hy
    have hy8 : (restr G T).edist (L.x n) y ≤ ((8 * presR0 d S : ℕ) : ℕ∞) :=
      hy.trans (by exact_mod_cast hD)
    obtain ⟨hdeg_y, hby⟩ := hdef.2.2 n hnN y hy8 hyF
    have hyT : y ∈ T := pg_mem_of_restr_edist_le G T (hgeom.2.2.1 n hnN) hy
    exact ⟨hdeg_y, by simp [presM, rdA, hyT, hby]⟩
  · intro y hy
    exact lt_of_not_ge (hnoA y hy)

open Classical in
/-- Count of active pivots with an announcement within distance `D + 1`. -/
private def pg_nearAnnCount (G : SimpleGraph V) (T : Finset V) (L : PresList V) (kt : ℕ → ℕ)
    (D : ℕ) (A : Finset V) (k : ℕ) : ℕ :=
  ((presAct L kt k).filter (fun n => ∃ y ∈ A, (restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞))).card

open Classical in
/-- Non-bulk active pivot count bound (clocks.md §6.2; prescribed.tex §`priorannouncements`). -/
private lemma pg_card_nonbulk_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ) (S f₀ : ℕ) (C₀ : ℝ)
    (L : PresList V) (F : Finset V) (hhyp : PrescHyp d G T b S f₀ C₀ L F) (ε : ℝ)
    (kt : ℕ → ℕ) (hkt : KtSeg L kt) (R D : ℕ)
    (hD : D ≤ 8 * presR0 d S) (h2R : 2 * R + 2 < 8 * presR0 d S)
    (A : Finset V) (k : ℕ) (hav : ∀ n ∈ presAct L kt k, L.x n ∈ (presM G T b ε).avail A) :
    ((presAct L kt k).filter (fun n => ¬ IsBulk (presM G T b ε) L kt d R D A k n)).card ≤
      (4 * R + 5 + f₀ * (3 * d ^ D)) * (segCount L + 1) + pg_nearAnnCount G T L kt D A k := by
  let E1 := (range L.N).filter (fun n => n < 2 * R + 2)
  let E2 := (range L.N).filter (fun n => L.N ≤ n + (2 * R + 2))
  let starts := (range L.N).filter (fun s => L.start s = true)
  let E3 := starts.biUnion (fun s => Finset.Icc (s - (2 * R + 2)) (s + (2 * R + 2)))
  let E4 := F.biUnion (fun y => (range L.N).filter (fun n => (restr G T).edist (L.x n) y ≤ (D : ℕ∞)))
  let E5 := (presAct L kt k).filter
    (fun n => ∃ y ∈ A, (restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞))
  have hsub : (presAct L kt k).filter (fun n => ¬ IsBulk (presM G T b ε) L kt d R D A k n) ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hnR : n ∈ range L.N := (Finset.mem_filter.mp hn.1).1
    by_cases h1 : n < 2 * R + 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnR, h1⟩))))
    by_cases h2 : L.N ≤ n + (2 * R + 2)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnR, h2⟩))))
    by_cases h3 : ∃ s < L.N, L.start s = true ∧ n - (2 * R + 2) < s ∧ s ≤ n + (2 * R + 2)
    · obtain ⟨s, hsN, hst, hs1, hs2⟩ := h3
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsN, hst⟩, ?_⟩
      rw [Finset.mem_Icc]; omega
    by_cases h4 : ∃ y ∈ F, (restr G T).edist (L.x n) y ≤ (D : ℕ∞)
    · obtain ⟨y, hyF, hyd⟩ := h4
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨y, hyF, Finset.mem_filter.mpr ⟨hnR, hyd⟩⟩
    by_cases h5 : ∃ y ∈ A, (restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, h5⟩)
    · exfalso
      apply hn.2
      exact pg_isBulk_of_not_exc G T b S f₀ C₀ L F hhyp ε kt hkt R D hD h2R A k n hn.1
        (hav n hn.1) (by omega) (by omega)
        (fun s hsN hst h => h3 ⟨s, hsN, hst, h⟩)
        (fun y hyF h => h4 ⟨y, hyF, h⟩)
        (fun y hyA h => h5 ⟨y, hyA, h⟩)
  have hE1 : E1.card ≤ 2 * R + 2 := by
    have : E1 ⊆ range (2 * R + 2) := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact (Finset.card_le_card this).trans (by simp)
  have hE2 : E2.card ≤ 2 * R + 2 := by
    have : E2 ⊆ Finset.Ico (L.N - (2 * R + 2)) L.N := fun n hn => by
      simp only [E2, Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_Ico]; omega
    exact (Finset.card_le_card this).trans (by rw [Nat.card_Ico]; omega)
  have hE3 : E3.card ≤ segCount L * (4 * R + 5) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ s ∈ starts, (Finset.Icc (s - (2 * R + 2)) (s + (2 * R + 2))).card
        ≤ ∑ _s ∈ starts, (4 * R + 5) := Finset.sum_le_sum fun s _ => by
          rw [Nat.card_Icc]; omega
      _ = starts.card * (4 * R + 5) := by simp
      _ = segCount L * (4 * R + 5) := rfl
  have hE4 : E4.card ≤ f₀ * (3 * d ^ D) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ y ∈ F, ((range L.N).filter (fun n => (restr G T).edist (L.x n) y ≤ (D : ℕ∞))).card
        ≤ ∑ _y ∈ F, (3 * d ^ D) :=
          Finset.sum_le_sum fun y _ => pg_card_pivots_in_ball hd G hdeg T hhyp.1 y D
      _ = F.card * (3 * d ^ D) := by simp
      _ ≤ f₀ * (3 * d ^ D) := Nat.mul_le_mul_right _ hhyp.2.2.1.1
  have hu : ((presAct L kt k).filter (fun n => ¬ IsBulk (presM G T b ε) L kt d R D A k n)).card ≤
      E1.card + E2.card + E3.card + E4.card + E5.card := by
    refine (Finset.card_le_card hsub).trans ?_
    calc (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5).card
        ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card + E5.card := Finset.card_union_le _ _
      _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card + E5.card := by linarith [Finset.card_union_le (E1 ∪ E2 ∪ E3) E4]
      _ ≤ (E1 ∪ E2).card + E3.card + E4.card + E5.card := by linarith [Finset.card_union_le (E1 ∪ E2) E3]
      _ ≤ E1.card + E2.card + E3.card + E4.card + E5.card := by linarith [Finset.card_union_le E1 E2]
  have hE5 : E5.card = pg_nearAnnCount G T L kt D A k := rfl
  have hcomb : E1.card + E2.card + E3.card + E4.card ≤
      (4 * R + 5 + f₀ * (3 * d ^ D)) * (segCount L + 1) := by
    have h1 : E1.card + E2.card + E3.card ≤ (4 * R + 5) * (segCount L + 1) := by nlinarith
    have h2 : E4.card ≤ f₀ * (3 * d ^ D) * (segCount L + 1) :=
      hE4.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    linarith [Nat.add_mul (4 * R + 5) (f₀ * (3 * d ^ D)) (segCount L + 1)]
  omega

open Classical in
/-- Combined upper bound on `presDrift` at `s ≥ S⁻⁶` (C24). -/
private lemma pg_drift_late_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S f₀ : ℕ) (C₀ : ℝ) (L : PresList V) (F : Finset V)
    (hhyp : PrescHyp d G T b S f₀ C₀ L F) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (kt : ℕ → ℕ) (hkt : KtSeg L kt) (A : Finset V) (k : ℕ)
    (hA : A ∈ indepSets G T) (hactK : ∀ n ∈ presAct L kt k, L.x n ∈ presK (presM G T b ε) L n A)
    {R D : ℕ} (hR1 : 1 ≤ R) (hRlt : R < presR0 d S) (hD : D ≤ 8 * presR0 d S)
    (h2R : 2 * R + 2 < 8 * presR0 d S)
    {cs CR : ℝ} (hcs : 0 < cs) (hCR : 0 ≤ CR)
    (htrunc : |presDrift (presM G T b ε) L kt none A k -
        presDrift (presM G T b ε) L kt (some R) A k| ≤
      (cs / 4) * ((presAct L kt k).card : ℝ))
    (hassigned_all : ∀ n ∈ presAct L kt k, |presAssigned (presM G T b ε) L kt R A k n| ≤ CR)
    (hassigned_bulk : ∀ n ∈ presAct L kt k, IsBulk (presM G T b ε) L kt d R D A k n →
      presAssigned (presM G T b ε) L kt R A k n ≤ -(7 * cs / 8)) :
    presDrift (presM G T b ε) L kt none A k ≤
      -(5 * cs / 8) * ((presAct L kt k).card : ℝ) +
        (CR + 7 * cs / 8) * ((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ) * ((segCount L + 1 : ℕ) : ℝ) +
        (CR + 7 * cs / 8) * (pg_nearAnnCount G T L kt D A k : ℝ) := by
  set M := presM G T b ε
  have hav : ∀ n ∈ presAct L kt k, L.x n ∈ M.avail A := fun n hn =>
    pg_presK_subset_avail M L n A (hactK n hn)
  have hnb := pg_card_nonbulk_le hd G hdeg T b S f₀ C₀ L F hhyp ε kt hkt R D hD h2R A k hav
  set NB := (presAct L kt k).filter (fun n => ¬ IsBulk M L kt d R D A k n)
  set BK := (presAct L kt k).filter (fun n => IsBulk M L kt d R D A k n)
  have hsplit : presDrift M L kt (some R) A k =
      ∑ n ∈ BK, presAssigned M L kt R A k n + ∑ n ∈ NB, presAssigned M L kt R A k n := by
    rw [pg_presDrift_some_eq_sum_assigned M L kt hR1 A k]
    exact (Finset.sum_filter_add_sum_filter_not (presAct L kt k)
      (fun n => IsBulk M L kt d R D A k n) _).symm
  have hBK_le : ∑ n ∈ BK, presAssigned M L kt R A k n ≤ -(7 * cs / 8) * (BK.card : ℝ) := by
    calc ∑ n ∈ BK, presAssigned M L kt R A k n
        ≤ ∑ _n ∈ BK, -(7 * cs / 8) := Finset.sum_le_sum fun n hn =>
          hassigned_bulk n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
      _ = -(7 * cs / 8) * (BK.card : ℝ) := by simp [mul_comm]
  have hNB_le : ∑ n ∈ NB, presAssigned M L kt R A k n ≤ CR * (NB.card : ℝ) := by
    calc ∑ n ∈ NB, presAssigned M L kt R A k n
        ≤ ∑ _n ∈ NB, CR := Finset.sum_le_sum fun n hn =>
          (le_abs_self _).trans (hassigned_all n (Finset.mem_filter.mp hn).1)
      _ = CR * (NB.card : ℝ) := by simp [mul_comm]
  have hcard_eq : (BK.card : ℝ) + (NB.card : ℝ) = ((presAct L kt k).card : ℝ) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (presAct L kt k)
      (fun n => IsBulk M L kt d R D A k n) (fun _ => (1 : ℝ))
    simpa [BK, NB] using h1
  have htr_upper : presDrift M L kt none A k ≤
      presDrift M L kt (some R) A k + (cs / 4) * ((presAct L kt k).card : ℝ) := by
    have := (abs_sub_le_iff.mp htrunc).1; linarith
  have hCM : 0 ≤ CR + 7 * cs / 8 := by linarith
  have hnbR : (NB.card : ℝ) ≤
      ((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ) * ((segCount L + 1 : ℕ) : ℝ) +
        (pg_nearAnnCount G T L kt D A k : ℝ) := by
    exact_mod_cast hnb
  have hmul := mul_le_mul_of_nonneg_left hnbR hCM
  have hdrift_R : presDrift M L kt (some R) A k ≤
      -(7 * cs / 8) * ((presAct L kt k).card : ℝ) + (CR + 7 * cs / 8) * (NB.card : ℝ) := by
    have hlin : -(7 * cs / 8) * (BK.card : ℝ) + CR * (NB.card : ℝ) =
        -(7 * cs / 8) * ((BK.card : ℝ) + (NB.card : ℝ)) + (CR + 7 * cs / 8) * (NB.card : ℝ) := by ring
    rw [hcard_eq] at hlin
    linarith [hsplit, hBK_le, hNB_le, hlin]
  calc presDrift M L kt none A k
      ≤ presDrift M L kt (some R) A k + (cs / 4) * ((presAct L kt k).card : ℝ) := htr_upper
    _ ≤ -(7 * cs / 8) * ((presAct L kt k).card : ℝ) + (CR + 7 * cs / 8) * (NB.card : ℝ) +
          (cs / 4) * ((presAct L kt k).card : ℝ) := by linarith
    _ ≤ -(5 * cs / 8) * ((presAct L kt k).card : ℝ) +
          (CR + 7 * cs / 8) * (((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ) *
            ((segCount L + 1 : ℕ) : ℝ) + (pg_nearAnnCount G T L kt D A k : ℝ)) := by linarith [hmul]
    _ = _ := by ring

end drift_bound

/-! ## §4. Single- and multi-announcement `presY` comparison -/

section jump_cmp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uniform lower bound on occupancy of an available critical pivot at `gridT ε k ≤ 1`. -/
private def pg_pMin (d : ℕ) : ℝ :=
  (lamc d * Real.exp (-1)) / ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d))

private lemma pg_pMin_pos {d : ℕ} (hd : 2 ≤ d) : 0 < pg_pMin d := by
  unfold pg_pMin
  have hl := lamc_pos hd
  have hm : 0 ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
  positivity

private lemma pg_presOcc_lower {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {L : PresList V} {n : ℕ} (hxT : L.x n ∈ T) (hbx : b (L.x n) = lamc d)
    {A : Finset V} {k : ℕ} (htk : SCClock.gridT ε k ≤ 1)
    (hmem : L.x n ∈ presK (presM G T b ε) L n A) :
    pg_pMin d ≤ presOcc (presM G T b ε) L n A k := by
  set M := presM G T b ε
  have hM := pg_presM_valid G (fun x hx => (hb x hx).1) hε0.le hε1.le
  have hact_le : ∀ v, M.actK k v ≤ max 1 (lamc d) := fun v => by
    have hpow : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hrda : rdA T b v ≤ max 1 (lamc d) := by
      unfold rdA; split_ifs with hv
      · exact (hb v hv).2.trans (le_max_right _ _)
      · exact le_max_left _ _
    have hrda0 : 0 ≤ rdA T b v := (pg_rdA_pos (fun x hx => (hb x hx).1) v).le
    unfold SCClock.ClockData.actK
    change (if v ∈ T then rdA T b v * (1 - ε) ^ k else rdA T b v) ≤ _
    split_ifs
    · exact (mul_le_of_le_one_right hrda0 hpow).trans hrda
    · exact hrda
  have hlow := rd_occ_lower G hdeg (SCClock.ClockData.actK_nonneg hM k) hact_le hmem
  rw [← SCGen.occf_eq_hcOcc] at hlow
  refine le_trans ?_ hlow
  unfold pg_pMin
  have hden : 0 < (1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d) := by
    have hm : 0 ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
    positivity
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [SCClock.ClockData.actK_eq_exp hε1 k (L.x n)]
  change lamc d * Real.exp (-1) ≤
    if L.x n ∈ T then rdA T b (L.x n) * Real.exp (-(SCClock.gridT ε k)) else rdA T b (L.x n)
  rw [if_pos hxT]
  simp only [rdA, if_pos hxT, hbx]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (lamc_pos hd).le

/-- Exact pinning identity: conditioning on `σ_z = 1` multiplies `occf(K, v)` by `1 + covf/(p_v p_z)`. -/
private lemma pg_occf_delN_eq {G : SimpleGraph V} [DecidableRel G.Adj] {a : V → ℝ}
    (ha : ∀ v, 0 < a v) {K : Finset V} {v z : V} (hv : v ∈ K) (hz : z ∈ K) (hvz : v ≠ z) :
    SCGen.occf G a (delN G K z) v =
      SCGen.occf G a K v * (1 + SCGen.covf G a K v z / (SCGen.occf G a K v * SCGen.occf G a K z)) := by
  have ha0 : ∀ u, 0 ≤ a u := fun u => (ha u).le
  have hpv : 0 < SCGen.occf G a K v := pg_occf_pos_of_mem ha hv
  have hpz : 0 < SCGen.occf G a K z := pg_occf_pos_of_mem ha hz
  have hcov : SCGen.covf G a K v z =
      SCGen.occf G a K z * (SCGen.occf G a (delN G K z) v - SCGen.occf G a K v) := by
    rw [SCGen.covf_eq_hcCov, SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc]
    unfold SCClock.hcCov
    have hcomm : (fun J => SCClock.occ v J * SCClock.occ z J) =
        (fun J => SCClock.occ z J * SCClock.occ v J) := by funext J; ring
    rw [hcomm, SCClock.hcE_occ_mul ha0 hz (SCClock.occ v)]
    have hins : (fun J => SCClock.occ v (insert z J)) = SCClock.occ v := by
      funext J; simp [SCClock.occ, hvz]
    rw [hins]
    change SCClock.hcOcc G a K z * SCClock.hcOcc G a (delN G K z) v -
      SCClock.hcOcc G a K v * SCClock.hcOcc G a K z = _
    ring
  rw [hcov]
  field_simp [hpv.ne', hpz.ne']
  ring

private lemma pg_presK_union_singleton (M : SCClock.ClockData V) (L : PresList V) (n : ℕ)
    (A : Finset V) (z : V) :
    presK M L n (A ∪ {z}) = delN M.G (presK M L n A) z := by
  have hAz : A ∪ {z} = insert z A := by rw [Finset.union_comm, ← Finset.insert_eq]
  unfold presK
  rw [hAz, SCClock.ClockData.avail_insert]
  cases L.u n with
  | none => rfl
  | some y =>
    ext u
    simp only [delN, Finset.mem_erase, Finset.mem_filter]
    tauto

/-- Elementary product perturbation: `∏ (y_i + η) ≤ ∏ y_i + |s| (M+1)^{|s|} η` for `0 ≤ y_i ≤ M`, `η ≤ 1`. -/
private lemma pg_prod_add_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) {M η : ℝ}
    (hM : 1 ≤ M) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ M) :
    ∏ i ∈ s, (y i + η) ≤ (∏ i ∈ s, y i) + (s.card : ℝ) * (M + 1) ^ s.card * η := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hya := hy a (Finset.mem_insert_self a s)
    have hys : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ M := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hih := ih hys
    have hP' : ∏ i ∈ s, (y i + η) ≤ (M + 1) ^ s.card := by
      calc ∏ i ∈ s, (y i + η) ≤ ∏ _i ∈ s, (M + 1) :=
            Finset.prod_le_prod₀ (fun i hi => by linarith [(hys i hi).1])
              (fun i hi => by linarith [(hys i hi).2])
        _ = (M + 1) ^ s.card := by simp
    have hpow : (M + 1) ^ s.card ≤ (M + 1) ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ M + 1) s.card]
    calc (y a + η) * ∏ i ∈ s, (y i + η)
        = y a * ∏ i ∈ s, (y i + η) + η * ∏ i ∈ s, (y i + η) := by ring
      _ ≤ y a * ((∏ i ∈ s, y i) + (s.card : ℝ) * (M + 1) ^ s.card * η) +
            η * (M + 1) ^ s.card :=
          add_le_add (mul_le_mul_of_nonneg_left hih hya.1) (mul_le_mul_of_nonneg_left hP' hη0)
      _ = y a * (∏ i ∈ s, y i) +
            (y a * (s.card : ℝ) * (M + 1) ^ s.card + (M + 1) ^ s.card) * η := by ring
      _ ≤ y a * (∏ i ∈ s, y i) +
            ((M + 1) * (s.card : ℝ) * (M + 1) ^ s.card + (M + 1) ^ (s.card + 1)) * η := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hη0)
          have h1 : y a * (s.card : ℝ) * (M + 1) ^ s.card ≤
              (M + 1) * (s.card : ℝ) * (M + 1) ^ s.card := by
            have : 0 ≤ (s.card : ℝ) * (M + 1) ^ s.card := by positivity
            nlinarith [hya.2]
          linarith
      _ = y a * (∏ i ∈ s, y i) + (((s.card + 1 : ℕ) : ℝ) * (M + 1) ^ (s.card + 1) * η) := by
          push_cast; rw [pow_succ]; ring

/-- Factorization of `presY (N :: r)` into inactive factors (unchanged) and active factors. -/
private lemma pg_presY_split_act {d : ℕ} (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    {k : ℕ} {r : List (Finset V)} (hlen : r.length = k) (N : Finset V) :
    presY d M L kt r =
        (∏ n ∈ (range L.N).filter (fun n => ¬ k < kt n),
          ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (kt n))) (kt n)) ^ L.ex n) *
        (∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (SCClock.annSet r) k) ^ L.ex n) ∧
    presY d M L kt (N :: r) =
        (∏ n ∈ (range L.N).filter (fun n => ¬ k < kt n),
          ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (kt n))) (kt n)) ^ L.ex n) *
        (∏ n ∈ presAct L kt k,
          ((d : ℝ) * presOcc M L n (SCClock.annSet r ∪ N) (k + 1)) ^ L.ex n) := by
  constructor
  · unfold presY
    rw [← Finset.prod_filter_mul_prod_filter_not (range L.N) (fun n => k < kt n), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun n hn => ?_
      have hk : kt n ≤ r.length := by have := (Finset.mem_filter.mp hn).2; omega
      rw [min_eq_right hk]
    · change ∏ n ∈ presAct L kt k, _ = _
      refine Finset.prod_congr rfl fun n hn => ?_
      have hk : r.length ≤ kt n := by have := (Finset.mem_filter.mp hn).2; omega
      rw [min_eq_left hk, pg_recPre_self, hlen]
  · unfold presY
    rw [← Finset.prod_filter_mul_prod_filter_not (range L.N) (fun n => k < kt n), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun n hn => ?_
      have hk : kt n ≤ r.length := by have := (Finset.mem_filter.mp hn).2; omega
      have hk' : kt n ≤ (N :: r).length := by simp; omega
      rw [min_eq_right hk', pg_recPre_cons_of_le N r hk]
    · change ∏ n ∈ presAct L kt k, _ = _
      refine Finset.prod_congr rfl fun n hn => ?_
      have hk : (N :: r).length ≤ kt n := by
        have := (Finset.mem_filter.mp hn).2; simp; omega
      rw [min_eq_left hk, pg_recPre_self]
      have hlen' : (N :: r).length = k + 1 := by simp [hlen]
      rw [hlen']
      rfl

/-- Coarse ratio bound `presY (N :: r) ≤ presY r * M^{|T|}` for multiple announcements `|N| ≥ 2`. -/
private lemma pg_presY_cons_le_mul {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : ℕ} {L : PresList V} (hgeom : PrescGeom d G T S L)
    (hex : ∀ n < L.N, L.ex n = 2) (hbl : ∀ n < L.N, b (L.x n) = lamc d)
    (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hlen : r.length = k)
    (htk : SCClock.gridT ε k ≤ 1) (N : Finset V) :
    presY d (presM G T b ε) L kt (N :: r) ≤
      presY d (presM G T b ε) L kt r * (max 1 ((pg_pMin d)⁻¹ ^ 2)) ^ T.card := by
  set M := presM G T b ε
  have hM := pg_presM_valid G (fun x hx => (hb x hx).1) hε0.le hε1.le
  by_cases h0 : presY d M L kt r = 0
  · rw [h0, zero_mul, pg_presY_cons_eq_zero hd (pg_rdA_pos (fun x hx => (hb x hx).1)) hε1
      (fun n hn => by rw [hex n hn]; omega) kt N r h0]
  have hmem := pg_mem_presK_of_presY_ne_zero (fun n hn => by rw [hex n hn]; omega) kt hlen h0
  obtain ⟨hr_eq, hNr_eq⟩ := pg_presY_split_act (d := d) M L kt hlen N
  rw [hr_eq, hNr_eq, mul_assoc]
  set B := max 1 ((pg_pMin d)⁻¹ ^ 2)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hFin_nonneg : 0 ≤ ∏ n ∈ (range L.N).filter (fun n => ¬ k < kt n),
      ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (kt n))) (kt n)) ^ L.ex n :=
    Finset.prod_nonneg fun n _ =>
      pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _
  refine mul_le_mul_of_nonneg_left ?_ hFin_nonneg
  have hcard : (presAct L kt k).card ≤ T.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using pg_presN_le_card G T hgeom)
  have hstep : ∏ n ∈ presAct L kt k,
      ((d : ℝ) * presOcc M L n (SCClock.annSet r ∪ N) (k + 1)) ^ L.ex n ≤
      (∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (SCClock.annSet r) k) ^ L.ex n) *
        B ^ (presAct L kt k).card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun n _ =>
      pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _)
      fun n hn => ?_
    have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hex n hnN]
    have hp := pg_presOcc_lower hd G hdeg hb hε0 hε1 (hgeom.2.2.1 n hnN) (hbl n hnN) htk (hmem n hn)
    have hpMin := pg_pMin_pos hd
    have hocc1 := pg_presOcc_le_one hM L n (SCClock.annSet r ∪ N) (k + 1)
    have hocc0 := pg_presOcc_nonneg hM L n (SCClock.annSet r ∪ N) (k + 1)
    have hd0 : (0 : ℝ) < d := by positivity
    have hsq1 : ((d : ℝ) * presOcc M L n (SCClock.annSet r ∪ N) (k + 1)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have : (d : ℝ) * presOcc M L n (SCClock.annSet r ∪ N) (k + 1) ≤ d := by nlinarith
      exact pow_le_pow_left₀ (mul_nonneg hd0.le hocc0) this 2
    have hsq2 : (d : ℝ) ^ 2 ≤ ((d : ℝ) * presOcc M L n (SCClock.annSet r) k) ^ 2 * B := by
      have hB2 : (pg_pMin d)⁻¹ ^ 2 ≤ B := le_max_right _ _
      have h1 : (pg_pMin d) ^ 2 ≤ presOcc M L n (SCClock.annSet r) k ^ 2 :=
        pow_le_pow_left₀ hpMin.le hp 2
      have h2 : (d : ℝ) ^ 2 * ((pg_pMin d) ^ 2 * (pg_pMin d)⁻¹ ^ 2) = (d : ℝ) ^ 2 := by
        field_simp [hpMin.ne']
      calc (d : ℝ) ^ 2 = ((d : ℝ) ^ 2 * (pg_pMin d) ^ 2) * (pg_pMin d)⁻¹ ^ 2 := by
            rw [mul_assoc, h2]
        _ ≤ ((d : ℝ) ^ 2 * presOcc M L n (SCClock.annSet r) k ^ 2) * B := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hB2 (sq_nonneg _) (by positivity)
        _ = ((d : ℝ) * presOcc M L n (SCClock.annSet r) k) ^ 2 * B := by ring
    exact hsq1.trans hsq2
  refine hstep.trans ?_
  have hprod0 : 0 ≤ ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (SCClock.annSet r) k) ^ L.ex n :=
    Finset.prod_nonneg fun n _ =>
      pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hcard) hprod0

/-- Announcement within distance `1` of an active pivot kills `presY`. -/
private lemma pg_presY_singleton_eq_zero_of_near {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (ε : ℝ) {L : PresList V} (hex : ∀ n < L.N, 1 ≤ L.ex n)
    (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)} (hlen : r.length = k) {z : V}
    (hnear : ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1) :
    presY d (presM G T b ε) L kt ({z} :: r) = 0 := by
  obtain ⟨n, hn, hd1⟩ := hnear
  have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hlt : k < kt n := (Finset.mem_filter.mp hn).2
  unfold presY
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hnN) ?_
  have hle : ({z} :: r).length ≤ kt n := by simp [hlen]; omega
  rw [min_eq_left hle, pg_recPre_self]
  have hnot_av : L.x n ∉ (presM G T b ε).avail (SCClock.annSet ({z} :: r)) := by
    rw [SCClock.ClockData.mem_avail]
    rintro ⟨_, hnotA, hnotAdj⟩
    have hzA : z ∈ SCClock.annSet ({z} :: r) := by simp [SCClock.annSet]
    have hne : (restr G T).edist (L.x n) z ≠ ⊤ := ne_top_of_le_ne_top (by simp) hd1
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    rw [← hp] at hd1
    have hlen_p : p.length ≤ 1 := by exact_mod_cast hd1
    cases p with
    | nil => exact hnotA hzA
    | cons hadj q =>
      cases q with
      | nil => exact hnotAdj z hzA (restr_le G T hadj).symm
      | cons _ _ => simp at hlen_p
  have hnot_K : L.x n ∉ presK (presM G T b ε) L n (SCClock.annSet ({z} :: r)) := fun h =>
    hnot_av (pg_presK_subset_avail (presM G T b ε) L n _ h)
  have h0 : presOcc (presM G T b ε) L n (SCClock.annSet ({z} :: r)) ({z} :: r).length = 0 :=
    SCGen.occf_of_notMem _ hnot_K
  have hex0 : L.ex n ≠ 0 := by have := hex n hnN; omega
  rw [h0, mul_zero, zero_pow hex0]

/-- Single-announcement comparison: `presY ({z} :: r) ≤ presY r * (presJ none A k z + K_sing * ε)`
uniformly in `L, kt, k, r, z` for small `ε`. -/
private lemma pg_presY_singleton_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεT : 2 * (T.card : ℝ) * ε ≤ 1)
    (hε_eta : (2 / pg_pMin d + 1) * (2 * (T.card : ℝ) / pg_pMin d) * ε ≤ 1)
    {S : ℕ} {L : PresList V} (hgeom : PrescGeom d G T S L) (hseg : PrescSeg G T L)
    (hbl : ∀ n < L.N, b (L.x n) = lamc d) (kt : ℕ → ℕ) {k : ℕ} {r : List (Finset V)}
    (hlen : r.length = k) (htk : SCClock.gridT ε k ≤ 1) {z : V}
    (hzav : z ∈ (presM G T b ε).avail (SCClock.annSet r)) :
    presY d (presM G T b ε) L kt ({z} :: r) ≤
      presY d (presM G T b ε) L kt r *
        (presJ (presM G T b ε) L kt none (SCClock.annSet r) k z +
          (T.card : ℝ) * (max 1 ((pg_pMin d)⁻¹ ^ 2) + 1) ^ T.card *
            ((2 / pg_pMin d + 1) * (2 * (T.card : ℝ) / pg_pMin d)) * ε) := by
  set M := presM G T b ε
  set A := SCClock.annSet r
  have hM := pg_presM_valid G (fun x hx => (hb x hx).1) hε0.le hε1.le
  have hex : ∀ n < L.N, L.ex n = 2 := fun n hn => (hseg.2 n hn).1
  by_cases h0 : presY d M L kt r = 0
  · rw [h0, zero_mul, pg_presY_cons_eq_zero hd (pg_rdA_pos (fun x hx => (hb x hx).1)) hε1
      (fun n hn => by rw [hex n hn]; omega) kt {z} r h0]
  by_cases hnear : ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1
  · rw [pg_presY_singleton_eq_zero_of_near G T b ε (fun n hn => by rw [hex n hn]; omega) kt hlen hnear]
    have hJ0 : presJ M L kt none A k z = 0 := by
      change (if ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1 then 0 else _) = 0
      rw [if_pos hnear]
    rw [hJ0, zero_add]
    have hpMin := pg_pMin_pos hd
    have hY0 := pg_presY_nonneg (d := d) hM L kt r
    exact mul_nonneg hY0 (by positivity)
  have hmem := pg_mem_presK_of_presY_ne_zero (fun n hn => by rw [hex n hn]; omega) kt hlen h0
  obtain ⟨hr_eq, hzr_eq⟩ := pg_presY_split_act (d := d) M L kt hlen {z}
  have hJ_eq : presJ M L kt none A k z =
      ∏ n ∈ presAct L kt k, (1 + presU M L n A k z) ^ L.ex n := by
    change (if ∃ n ∈ presAct L kt k, (restr G T).edist (L.x n) z ≤ 1 then 0
      else ∏ n ∈ presAct L kt k, (1 + presUR M L none n A k z) ^ L.ex n) = _
    rw [if_neg hnear]
    rfl
  set p := pg_pMin d
  have hp0 : 0 < p := pg_pMin_pos hd
  set B := max 1 (p⁻¹ ^ 2)
  set η := (2 / p + 1) * (2 * (T.card : ℝ) / p) * ε
  have hη0 : 0 ≤ η := by positivity
  have hfac : ∀ n ∈ presAct L kt k,
      ((d : ℝ) * presOcc M L n (A ∪ {z}) (k + 1)) ^ L.ex n ≤
        ((d : ℝ) * presOcc M L n A k) ^ L.ex n *
          ((1 + presU M L n A k z) ^ L.ex n + η) ∧
      0 ≤ (1 + presU M L n A k z) ^ L.ex n ∧
      (1 + presU M L n A k z) ^ L.ex n ≤ B := by
    intro n hn
    have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hnot1 : ¬ ((restr G T).edist (L.x n) z ≤ 1) := fun h => hnear ⟨n, hn, h⟩
    have hxz : L.x n ≠ z := fun h => hnot1 (by rw [h, SimpleGraph.edist_self]; exact bot_le)
    have hzK : z ∈ presK M L n A := by
      unfold presK
      cases hu : L.u n with
      | none => exact hzav
      | some y =>
        refine Finset.mem_erase.mpr ⟨?_, hzav⟩
        intro hzy
        subst hzy
        apply hnot1
        have hadj : (restr G T).Adj z (L.x n) := by
          cases hs : L.start n with
          | false =>
            have ⟨_, hu', ha⟩ := (hseg.2 n hnN).2.1 hs
            rw [hu] at hu'; injection hu' with h'; rwa [h']
          | true =>
            obtain ⟨y', hu', ha⟩ := (hseg.2 n hnN).2.2 hs
            rw [hu] at hu'; injection hu' with h'; rwa [h']
        rw [SimpleGraph.edist_comm]
        have hed := SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
        simpa using hed
    have hact_pos := pg_actK_pos (M := M) (pg_rdA_pos (fun x hx => (hb x hx).1)) rfl hε1 k
    have hpin := pg_occf_delN_eq (G := G) hact_pos (hmem n hn) hzK hxz
    have hK' : presK M L n (A ∪ {z}) = delN G (presK M L n A) z :=
      pg_presK_union_singleton M L n A z
    have hbn_eq : presOcc M L n (A ∪ {z}) k = presOcc M L n A k * (1 + presU M L n A k z) := by
      unfold presOcc presU presPv
      rw [hK', if_pos hzK]
      exact hpin
    have han_low : p ≤ presOcc M L n A k :=
      pg_presOcc_lower hd G hdeg hb hε0 hε1 (hgeom.2.2.1 n hnN) (hbl n hnN) htk (hmem n hn)
    have han_pos : 0 < presOcc M L n A k := lt_of_lt_of_le hp0 han_low
    have hbn0 : 0 ≤ presOcc M L n (A ∪ {z}) k := pg_presOcc_nonneg hM L n (A ∪ {z}) k
    have hbn1 : presOcc M L n (A ∪ {z}) k ≤ 1 := pg_presOcc_le_one hM L n (A ∪ {z}) k
    have hu0 : 0 ≤ 1 + presU M L n A k z := by nlinarith
    have hu_le : 1 + presU M L n A k z ≤ p⁻¹ := by
      have h1 : presOcc M L n A k * (1 + presU M L n A k z) ≤ 1 := by linarith
      have h2 : p * (1 + presU M L n A k z) ≤ 1 :=
        (mul_le_mul_of_nonneg_right han_low hu0).trans h1
      rw [inv_eq_one_div, le_div_iff₀ hp0]; linarith
    have hdisc : |presOcc M L n (A ∪ {z}) (k + 1) - presOcc M L n (A ∪ {z}) k| ≤
        2 * (T.card : ℝ) * ε := by
      unfold presOcc
      rw [SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc, SCClock.ClockData.actK_succ]
      have hKsub : presK M L n (A ∪ {z}) ⊆ T := fun u hu =>
        (SCClock.ClockData.mem_avail.mp (pg_presK_subset_avail M L n (A ∪ {z}) hu)).1
      have hKcard : ((presK M L n (A ∪ {z})).card : ℝ) ≤ T.card := by
        exact_mod_cast Finset.card_le_card hKsub
      have h2K : 2 * ((presK M L n (A ∪ {z})).card : ℝ) * ε ≤ 1 := by nlinarith
      have hsub_le := SCClock.hcE_disc_sub_le (G := G) (SCClock.ClockData.actK_nonneg hM k)
        (presK M L n (A ∪ {z})) T (SCClock.occ (L.x n))
        (fun J => by unfold SCClock.occ; split_ifs <;> norm_num) hε0.le h2K
      have hsum_le := SCClock.sum_hcOcc_le_card (G := G)
        (SCClock.ClockData.actK_nonneg hM k) (presK M L n (A ∪ {z})) T
      exact hsub_le.trans (by nlinarith)
    set δ := 2 * (T.card : ℝ) / p * ε
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by
      have : 1 ≤ 2 / p + 1 := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0.le]
      nlinarith
    have hcn_le : presOcc M L n (A ∪ {z}) (k + 1) ≤
        presOcc M L n A k * (1 + presU M L n A k z + δ) := by
      have h1 : presOcc M L n (A ∪ {z}) (k + 1) ≤
          presOcc M L n (A ∪ {z}) k + 2 * (T.card : ℝ) * ε := by
        linarith [(abs_sub_le_iff.mp hdisc).1]
      have h2 : 2 * (T.card : ℝ) * ε ≤ presOcc M L n A k * δ := by
        have e : p * δ = 2 * (T.card : ℝ) * ε := by
          dsimp only [δ]; field_simp [hp0.ne']
        rw [← e]; exact mul_le_mul_of_nonneg_right han_low hδ0
      rw [hbn_eq] at h1
      linarith
    rw [hex n hnN]
    refine ⟨?_, sq_nonneg _, (pow_le_pow_left₀ hu0 hu_le 2).trans (le_max_right _ _)⟩
    have hcn0 := pg_presOcc_nonneg hM L n (A ∪ {z}) (k + 1)
    have hsq : ((d : ℝ) * presOcc M L n (A ∪ {z}) (k + 1)) ^ 2 ≤
        ((d : ℝ) * presOcc M L n A k) ^ 2 * (1 + presU M L n A k z + δ) ^ 2 := by
      have hmul : (d : ℝ) * presOcc M L n (A ∪ {z}) (k + 1) ≤
          ((d : ℝ) * presOcc M L n A k) * (1 + presU M L n A k z + δ) := by
        have := mul_le_mul_of_nonneg_left hcn_le (Nat.cast_nonneg (α := ℝ) d)
        linarith
      calc ((d : ℝ) * presOcc M L n (A ∪ {z}) (k + 1)) ^ 2
          ≤ (((d : ℝ) * presOcc M L n A k) * (1 + presU M L n A k z + δ)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hcn0) hmul 2
        _ = ((d : ℝ) * presOcc M L n A k) ^ 2 * (1 + presU M L n A k z + δ) ^ 2 := by ring
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hquad : (1 + presU M L n A k z + δ) ^ 2 =
        (1 + presU M L n A k z) ^ 2 + (2 * (1 + presU M L n A k z) + δ) * δ := by ring
    rw [hquad]
    refine add_le_add le_rfl ?_
    have hcoef : 2 * (1 + presU M L n A k z) + δ ≤ 2 / p + 1 := by
      have : 2 * (1 + presU M L n A k z) ≤ 2 * p⁻¹ := by linarith
      rw [div_eq_mul_inv]; linarith
    have heta : (2 / p + 1) * δ = η := by dsimp only [δ, η]; ring
    rw [← heta]
    exact mul_le_mul_of_nonneg_right hcoef hδ0
  rw [hr_eq, hzr_eq, mul_assoc]
  have hFin_nonneg : 0 ≤ ∏ n ∈ (range L.N).filter (fun n => ¬ k < kt n),
      ((d : ℝ) * presOcc M L n (SCClock.annSet (recPre r (kt n))) (kt n)) ^ L.ex n :=
    Finset.prod_nonneg fun n _ =>
      pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _
  refine mul_le_mul_of_nonneg_left ?_ hFin_nonneg
  have hprod_le : ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n (A ∪ {z}) (k + 1)) ^ L.ex n ≤
      (∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n A k) ^ L.ex n) *
        (∏ n ∈ presAct L kt k, ((1 + presU M L n A k z) ^ L.ex n + η)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun n _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _)
      fun n hn => (hfac n hn).1
  refine hprod_le.trans ?_
  have hprod0 : 0 ≤ ∏ n ∈ presAct L kt k, ((d : ℝ) * presOcc M L n A k) ^ L.ex n :=
    Finset.prod_nonneg fun n _ =>
      pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pg_presOcc_nonneg hM L n _ _)) _
  refine mul_le_mul_of_nonneg_left ?_ hprod0
  have hpert := pg_prod_add_le (presAct L kt k) (fun n => (1 + presU M L n A k z) ^ L.ex n)
    (le_max_left 1 (p⁻¹ ^ 2)) hη0 hε_eta (fun n hn => (hfac n hn).2)
  rw [← hJ_eq] at hpert
  refine hpert.trans (add_le_add le_rfl ?_)
  have hcard : (presAct L kt k).card ≤ T.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using pg_presN_le_card G T hgeom)
  have hcardR : ((presAct L kt k).card : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hB1 : 1 ≤ B + 1 := by linarith [le_max_left (1 : ℝ) (p⁻¹ ^ 2)]
  have hpow : (B + 1) ^ (presAct L kt k).card ≤ (B + 1) ^ T.card := pow_le_pow_right₀ hB1 hcard
  calc ((presAct L kt k).card : ℝ) * (B + 1) ^ (presAct L kt k).card * η
      ≤ (T.card : ℝ) * (B + 1) ^ T.card * η := by
        refine mul_le_mul_of_nonneg_right ?_ hη0
        exact mul_le_mul hcardR hpow (by positivity) (Nat.cast_nonneg _)
    _ = (T.card : ℝ) * (B + 1) ^ T.card * ((2 / p + 1) * (2 * (T.card : ℝ) / p)) * ε := by
        dsimp only [η]; ring

end jump_cmp

/-! ## §5. Discrete compensator and one-step supermartingale bound -/

section comp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Discrete compensator `P_k(A) = C₁ ∑_{z ∈ A} ∑_{n active} 1_{dist(z, x_n) ≤ D+1} (t_n − t_k)`
(clocks.md §6.3; prescribed.tex §`priorannouncements`). -/
private def pg_compP (G : SimpleGraph V) (T : Finset V) (L : PresList V) (kt : ℕ → ℕ)
    (ε C₁ : ℝ) (D : ℕ) (A : Finset V) (k : ℕ) : ℝ :=
  C₁ * ∑ z ∈ A, ∑ n ∈ presAct L kt k,
    if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
      SCClock.gridT ε (kt n) - SCClock.gridT ε k
    else 0

private lemma pg_gridT_mono {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {a b : ℕ} (h : a ≤ b) :
    SCClock.gridT ε a ≤ SCClock.gridT ε b := by
  unfold SCClock.gridT
  have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  nlinarith

private lemma pg_compP_nonneg (G : SimpleGraph V) (T : Finset V) (L : PresList V) (kt : ℕ → ℕ)
    {ε C₁ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC₁ : 0 ≤ C₁) (D : ℕ) (A : Finset V) (k : ℕ) :
    0 ≤ pg_compP G T L kt ε C₁ D A k := by
  unfold pg_compP
  refine mul_nonneg hC₁ (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun n hn => ?_)
  split_ifs
  · have hk : k ≤ kt n := (Finset.mem_filter.mp hn).2.le
    linarith [pg_gridT_mono hε0 hε1 hk]
  · exact le_rfl

private lemma pg_compP_empty (G : SimpleGraph V) (T : Finset V) (L : PresList V) (kt : ℕ → ℕ)
    (ε C₁ : ℝ) (D k : ℕ) : pg_compP G T L kt ε C₁ D ∅ k = 0 := by
  simp [pg_compP]

private lemma pg_compP_eq_zero_of_all_le (G : SimpleGraph V) (T : Finset V) (L : PresList V)
    (kt : ℕ → ℕ) (ε C₁ : ℝ) (D : ℕ) (A : Finset V) {K : ℕ} (hkt : ∀ n < L.N, kt n ≤ K) :
    pg_compP G T L kt ε C₁ D A K = 0 := by
  have hempty : presAct L kt K = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun n hn => ?_
    have := hkt n (Finset.mem_range.mp hn); omega
  simp [pg_compP, hempty]

private lemma pg_compP_union_of_disjoint (G : SimpleGraph V) (T : Finset V) (L : PresList V)
    (kt : ℕ → ℕ) (ε C₁ : ℝ) (D : ℕ) {A N : Finset V} (hd : Disjoint A N) (k : ℕ) :
    pg_compP G T L kt ε C₁ D (A ∪ N) k =
      pg_compP G T L kt ε C₁ D A k + pg_compP G T L kt ε C₁ D N k := by
  unfold pg_compP
  rw [Finset.sum_union hd, mul_add]

/-- Deterministic drift of the compensator: `P_{k+1}(A) − P_k(A) ≤ −C₁ ε M_k(A)`. -/
private lemma pg_compP_drift_le (G : SimpleGraph V) (T : Finset V) (L : PresList V) (kt : ℕ → ℕ)
    {ε C₁ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC₁ : 0 ≤ C₁) (D : ℕ) (A : Finset V) (k : ℕ) :
    pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k ≤
      -(C₁ * ε * (pg_nearAnnCount G T L kt D A k : ℝ)) := by
  classical
  have hsub : presAct L kt (k + 1) ⊆ presAct L kt k := fun n hn => by
    simp only [presAct, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1, by omega⟩
  have hdt : SCClock.gridT ε (k + 1) - SCClock.gridT ε k = -Real.log (1 - ε) := by
    unfold SCClock.gridT; push_cast; ring
  have hdt_ge : ε ≤ -Real.log (1 - ε) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε); linarith
  have hdiff_z : ∀ z ∈ A,
      (∑ n ∈ presAct L kt (k + 1),
          if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
            SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1) else 0) -
      (∑ n ∈ presAct L kt k,
          if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
            SCClock.gridT ε (kt n) - SCClock.gridT ε k else 0) =
      ∑ n ∈ presAct L kt k,
        if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then -(-Real.log (1 - ε)) else 0 := by
    intro z _
    have hex : ∑ n ∈ presAct L kt (k + 1),
        (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
          SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1) else 0) =
        ∑ n ∈ presAct L kt k,
          if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
            SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1) else 0 := by
      refine Finset.sum_subset hsub fun n hn hnot => ?_
      have hk1 : k < kt n := (Finset.mem_filter.mp hn).2
      have hk2 : ¬ (k + 1 < kt n) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h⟩)
      have heq : kt n = k + 1 := by omega
      simp [heq]
    rw [hex, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> linarith [hdt]
  unfold pg_compP
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff_z, Finset.sum_comm]
  have hinner : ∑ n ∈ presAct L kt k, ∑ z ∈ A,
      (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then -(-Real.log (1 - ε)) else 0) ≤
      -(ε * (pg_nearAnnCount G T L kt D A k : ℝ)) := by
    have hstep : ∀ n ∈ presAct L kt k,
        ∑ z ∈ A, (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then -(-Real.log (1 - ε)) else 0) ≤
          if ∃ y ∈ A, (restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞) then -ε else 0 := by
      intro n _
      split_ifs with hex
      · obtain ⟨y, hyA, hyd⟩ := hex
        have hy' : (restr G T).edist y (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) := by
          rwa [SimpleGraph.edist_comm]
        have hle := Finset.single_le_sum
          (f := fun z => if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then -Real.log (1 - ε) else 0)
          (fun z _ => by split_ifs <;> linarith) hyA
        rw [if_pos hy'] at hle
        have hneg : ∑ z ∈ A, (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
              -(-Real.log (1 - ε)) else 0) =
            -(∑ z ∈ A, if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
              -Real.log (1 - ε) else 0) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        linarith
      · exact Finset.sum_nonpos fun z _ => by split_ifs <;> linarith
    calc _ ≤ ∑ n ∈ presAct L kt k,
          (if ∃ y ∈ A, (restr G T).edist (L.x n) y ≤ ((D + 1 : ℕ) : ℕ∞) then -ε else 0) :=
          Finset.sum_le_sum hstep
      _ = -(ε * (pg_nearAnnCount G T L kt D A k : ℝ)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          unfold pg_nearAnnCount; ring
  have := mul_le_mul_of_nonneg_left hinner hC₁
  linarith

/-- Elementary inequality `e^x - 1 ≤ 2x` on `[0, 1/2]`. -/
private lemma pg_exp_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h4 : (1 - x) * Real.exp x ≤ (1 - x) * (1 + 2 * x) := h2.trans h3
  have h5 : Real.exp x ≤ 1 + 2 * x := le_of_mul_le_mul_left h4 (by linarith)
  linarith

/-- Pointwise bound on singleton compensator jump `Δ_z P ≤ C₁ · 3 d^{D+1} · s₀`. -/
private lemma pg_compP_singleton_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) {S : ℕ} {L : PresList V}
    (hgeom : PrescGeom d G T S L) (kt : ℕ → ℕ) {ε s₀ C₁ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hs₀ : 0 ≤ s₀) (hC₁ : 0 ≤ C₁) (hkt : ∀ n < L.N, SCClock.gridT ε (kt n) ≤ s₀)
    (D k : ℕ) (z : V) :
    pg_compP G T L kt ε C₁ D {z} (k + 1) ≤ C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ := by
  classical
  unfold pg_compP
  rw [Finset.sum_singleton]
  have hsub : (presAct L kt (k + 1)).filter (fun n => (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞)) ⊆
      (range L.N).filter (fun n => (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞)) := by
    intro n hn
    simp only [presAct, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1.1, by rw [SimpleGraph.edist_comm]; exact hn.2⟩
  have hcard : ((presAct L kt (k + 1)).filter
      (fun n => (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞))).card ≤ 3 * d ^ (D + 1) :=
    (Finset.card_le_card hsub).trans (pg_card_pivots_in_ball hd G hdeg T hgeom z (D + 1))
  have hsum : ∑ n ∈ presAct L kt (k + 1),
      (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
        SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1) else 0) ≤
      ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ := by
    rw [← Finset.sum_filter]
    calc ∑ n ∈ (presAct L kt (k + 1)).filter
            (fun n => (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞)),
            (SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1))
        ≤ ∑ _n ∈ (presAct L kt (k + 1)).filter
            (fun n => (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞)), s₀ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
          have htk0 : 0 ≤ SCClock.gridT ε (k + 1) := by
            have := pg_gridT_mono hε0 hε1 (Nat.zero_le (k + 1))
            simpa [SCClock.gridT] using this
          linarith [hkt n hnN]
      _ = (((presAct L kt (k + 1)).filter
            (fun n => (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞))).card : ℝ) * s₀ := by
          simp
      _ ≤ ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs₀
  calc C₁ * ∑ n ∈ presAct L kt (k + 1), _ ≤ C₁ * (((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀) :=
        mul_le_mul_of_nonneg_left hsum hC₁
    _ = C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ := by ring

/-- Jump-compensator drift bound: `∑_z p(z) J_z (e^{Δ_z P} - 1) ≤ 2 C_tr C₁ · 3 d^{D+1} s₀ · m_k`. -/
private lemma pg_jump_comp_sum_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {b : V → ℝ} (hb : ∀ x ∈ T, 0 < b x)
    {S : ℕ} {L : PresList V} (hgeom : PrescGeom d G T S L) (kt : ℕ → ℕ)
    {ε s₀ C₁ C_tr : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hs₀ : 0 ≤ s₀) (hC₁ : 0 ≤ C₁)
    (hCtr : 0 ≤ C_tr) (hkt : ∀ n < L.N, SCClock.gridT ε (kt n) ≤ s₀)
    {D : ℕ} (hs_half : C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ ≤ 1 / 2)
    (A : Finset V) (k : ℕ) (hJ : ∀ z, presJ (presM G T b ε) L kt none A k z ≤ C_tr) :
    ∑ z ∈ T, presP (presM G T b ε) A k z * presJ (presM G T b ε) L kt none A k z *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) ≤
      2 * C_tr * C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ * ((presAct L kt k).card : ℝ) := by
  classical
  set M := presM G T b ε
  have hM := pg_presM_valid G hb hε0.le hε1.le
  have hdegR : ∀ v, (restr G T).degree v ≤ d + 1 := fun v =>
    (pg_restr_degree_le G T v).trans (hdeg v)
  have hsub_act : presAct L kt (k + 1) ⊆ presAct L kt k := fun n hn => by
    simp only [presAct, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1, by omega⟩
  have hterm : ∀ z ∈ T, presP M A k z * presJ M L kt none A k z *
      (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) ≤
      2 * C_tr * C₁ * s₀ * ∑ n ∈ presAct L kt k,
        (if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0) := by
    intro z _
    have hP0 : 0 ≤ presP M A k z := (rd_occf_mem G (SCClock.ClockData.actK_nonneg hM k) _ _).1
    have hP1 : presP M A k z ≤ 1 := (rd_occf_mem G (SCClock.ClockData.actK_nonneg hM k) _ _).2
    have hD0 : 0 ≤ pg_compP G T L kt ε C₁ D {z} (k + 1) :=
      pg_compP_nonneg G T L kt hε0.le hε1 hC₁ D {z} (k + 1)
    have hD_le := (pg_compP_singleton_le hd G hdeg T hgeom kt hε0.le hε1 hs₀ hC₁ hkt D k z).trans hs_half
    have hexp0 : 0 ≤ Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1 := by
      linarith [Real.one_le_exp hD0]
    have hexp_le := pg_exp_sub_one_le hD0 hD_le
    have hPJ : presP M A k z * presJ M L kt none A k z ≤ C_tr := by
      have hJle := hJ z
      by_cases hJ0 : 0 ≤ presJ M L kt none A k z
      · calc presP M A k z * presJ M L kt none A k z ≤ 1 * presJ M L kt none A k z :=
              mul_le_mul_of_nonneg_right hP1 hJ0
          _ = presJ M L kt none A k z := one_mul _
          _ ≤ C_tr := hJle
      · have : presP M A k z * presJ M L kt none A k z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hP0 (le_of_not_ge hJ0)
        linarith
    have hcomp_le : pg_compP G T L kt ε C₁ D {z} (k + 1) ≤
        C₁ * s₀ * ∑ n ∈ presAct L kt k,
          if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0 := by
      unfold pg_compP
      rw [Finset.sum_singleton, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      rw [Finset.mul_sum]
      calc ∑ n ∈ presAct L kt (k + 1),
            (if (restr G T).edist z (L.x n) ≤ ((D + 1 : ℕ) : ℕ∞) then
              SCClock.gridT ε (kt n) - SCClock.gridT ε (k + 1) else 0)
          ≤ ∑ n ∈ presAct L kt (k + 1),
            s₀ * (if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [SimpleGraph.edist_comm]
            split_ifs
            · have hnN : n < L.N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have htk0 : 0 ≤ SCClock.gridT ε (k + 1) := by
                have := pg_gridT_mono hε0.le hε1 (Nat.zero_le (k + 1))
                simpa [SCClock.gridT] using this
              rw [mul_one]; linarith [hkt n hnN]
            · simp
        _ ≤ ∑ n ∈ presAct L kt k,
            s₀ * (if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_act fun n _ _ => by
              split_ifs <;> positivity
    calc presP M A k z * presJ M L kt none A k z *
            (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)
        ≤ C_tr * (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) :=
          mul_le_mul_of_nonneg_right hPJ hexp0
      _ ≤ C_tr * (2 * pg_compP G T L kt ε C₁ D {z} (k + 1)) :=
          mul_le_mul_of_nonneg_left hexp_le hCtr
      _ ≤ C_tr * (2 * (C₁ * s₀ * ∑ n ∈ presAct L kt k,
            if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp_le zero_le_two) hCtr
      _ = _ := by ring
  calc ∑ z ∈ T, _
      ≤ ∑ z ∈ T, (2 * C_tr * C₁ * s₀ * ∑ n ∈ presAct L kt k,
          if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = 2 * C_tr * C₁ * s₀ * ∑ n ∈ presAct L kt k,
          ∑ z ∈ T, (if (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞) then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * C_tr * C₁ * s₀ * ∑ _n ∈ presAct L kt k, ((3 * d ^ (D + 1) : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
        rw [Finset.sum_boole]
        have hsub : T.filter (fun z => (restr G T).edist (L.x n) z ≤ ((D + 1 : ℕ) : ℕ∞)) ⊆
            SCArms.N.geo_cnt_ball (restr G T) (L.x n) (D + 1) := fun z hz => by
          rw [SCArms.N.geo_cnt_ball, Finset.mem_filter]
          exact ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans
          (SCArms.N.geo_cnt_ball_card hd hdegR (L.x n) (D + 1))
    _ = 2 * C_tr * C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ * ((presAct L kt k).card : ℝ) := by
        simp; ring

/-- Decomposition of a sum over `T.powerset` into `∅`, singletons, and sets of card `≥ 2`. -/
private lemma pg_sum_powerset_split (T : Finset V) (f : Finset V → ℝ) :
    ∑ N ∈ T.powerset, f N =
      f ∅ + ∑ z ∈ T, f {z} + ∑ N ∈ T.powerset, (if 2 ≤ N.card then f N else 0) := by
  have hpt : ∀ N ∈ T.powerset, f N = (if N.card = 0 then f N else 0) +
      (if N.card = 1 then f N else 0) + (if 2 ≤ N.card then f N else 0) := by
    intro N _
    rcases Nat.lt_or_ge N.card 2 with h | h
    · have : N.card = 0 ∨ N.card = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 2
  · rw [← Finset.sum_filter]
    have : T.powerset.filter (fun N => N.card = 0) = {∅} := by
      ext N
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨Finset.empty_subset _, rfl⟩⟩
    rw [this, Finset.sum_singleton]
  · rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
      Finset.sum_map]
    rfl

/-- One-step compensated supermartingale inequality for `Fp r = presY r * exp(P_k(A))`. -/
private lemma pg_one_step_comp {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    {S f₀ R D : ℕ} {C₀ cs C_tr CR C₁ s₀ K₀_exp : ℝ}
    (hcs : 0 < cs) (hCtr : 0 ≤ C_tr) (hCR : 0 ≤ CR) (hC₁_eq : C₁ = CR + 7 * cs / 8)
    (hs₀_pos : 0 < s₀) (hs₀_1 : s₀ ≤ 1)
    (hs₀_half : C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ ≤ 1 / 2)
    (hs₀_jump : 2 * C_tr * C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ ≤ cs / 8)
    (hR1 : 1 ≤ R) (hRlt : R < presR0 d S) (hDle : D ≤ 8 * presR0 d S)
    (h2Rlt : 2 * R + 2 < 8 * presR0 d S) (hK₀_exp0 : 0 ≤ K₀_exp)
    {L : PresList V} {F : Finset V} (hhyp : PrescHyp d G T b S f₀ C₀ L F)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hεT : 2 * (T.card : ℝ) * ε ≤ 1)
    (hε_eta : (2 / pg_pMin d + 1) * (2 * (T.card : ℝ) / pg_pMin d) * ε ≤ 1)
    {kt : ℕ → ℕ} (hktSeg : KtSeg L kt) (hkt_s0 : ∀ n < L.N, SCClock.gridT ε (kt n) ≤ s₀)
    {k : ℕ} (htk_s0 : SCClock.gridT ε k ≤ s₀)
    {r : List (Finset V)} (hr : r ∈ (presM G T b ε).recs k)
    (hprob : (presM G T b ε).recordProb r ≠ 0)
    (hexp_step : |∑ N ∈ T.powerset, (presM G T b ε).transProb (SCClock.annSet r) k N *
        presY d (presM G T b ε) L kt (N :: r) -
      presY d (presM G T b ε) L kt r *
        (1 + ε * presDrift (presM G T b ε) L kt none (SCClock.annSet r) k)| ≤
      ε ^ 2 * K₀_exp * presY d (presM G T b ε) L kt r)
    (hJ_of : presY d (presM G T b ε) L kt r ≠ 0 →
      ∀ z, presJ (presM G T b ε) L kt none (SCClock.annSet r) k z ≤ C_tr)
    (hearly_of : presY d (presM G T b ε) L kt r ≠ 0 →
      |presDrift (presM G T b ε) L kt none (SCClock.annSet r) k| ≤
        C_tr * (((presAct L kt k).card : ℝ) ^ 2 + (presAct L kt k).card))
    (htrunc_of : presY d (presM G T b ε) L kt r ≠ 0 → ((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k →
      |presDrift (presM G T b ε) L kt none (SCClock.annSet r) k -
          presDrift (presM G T b ε) L kt (some R) (SCClock.annSet r) k| ≤
        (cs / 4) * ((presAct L kt k).card : ℝ))
    (hCR_of : presY d (presM G T b ε) L kt r ≠ 0 →
      ∀ n ∈ presAct L kt k, |presAssigned (presM G T b ε) L kt R (SCClock.annSet r) k n| ≤ CR)
    (hbulk_of : presY d (presM G T b ε) L kt r ≠ 0 →
      ∀ n ∈ presAct L kt k, IsBulk (presM G T b ε) L kt d R D (SCClock.annSet r) k n →
        presAssigned (presM G T b ε) L kt R (SCClock.annSet r) k n ≤ -(7 * cs / 8)) :
    let M := presM G T b ε
    let p := pg_pMin d
    let B := max 1 (p⁻¹ ^ 2)
    let K_sing := (T.card : ℝ) * ((T.card : ℝ) * (B + 1) ^ T.card *
      ((2 / p + 1) * (2 * (T.card : ℝ) / p))) * Real.exp (1 / 2)
    let K_mult := (T.card : ℝ) ^ 2 * B ^ T.card *
      Real.exp (C₁ * (T.card : ℝ) * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀)
    let C_g := C₁ * ((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ)
    let Bk := -(cs / 2) * ((presAct L kt k).card : ℝ) + C_g * ((segCount L + 1 : ℕ) : ℝ) +
      (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
        (2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2 else 0)
    ∑ N ∈ M.B.powerset, M.transProb (SCClock.annSet r) k N *
        (presY d M L kt (N :: r) * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) ≤
      Real.exp (ε * Bk + ε ^ 2 * (K₀_exp + K_sing + K_mult)) *
        (presY d M L kt r * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet r) r.length)) := by
  intro M p B K_sing K_mult C_g Bk
  have hb_pos : ∀ x ∈ T, 0 < b x := fun x hx => (hb x hx).1
  have hε1 : ε < 1 := by linarith
  have hC₁ : 0 ≤ C₁ := by linarith
  have hM := pg_presM_valid G hb_pos hε0.le hε1.le
  obtain ⟨hgeom, hseg, hdef, hneut⟩ := hhyp
  have hex2 : ∀ n < L.N, L.ex n = 2 := fun n hn => (hseg.2 n hn).1
  have hbl : ∀ n < L.N, b (L.x n) = lamc d := fun n hn =>
    (hdef.2.2 n hn (L.x n) (by simp) (hdef.2.1 n hn)).2
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hA : SCClock.annSet r ∈ indepSets G T := (SCClock.ClockData.annSet_valid hM hprob).1
  have htk_1 : SCClock.gridT ε k ≤ 1 := htk_s0.trans hs₀_1
  set A := SCClock.annSet r
  by_cases hY0 : presY d M L kt r = 0
  · have hzero : ∀ N ∈ M.B.powerset, M.transProb A k N *
        (presY d M L kt (N :: r) * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) = 0 :=
      fun N _ => by
        rw [pg_presY_cons_eq_zero hd (pg_rdA_pos hb_pos) hε1
          (fun n hn => by rw [hex2 n hn]; omega) kt N r hY0, zero_mul, mul_zero]
    rw [Finset.sum_eq_zero hzero, hY0, zero_mul, mul_zero]
  have hYpos : 0 < presY d M L kt r :=
    lt_of_le_of_ne (pg_presY_nonneg hM L kt r) (Ne.symm hY0)
  have hactK := pg_mem_presK_of_presY_ne_zero (fun n hn => by rw [hex2 n hn]; omega) kt hlen hY0
  have hJ_le := hJ_of hY0
  have hdrift_early := hearly_of hY0
  have hfactor : ∑ N ∈ T.powerset, M.transProb A k N *
        (presY d M L kt (N :: r) * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) =
      Real.exp (pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) *
        Real.exp (pg_compP G T L kt ε C₁ D A k) *
        ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) *
          Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) := by
    rw [← Real.exp_add, sub_add_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases ht0 : M.transProb A k N = 0
    · simp [ht0]
    · have hdisj := SCClock.ClockData.disjoint_of_transProb_ne_zero ht0
      have hlen' : (N :: r).length = k + 1 := by simp [hlen]
      rw [hlen', show SCClock.annSet (N :: r) = A ∪ N from rfl,
        pg_compP_union_of_disjoint G T L kt ε C₁ D hdisj (k + 1), Real.exp_add]
      ring
  have hsplit : ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) *
        Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) =
      (∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r)) +
      (∑ z ∈ T, M.transProb A k {z} * presY d M L kt ({z} :: r) *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) +
      (∑ N ∈ T.powerset, if 2 ≤ N.card then
        M.transProb A k N * presY d M L kt (N :: r) *
          (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1) else 0) := by
    have h1 : ∀ N ∈ T.powerset,
        M.transProb A k N * presY d M L kt (N :: r) *
          Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) =
        M.transProb A k N * presY d M L kt (N :: r) +
        M.transProb A k N * presY d M L kt (N :: r) *
          (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1) := fun N _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 := pg_sum_powerset_split T (fun N => M.transProb A k N * presY d M L kt (N :: r) *
      (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1))
    rw [h2, pg_compP_empty, Real.exp_zero, sub_self, mul_zero, zero_add, add_assoc]
  have ha : ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) ≤
      presY d M L kt r * (1 + ε * presDrift M L kt none A k + ε ^ 2 * K₀_exp) := by
    linarith [(abs_sub_le_iff.mp hexp_step).1]
  set K_sing_fac := (T.card : ℝ) * (B + 1) ^ T.card * ((2 / p + 1) * (2 * (T.card : ℝ) / p))
  have hp0 : 0 < p := pg_pMin_pos hd
  have hKsf0 : 0 ≤ K_sing_fac := by
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hb_sing : ∑ z ∈ T, M.transProb A k {z} * presY d M L kt ({z} :: r) *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) ≤
      presY d M L kt r * (ε * (∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) + ε ^ 2 * K_sing) := by
    have hterm_z : ∀ z ∈ T,
        M.transProb A k {z} * presY d M L kt ({z} :: r) *
          (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) ≤
        presY d M L kt r * (ε * presP M A k z * presJ M L kt none A k z *
            (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) +
          ε ^ 2 * (K_sing_fac * Real.exp (1 / 2))) := by
      intro z hzT
      have hDz0 : 0 ≤ pg_compP G T L kt ε C₁ D {z} (k + 1) :=
        pg_compP_nonneg G T L kt hε0.le hε1 hC₁ D {z} (k + 1)
      have hDz_le : pg_compP G T L kt ε C₁ D {z} (k + 1) ≤ 1 / 2 :=
        (pg_compP_singleton_le hd G hdeg T hgeom kt hε0.le hε1 hs₀_pos.le hC₁ hkt_s0 D k z).trans hs₀_half
      have hexp0 : 0 ≤ Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1 := by
        linarith [Real.one_le_exp hDz0]
      have hexp_le : Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1 ≤ Real.exp (1 / 2) := by
        linarith [Real.exp_le_exp.mpr hDz_le]
      by_cases htz : M.transProb A k {z} = 0
      · rw [htz, zero_mul, zero_mul]
        have hP0 : 0 ≤ presP M A k z := (rd_occf_mem G (SCClock.ClockData.actK_nonneg hM k) _ _).1
        have hJ0 : 0 ≤ presJ M L kt none A k z := by
          unfold presJ
          split_ifs
          · exact le_rfl
          · exact Finset.prod_nonneg fun n hn => by
              rw [hex2 n (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)]
              exact sq_nonneg _
        exact mul_nonneg hYpos.le (by positivity)
      have hzav : z ∈ M.avail A := by
        rw [SCClock.ClockData.transProb_eq hM hA k {z}] at htz
        split_ifs at htz with hcond
        · exact (Finset.mem_inter.mp (hcond.1 (Finset.mem_singleton_self z))).2
        · exact absurd rfl htz
      have hzA : z ∉ A := (SCClock.ClockData.mem_avail.mp hzav).2.1
      have htr_le : M.transProb A k {z} ≤ ε * presP M A k z := by
        have hsb := (SCClock.ClockData.transProb_single_bounds hM A k hzT hzA).1
        have hpm : M.postMean A k z = presP M A k z := by
          unfold SCClock.ClockData.postMean presP
          rw [SCClock.ClockData.postE_eq_hcE hM hA, SCGen.occf_eq_hcOcc]
          unfold SCClock.hcOcc
          congr 1; funext J; simp [SCClock.occ, hzA]
        rw [hpm] at hsb
        change 0 ≤ ε * presP M A k z - M.transProb A k {z} at hsb
        linarith
      have hY_sing := pg_presY_singleton_le hd G hdeg hb hε0 hε1 hεT hε_eta hgeom hseg hbl kt
        hlen htk_1 hzav
      have hP1 : presP M A k z ≤ 1 := (rd_occf_mem G (SCClock.ClockData.actK_nonneg hM k) _ _).2
      have hP0 : 0 ≤ presP M A k z := (rd_occf_mem G (SCClock.ClockData.actK_nonneg hM k) _ _).1
      calc M.transProb A k {z} * presY d M L kt ({z} :: r) *
            (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)
          ≤ (ε * presP M A k z) * (presY d M L kt r * (presJ M L kt none A k z + K_sing_fac * ε)) *
              (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hexp0
            exact mul_le_mul htr_le hY_sing (pg_presY_nonneg hM L kt _) (by positivity)
        _ = presY d M L kt r * (ε * presP M A k z * presJ M L kt none A k z *
                (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) +
              ε ^ 2 * (presP M A k z * K_sing_fac *
                (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1))) := by ring
        _ ≤ presY d M L kt r * (ε * presP M A k z * presJ M L kt none A k z *
                (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) +
              ε ^ 2 * (K_sing_fac * Real.exp (1 / 2))) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε))) hYpos.le
            calc presP M A k z * K_sing_fac * (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)
                ≤ 1 * K_sing_fac * Real.exp (1 / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hP1 hKsf0) hexp_le hexp0 (by positivity)
              _ = K_sing_fac * Real.exp (1 / 2) := by ring
    calc ∑ z ∈ T, _
        ≤ ∑ z ∈ T, presY d M L kt r * (ε * presP M A k z * presJ M L kt none A k z *
              (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) +
            ε ^ 2 * (K_sing_fac * Real.exp (1 / 2))) := Finset.sum_le_sum hterm_z
      _ = presY d M L kt r * (ε * (∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
              (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) +
            ε ^ 2 * K_sing) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          refine congrArg (presY d M L kt r * ·) (congrArg₂ (· + ·) ?_ ?_)
          · exact Finset.sum_congr rfl fun z _ => by ring
          · dsimp only [K_sing, K_sing_fac]; ring
  set M_P := C₁ * (T.card : ℝ) * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀
  have hc_mult : ∑ N ∈ T.powerset, (if 2 ≤ N.card then
        M.transProb A k N * presY d M L kt (N :: r) *
          (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1) else 0) ≤
      presY d M L kt r * (ε ^ 2 * K_mult) := by
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    have hterm_N : ∀ N ∈ T.powerset,
        (if 2 ≤ N.card then
          M.transProb A k N * presY d M L kt (N :: r) *
            (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1) else 0) ≤
        (presY d M L kt r * B ^ T.card * Real.exp M_P) *
          (if 2 ≤ N.card then M.transProb A k N else 0) := by
      intro N hN
      split_ifs with h2
      · have htr0 := SCClock.ClockData.transProb_nonneg hM A k N
        have hYN := pg_presY_cons_le_mul hd G hdeg hb hε0 hε1 hgeom hex2 hbl kt hlen htk_1 N
        have hPN_le : pg_compP G T L kt ε C₁ D N (k + 1) ≤ M_P := by
          have hsumN : pg_compP G T L kt ε C₁ D N (k + 1) =
              ∑ z ∈ N, pg_compP G T L kt ε C₁ D {z} (k + 1) := by
            unfold pg_compP
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by simp
          rw [hsumN]
          have hNcard : (N.card : ℝ) ≤ T.card := by
            exact_mod_cast Finset.card_le_card (Finset.mem_powerset.mp hN)
          calc ∑ z ∈ N, pg_compP G T L kt ε C₁ D {z} (k + 1)
              ≤ ∑ _z ∈ N, C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀ := Finset.sum_le_sum fun z _ =>
                pg_compP_singleton_le hd G hdeg T hgeom kt hε0.le hε1 hs₀_pos.le hC₁ hkt_s0 D k z
            _ = (N.card : ℝ) * (C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀) := by simp
            _ ≤ (T.card : ℝ) * (C₁ * ((3 * d ^ (D + 1) : ℕ) : ℝ) * s₀) :=
                mul_le_mul_of_nonneg_right hNcard (by positivity)
            _ = M_P := by dsimp only [M_P]; ring
        have hPN0 := pg_compP_nonneg G T L kt hε0.le hε1 hC₁ D N (k + 1)
        have hexp_le : Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1 ≤ Real.exp M_P := by
          linarith [Real.exp_le_exp.mpr hPN_le]
        have hexp0 : 0 ≤ Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1 := by
          linarith [Real.one_le_exp hPN0]
        calc M.transProb A k N * presY d M L kt (N :: r) *
              (Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) - 1)
            ≤ M.transProb A k N * (presY d M L kt r * B ^ T.card) * Real.exp M_P :=
              mul_le_mul (mul_le_mul_of_nonneg_left hYN htr0) hexp_le hexp0 (by positivity)
          _ = _ := by ring
      · simp
    have htwo := SCClock.ClockData.announce_two_le hM hA k
    have hunann := SCClock.ClockData.unannOcc_le_card hM hA k
    have htwo' : ∑ N ∈ T.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) ≤
        ε ^ 2 * (T.card : ℝ) ^ 2 := by
      refine htwo.trans ?_
      change ε ^ 2 * (T.card : ℝ) * M.unannOcc A k ≤ _
      calc ε ^ 2 * (T.card : ℝ) * M.unannOcc A k
          ≤ ε ^ 2 * (T.card : ℝ) * (T.card : ℝ) :=
            mul_le_mul_of_nonneg_left hunann (by positivity)
        _ = ε ^ 2 * (T.card : ℝ) ^ 2 := by ring
    calc ∑ N ∈ T.powerset, _
        ≤ ∑ N ∈ T.powerset, (presY d M L kt r * B ^ T.card * Real.exp M_P) *
            (if 2 ≤ N.card then M.transProb A k N else 0) := Finset.sum_le_sum hterm_N
      _ = (presY d M L kt r * B ^ T.card * Real.exp M_P) *
            ∑ N ∈ T.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ (presY d M L kt r * B ^ T.card * Real.exp M_P) * (ε ^ 2 * (T.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left htwo' (by positivity)
      _ = presY d M L kt r * (ε ^ 2 * K_mult) := by dsimp only [K_mult, M_P]; ring
  have hjump_sum := (pg_jump_comp_sum_le hd G hdeg hb_pos hgeom kt hε0 hε1 hs₀_pos.le hC₁
    hCtr hkt_s0 hs₀_half A k hJ_le).trans
    (mul_le_mul_of_nonneg_right hs₀_jump (Nat.cast_nonneg _))
  have hDeff : presDrift M L kt none A k +
      (∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) -
      C₁ * (pg_nearAnnCount G T L kt D A k : ℝ) ≤ Bk := by
    dsimp only [Bk]
    by_cases hearly : SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹
    · rw [if_pos hearly]
      have hm_sq : ((presAct L kt k).card : ℝ) ≤ ((presAct L kt k).card : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.le_mul_self (presAct L kt k).card
      have hdrift_le : presDrift M L kt none A k ≤
          2 * C_tr * ((presAct L kt k).card : ℝ) ^ 2 := by
        have h1 := (le_abs_self _).trans hdrift_early
        have h2 : C_tr * ((presAct L kt k).card : ℝ) ≤ C_tr * ((presAct L kt k).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hm_sq hCtr
        linarith
      have hM0 : 0 ≤ C₁ * (pg_nearAnnCount G T L kt D A k : ℝ) :=
        mul_nonneg hC₁ (Nat.cast_nonneg _)
      have hCg_nonneg : 0 ≤ C_g * ((segCount L + 1 : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg hC₁ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hcs_sq : cs * ((presAct L kt k).card : ℝ) ≤ cs * ((presAct L kt k).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hm_sq hcs.le
      have hcs_m0 : 0 ≤ cs * ((presAct L kt k).card : ℝ) := mul_nonneg hcs.le (Nat.cast_nonneg _)
      have hexp_sq : (2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2 =
          2 * C_tr * ((presAct L kt k).card : ℝ) ^ 2 + cs * ((presAct L kt k).card : ℝ) ^ 2 := by ring
      have hjs : ∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
          (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1) ≤
          cs / 8 * ((presAct L kt k).card : ℝ) := hjump_sum
      linarith [hjs, hdrift_le, hM0, hCg_nonneg, hcs_sq, hcs_m0, hexp_sq]
    · rw [if_neg hearly, add_zero]
      have hlate_t : ((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k := le_of_not_gt hearly
      have hlate := pg_drift_late_le hd G hdeg T b hb S f₀ C₀ L F ⟨hgeom, hseg, hdef, hneut⟩
        ε hε0 hε1 kt hktSeg A k hA hactK hR1 hRlt hDle h2Rlt hcs hCR
        (htrunc_of hY0 hlate_t) (hCR_of hY0) (hbulk_of hY0)
      rw [← hC₁_eq] at hlate
      have hCg_eq : C₁ * ((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ) = C_g := rfl
      rw [hCg_eq] at hlate
      linarith [hjump_sum]
  set X := ε * (presDrift M L kt none A k +
      ∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
        (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) + ε ^ 2 * (K₀_exp + K_sing + K_mult)
  have hinner_le : ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) *
        Real.exp (pg_compP G T L kt ε C₁ D N (k + 1)) ≤
      presY d M L kt r * (1 + X) := by
    rw [hsplit]
    have hcomb := add_le_add (add_le_add ha hb_sing) hc_mult
    refine hcomb.trans ?_
    dsimp only [X]; linarith
  have hcomp_drift := pg_compP_drift_le G T L kt hε0.le hε1 hC₁ D A k
  change ∑ N ∈ T.powerset, M.transProb A k N *
      (presY d M L kt (N :: r) * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) ≤ _
  rw [hfactor]
  set Fpr := presY d M L kt r * Real.exp (pg_compP G T L kt ε C₁ D A r.length)
  have hFp_eq : Real.exp (pg_compP G T L kt ε C₁ D A k) * presY d M L kt r = Fpr := by
    dsimp only [Fpr]; rw [hlen]; ring
  have hFp0 : 0 ≤ Fpr := mul_nonneg hYpos.le (Real.exp_pos _).le
  calc Real.exp (pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) *
          Real.exp (pg_compP G T L kt ε C₁ D A k) *
          ∑ N ∈ T.powerset, M.transProb A k N * presY d M L kt (N :: r) *
            Real.exp (pg_compP G T L kt ε C₁ D N (k + 1))
      ≤ Real.exp (pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) *
          Real.exp (pg_compP G T L kt ε C₁ D A k) * (presY d M L kt r * (1 + X)) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = Real.exp (pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) *
          (1 + X) * Fpr := by rw [← hFp_eq]; ring
    _ ≤ Real.exp (pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) *
          Real.exp X * Fpr :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp X]) (Real.exp_pos _).le) hFp0
    _ = Real.exp ((pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k) + X) *
          Fpr := by rw [← Real.exp_add]
    _ ≤ Real.exp (ε * Bk + ε ^ 2 * (K₀_exp + K_sing + K_mult)) * Fpr := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hFp0
        have h1 : pg_compP G T L kt ε C₁ D A (k + 1) - pg_compP G T L kt ε C₁ D A k + X ≤
            ε * (presDrift M L kt none A k +
              (∑ z ∈ T, presP M A k z * presJ M L kt none A k z *
                (Real.exp (pg_compP G T L kt ε C₁ D {z} (k + 1)) - 1)) -
              C₁ * (pg_nearAnnCount G T L kt D A k : ℝ)) + ε ^ 2 * (K₀_exp + K_sing + K_mult) := by
          dsimp only [X]; linarith [hcomp_drift]
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hDeff hε0.le) le_rfl)

end comp

/-! ## §6. Time-sum identities and main theorem `presc_gronwall_proof` -/

section main

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pg_sum_act_card_eq (L : PresList V) (kt : ℕ → ℕ) {K₀ : ℕ}
    (hkt : ∀ n < L.N, kt n ≤ K₀) :
    ∑ k ∈ range K₀, ((presAct L kt k).card : ℝ) = ∑ n ∈ range L.N, (kt n : ℝ) := by
  have h1 : ∀ k ∈ range K₀, ((presAct L kt k).card : ℝ) =
      ∑ n ∈ range L.N, (if k < kt n then (1 : ℝ) else 0) := fun k _ => by
    unfold presAct; rw [Finset.sum_boole]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_boole]
  have heq : (range K₀).filter (fun k => k < kt n) = range (kt n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hkt n (Finset.mem_range.mp hn)
    omega
  rw [heq, Finset.card_range]

private lemma pg_sum_early_le (L : PresList V) (kt : ℕ → ℕ) {S Tcard K₀ : ℕ}
    (hS : 2 ≤ S) (hNS : L.N ≤ S) (hNT : L.N ≤ Tcard) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ k ∈ range K₀, (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
        ε * ((presAct L kt k).card : ℝ) ^ 2 else 0) ≤
      1 + ε * (Tcard : ℝ) ^ 2 := by
  classical
  let E := (range K₀).filter (fun k => SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹)
  rw [← Finset.sum_filter]
  change ∑ k ∈ E, ε * ((presAct L kt k).card : ℝ) ^ 2 ≤ 1 + ε * (Tcard : ℝ) ^ 2
  by_cases hE : E.Nonempty
  · let km := E.max' hE
    have hkm_mem : km ∈ E := Finset.max'_mem E hE
    have hkm_lt : SCClock.gridT ε km < ((S : ℝ) ^ 6)⁻¹ := (Finset.mem_filter.mp hkm_mem).2
    have hkm_eps : (km : ℝ) * ε < ((S : ℝ) ^ 6)⁻¹ :=
      lt_of_le_of_lt (SCClock.gridT_bounds hε1 km).1 hkm_lt
    have hEcard : E.card ≤ km + 1 := by
      have hsub : E ⊆ range (km + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' E k hk))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hm_le_S : ∀ k ∈ E, ((presAct L kt k).card : ℝ) ≤ S := fun k _ => by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hNS)
    have hm_le_T : ∀ k ∈ E, ((presAct L kt k).card : ℝ) ≤ Tcard := fun k _ => by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hNT)
    set M := min (S : ℝ) (Tcard : ℝ)
    have hM0 : 0 ≤ M := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hMS : M ≤ S := min_le_left _ _
    have hMT : M ≤ Tcard := min_le_right _ _
    have hsum : ∑ k ∈ E, ε * ((presAct L kt k).card : ℝ) ^ 2 ≤ (E.card : ℝ) * (ε * M ^ 2) := by
      calc ∑ k ∈ E, ε * ((presAct L kt k).card : ℝ) ^ 2
          ≤ ∑ _k ∈ E, ε * M ^ 2 := Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_min (hm_le_S k hk) (hm_le_T k hk)) 2) hε0.le
        _ = (E.card : ℝ) * (ε * M ^ 2) := by simp
    have hEcardR : (E.card : ℝ) ≤ (km : ℝ) + 1 := by exact_mod_cast hEcard
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
    have hS6 : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 6 := pow_le_pow_right₀ hS1 (by omega)
    have hSpos : (0 : ℝ) < (S : ℝ) ^ 6 := by positivity
    have hpart1 : ((S : ℝ) ^ 6)⁻¹ * M ^ 2 ≤ 1 := by
      have hM2 : M ^ 2 ≤ (S : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hMS 2
      rw [inv_mul_le_iff₀ hSpos, mul_one]
      exact hM2.trans hS6
    have hpart2 : ε * M ^ 2 ≤ ε * (Tcard : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMT 2) hε0.le
    calc ∑ k ∈ E, ε * ((presAct L kt k).card : ℝ) ^ 2
        ≤ ((km : ℝ) + 1) * (ε * M ^ 2) :=
          hsum.trans (mul_le_mul_of_nonneg_right hEcardR (by positivity))
      _ = ((km : ℝ) * ε) * M ^ 2 + ε * M ^ 2 := by ring
      _ ≤ ((S : ℝ) ^ 6)⁻¹ * M ^ 2 + ε * (Tcard : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hkm_eps.le (sq_nonneg M)) hpart2
      _ ≤ 1 + ε * (Tcard : ℝ) ^ 2 := add_le_add hpart1 le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty]
    positivity

/-- Grönwall assembly over `K₀ = sup kt` steps for the large-`S` regime (clocks.md §6.3). -/
private lemma pg_gronwall_assembly {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} {b : V → ℝ} (hb : ∀ x ∈ T, 0 < b x)
    {S f₀ D K₀ K : ℕ} {C₀ cs C_tr C₁ C_g s₀ K_tot E_const C ε : ℝ}
    (hcs : 0 < cs) (hCtr : 0 ≤ C_tr) (hCg0 : 0 ≤ C_g) (hs₀_1 : s₀ ≤ 1) (hKtot0 : 0 ≤ K_tot)
    (hE_eq : E_const = max 0 (2 * (d : ℝ) * C₀) + 2 * (2 * C_tr + cs) + 1 + C_g)
    (hCexp : Real.exp E_const ≤ C)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hε_Ktot : ε * K_tot ≤ 1)
    (hε_Tsq : ε * (T.card : ℝ) ^ 2 ≤ 1)
    {L : PresList V} {F : Finset V} (hhyp : PrescHyp d G T b S f₀ C₀ L F)
    {kt : ℕ → ℕ} (hK₀_K : K₀ ≤ K) (hkt_K₀ : ∀ n < L.N, kt n ≤ K₀)
    (hK₀_t : SCClock.gridT ε K₀ ≤ s₀)
    (hstep : ∀ k < K₀, ∀ r ∈ (presM G T b ε).recs k, (presM G T b ε).recordProb r ≠ 0 →
      ∑ N ∈ (presM G T b ε).B.powerset, (presM G T b ε).transProb (SCClock.annSet r) k N *
          (presY d (presM G T b ε) L kt (N :: r) *
            Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) ≤
        Real.exp (ε * (-(cs / 2) * ((presAct L kt k).card : ℝ) + C_g * ((segCount L + 1 : ℕ) : ℝ) +
          (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
            (2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2 else 0)) + ε ^ 2 * K_tot) *
          (presY d (presM G T b ε) L kt r *
            Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet r) r.length))) :
    ∑ r ∈ (presM G T b ε).recs K, (presM G T b ε).recordProb r * presY d (presM G T b ε) L kt r ≤
      C ^ (segCount L + 1) * Real.exp (-((cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n))) := by
  set M := presM G T b ε
  have hε1 : ε < 1 := by linarith
  have hM := pg_presM_valid G hb hε0.le hε1.le
  obtain ⟨hgeom, hseg, _, hneut⟩ := hhyp
  have hex2 : ∀ n < L.N, L.ex n = 2 := fun n hn => (hseg.2 n hn).1
  rw [pg_expect_presY_eq_of_le d hM L kt hK₀_K hkt_K₀]
  let Fp : List (Finset V) → ℝ := fun r =>
    presY d M L kt r * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet r) r.length)
  let Bk : ℕ → ℝ := fun k =>
    -(cs / 2) * ((presAct L kt k).card : ℝ) + C_g * ((segCount L + 1 : ℕ) : ℝ) +
      if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
        (2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2 else 0
  let ck : ℕ → ℝ := fun k => Real.exp (ε * Bk k + ε ^ 2 * K_tot)
  have hgron := SCObs.gronwall_rec_lt hM Fp ck (fun k => (Real.exp_pos _).le) K₀ hstep
  have hLHS : ∑ r ∈ M.recs K₀, M.recordProb r * presY d M L kt r =
      ∑ r ∈ M.recs K₀, M.recordProb r * Fp r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only [Fp]
    rw [SCClock.ClockData.length_of_mem_recs hr,
      pg_compP_eq_zero_of_all_le G T L kt ε C₁ D _ hkt_K₀, Real.exp_zero, mul_one]
  have hFp_nil : Fp [] ≤ Real.exp (2 * (d : ℝ) * C₀) := by
    dsimp only [Fp]
    simp only [SCClock.annSet, List.length_nil, pg_compP_empty, Real.exp_zero, mul_one]
    exact pg_presY_nil_le hd G hb hε0.le hε1.le hex2 hneut kt
  have hK₀_eps : (K₀ : ℝ) * ε ≤ 1 :=
    (SCClock.gridT_bounds hε1 K₀).1.trans (hK₀_t.trans hs₀_1)
  have hsum_act : (1 / 2) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n) ≤
      ∑ k ∈ range K₀, ε * ((presAct L kt k).card : ℝ) := by
    rw [← Finset.mul_sum, pg_sum_act_card_eq L kt hkt_K₀, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hgb := (SCClock.gridT_bounds hε1 (kt n)).2
    have hle : SCClock.gridT ε (kt n) ≤ 2 * ((kt n : ℝ) * ε) := by
      refine hgb.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h1 : (kt n : ℝ) * ε * 1 ≤ (kt n : ℝ) * ε * (2 * (1 - ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) hε0.le)
      linarith
    linarith
  have hsum_early : ∑ k ∈ range K₀, (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
        ε * ((2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2) else 0) ≤
      2 * (2 * C_tr + cs) := by
    have hrew : ∀ k ∈ range K₀,
        (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
          ε * ((2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2) else 0) =
        (2 * C_tr + cs) * (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
          ε * ((presAct L kt k).card : ℝ) ^ 2 else 0) := fun k _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hpe := pg_sum_early_le L kt (K₀ := K₀) hgeom.1 hgeom.2.1 (pg_presN_le_card G T hgeom) hε0 hε1
    have : 1 + ε * (T.card : ℝ) ^ 2 ≤ 2 := by linarith
    nlinarith [hpe, hCtr, hcs]
  have hprod_ck : ∏ k ∈ range K₀, ck k ≤
      Real.exp (C_g * ((segCount L + 1 : ℕ) : ℝ) + 2 * (2 * C_tr + cs) + 1 -
        (cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n)) := by
    dsimp only [ck]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hexpand : ∑ k ∈ range K₀, (ε * Bk k + ε ^ 2 * K_tot) =
        -(cs / 2) * (∑ k ∈ range K₀, ε * ((presAct L kt k).card : ℝ)) +
        ((K₀ : ℝ) * ε) * (C_g * ((segCount L + 1 : ℕ) : ℝ)) +
        (∑ k ∈ range K₀, if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
          ε * ((2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2) else 0) +
        ((K₀ : ℝ) * ε) * (ε * K_tot) := by
      have hterm : ∀ k ∈ range K₀, ε * Bk k + ε ^ 2 * K_tot =
          (-(cs / 2) * (ε * ((presAct L kt k).card : ℝ)) +
            ε * (C_g * ((segCount L + 1 : ℕ) : ℝ))) +
          ((if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
            ε * ((2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2) else 0) +
            ε * (ε * K_tot)) := fun k _ => by
        dsimp only [Bk]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hexpand]
    have h1 : -(cs / 2) * (∑ k ∈ range K₀, ε * ((presAct L kt k).card : ℝ)) ≤
        -((cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n)) := by
      nlinarith [hsum_act, hcs]
    have h2 : ((K₀ : ℝ) * ε) * (C_g * ((segCount L + 1 : ℕ) : ℝ)) ≤
        C_g * ((segCount L + 1 : ℕ) : ℝ) :=
      mul_le_of_le_one_left (mul_nonneg hCg0 (Nat.cast_nonneg _)) hK₀_eps
    have h3 : ((K₀ : ℝ) * ε) * (ε * K_tot) ≤ 1 := by
      calc ((K₀ : ℝ) * ε) * (ε * K_tot) ≤ 1 * 1 :=
            mul_le_mul hK₀_eps hε_Ktot (by positivity) zero_le_one
        _ = 1 := one_mul 1
    linarith [hsum_early]
  rw [hLHS]
  calc ∑ r ∈ M.recs K₀, M.recordProb r * Fp r
      ≤ (∏ k ∈ range K₀, ck k) * Fp [] := hgron
    _ ≤ Real.exp (C_g * ((segCount L + 1 : ℕ) : ℝ) + 2 * (2 * C_tr + cs) + 1 -
          (cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n)) *
        Real.exp (2 * (d : ℝ) * C₀) := by
        refine mul_le_mul hprod_ck hFp_nil ?_ (Real.exp_pos _).le
        exact mul_nonneg (pg_presY_nonneg hM L kt []) (Real.exp_pos _).le
    _ = Real.exp (2 * (d : ℝ) * C₀ + 2 * (2 * C_tr + cs) + 1 + C_g * ((segCount L + 1 : ℕ) : ℝ)) *
          Real.exp (-((cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ C ^ (segCount L + 1) *
          Real.exp (-((cs / 4) * ∑ n ∈ range L.N, SCClock.gridT ε (kt n))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hge1 : (1 : ℝ) ≤ ((segCount L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (segCount L)
        have hE_le : 2 * (d : ℝ) * C₀ + 2 * (2 * C_tr + cs) + 1 + C_g * ((segCount L + 1 : ℕ) : ℝ) ≤
            ((segCount L + 1 : ℕ) : ℝ) * E_const := by
          rw [hE_eq]
          have h0 : 0 ≤ max 0 (2 * (d : ℝ) * C₀) + 2 * (2 * C_tr + cs) + 1 := by
            have := le_max_left (0 : ℝ) (2 * (d : ℝ) * C₀)
            linarith
          have h1 : 2 * (d : ℝ) * C₀ ≤ max 0 (2 * (d : ℝ) * C₀) := le_max_right _ _
          nlinarith
        calc Real.exp (2 * (d : ℝ) * C₀ + 2 * (2 * C_tr + cs) + 1 + C_g * ((segCount L + 1 : ℕ) : ℝ))
            ≤ Real.exp (((segCount L + 1 : ℕ) : ℝ) * E_const) := Real.exp_le_exp.mpr hE_le
          _ = (Real.exp E_const) ^ (segCount L + 1) := by rw [Real.exp_nat_mul]
          _ ≤ C ^ (segCount L + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hCexp _

/-- **[PRESC] (C17)**: discrete prescribed product estimate (`SCClkSibMajNodes.lean:57`). -/
theorem presc_gronwall_proof {d : ℕ} (hd : 2 ≤ d) (H_exp : PrescDriftExpStmt d)
    (H_trunc : PrescTruncStmt d) (H_bulk : PrescBulkStmt d) (H_sign : PrescTreeSignStmt d) :
    PrescStmt d := by
  intro C₀ f₀
  obtain ⟨C_tr, c_tr, hCtr, hctr, Htr_main, Htr_CR⟩ := H_trunc
  obtain ⟨cs, hcs, R₁, Hsign⟩ := H_sign
  set R : ℕ := max 1 (max R₁ (Nat.ceil (Real.log (8 * C_tr / cs + 1) / c_tr) + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRR1 : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_exp : C_tr * Real.exp (-(c_tr * (R : ℝ))) ≤ cs / 8 := by
    have hRge : Real.log (8 * C_tr / cs + 1) / c_tr ≤ (R : ℝ) := by
      have h1 : Nat.ceil (Real.log (8 * C_tr / cs + 1) / c_tr) ≤ R :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h1 : Real.log (8 * C_tr / cs + 1) ≤ c_tr * (R : ℝ) := by
      rw [div_le_iff₀ hctr] at hRge; linarith
    have hpos : 0 < 8 * C_tr / cs + 1 := by positivity
    have h2 : 8 * C_tr / cs + 1 ≤ Real.exp (c_tr * (R : ℝ)) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h1
    have h3 : Real.exp (-(c_tr * (R : ℝ))) ≤ (8 * C_tr / cs + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hpos h2
    calc C_tr * Real.exp (-(c_tr * (R : ℝ)))
        ≤ C_tr * (8 * C_tr / cs + 1)⁻¹ := mul_le_mul_of_nonneg_left h3 hCtr
      _ ≤ cs / 8 := by
          rw [mul_inv_le_iff₀ hpos]
          have : C_tr = (cs / 8) * (8 * C_tr / cs) := by field_simp [hcs.ne']
          linarith [hcs]
  obtain ⟨CR, hCR, HCR⟩ := Htr_CR R hR1
  obtain ⟨bR, hbR_bulk⟩ := H_bulk R hR1
  have hbR_le : bR ≤ -cs := Hsign R hRR1 bR hbR_bulk
  obtain ⟨D, s_bulk, hs_bulk, Hbulk⟩ := hbR_bulk (cs / 8) (by positivity)
  set M_rad : ℕ := max R (max D (2 * R + 2))
  set S_min : ℕ := max (d ^ M_rad) (Nat.ceil (8 * C_tr / cs) + 2)
  set C₁ : ℝ := CR + 7 * cs / 8 with hC₁_def
  have hC₁ : 0 < C₁ := by linarith
  set Bd : ℝ := ((3 * d ^ (D + 1) : ℕ) : ℝ) with hBd_def
  have hBd0 : 0 ≤ Bd := Nat.cast_nonneg _
  have hC1Bd : 0 ≤ C₁ * Bd := mul_nonneg hC₁.le hBd0
  have htrC1Bd : 0 ≤ 2 * C_tr * C₁ * Bd := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCtr) hC₁.le) hBd0
  obtain ⟨s₀, hs₀_eq⟩ : ∃ x : ℝ, x = min 1 (min s_bulk (min ((2 * (C₁ * Bd + 1))⁻¹)
      (cs / (8 * (2 * C_tr * C₁ * Bd + 1))))) := ⟨_, rfl⟩
  have hs₀_pos : 0 < s₀ := by
    rw [hs₀_eq]
    exact lt_min one_pos (lt_min hs_bulk (lt_min (inv_pos.mpr (by linarith))
      (div_pos hcs (by linarith))))
  have hs₀_1 : s₀ ≤ 1 := by rw [hs₀_eq]; exact min_le_left _ _
  have hs₀_bulk : s₀ ≤ s_bulk := by rw [hs₀_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hs₀_half : C₁ * Bd * s₀ ≤ 1 / 2 := by
    have hle : s₀ ≤ (2 * (C₁ * Bd + 1))⁻¹ := by
      rw [hs₀_eq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hpos : 0 < C₁ * Bd + 1 := by linarith
    calc C₁ * Bd * s₀ ≤ (C₁ * Bd + 1) * (2 * (C₁ * Bd + 1))⁻¹ :=
          mul_le_mul (by linarith) hle hs₀_pos.le hpos.le
      _ = 1 / 2 := by field_simp [hpos.ne']
  have hs₀_jump : 2 * C_tr * C₁ * Bd * s₀ ≤ cs / 8 := by
    have hle : s₀ ≤ cs / (8 * (2 * C_tr * C₁ * Bd + 1)) := by
      rw [hs₀_eq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hpos : 0 < 2 * C_tr * C₁ * Bd + 1 := by linarith
    calc 2 * C_tr * C₁ * Bd * s₀
        ≤ (2 * C_tr * C₁ * Bd + 1) * (cs / (8 * (2 * C_tr * C₁ * Bd + 1))) :=
          mul_le_mul (by linarith) hle hs₀_pos.le hpos.le
      _ = cs / 8 := by field_simp [hpos.ne']
  set c : ℝ := cs / 4 with hc_def
  have hc_pos : 0 < c := by linarith
  set C_g : ℝ := C₁ * ((4 * R + 5 + f₀ * (3 * d ^ D) : ℕ) : ℝ) with hCg_def
  have hCg0 : 0 ≤ C_g := mul_nonneg hC₁.le (Nat.cast_nonneg _)
  set E_const : ℝ := max 0 (2 * (d : ℝ) * C₀) + 2 * (2 * C_tr + cs) + 1 + C_g with hE_def
  obtain ⟨C, hC_eq⟩ : ∃ x : ℝ, x = max 1 (max (Real.exp E_const)
      (((d : ℝ) ^ 2) ^ S_min * Real.exp (c * (S_min : ℝ) * s₀))) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC_eq]; exact le_max_left _ _
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hCexp : Real.exp E_const ≤ C := by
    rw [hC_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCsmall : ((d : ℝ) ^ 2) ^ S_min * Real.exp (c * (S_min : ℝ) * s₀) ≤ C := by
    rw [hC_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨s₀, c, C, hs₀_pos, hc_pos, hC0, ?_⟩
  intro V _ _ G _ hdeg T b hb
  have hb_pos : ∀ x ∈ T, 0 < b x := fun x hx => (hb x hx).1
  by_cases hTne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hTne
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro S L F hhyp ε hε0 hεle kt K _ _
    have hN0 : L.N = 0 := by
      have := pg_presN_le_card G T hhyp.1
      rw [hTne, Finset.card_empty] at this; omega
    have hM := pg_presM_valid G hb_pos hε0.le (by linarith)
    have hY1 : ∀ r, presY d (presM G T b ε) L kt r = 1 := fun r => by simp [presY, hN0]
    simp_rw [hY1, mul_one]
    rw [SCClock.ClockData.sum_recordProb hM K]
    unfold segCount
    rw [hN0]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Finset.sum_empty,
      mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add, pow_one]
    exact hC1
  obtain ⟨v₀, _⟩ := hTne
  obtain ⟨K₀_exp, hK₀_exp0, HK₀_exp⟩ := pg_exists_unif_K0 H_exp G T b hb_pos v₀
  set p := pg_pMin d
  have hp0 : 0 < p := pg_pMin_pos hd
  set B := max 1 (p⁻¹ ^ 2)
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  set η_coef : ℝ := (2 / p + 1) * (2 * (T.card : ℝ) / p)
  have hηc0 : 0 ≤ η_coef := mul_nonneg (by positivity) (by positivity)
  set K_sing : ℝ := (T.card : ℝ) * ((T.card : ℝ) * (B + 1) ^ T.card * η_coef) * Real.exp (1 / 2)
  have hKs0 : 0 ≤ K_sing :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) hηc0))
      (Real.exp_pos _).le
  set K_mult : ℝ := (T.card : ℝ) ^ 2 * B ^ T.card * Real.exp (C₁ * (T.card : ℝ) * Bd * s₀)
  have hKm0 : 0 ≤ K_mult :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hB0 _)) (Real.exp_pos _).le
  set K_tot : ℝ := K₀_exp + K_sing + K_mult
  have hKtot0 : 0 ≤ K_tot := by linarith
  obtain ⟨ε₀, hε₀_eq⟩ : ∃ x : ℝ, x = min (1 / 2) (min ((2 * (T.card : ℝ) + 1)⁻¹)
      (min ((η_coef + 1)⁻¹) (min ((K_tot + 1)⁻¹) (((T.card : ℝ) ^ 2 + 1)⁻¹)))) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_eq]
    exact lt_min (by norm_num) (lt_min
      (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) T.card])) (lt_min
      (inv_pos.mpr (by linarith)) (lt_min
      (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith [sq_nonneg (T.card : ℝ)])))))
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro S L F hhyp ε hε0 hεle kt K hktSeg hktK
  have hε_half : ε ≤ 1 / 2 := hεle.trans (by rw [hε₀_eq]; exact min_le_left _ _)
  have hε1 : ε < 1 := by linarith
  have hεT : 2 * (T.card : ℝ) * ε ≤ 1 := by
    have hle : ε ≤ (2 * (T.card : ℝ) + 1)⁻¹ :=
      hεle.trans (by rw [hε₀_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _))
    have hpos : 0 < 2 * (T.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T.card]
    calc 2 * (T.card : ℝ) * ε ≤ (2 * (T.card : ℝ) + 1) * (2 * (T.card : ℝ) + 1)⁻¹ :=
          mul_le_mul (by linarith) hle hε0.le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hε_eta : η_coef * ε ≤ 1 := by
    have hle : ε ≤ (η_coef + 1)⁻¹ :=
      hεle.trans (by rw [hε₀_eq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hpos : 0 < η_coef + 1 := by linarith
    calc η_coef * ε ≤ (η_coef + 1) * (η_coef + 1)⁻¹ :=
          mul_le_mul (by linarith) hle hε0.le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hε_Ktot : ε * K_tot ≤ 1 := by
    have hle : ε ≤ (K_tot + 1)⁻¹ :=
      hεle.trans (by rw [hε₀_eq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hpos : 0 < K_tot + 1 := by linarith
    calc ε * K_tot ≤ (K_tot + 1)⁻¹ * (K_tot + 1) :=
          mul_le_mul hle (by linarith) hKtot0 (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hε_Tsq : ε * (T.card : ℝ) ^ 2 ≤ 1 := by
    have hle : ε ≤ ((T.card : ℝ) ^ 2 + 1)⁻¹ :=
      hεle.trans (by rw [hε₀_eq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))))
    have hpos : 0 < (T.card : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (T.card : ℝ)]
    calc ε * (T.card : ℝ) ^ 2 ≤ ((T.card : ℝ) ^ 2 + 1)⁻¹ * ((T.card : ℝ) ^ 2 + 1) :=
          mul_le_mul hle (by linarith) (sq_nonneg _) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  set M := presM G T b ε
  have hM := pg_presM_valid G hb_pos hε0.le hε1.le
  obtain ⟨hgeom, hseg, hdef, hneut⟩ := hhyp
  have hex2 : ∀ n < L.N, L.ex n = 2 := fun n hn => (hseg.2 n hn).1
  have hex12 : ∀ n < L.N, 1 ≤ L.ex n ∧ L.ex n ≤ 2 := fun n hn => by rw [hex2 n hn]; omega
  -- Small `S < S_min`
  by_cases hS : S < S_min
  · have hNS : L.N ≤ S_min := hgeom.2.1.trans hS.le
    have hsum_t : ∑ n ∈ range L.N, SCClock.gridT ε (kt n) ≤ (S_min : ℝ) * s₀ := by
      calc ∑ n ∈ range L.N, SCClock.gridT ε (kt n)
          ≤ ∑ _n ∈ range L.N, s₀ := Finset.sum_le_sum fun n hn => (hktK n (Finset.mem_range.mp hn)).2
        _ = (L.N : ℝ) * s₀ := by simp
        _ ≤ (S_min : ℝ) * s₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hNS) hs₀_pos.le
    have hCpow : C ≤ C ^ (segCount L + 1) := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ (segCount L + 1) := pow_le_pow_right₀ hC1 (Nat.succ_pos (segCount L))
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_one hd1 2
    calc ∑ r ∈ M.recs K, M.recordProb r * presY d M L kt r
        ≤ ∑ r ∈ M.recs K, M.recordProb r * ((d : ℝ) ^ 2) ^ L.N :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (pg_presY_le_pow hM hex2 kt r)
              (SCClock.ClockData.recordProb_nonneg hM r)
      _ = ((d : ℝ) ^ 2) ^ L.N := by
          rw [← Finset.sum_mul, SCClock.ClockData.sum_recordProb hM K, one_mul]
      _ ≤ ((d : ℝ) ^ 2) ^ S_min := pow_le_pow_right₀ hd2 hNS
      _ = (((d : ℝ) ^ 2) ^ S_min * Real.exp (c * (S_min : ℝ) * s₀)) *
            Real.exp (-(c * (S_min : ℝ) * s₀)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C ^ (segCount L + 1) * Real.exp (-(c * ∑ n ∈ range L.N, SCClock.gridT ε (kt n))) := by
          refine mul_le_mul (hCsmall.trans hCpow) ?_ (Real.exp_pos _).le (pow_nonneg hC0 _)
          refine Real.exp_le_exp.mpr ?_
          have hcmul := mul_le_mul_of_nonneg_left hsum_t hc_pos.le
          linarith
  -- Large `S ≥ S_min`
  push Not at hS
  have hlog : M_rad ≤ Nat.log d (2 * S) := by
    have hpow : d ^ M_rad ≤ 2 * S := (le_trans (le_max_left _ _) hS).trans (by omega)
    exact Nat.le_log_of_pow_le (by omega) hpow
  have hR0_gt : M_rad < presR0 d S := by unfold presR0; omega
  have hRlt : R < presR0 d S := lt_of_le_of_lt (le_max_left _ _) hR0_gt
  have hDle : D ≤ 8 * presR0 d S := by
    have : D ≤ M_rad := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have h2Rlt : 2 * R + 2 < 8 * presR0 d S := by
    have : 2 * R + 2 ≤ M_rad := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have hS10 : C_tr * ((S : ℝ) ^ 10)⁻¹ ≤ cs / 8 := by
    have hSge : Nat.ceil (8 * C_tr / cs) + 2 ≤ S := le_trans (le_max_right _ _) hS
    have hS_real : 8 * C_tr / cs ≤ (S : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 * C_tr / cs) ≤ S))
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
    have hS10_ge : (S : ℝ) ≤ (S : ℝ) ^ 10 := by
      simpa using pow_le_pow_right₀ hS1 (by omega : 1 ≤ 10)
    have hSpos : (0 : ℝ) < (S : ℝ) ^ 10 := by positivity
    rw [mul_inv_le_iff₀ hSpos]
    calc C_tr = (cs / 8) * (8 * C_tr / cs) := by field_simp [hcs.ne']
      _ ≤ (cs / 8) * (S : ℝ) := mul_le_mul_of_nonneg_left hS_real (by positivity)
      _ ≤ (cs / 8) * (S : ℝ) ^ 10 := mul_le_mul_of_nonneg_left hS10_ge (by positivity)
  set K₀ : ℕ := (range L.N).sup kt
  have hkt_K₀ : ∀ n < L.N, kt n ≤ K₀ := fun n hn =>
    Finset.le_sup (f := kt) (Finset.mem_range.mpr hn)
  have hK₀_K : K₀ ≤ K := Finset.sup_le fun n hn => (hktK n (Finset.mem_range.mp hn)).1
  have hK₀_t : SCClock.gridT ε K₀ ≤ s₀ := by
    by_cases hN0 : L.N = 0
    · have : K₀ = 0 := by simp [K₀, hN0]
      rw [this]; simp [SCClock.gridT]; exact hs₀_pos.le
    · obtain ⟨n, hn, hne⟩ := Finset.exists_mem_eq_sup (range L.N)
        (Finset.nonempty_range_iff.mpr hN0) kt
      rw [show K₀ = kt n from hne]
      exact (hktK n (Finset.mem_range.mp hn)).2
  have hbl : ∀ n < L.N, b (L.x n) = lamc d := fun n hn =>
    (hdef.2.2 n hn (L.x n) (by simp) (hdef.2.1 n hn)).2
  have hstep : ∀ k < K₀, ∀ r ∈ M.recs k, M.recordProb r ≠ 0 →
      ∑ N ∈ M.B.powerset, M.transProb (SCClock.annSet r) k N *
          (presY d M L kt (N :: r) *
            Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet (N :: r)) (N :: r).length)) ≤
        Real.exp (ε * (-(cs / 2) * ((presAct L kt k).card : ℝ) + C_g * ((segCount L + 1 : ℕ) : ℝ) +
          (if SCClock.gridT ε k < ((S : ℝ) ^ 6)⁻¹ then
            (2 * C_tr + cs) * ((presAct L kt k).card : ℝ) ^ 2 else 0)) + ε ^ 2 * K_tot) *
          (presY d M L kt r * Real.exp (pg_compP G T L kt ε C₁ D (SCClock.annSet r) r.length)) := by
    intro k hk r hr hprob
    have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hA : SCClock.annSet r ∈ indepSets G T := (SCClock.ClockData.annSet_valid hM hprob).1
    have htk_s0 : SCClock.gridT ε k ≤ s₀ := (pg_gridT_mono hε0.le hε1 hk.le).trans hK₀_t
    have htk_1 : SCClock.gridT ε k ≤ 1 := htk_s0.trans hs₀_1
    have hstate_of : presY d M L kt r ≠ 0 → PrescState d G T b S L ε kt (SCClock.annSet r) k :=
      fun hY0 => ⟨hgeom, hbl, hε0, hε1, htk_1, hA,
        pg_mem_presK_of_presY_ne_zero (fun n hn => by rw [hex2 n hn]; omega) kt hlen hY0⟩
    exact pg_one_step_comp hd G hdeg T b hb hcs hCtr hCR hC₁_def hs₀_pos hs₀_1
      hs₀_half hs₀_jump hR1 hRlt hDle h2Rlt hK₀_exp0 ⟨hgeom, hseg, hdef, hneut⟩
      hε0 hε_half hεT hε_eta hktSeg (fun n hn => (hktK n hn).2) htk_s0 hr hprob
      (HK₀_exp S L hgeom hseg ε hε0 hε_half kt k htk_1 r hr hprob)
      (fun hY0 => (Htr_main V G hdeg T b hb S L ε kt _ k (hstate_of hY0) hex12).1)
      (fun hY0 => (Htr_main V G hdeg T b hb S L ε kt _ k (hstate_of hY0) hex12).2.1)
      (fun hY0 hlate => ((Htr_main V G hdeg T b hb S L ε kt _ k (hstate_of hY0) hex12).2.2.1
        hlate R hR1 hRlt).trans (by
          have heq : C_tr * ((presAct L kt k).card : ℝ) *
              (Real.exp (-(c_tr * (R : ℝ))) + ((S : ℝ) ^ 10)⁻¹) =
              ((presAct L kt k).card : ℝ) *
                (C_tr * Real.exp (-(c_tr * (R : ℝ))) + C_tr * ((S : ℝ) ^ 10)⁻¹) := by ring
          rw [heq]
          have hsum_err : C_tr * Real.exp (-(c_tr * (R : ℝ))) + C_tr * ((S : ℝ) ^ 10)⁻¹ ≤ cs / 4 := by
            linarith [hR_exp, hS10]
          have := mul_le_mul_of_nonneg_left hsum_err (Nat.cast_nonneg (α := ℝ) (presAct L kt k).card)
          linarith))
      (fun hY0 => HCR V G hdeg T b hb S L ε kt _ k (hstate_of hY0) hex12 hRlt)
      (fun hY0 n _ hbk => by
        have hb_c := Hbulk V G hdeg T b hb L kt ε hε0 hε1 _ k n hA (htk_s0.trans hs₀_bulk) hbk
        linarith [(abs_sub_le_iff.mp hb_c).1, hbR_le])
  exact pg_gronwall_assembly hd G hb_pos hcs hCtr hCg0 hs₀_1 hKtot0 hE_def hCexp
    hε0 hε_half hε_Ktot hε_Tsq ⟨hgeom, hseg, hdef, hneut⟩ hK₀_K hkt_K₀ hK₀_t hstep

end main

end N
end SM
end SCClkSib
end CritFPTAS
