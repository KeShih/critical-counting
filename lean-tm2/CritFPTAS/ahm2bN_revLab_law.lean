import CritFPTAS.AHRDLabel

/-!
# ahm2b node `revLab_law` (REVLAB): the joint law of the hit lengths and the request labels

Frozen statement: `AHRDNodes.lean` (`CritFPTAS.AH.revLab_law`, unchanged since v0); design report
`formalization/reports/AHM2-design.md` §6, §11.3–§11.4 (REVLAB).  `may_assume`: none.

Sources:

* `proof/readout.md:17–21` (R17, T2): "The public trial at every departure chooses a simple reverse
  graph path starting there, giving each individual path of length `1 ≤ b ≤ H` mass
  `q_b = c q^b d^{-b}` … On a simple path just one trajectory at each available length passes,
  namely that consecutive suffix."  "Different departures use independent trials."
* `proof/packets.md:3` (T7): "Treat the terminal as having a dummy departure … using a fresh block
  of trials, obtaining its site and incoming edge from that letter."
* `proof/packets.md:15` (LABK): "If the tuples have identical address lists, take the conditional
  mixture for the string given the list."

## Theorems

* `N.revLab_law` — the frozen statement, verbatim (namespace `CritFPTAS.AH.N`, node-file
  convention §11.2); `N.revLab_law_proof` — the same statement under the name requested by the
  workflow (a one-line alias).

## Proof

For a fixed pair `(hits, x)` the **fibre** `∑_D jointWeight(D) · ∏_j labStepW(D_j, x_j) ·
1{revHits D = hits}` is computed (`revLab_law_fiber`); the statement follows by writing
`F (revHits D) x = ∑_hits 1{revHits D = hits} F hits x` and exchanging the finite sums.

* `revLab_law_ind` — `1{revHits D = hits}` is a product of one condition per departure `j` (the base
  reverse trial, index `0`, against `hits (rev j)`) and one terminal condition (the dummy reverse
  trial, index `6`, read at the last real departure `j = 0`).
* Hence the integrand is a product over departures of one function of the joint draw `D j`, and
  `Finset.prod_univ_sum` turns the fibre into a product of step sums.
* `revLab_law_step` — at one departure the `12` trials are independent (`stepWeight` is a product
  over trials): the step sum is the product of `12` trial sums (`revLab_law_prod12`, explicit
  trial indices `revLab_law_ix`), namely the hit-length law of trial `0`, the hit-length law of
  trial `6` (at the terminal) or `1`, the label marginals `reqLabLaw` of trials `1–4`, `7–10`
  (`revLab_law_req_sum`, `revLab_law_dumreq_sum`, from `AHReqTable.sum_push_condW`), and `1` for
  the deterministic reads `5`, `11`.
* `revLab_law_hit_sum` (generic) + `revLab_law_rev_base` (T2: `revTable_unique_hit`,
  `revTable_law_path`, `revSuffix_mem_supp`) and `revLab_law_rev_dummy` (T7:
  `dummyRev_unique_hit`, `dummyTable_live`) give `revHitLaw` at times `t'` and `t' + 1`; the clamp
  `min _ H` is harmless since hits have length `≤ H`.
* Liveness of every departure and of its child (`revLab_law_live_step`) makes `dummyTarget` a
  terminal (`revLab_law_dummyTarget`), so the dummy request copies draw from the request table at
  the terminal context.

The hypothesis `hB : 2 (d + 2) ≤ B` of the frozen statement is **not used**: the label marginal of
the conditional string law is `reqLabLaw` whether or not the guard of `reqLabLaw` holds (`hB` only
makes the masses exactly `B^{-q}`, `reqLabLaw_eq`).  The (R17) mass condition `hκ`, `hc` is used
(through `revTable_law_path`).

Reused (exact names): `AH.revTable_unique_hit`, `AH.revTable_law_path`, `AH.revSuffix_mem_supp`,
`AH.length_of_mem_simplePathsFrom` (AHRevTable); `AH.dummyRev_unique_hit`, `AH.dummyTable_live`
(AHDummy); `AH.sum_push_condW`, `AH.labW`, `AH.pushW` (AHReqTable); `AH.readTable_k` (AHReadTable);
`stepSupp`, `stepWeight`, `jointSupp`, `jointWeight`, `sum_jointWeight`, `stepHist_zero`,
`stepHist_succ`, `stepHist_fst` (PublicTableDraw); `DirectedProblem.run_ext`, `step_eq_some`,
`run_inv` (Process); Mathlib `Finset.prod_univ_sum`, `Fintype.prod_boole`, `Fintype.prod_ite_eq'`,
`ite_zero_mul_ite_zero`, `Fin.forall_fin_succ'`, `Fin.prod_univ_castSucc`, `Fin.prod_univ_add`,
`Fin.prod_univ_four`, `Equiv.prod_comp`, `Fin.revPerm`, `Finset.sum_image`, `Finset.sum_nbij'`.
-/

namespace CritFPTAS.AH.N

open Finset

section Generic

variable {V : Type} [DecidableEq V]

/-- The generic hit-length law of a trial with a unique hit at every available length. -/
theorem revLab_law_hit_sum (s : Finset (List V)) (law : List V → ℝ)
    (hsum : ∑ a ∈ s, law a = 1) (ver : List V → Prop) [DecidablePred ver]
    (S : ℕ → List V) (m H : ℕ) (hmH : m ≤ H)
    (hver : ∀ a ∈ s, ver a ↔ ∃ b, 1 ≤ b ∧ b ≤ m ∧ a = S b)
    (hS : ∀ b, 1 ≤ b → b ≤ m → (S b).length = b + 1 ∧ S b ∈ s)
    (q : ℕ → ℝ) (hq : ∀ b, 1 ≤ b → b ≤ m → law (S b) = q b) (b0 : ℕ) :
    ∑ a ∈ s, law a * (if min (if ver a then a.length - 1 else 0) H = b0 then 1 else 0) =
      if b0 = 0 then 1 - ∑ b ∈ Finset.Icc 1 m, q b else if b0 ≤ m then q b0 else 0 := by
  have key : ∀ a ∈ s, (if min (if ver a then a.length - 1 else 0) H = b0 then (1 : ℝ) else 0) =
      if b0 = 0 then (if ver a then 0 else 1) else (if b0 ≤ m ∧ a = S b0 then 1 else 0) := by
    intro a ha
    by_cases hv : ver a
    · obtain ⟨b, hb1, hbm, rfl⟩ := (hver _ ha).1 hv
      obtain ⟨hlen, -⟩ := hS b hb1 hbm
      rw [if_pos hv, hlen, Nat.add_sub_cancel, min_eq_left (hbm.trans hmH)]
      by_cases hb0 : b0 = 0
      · rw [if_pos hb0, if_pos hv, if_neg (by omega)]
      · rw [if_neg hb0]
        by_cases hbb : b = b0
        · subst hbb
          rw [if_pos rfl, if_pos ⟨hbm, rfl⟩]
        · rw [if_neg hbb, if_neg]
          rintro ⟨hb0m, he⟩
          have := (hS b0 (by omega) hb0m).1
          rw [← he, hlen] at this
          omega
    · rw [if_neg hv, Nat.zero_min]
      by_cases hb0 : b0 = 0
      · rw [if_pos hb0.symm, if_pos hb0, if_neg hv]
      · rw [if_neg (Ne.symm hb0), if_neg hb0, if_neg]
        rintro ⟨hb0m, rfl⟩
        exact hv ((hver _ ha).2 ⟨b0, by omega, hb0m, rfl⟩)
  rw [Finset.sum_congr rfl fun a ha => by rw [key a ha]]
  by_cases hb0 : b0 = 0
  · simp only [if_pos hb0]
    have hfilt : s.filter ver = (Finset.Icc 1 m).image S := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨ha, hv⟩
        obtain ⟨b, hb1, hbm, rfl⟩ := (hver _ ha).1 hv
        exact ⟨b, ⟨hb1, hbm⟩, rfl⟩
      · rintro ⟨b, ⟨hb1, hbm⟩, rfl⟩
        exact ⟨(hS b hb1 hbm).2, (hver _ (hS b hb1 hbm).2).2 ⟨b, hb1, hbm, rfl⟩⟩
    have hinj : Set.InjOn S (Finset.Icc 1 m : Set ℕ) := by
      intro b hb b' hb' he
      simp only [Finset.coe_Icc, Set.mem_Icc] at hb hb'
      have h1 := (hS b hb.1 hb.2).1
      have h2 := (hS b' hb'.1 hb'.2).1
      rw [he] at h1
      omega
    have e1 : ∑ a ∈ s, law a * (if ver a then (0 : ℝ) else 1) =
        ∑ a ∈ s, law a - ∑ a ∈ s.filter ver, law a := by
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [e1, hsum, hfilt, Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.1 hb
    exact hq b hb1 hbm
  · simp only [if_neg hb0]
    by_cases hbm : b0 ≤ m
    · rw [if_pos hbm]
      rw [Finset.sum_eq_single (S b0)]
      · rw [if_pos ⟨hbm, rfl⟩, mul_one]
        exact hq b0 (by omega) hbm
      · intro a _ hne
        rw [if_neg (fun h => hne h.2), mul_zero]
      · intro hn
        exact absurd (hS b0 (by omega) hbm).2 hn
    · rw [if_neg hbm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun h => hbm h.1), mul_zero]

end Generic

section Tables

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The trial index `k < 12` of `readTable`. -/
def revLab_law_ix (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) (k : ℕ) (hk : k < 12) :
    Fin (readTable P H κ c B Q r₁).k :=
  ⟨k, by rw [readTable_k]; exact hk⟩

theorem revLab_law_prod12 {α : Type*} [CommMonoid α] (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ)
    (B Q r₁ : ℕ) (f : Fin (readTable P H κ c B Q r₁).k → α) :
    ∏ i, f i =
      f (revLab_law_ix P H κ c B Q r₁ 0 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 1 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 2 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 3 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 4 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 5 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 6 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 7 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 8 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 9 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 10 (by norm_num)) *
      f (revLab_law_ix P H κ c B Q r₁ 11 (by norm_num)) := by
  have key : ∀ g : Fin 12 → α, ∏ i, g i = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 *
      g 9 * g 10 * g 11 := by
    intro g
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp only [mul_one, ← mul_assoc]
    rfl
  exact key f


/-! ### Index bookkeeping for the `12` trials of `readTable` -/

@[simp] theorem revLab_law_ix_val (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) (k : ℕ)
    (hk : k < 12) : (revLab_law_ix P H κ c B Q r₁ k hk : ℕ) = k := rfl

theorem revLab_law_rev_ix (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    rdRevIdx P H κ c B Q r₁ = revLab_law_ix P H κ c B Q r₁ 0 (by norm_num) := rfl

theorem revLab_law_dumrev_ix (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    rdDumRevIdx P H κ c B Q r₁ = revLab_law_ix P H κ c B Q r₁ 6 (by norm_num) := rfl

theorem revLab_law_req_ix (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    rdReqIdx P H κ c B Q r₁ 0 = revLab_law_ix P H κ c B Q r₁ 1 (by norm_num) ∧
    rdReqIdx P H κ c B Q r₁ 1 = revLab_law_ix P H κ c B Q r₁ 2 (by norm_num) ∧
    rdReqIdx P H κ c B Q r₁ 2 = revLab_law_ix P H κ c B Q r₁ 3 (by norm_num) ∧
    rdReqIdx P H κ c B Q r₁ 3 = revLab_law_ix P H κ c B Q r₁ 4 (by norm_num) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem revLab_law_dumreq_ix (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    rdDumReqIdx P H κ c B Q r₁ 0 = revLab_law_ix P H κ c B Q r₁ 7 (by norm_num) ∧
    rdDumReqIdx P H κ c B Q r₁ 1 = revLab_law_ix P H κ c B Q r₁ 8 (by norm_num) ∧
    rdDumReqIdx P H κ c B Q r₁ 2 = revLab_law_ix P H κ c B Q r₁ 9 (by norm_num) ∧
    rdDumReqIdx P H κ c B Q r₁ 3 = revLab_law_ix P H κ c B Q r₁ 10 (by norm_num) :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [Fintype V] in
/-- The terminal of a move into a live child is the child's current vertex. -/
theorem revLab_law_dummyTarget (P : DirectedProblem V d) {t' : ℕ} (h : Word d t')
    {st st' : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (hst' : P.run (ext h ℓ) = some st') : dummyTarget P st.pred st.cur ℓ = some st'.cur := by
  have hrun : P.run (ext h ℓ) = P.step st ℓ := by rw [P.run_ext, hst]; rfl
  rw [hrun] at hst'
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hst'
  have I := P.run_inv h st hst
  simp [dummyTarget, hu, I.sub I.cur_mem, I.sub huR]

omit [Fintype V] in
/-- The label marginal of the conditional label law of a one-trial labelled table. -/
theorem revLab_law_label_marginal (𝔏 : LabeledTable V d) (i0 : Fin 𝔏.k)
    (hsub : ∀ i : Fin 𝔏.k, i = i0) (t : ℕ) (p : Option V) (u : V) (ℓ : Letter d) (y : 𝔏.Lab) :
    ∑ a ∈ 𝔏.toPublic.supp i0 t p u ℓ,
        (𝔏.toPublic.law i0 t p u ℓ a : ℝ) * condW 𝔏 t p u ℓ (fun _ => a) (fun _ => y) =
      (𝔏.law i0 t p u ℓ y : ℝ) := by
  classical
  have h := sum_push_condW (X := ℝ) 𝔏 t p u ℓ
    (fun (x : Fin 𝔏.k → 𝔏.Lab) (_ : Fin 𝔏.k → List V) => if x i0 = y then (1 : ℝ) else 0)
  have hsingle : ∀ (g : (Fin 𝔏.k → 𝔏.Lab) → ℝ),
      ∑ x, g x • (if x i0 = y then (1 : ℝ) else 0) = g (fun _ => y) := by
    intro g
    rw [Finset.sum_eq_single (fun _ => y)]
    · simp
    · intro x _ hx
      have : x i0 ≠ y := fun h' => hx (funext fun i => by rw [hsub i]; exact h')
      simp [this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp only [hsingle] at h
  have hl : labW 𝔏 t p u ℓ (fun _ => y) = (𝔏.law i0 t p u ℓ y : ℝ) := by
    simp only [labW]
    rw [Finset.prod_eq_single i0]
    · intro i _ hi; exact absurd (hsub i) hi
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hl] at h
  rw [← h]
  refine Finset.sum_nbij' (fun (a : List V) => (fun _ => a : Fin 𝔏.k → List V))
    (fun T => T i0) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Fintype.mem_piFinset] at ha ⊢
    intro i
    rw [hsub i]
    exact ha
  · intro T hT
    simp only [Fintype.mem_piFinset] at hT ⊢
    exact hT _
  · intro a _
    rfl
  · intro T _
    funext i
    rw [hsub i]
  · intro a _
    simp only [pushW, smul_eq_mul]
    congr 1
    exact (Fintype.prod_eq_single (f := fun i : Fin 𝔏.k => (𝔏.toPublic.law i t p u ℓ a : ℝ)) i0
      (fun i hi => absurd (hsub i) hi)).symm

/-- The label marginal of the conditional string law of the request table. -/
theorem revLab_law_req_sum (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (u : V)
    (ℓ : Letter d) (y : ReqLab Q d) :
    ∑ a ∈ (reqTable P B Q).supp ⟨0, Nat.zero_lt_one⟩ t p u ℓ,
        ((reqTable P B Q).law ⟨0, Nat.zero_lt_one⟩ t p u ℓ a : ℝ) * rdReqW P B Q t p u ℓ a y =
      (reqLabLaw d B Q y : ℝ) :=
  revLab_law_label_marginal (reqLabeled P B Q) ⟨0, Nat.zero_lt_one⟩
    (fun i => Fin.ext (Nat.lt_one_iff.1 i.isLt)) t p u ℓ y

omit [Fintype V] [DecidableEq V] in
/-- Every trial law sums to one (as reals). -/
theorem revLab_law_table_sum_one (𝔗 : PublicTable V d) (i : Fin 𝔗.k) (t : ℕ) (p : Option V) (u : V)
    (ℓ : Letter d) : ∑ a ∈ 𝔗.supp i t p u ℓ, (𝔗.law i t p u ℓ a : ℝ) = 1 := by
  rw [← Rat.cast_sum, 𝔗.law_sum]
  simp

/-- The label marginal of a dummy request trial at a departure with a terminal. -/
theorem revLab_law_dumreq_sum (P : DirectedProblem V d) (B Q t : ℕ) (p : Option V) (u u' : V)
    (ℓ : Letter d) (htgt : dummyTarget P p u ℓ = some u') (y : ReqLab Q d) :
    ∑ a ∈ (dummyTable P (reqTable P B Q)).supp ⟨0, Nat.zero_lt_one⟩ t p u ℓ,
        ((dummyTable P (reqTable P B Q)).law ⟨0, Nat.zero_lt_one⟩ t p u ℓ a : ℝ) *
          rdDumReqW P B Q t p u ℓ a y =
      (reqLabLaw d B Q y : ℝ) := by
  simp only [dummyTable, rdDumReqW, htgt]
  exact revLab_law_req_sum P B Q (t + 1) (some u) u' ℓ y

open Classical in
/-- The hit-length law of the base reverse trial at a live history of length `t'`. -/
theorem revLab_law_rev_base (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (P : DirectedProblem V d) (H : ℕ)
    {t' : ℕ} (h : Word d t') {st : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (b0 : Fin (H + 1)) :
    ∑ a ∈ (revTable P H κ c).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ,
        ((revTable P H κ c).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) *
          (if min (if revVerified P st.pred (P.report h (fun _ : Fin 1 => a) 0)
            then a.length - 1 else 0) H = (b0 : ℕ) then 1 else 0) =
      revHitLaw d H κ c t' b0 := by
  rw [revLab_law_hit_sum ((revTable P H κ c).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ) _
    (revLab_law_table_sum_one _ _ _ _ _ _)
    (fun a => revVerified P st.pred (P.report h (fun _ : Fin 1 => a) 0))
    (revSuffix P h) (min t' H) H (min_le_right _ _)
    (fun a ha => revTable_unique_hit P H κ c h hst ⟨0, Nat.zero_lt_one⟩ ℓ a ha)
    (fun b hb1 hbm => ⟨length_of_mem_simplePathsFrom (revSuffix_mem_supp P H κ c h hst hb1 hbm).1,
      (revSuffix_mem_supp P H κ c h hst hb1 hbm).2 ⟨0, Nat.zero_lt_one⟩ ℓ⟩)
    (qRev d κ c)
    (fun b hb1 hbm => by
      have hl := revTable_law_path hd hκ hc P H hb1 ((le_min_iff.1 hbm).2)
        (revSuffix_mem_supp P H κ c h hst hb1 hbm).1 ⟨0, Nat.zero_lt_one⟩ t' st.pred ℓ
      rw [hl, qRev]
      push_cast
      ring)]
  unfold revHitLaw
  have hb0 := b0.isLt
  by_cases h0 : (b0 : ℕ) = 0
  · simp [h0]
  · simp only [h0, if_false]
    by_cases h1 : (b0 : ℕ) ≤ t'
    · rw [if_pos (le_min h1 (by omega)), if_pos h1]
    · rw [if_neg (fun h' => h1 (le_min_iff.1 h').1), if_neg h1]

open Classical in
/-- The hit-length law of the dummy reverse trial read at the last real departure (history `h` of
length `t'`, live child `ext h ℓ`): the law of the hit length at the terminal, time `t' + 1`. -/
theorem revLab_law_rev_dummy (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (P : DirectedProblem V d) (H : ℕ)
    {t' : ℕ} (h : Word d t') {st st' : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (hst' : P.run (ext h ℓ) = some st') (b6 : Fin (H + 1)) :
    ∑ a ∈ (dummyTable P (revTable P H κ c)).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ,
        ((dummyTable P (revTable P H κ c)).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) *
          (if min (if revVerified P (some st.cur)
              (patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => a) 0))
            then a.length - 1 else 0) H = (b6 : ℕ) then 1 else 0) =
      revHitLaw d H κ c (t' + 1) b6 := by
  obtain ⟨hs, hl, -⟩ := dummyTable_live P (revTable P H κ c) h hst ℓ hst'
  rw [revLab_law_hit_sum ((dummyTable P (revTable P H κ c)).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred
      st.cur ℓ) _ (revLab_law_table_sum_one _ _ _ _ _ _)
    (fun a => revVerified P (some st.cur)
      (patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => a) 0)))
    (revSuffix P (ext h ℓ)) (min (t' + 1) H) H (min_le_right _ _)
    (fun a ha => dummyRev_unique_hit P H κ c h hst ℓ hst' ⟨0, Nat.zero_lt_one⟩ a ha)
    (fun b hb1 hbm => ⟨length_of_mem_simplePathsFrom
        (revSuffix_mem_supp P H κ c (ext h ℓ) hst' hb1 hbm).1, by
      rw [hs]
      exact (revSuffix_mem_supp P H κ c (ext h ℓ) hst' hb1 hbm).2 ⟨0, Nat.zero_lt_one⟩ ℓ⟩)
    (qRev d κ c)
    (fun b hb1 hbm => by
      rw [hl]
      have hl' := revTable_law_path hd hκ hc P H hb1 ((le_min_iff.1 hbm).2)
        (revSuffix_mem_supp P H κ c (ext h ℓ) hst' hb1 hbm).1 ⟨0, Nat.zero_lt_one⟩ (t' + 1)
        st'.pred ℓ
      refine (congrArg (Rat.cast : ℚ → ℝ) hl').trans ?_
      rw [qRev]
      push_cast
      ring)]
  unfold revHitLaw
  have hb0 := b6.isLt
  by_cases h0 : (b6 : ℕ) = 0
  · simp [h0]
  · simp only [h0, if_false]
    by_cases h1 : (b6 : ℕ) ≤ t' + 1
    · rw [if_pos (le_min h1 (by omega)), if_pos h1]
    · rw [if_neg (fun h' => h1 (le_min_iff.1 h').1), if_neg h1]

/-- **One departure** (the `12` trials are independent): at a live history `h` with live child
`ext h ℓ`, the step average of the label weights times a test function `g0` of the reverse trial and
`g6` of the dummy reverse trial factors into the trial averages of `g0`, `g6` and the label
marginals `reqLabLaw` of the `8` request trials. -/
theorem revLab_law_step (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {t' : ℕ}
    (h : Word d t') {st st' : WalkState V} (hst : P.run h = some st) (ℓ : Letter d)
    (hst' : P.run (ext h ℓ) = some st') (x : Fin (4 + 4) → ReqLab Q d) (g0 g6 : List V → ℝ)
    (v0 v6 : ℝ)
    (h0 : ∑ a ∈ (revTable P H κ c).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ,
      ((revTable P H κ c).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) * g0 a = v0)
    (h6 : ∑ a ∈ (dummyTable P (revTable P H κ c)).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ,
      ((dummyTable P (revTable P H κ c)).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) *
        g6 a = v6) :
    ∑ T ∈ stepSupp P (readTable P H κ c B Q r₁) h ℓ,
        stepWeight P (readTable P H κ c B Q r₁) h ℓ T *
          labStepW P (readLabKernel P H κ c B Q r₁) h ℓ T x *
          g0 (T (rdRevIdx P H κ c B Q r₁)) * g6 (T (rdDumRevIdx P H κ c B Q r₁)) =
      v0 * v6 * ∏ l, (reqLabLaw d B Q (x l) : ℝ) := by
  have htgt := revLab_law_dummyTarget P h hst ℓ hst'
  obtain ⟨q1, q2, q3, q4⟩ := revLab_law_req_ix P H κ c B Q r₁
  obtain ⟨q7, q8, q9, q10⟩ := revLab_law_dumreq_ix P H κ c B Q r₁
  set ex : Fin (readTable P H κ c B Q r₁).k → List V → ℝ := fun i a =>
    if (i : ℕ) = 0 then g0 a
    else if (i : ℕ) = 1 then rdReqW P B Q t' st.pred st.cur ℓ a (x (Fin.castAdd 4 0))
    else if (i : ℕ) = 2 then rdReqW P B Q t' st.pred st.cur ℓ a (x (Fin.castAdd 4 1))
    else if (i : ℕ) = 3 then rdReqW P B Q t' st.pred st.cur ℓ a (x (Fin.castAdd 4 2))
    else if (i : ℕ) = 4 then rdReqW P B Q t' st.pred st.cur ℓ a (x (Fin.castAdd 4 3))
    else if (i : ℕ) = 6 then g6 a
    else if (i : ℕ) = 7 then rdDumReqW P B Q t' st.pred st.cur ℓ a (x (Fin.natAdd 4 0))
    else if (i : ℕ) = 8 then rdDumReqW P B Q t' st.pred st.cur ℓ a (x (Fin.natAdd 4 1))
    else if (i : ℕ) = 9 then rdDumReqW P B Q t' st.pred st.cur ℓ a (x (Fin.natAdd 4 2))
    else if (i : ℕ) = 10 then rdDumReqW P B Q t' st.pred st.cur ℓ a (x (Fin.natAdd 4 3))
    else 1 with hex
  have hclaim : ∀ T : Fin (readTable P H κ c B Q r₁).k → List V,
      (∏ i, ((readTable P H κ c B Q r₁).law i t' st.pred st.cur ℓ (T i) : ℝ)) *
          (readLabKernel P H κ c B Q r₁).cw t' st.pred st.cur ℓ T x *
          g0 (T (rdRevIdx P H κ c B Q r₁)) * g6 (T (rdDumRevIdx P H κ c B Q r₁)) =
        ∏ i, (((readTable P H κ c B Q r₁).law i t' st.pred st.cur ℓ (T i) : ℝ) * ex i (T i)) := by
    intro T
    rw [Finset.prod_mul_distrib, mul_assoc, mul_assoc]
    congr 1
    rw [revLab_law_prod12 P H κ c B Q r₁ (fun i => ex i (T i))]
    show (∏ i : Fin (4 + 4), rdLabW P H κ c B Q r₁ t' st.pred st.cur ℓ T i (x i)) *
      (g0 (T (rdRevIdx P H κ c B Q r₁)) * g6 (T (rdDumRevIdx P H κ c B Q r₁))) = _
    rw [Fin.prod_univ_add]
    simp only [rdLabW, Fin.addCases_left, Fin.addCases_right, Fin.prod_univ_four, q1, q2, q3, q4,
      q7, q8, q9, q10, revLab_law_rev_ix, revLab_law_dumrev_ix, hex, revLab_law_ix_val]
    norm_num
    ring
  simp only [stepSupp, stepWeight, labStepW, hst]
  rw [Finset.sum_congr rfl (fun T _ => hclaim T)]
  rw [← Finset.prod_univ_sum (t := fun i => (readTable P H κ c B Q r₁).supp i t' st.pred st.cur ℓ)
    (f := fun i a => ((readTable P H κ c B Q r₁).law i t' st.pred st.cur ℓ a : ℝ) * ex i a)]
  rw [revLab_law_prod12 P H κ c B Q r₁
    (fun i => ∑ a ∈ (readTable P H κ c B Q r₁).supp i t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law i t' st.pred st.cur ℓ a : ℝ) * ex i a)]
  have hreq : ∀ y, ∑ a ∈ (reqTable P B Q).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ,
      ((reqTable P B Q).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) *
        rdReqW P B Q t' st.pred st.cur ℓ a y = (reqLabLaw d B Q y : ℝ) :=
    revLab_law_req_sum P B Q t' st.pred st.cur ℓ
  have hdreq : ∀ y, ∑ a ∈ (dummyTable P (reqTable P B Q)).supp ⟨0, Nat.zero_lt_one⟩ t' st.pred
      st.cur ℓ,
          ((dummyTable P (reqTable P B Q)).law ⟨0, Nat.zero_lt_one⟩ t' st.pred st.cur ℓ a : ℝ) *
        rdDumReqW P B Q t' st.pred st.cur ℓ a y = (reqLabLaw d B Q y : ℝ) :=
    revLab_law_dumreq_sum P B Q t' st.pred st.cur st'.cur ℓ htgt
  have e0 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 0 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 0 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 0 (by norm_num)) a =
      v0 := by
    simp only [hex, revLab_law_ix_val, if_pos]
    exact h0
  have e1 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 1 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 1 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 1 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.castAdd 4 0)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hreq _
  have e2 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 2 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 2 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 2 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.castAdd 4 1)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hreq _
  have e3 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 3 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 3 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 3 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.castAdd 4 2)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hreq _
  have e4 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 4 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 4 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 4 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.castAdd 4 3)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hreq _
  have e5 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 5 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 5 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 5 (by norm_num)) a =
      1 := by
    have hx : ∀ a, ex (revLab_law_ix P H κ c B Q r₁ 5 (by norm_num)) a = 1 := fun a => rfl
    simp only [hx, mul_one]
    exact revLab_law_table_sum_one _ _ _ _ _ _
  have e6 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 6 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 6 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 6 (by norm_num)) a =
      v6 := by
    simp only [hex, revLab_law_ix_val]
    exact h6
  have e7 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 7 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 7 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 7 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.natAdd 4 0)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hdreq _
  have e8 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 8 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 8 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 8 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.natAdd 4 1)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hdreq _
  have e9 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 9 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 9 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 9 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.natAdd 4 2)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hdreq _
  have e10 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 10 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 10 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 10 (by norm_num)) a =
      (reqLabLaw d B Q (x (Fin.natAdd 4 3)) : ℝ) := by
    simp only [hex, revLab_law_ix_val]
    exact hdreq _
  have e11 : ∑ a ∈ (readTable P H κ c B Q r₁).supp
        (revLab_law_ix P H κ c B Q r₁ 11 (by norm_num)) t' st.pred st.cur ℓ,
      ((readTable P H κ c B Q r₁).law (revLab_law_ix P H κ c B Q r₁ 11 (by norm_num)) t' st.pred
        st.cur ℓ a : ℝ) * ex (revLab_law_ix P H κ c B Q r₁ 11 (by norm_num)) a =
      1 := by
    have hx : ∀ a, ex (revLab_law_ix P H κ c B Q r₁ 11 (by norm_num)) a = 1 := fun a => rfl
    simp only [hx, mul_one]
    exact revLab_law_table_sum_one _ _ _ _ _ _
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Fin.prod_univ_add, Fin.prod_univ_four,
    Fin.prod_univ_four]
  ring


/-! ### The hit lengths as functions of one trial -/

omit [Fintype V] in
/-- Every departure of a live history is live and has a live child. -/
theorem revLab_law_live_step (P : DirectedProblem V d) : ∀ {t : ℕ} (w : Word d t), P.live w →
    ∀ j : Fin t, ∃ st st' : WalkState V, P.run (stepHist t w j).2 = some st ∧
      P.run (ext (stepHist t w j).2 (w j)) = some st'
  | 0, _, _, j => j.elim0
  | t + 1, w, hw, j => by
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 hw
    have hrun : P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) := rfl
    obtain ⟨st, hst, -⟩ := Option.bind_eq_some_iff.1 (hrun ▸ hst')
    refine Fin.cases ?_ (fun j' => ?_) j
    · refine ⟨st, st', by simpa using hst, ?_⟩
      simp only [stepHist_zero]
      rw [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w]
      exact hst'
    · have hw' : P.live (Fin.tail w) := by
        unfold DirectedProblem.live; rw [hst]; rfl
      obtain ⟨s1, s2, h1, h2⟩ := revLab_law_live_step P (Fin.tail w) hw' j'
      exact ⟨s1, s2, by simpa using h1, h2⟩

open Classical in
/-- The hit length read by the base reverse trial (tuple `a`) at the departure after `h`. -/
noncomputable def revLab_law_bHit (P : DirectedProblem V d) {t' : ℕ} (h : Word d t') (a : List V) :
    ℕ :=
  match P.run h with
  | some st =>
    if revVerified P st.pred (P.report h (fun _ : Fin 1 => a) 0) then a.length - 1 else 0
  | none => 0

open Classical in
/-- The hit length read by the dummy reverse trial (tuple `a`) at the departure after `h` with
letter `ℓ`. -/
noncomputable def revLab_law_dHit (P : DirectedProblem V d) {t' : ℕ} (h : Word d t') (ℓ : Letter d)
    (a : List V) : ℕ :=
  match P.run h with
  | some st =>
    if revVerified P (some st.cur)
      (patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => a) 0))
    then a.length - 1 else 0
  | none => 0

theorem revLab_law_revHitBase_eq (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {t : ℕ}
    (w : Word d t) (D : Fin t → Fin (readTable P H κ c B Q r₁).k → List V) (j : Fin t) :
    revHitBase P H κ c B Q r₁ w D j =
      revLab_law_bHit P (stepHist t w j).2 (D j (rdRevIdx P H κ c B Q r₁)) := rfl

theorem revLab_law_revHitDummy_eq (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {n : ℕ}
    (w : Word d (n + 1)) (D : Fin (n + 1) → Fin (readTable P H κ c B Q r₁).k → List V) :
    revHitDummy P H κ c B Q r₁ w D =
      revLab_law_dHit P (stepHist (n + 1) w 0).2 (w 0) (D 0 (rdDumRevIdx P H κ c B Q r₁)) := rfl

omit [Fintype V] in
open Classical in
theorem revLab_law_bHit_of_run (P : DirectedProblem V d) {t' : ℕ} (h : Word d t') {st : WalkState V}
    (hst : P.run h = some st) (a : List V) :
    revLab_law_bHit P h a =
      if revVerified P st.pred (P.report h (fun _ : Fin 1 => a) 0) then a.length - 1 else 0 := by
  unfold revLab_law_bHit
  rw [hst]

omit [Fintype V] in
open Classical in
theorem revLab_law_dHit_of_run (P : DirectedProblem V d) {t' : ℕ} (h : Word d t') {st : WalkState V}
    (hst : P.run h = some st) (ℓ : Letter d) (a : List V) :
    revLab_law_dHit P h ℓ a =
      if revVerified P (some st.cur)
        (patchReport st.pred st.cur ℓ (P.report h (fun _ : Fin 1 => a) 0))
      then a.length - 1 else 0 := by
  unfold revLab_law_dHit
  rw [hst]

/-- The event `revHits = hits` as a product of one condition per departure and one at the
terminal. -/
theorem revLab_law_ind (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) {n : ℕ}
    (w : Word d (n + 1)) (D : Fin (n + 1) → Fin (readTable P H κ c B Q r₁).k → List V)
    (hits : Fin (n + 1 + 1) → Fin (H + 1)) :
    (if revHits P H κ c B Q r₁ w D = hits then (1 : ℝ) else 0) =
      (∏ j : Fin (n + 1), if min (revLab_law_bHit P (stepHist (n + 1) w j).2
          (D j (rdRevIdx P H κ c B Q r₁))) H = (hits (Fin.castSucc (Fin.rev j)) : ℕ)
        then (1 : ℝ) else 0) *
      (if min (revLab_law_dHit P (stepHist (n + 1) w 0).2 (w 0)
          (D 0 (rdDumRevIdx P H κ c B Q r₁))) H =
          (hits (Fin.last (n + 1)) : ℕ) then 1 else 0) := by
  have key : ∀ τ : Fin (n + 1 + 1), (revHits P H κ c B Q r₁ w D τ : ℕ) =
      min (if h : (τ : ℕ) < n + 1 then revHitBase P H κ c B Q r₁ w D (Fin.rev ⟨τ, h⟩)
        else revHitDummy P H κ c B Q r₁ w D) H := fun τ => rfl
  have hiff : revHits P H κ c B Q r₁ w D = hits ↔
      (∀ j : Fin (n + 1), min (revLab_law_bHit P (stepHist (n + 1) w j).2
          (D j (rdRevIdx P H κ c B Q r₁))) H = (hits (Fin.castSucc (Fin.rev j)) : ℕ)) ∧
      min (revLab_law_dHit P (stepHist (n + 1) w 0).2 (w 0) (D 0 (rdDumRevIdx P H κ c B Q r₁))) H =
          (hits (Fin.last (n + 1)) : ℕ) := by
    rw [funext_iff]
    simp only [Fin.ext_iff]
    rw [Fin.forall_fin_succ']
    have hc : ∀ i : Fin (n + 1), (revHits P H κ c B Q r₁ w D (Fin.castSucc i) : ℕ) =
        min (revLab_law_bHit P (stepHist (n + 1) w (Fin.rev i)).2
          (D (Fin.rev i) (rdRevIdx P H κ c B Q r₁))) H := by
      intro i
      rw [key, dif_pos (by simp only [Fin.val_castSucc]; exact i.isLt), revLab_law_revHitBase_eq]
      rfl
    have hl : (revHits P H κ c B Q r₁ w D (Fin.last (n + 1)) : ℕ) =
        min (revLab_law_dHit P (stepHist (n + 1) w 0).2 (w 0)
            (D 0 (rdDumRevIdx P H κ c B Q r₁))) H := by
      rw [key, dif_neg (by simp), revLab_law_revHitDummy_eq]
    simp only [hc, hl]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hall j
      have := hall (Fin.rev j)
      rwa [Fin.rev_rev] at this
    · intro hall i
      have := hall (Fin.rev i)
      rwa [Fin.rev_rev] at this
  rw [Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  by_cases hcase : revHits P H κ c B Q r₁ w D = hits
  · rw [if_pos hcase, if_pos (hiff.1 hcase)]
  · rw [if_neg hcase, if_neg (fun h' => hcase (hiff.2 h'))]

/-! ### The fibres of `(revHits, labels)` -/

/-- **The fibre at level `n + 1`**: on a live history, the joint mass of the draw sequences with
hit lengths `hits`, weighted by the label weights of `x`, is the product of the hit-length laws and
of the request label laws. -/
theorem revLab_law_fiber_succ (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (P : DirectedProblem V d)
    (H B Q r₁ : ℕ) {n : ℕ} (w : Word d (n + 1)) (hw : P.live w)
    (hits : Fin (n + 1 + 1) → Fin (H + 1)) (x : Fin (n + 1) → Fin (4 + 4) → ReqLab Q d) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Q r₁) (n + 1) w,
        jointWeight P (readTable P H κ c B Q r₁) (n + 1) w D *
          (∏ j, labStepW P (readLabKernel P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) (D j)
            (x j)) *
          (if revHits P H κ c B Q r₁ w D = hits then (1 : ℝ) else 0) =
      (∏ τ : Fin (n + 1 + 1), revHitLaw d H κ c τ (hits τ)) *
        ∏ j, ∏ i, (reqLabLaw d B Q (x j i) : ℝ) := by
  set g0 : Fin (n + 1) → List V → ℝ := fun j a =>
    if min (revLab_law_bHit P (stepHist (n + 1) w j).2 a) H = (hits (Fin.castSucc (Fin.rev j)) : ℕ)
    then 1 else 0 with hg0
  set g6 : Fin (n + 1) → List V → ℝ := fun j a =>
    if j = 0 then
      (if min (revLab_law_dHit P (stepHist (n + 1) w j).2 (w j) a) H = (hits (Fin.last (n + 1)) : ℕ)
      then 1 else 0)
    else 1 with hg6
  have hint : ∀ D : Fin (n + 1) → Fin (readTable P H κ c B Q r₁).k → List V,
      jointWeight P (readTable P H κ c B Q r₁) (n + 1) w D *
          (∏ j, labStepW P (readLabKernel P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) (D j)
            (x j)) *
          (if revHits P H κ c B Q r₁ w D = hits then (1 : ℝ) else 0) =
        ∏ j, (stepWeight P (readTable P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) (D j) *
          labStepW P (readLabKernel P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) (D j) (x j) *
          g0 j (D j (rdRevIdx P H κ c B Q r₁)) * g6 j (D j (rdDumRevIdx P H κ c B Q r₁))) := by
    intro D
    rw [revLab_law_ind, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h6 : ∏ j, g6 j (D j (rdDumRevIdx P H κ c B Q r₁)) =
        (if min (revLab_law_dHit P (stepHist (n + 1) w 0).2 (w 0)
            (D 0 (rdDumRevIdx P H κ c B Q r₁))) H =
          (hits (Fin.last (n + 1)) : ℕ) then 1 else 0) :=
      Fintype.prod_ite_eq' (0 : Fin (n + 1)) (fun j =>
        if min (revLab_law_dHit P (stepHist (n + 1) w j).2 (w j)
            (D j (rdDumRevIdx P H κ c B Q r₁))) H =
          (hits (Fin.last (n + 1)) : ℕ) then (1 : ℝ) else 0)
    rw [h6]
    simp only [jointWeight, hg0]
    ring
  rw [Finset.sum_congr rfl (fun D _ => hint D)]
  unfold jointSupp
  rw [← Finset.prod_univ_sum
    (t := fun j => stepSupp P (readTable P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j))
    (f := fun j T => stepWeight P (readTable P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) T *
      labStepW P (readLabKernel P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) T (x j) *
      g0 j (T (rdRevIdx P H κ c B Q r₁)) * g6 j (T (rdDumRevIdx P H κ c B Q r₁)))]
  have hstep : ∀ j : Fin (n + 1),
      ∑ T ∈ stepSupp P (readTable P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j),
        stepWeight P (readTable P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) T *
          labStepW P (readLabKernel P H κ c B Q r₁) (stepHist (n + 1) w j).2 (w j) T (x j) *
          g0 j (T (rdRevIdx P H κ c B Q r₁)) * g6 j (T (rdDumRevIdx P H κ c B Q r₁)) =
        revHitLaw d H κ c (stepHist (n + 1) w j).1 (hits (Fin.castSucc (Fin.rev j))) *
          (if j = 0 then revHitLaw d H κ c ((stepHist (n + 1) w j).1 + 1) (hits (Fin.last (n + 1)))
            else 1) *
          ∏ l, (reqLabLaw d B Q (x j l) : ℝ) := by
    intro j
    obtain ⟨st, st', hst, hst'⟩ := revLab_law_live_step P w hw j
    refine revLab_law_step P H κ c B Q r₁ (stepHist (n + 1) w j).2 hst (w j) hst' (x j) (g0 j)
        (g6 j)
      _ _ ?_ ?_
    · simp only [hg0, revLab_law_bHit_of_run P _ hst]
      exact revLab_law_rev_base hd hκ hc P H _ hst (w j) _
    · by_cases hj : j = 0
      · subst hj
        simp only [hg6, if_true, revLab_law_dHit_of_run P _ hst]
        exact revLab_law_rev_dummy hd hκ hc P H _ hst (w 0) hst' _
      · simp only [hg6, hj, if_false, mul_one]
        exact revLab_law_table_sum_one _ _ _ _ _ _
  have hA : ∏ j : Fin (n + 1),
      revHitLaw d H κ c (stepHist (n + 1) w j).1 (hits (Fin.castSucc (Fin.rev j))) =
        ∏ τ : Fin (n + 1), revHitLaw d H κ c τ (hits (Fin.castSucc τ)) := by
    rw [← Equiv.prod_comp (Fin.revPerm (n := n + 1))
      (fun τ : Fin (n + 1) => revHitLaw d H κ c (τ : ℕ) (hits (Fin.castSucc τ)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, stepHist_fst, Fin.val_rev]
  have hB : ∏ τ : Fin (n + 1 + 1), revHitLaw d H κ c τ (hits τ) =
      (∏ τ : Fin (n + 1), revHitLaw d H κ c τ (hits (Fin.castSucc τ))) *
        revHitLaw d H κ c (n + 1) (hits (Fin.last (n + 1))) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  rw [Finset.prod_congr rfl (fun j _ => hstep j), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Fintype.prod_ite_eq', hA, hB]
  simp only [stepHist_zero]

/-- **The fibre at level `0`** (no departure; the terminal has no hit). -/
theorem revLab_law_fiber_zero (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ)
    (w : Word d 0) (hits : Fin (0 + 1) → Fin (H + 1)) (x : Fin 0 → Fin (4 + 4) → ReqLab Q d) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Q r₁) 0 w,
        jointWeight P (readTable P H κ c B Q r₁) 0 w D *
          (∏ j, labStepW P (readLabKernel P H κ c B Q r₁) (stepHist 0 w j).2 (w j) (D j) (x j)) *
          (if revHits P H κ c B Q r₁ w D = hits then (1 : ℝ) else 0) =
      (∏ τ : Fin (0 + 1), revHitLaw d H κ c τ (hits τ)) *
        ∏ j, ∏ i, (reqLabLaw d B Q (x j i) : ℝ) := by
  have hcond : ∀ D : Fin 0 → Fin (readTable P H κ c B Q r₁).k → List V,
      revHits P H κ c B Q r₁ w D = hits ↔ (hits 0 : ℕ) = 0 := by
    intro D
    have hv : ∀ τ : Fin (0 + 1), (revHits P H κ c B Q r₁ w D τ : ℕ) = 0 := by
      intro τ
      show min (if h : (τ : ℕ) < 0 then _ else revHitDummy P H κ c B Q r₁ w D) H = 0
      rw [dif_neg (Nat.not_lt_zero _)]
      simp [revHitDummy]
    constructor
    · intro h
      rw [← h, hv]
    · intro h
      funext τ
      exact Fin.ext (by rw [hv, show τ = 0 from Fin.ext (by omega), h])
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hcond]
  rw [← Finset.sum_mul, sum_jointWeight, one_mul, Fin.prod_univ_one]
  unfold revHitLaw
  simp only [Fin.val_zero, Nat.zero_min, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty, sub_zero]
  by_cases h0 : (hits 0 : ℕ) = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg (by omega)]

/-- **The fibre** at every level: on a live history, the joint mass of the draw sequences with hit
lengths `hits`, weighted by the label weights of `x`, is the product of the laws. -/
theorem revLab_law_fiber (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (P : DirectedProblem V d)
    (H B Q r₁ : ℕ) : ∀ {t : ℕ} (w : Word d t), P.live w →
    ∀ (hits : Fin (t + 1) → Fin (H + 1)) (x : Fin t → Fin (4 + 4) → ReqLab Q d),
    ∑ D ∈ jointSupp P (readTable P H κ c B Q r₁) t w,
        jointWeight P (readTable P H κ c B Q r₁) t w D *
          (∏ j, labStepW P (readLabKernel P H κ c B Q r₁) (stepHist t w j).2 (w j) (D j) (x j)) *
          (if revHits P H κ c B Q r₁ w D = hits then (1 : ℝ) else 0) =
      (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
        ∏ j, ∏ i, (reqLabLaw d B Q (x j i) : ℝ)
  | 0, w, _, hits, x => revLab_law_fiber_zero P H κ c B Q r₁ w hits x
  | _ + 1, w, hw, hits, x => revLab_law_fiber_succ hd hκ hc P H B Q r₁ w hw hits x

end Tables

/-! ## The node theorem -/

/-- **REVLAB** (frozen statement `AHRDNodes.lean`, `CritFPTAS.AH.revLab_law`, verbatim). -/
theorem revLab_law {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
    (hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (hw : P.live w)
    (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
      ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x := by
  -- the test function as a sum over the hit lengths
  have hF : ∀ (D : Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V)
      (x : Fin t → Fin (4 + 4) → ReqLab Qlen d),
      F (revHits P H κ c B Qlen r₁ w D) x = ∑ hits : Fin (t + 1) → Fin (H + 1),
        (((if revHits P H κ c B Qlen r₁ w D = hits then (1 : ℝ) else 0) : ℝ) : ℂ) * F hits x := by
    intro D x
    rw [Finset.sum_eq_single (revHits P H κ c B Qlen r₁ w D)]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      simp
    · intro hn; exact absurd (Finset.mem_univ _) hn
  calc ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x
      = ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d, ∑ hits : Fin (t + 1) → Fin (H + 1),
          (((jointWeight P (readTable P H κ c B Qlen r₁) t w D *
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) *
            (if revHits P H κ c B Qlen r₁ w D = hits then (1 : ℝ) else 0) : ℝ) : ℂ) *
                F hits x) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hF D x, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun hits _ => ?_
        push_cast
        ring
    _ = ∑ hits : Fin (t + 1) → Fin (H + 1), ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          (((∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
            jointWeight P (readTable P H κ c B Qlen r₁) t w D *
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) *
            (if revHits P H κ c B Qlen r₁ w D = hits then (1 : ℝ) else 0) : ℝ) : ℂ) *
                F hits x) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun hits _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
    _ = ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x := by
        refine Finset.sum_congr rfl fun hits _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [revLab_law_fiber hd hκ hc P H B Qlen r₁ w hw hits x, Complex.ofReal_mul, mul_assoc]

/-- The node theorem under the name requested by the workflow (same statement). -/
theorem revLab_law_proof {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
    (hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (hw : P.live w)
    (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ) :
    ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
        ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
        ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
            (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
      ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x :=
  revLab_law hd P H hκ hc B Qlen r₁ hB w hw F

end CritFPTAS.AH.N
