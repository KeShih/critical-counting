import CriticalCounting.HardCore.Seeds.Consistency

/-!
# Seed records: current seeds and next-time seed vectors per live slot

Paper, §2 ("Finite measures instead of a semidefinite program"): "Let `µ_t` be the live
subprobability at time `t`. Conditional on its path draw the current seeds, and for each live
next slot draw one independent vector of next-time seeds given the extended path, shared by all
pulls through that slot. Split by the live-slot pattern `b`. The live-slot extensions push forward
with weight `1/d` to the next live law on its path and base seeds; no nested calendars are
required."

## The record model (deliverable (e))

Fix a port numbering `P` and a directed root `s`.  At time `t`:

* `Sd t`: the seed vectors at time `t` (`Nominal.lean`), with product law `wS t` and decoded
  nominal path `Xs t σ`; `liveS t σ`, `liveK t σ k`: the replayed history (resp. its child through
  slot `k`) is alive.
* `kap t σ k`: the law of the next-time seed vector of slot `k`: for a live slot, the seed law at
  time `t + 1` conditioned on decoding to the extended path `extNext (Xs t σ) t k` (the path, then
  the nominal move through `k`); for a dead slot it is never used and is the unconditional seed
  law.
* `SRec t = Sd t × (Fin d → Sd (t+1))`: a record carries its current seeds and one next-time seed
  vector per slot; `SRecAll H = Σ t ≤ H, SRec t`.
* `seedMu H t`: the record law at time `t`: (current seeds on live paths) `×` (independent
  next-time vectors).  Since the path is a function of the seeds, "conditional on its path draw
  the current seeds" is the restriction of the seed law to live paths.
* `seedPull`: pulling through a live slot `k` moves to the time-`t+1` record whose current seeds
  are the slot's next-time vector (its own next-time vectors are a fixed default: only next-time
  span functions are ever pulled, so no nested calendar is needed).
* `Yseed`: the current angle of a record.

## Main results

* `decoded_nomLaw_pos`, `decoded_step`: decoded paths are nominal paths of positive probability.
* `sum_kap`: each next-time kernel is a probability law.
* `seedGibbs` (**Gibbs identity on records**): on every record of positive mass at a time
  `t < H`, `Y = F(C(Y ∘ pull))` with the critical `F` (`d ≥ 2`, injective ports).
* `seedPush` (**exact pushforward for next-time span functions**): for every function `g` of
  the current seeds of time-`(t+1)` records, `(1/d) Σ_k ‖g ∘ pull_k‖²_{µ_t} = ‖g‖²_{µ_{t+1}}` —
  the `push` field of `RegressionRun`; `seed_push_field`: the field itself, for base tests that
  read only the current seeds.
* `wnorm_seedMu_Yseed`: the record law at time `t` is the live law — the `L²` norm of the
  current angle under `seedMu t` equals its norm under `trueLaw t` of `Main.lean`.

## Deviations

* Next-time vectors are drawn for every slot (dead slots get the unconditional law and are never
  pulled), so that records of a fixed time form one finite type; the paper draws them only for
  live slots and splits by the live-slot pattern `b` (`liveK` records the pattern).
* `PortInj` (injective port numbering) is assumed where the history must be a function of the
  nominal path.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace PortNumbering

variable (P : PortNumbering G d)

/-! ### Small facts about nominal laws -/

lemma nomLaw_congr (q0 : NState V d) {t : ℕ} {p p' : ℕ → NState V d}
    (h : ∀ i ≤ t, p i = p' i) : P.nomLaw q0 t p = P.nomLaw q0 t p' := by
  unfold nomLaw Seeds.pathW
  rw [h 0 (Nat.zero_le _)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [zero_add]
  rw [h i (by omega), h (i + 1) (by omega)]

lemma nomLaw_succ (q0 : NState V d) (t : ℕ) (p : ℕ → NState V d) :
    P.nomLaw q0 (t + 1) p = P.nomLaw q0 t p * P.nomStep (p t) (p (t + 1)) := by
  unfold nomLaw
  rw [Seeds.pathW_succ]
  simp only [nomQ, zero_add]
  ring

lemma nomLaw_nonneg (q0 : NState V d) (t : ℕ) (p : ℕ → NState V d) : 0 ≤ P.nomLaw q0 t p := by
  unfold nomLaw
  exact mul_nonneg (by split_ifs <;> norm_num)
    (Seeds.pathW_nonneg (fun _ => P.nomStep_nonneg) _ _ _)

/-- Under `PortInj`, the nominal move to the dart of a present slot has probability `1/d`. -/
lemma nomStep_dart (hinj : P.PortInj) (st : HState V d) {k : Fin d} {u : V}
    (h : P.slotNbr st k = some u) :
    P.nomStep (some (st.x, st.inc)) (some (u, P.backPort u st.x)) = 1 / d := by
  unfold nomStep
  congr 1
  have hmem : ∀ k', k' ∈ (univ.filter fun k' =>
      P.nomMove (some (st.x, st.inc)) k' = some (u, P.backPort u st.x)) ↔ P.slotNbr st k' = some u := by
    intro k'
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, nomMove]
    show Option.map _ (P.slotNbr st k') = _ ↔ _
    rcases P.slotNbr st k' with _ | u'
    · simp
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rw [h]⟩
  have : (univ.filter fun k' =>
      P.nomMove (some (st.x, st.inc)) k' = some (u, P.backPort u st.x)) = {k} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨(hmem k).mpr h, fun k' hk' => ?_⟩
    exact Fin.succAbove_right_injective (hinj st.x _ _ u ((hmem k').mp hk') h)
  rw [this, card_singleton, Nat.cast_one]

/-- Along a path whose steps are nominal moves, the replayed history sits on the path's darts. -/
lemma histOf_dart (s : HState V d) {p : ℕ → NState V d} (h0 : p 0 = rootDart s) :
    ∀ t, (∀ i < t, ∃ k, P.nomMove (p i) k = p (i + 1)) →
      ∀ {st : HState V d}, P.histOf s p t = some st → p t = some (st.x, st.inc) := by
  intro t
  induction t with
  | zero => intro _ st h; cases h; exact h0
  | succ t ih =>
    intro hstep st h
    simp only [histOf] at h
    rcases h1 : P.histOf s p t with _ | st'
    · rw [h1] at h; cases h
    · rw [h1] at h
      simp only [Option.bind_some] at h
      have hd := ih (fun i hi => hstep i (by omega)) h1
      obtain ⟨k, hk⟩ := hstep t (by omega)
      rw [hd] at hk
      rw [← hk]
      rw [← hk] at h
      simp only [nomMove] at h ⊢
      have hsl : P.slotNbr st' k = P.nbr st'.x (st'.inc.succAbove k) := rfl
      rw [← hsl] at h ⊢
      rcases hu : P.slotNbr st' k with _ | u
      · rw [hu] at h; cases h
      · rw [hu] at h
        simp only [Option.map_some, histStep] at h ⊢
        rcases hk' : P.slotOf st' u with _ | k'
        · rw [hk'] at h; cases h
        · rw [hk'] at h
          simp only [Option.bind_some] at h
          have hk'u : P.slotNbr st' k' = some u := by
            unfold slotOf at hk'
            split_ifs at hk' with hne
            cases hk'
            exact (mem_filter.mp ((univ.filter _).min'_mem hne)).2
          unfold child at h
          rw [hk'u] at h
          simp only [Option.bind_some] at h
          split_ifs at h
          cases h
          rfl

/-! ### Seeds of a root -/

section Records

variable (s : HState V d)

/-- Seed vectors at time `t`. -/
abbrev Sd (t : ℕ) : Type := P.NomSeeds (rootDart s) t

/-- The product seed law at time `t`. -/
def wS (t : ℕ) (σ : P.Sd s t) : ℝ := Seeds.pmass (P.nomSeedLaw (rootDart s) t) σ

/-- The decoded nominal path. -/
def Xs (t : ℕ) (σ : P.Sd s t) : ℕ → NState V d := P.nomDecode (rootDart s) t σ

/-- The replayed history of the decoded path is alive at time `t`. -/
def liveS (t : ℕ) (σ : P.Sd s t) : Bool := (P.histOf s (P.Xs s t σ) t).isSome

/-- Its child through slot `k` is alive. -/
def liveK (t : ℕ) (σ : P.Sd s t) (k : Fin d) : Bool :=
  ((P.histOf s (P.Xs s t σ) t).bind fun st => P.child st k).isSome

/-- The path `p` up to `t`, extended by the nominal move through slot `k`. -/
def extNext (p : ℕ → NState V d) (t : ℕ) (k : Fin d) (i : ℕ) : NState V d :=
  if i ≤ t then p i else P.nomMove (p t) k

/-- The law of the next-time seed vector of slot `k`: the time-`(t+1)` seed law conditioned on
the extended path (for a live slot); the unconditional seed law for a dead slot. -/
def kap (t : ℕ) (σ : P.Sd s t) (k : Fin d) (σ' : P.Sd s (t + 1)) : ℝ :=
  if P.liveK s t σ k then
    P.wS s (t + 1) σ'
      * (if ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i then 1 else 0)
      / P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k)
  else P.wS s (t + 1) σ'

/-- A record at time `t`: current seeds and one next-time seed vector per slot. -/
abbrev SRec (t : ℕ) : Type := P.Sd s t × (Fin d → P.Sd s (t + 1))

/-- Records of all times `t ≤ H`. -/
abbrev SRecAll (H : ℕ) : Type := Σ t : Fin (H + 1), P.SRec s t

/-- The mass of a record (at its own time). -/
def recLaw {H : ℕ} (ω : P.SRecAll s H) : ℝ :=
  P.wS s ω.1 ω.2.1 * (if P.liveS s ω.1 ω.2.1 then 1 else 0)
    * ∏ k, P.kap s ω.1 ω.2.1 k (ω.2.2 k)

/-- The record law at time `t`. -/
def seedMu (H t : ℕ) (ω : P.SRecAll s H) : ℝ := if (ω.1 : ℕ) = t then P.recLaw s ω else 0

/-- A fixed default seed vector (every seed at the atom `0`). -/
def defaultSeed (t : ℕ) : P.Sd s t := fun _ => ⟨0, by
  unfold Seeds.atoms
  exact mem_filter.mpr ⟨Seeds.zero_mem_bps _, le_refl _, one_pos⟩⟩

/-- Pull through slot `k`: the time-`(t+1)` record whose current seeds are the slot's next-time
vector (`none` on a dead slot or at the horizon). -/
def seedPull (H : ℕ) (ω : P.SRecAll s H) (k : Fin d) : Option (P.SRecAll s H) :=
  if h : (ω.1 : ℕ) < H ∧ P.liveK s ω.1 ω.2.1 k = true then
    some ⟨⟨ω.1 + 1, by omega⟩, (ω.2.2 k, fun _ => P.defaultSeed s _)⟩
  else none

variable (G) in
/-- The current angle of a record. -/
def Yseed (lam : ℝ) (H : ℕ) (ω : P.SRecAll s H) : ℝ :=
  P.curAngle G lam s ω.1 (P.Xs s ω.1 ω.2.1)

/-! ### Decoded paths are nominal paths of positive probability -/

lemma Xs_zero (t : ℕ) (σ : P.Sd s t) : P.Xs s t σ 0 = rootDart s :=
  Seeds.fill_left _ _ _ 0 _ _

lemma pathW_padQ_eq (t : ℕ) (p : ℕ → NState V d) :
    Seeds.pathW (P.padQ t) 0 t p = Seeds.pathW P.nomQ 0 t p := by
  unfold Seeds.pathW
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [padQ, nomQ, show i < t from mem_range.mp hi]

lemma decoded_nomLaw_pos (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) :
    0 < P.nomLaw (rootDart s) t (P.Xs s t σ) := by
  have hpos := Seeds.pathW_decodePath_pos (P.padQ_nonneg t) (P.sum_padQ hd t) (rootDart s)
    (padExp t) σ
  have ht := le_two_pow_padExp t
  rw [show 2 ^ padExp t = t + (2 ^ padExp t - t) by omega, Seeds.pathW_add] at hpos
  have h2 := Seeds.pathW_nonneg (P.padQ_nonneg t) (0 + t) (2 ^ padExp t - t)
    (Seeds.decodePath (P.padQ t) (rootDart s) (padExp t) σ)
  have h1 : 0 < Seeds.pathW (P.padQ t) 0 t
      (Seeds.decodePath (P.padQ t) (rootDart s) (padExp t) σ) := by
    by_contra hA
    have hA' := le_of_not_gt hA
    nlinarith
  unfold nomLaw
  rw [if_pos (P.Xs_zero s t σ), one_mul, ← pathW_padQ_eq]
  exact h1

lemma decoded_step (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) :
    ∀ i < t, ∃ k, P.nomMove (P.Xs s t σ i) k = P.Xs s t σ (i + 1) := by
  intro i hi
  have hpos := P.decoded_nomLaw_pos s hd t σ
  unfold nomLaw Seeds.pathW at hpos
  have hne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (ne_of_gt hpos)) i (mem_range.mpr hi)
  simp only [nomQ, zero_add, nomStep] at hne
  have : (univ.filter fun k => P.nomMove (P.Xs s t σ i) k = P.Xs s t σ (i + 1)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hne
    exact hne rfl
  obtain ⟨k, hk⟩ := this
  exact ⟨k, (mem_filter.mp hk).2⟩

lemma histOf_Xs_dart (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) {st : HState V d}
    (h : P.histOf s (P.Xs s t σ) t = some st) : P.Xs s t σ t = some (st.x, st.inc) :=
  P.histOf_dart s (P.Xs_zero s t σ) t (P.decoded_step s hd t σ) h

/-! ### The next-time kernels are probability laws -/

lemma kap_nonneg (t : ℕ) (σ : P.Sd s t) (k : Fin d) (σ' : P.Sd s (t + 1)) :
    0 ≤ P.kap s t σ k σ' := by
  have hw : 0 ≤ P.wS s (t + 1) σ' :=
    Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) σ'
  unfold kap
  by_cases hl : P.liveK s t σ k = true
  · rw [if_pos hl]
    exact div_nonneg (mul_nonneg hw (by split_ifs <;> norm_num)) (P.nomLaw_nonneg _ _ _)
  · rw [if_neg hl]; exact hw

lemma sum_wS (t : ℕ) : ∑ σ, P.wS s t σ = 1 :=
  Seeds.sum_pmass (Seeds.sum_seedLaw (Q := P.padQ t) (rootDart s) (padExp t))

lemma extNext_nomLaw_pos (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) (k : Fin d) :
    0 < P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k) := by
  rw [nomLaw_succ, P.nomLaw_congr (rootDart s) (p' := P.Xs s t σ)
    (fun i hi => by simp [extNext, hi])]
  refine mul_pos (P.decoded_nomLaw_pos s hd t σ) ?_
  simp only [extNext, le_refl, if_true, show ¬ (t + 1 ≤ t) by omega, if_false]
  unfold nomStep
  apply div_pos _ (by exact_mod_cast (show 0 < d by omega))
  exact_mod_cast Finset.card_pos.mpr ⟨k, by simp⟩

lemma sum_kap (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) (k : Fin d) :
    ∑ σ', P.kap s t σ k σ' = 1 := by
  unfold kap
  split_ifs
  · rw [← Finset.sum_div]
    have h := P.seed_nomPath_law hd (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k)
    unfold Seeds.pexp at h
    have e : ∑ σ', P.wS s (t + 1) σ' * (if ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i
        = P.extNext (P.Xs s t σ) t k i then (1 : ℝ) else 0)
        = P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k) := h
    rw [e, div_self (P.extNext_nomLaw_pos s hd t σ k).ne']
  · exact P.sum_wS s (t + 1)


/-! ### Replaying one nominal move -/

omit s in
lemma histStep_nomMove (hinj : P.PortInj) (st : HState V d) (k : Fin d) :
    P.histStep st (P.nomMove (some (st.x, st.inc)) k) = P.child st k := by
  simp only [nomMove]
  have hsl : P.slotNbr st k = P.nbr st.x (st.inc.succAbove k) := rfl
  rw [← hsl]
  rcases hu : P.slotNbr st k with _ | u
  · simp [histStep, child, hu]
  · simp only [Option.map_some, histStep, P.slotOf_eq hinj hu, Option.bind_some]

/-- The next-time seeds of a live slot, decoding to the extended path, carry the child. -/
lemma histOf_next (hinj : P.PortInj) (hd : 1 ≤ d) {t : ℕ} {σ : P.Sd s t} {st : HState V d}
    (hst : P.histOf s (P.Xs s t σ) t = some st) (k : Fin d) {σ' : P.Sd s (t + 1)}
    (hσ' : ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i) :
    P.histOf s (P.Xs s (t + 1) σ') (t + 1) = P.child st k := by
  rw [P.histOf_congr s (t + 1) hσ']
  simp only [histOf]
  rw [P.histOf_congr s (p := P.extNext (P.Xs s t σ) t k) (p' := P.Xs s t σ) t
    (fun i hi => by simp [extNext, hi]), hst]
  simp only [Option.bind_some, extNext, show ¬ (t + 1 ≤ t) by omega, if_false]
  rw [P.histOf_Xs_dart s hd t σ hst, P.histStep_nomMove hinj]

lemma recLaw_pos_live {H : ℕ} {ω : P.SRecAll s H} (hpos : 0 < P.recLaw s ω) :
    P.liveS s ω.1 ω.2.1 = true := by
  by_contra h
  unfold recLaw at hpos
  rw [if_neg h] at hpos
  simp at hpos

lemma recLaw_pos_next {H : ℕ} {ω : P.SRecAll s H} (hpos : 0 < P.recLaw s ω) {k : Fin d}
    (hk : P.liveK s ω.1 ω.2.1 k = true) :
    ∀ i ≤ (ω.1 : ℕ) + 1, P.Xs s (ω.1 + 1) (ω.2.2 k) i = P.extNext (P.Xs s ω.1 ω.2.1) ω.1 k i := by
  have hprod : ∏ j, P.kap s ω.1 ω.2.1 j (ω.2.2 j) ≠ 0 := by
    intro h0
    unfold recLaw at hpos
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hkap := Finset.prod_ne_zero_iff.mp hprod k (mem_univ k)
  unfold kap at hkap
  rw [if_pos hk] at hkap
  by_contra hno
  rw [if_neg hno, mul_zero, zero_div] at hkap
  exact hkap rfl

/-- **Gibbs identity on seed records**: on every record of positive mass at a time `t < H`,
`Y = F(C(Y ∘ pull))`. -/
theorem seedGibbs (hd : 2 ≤ d) (hinj : P.PortInj) (hs : P.Good s) {H : ℕ}
    {ω : P.SRecAll s H} (hpos : 0 < P.recLaw s ω) (ht : (ω.1 : ℕ) < H) :
    P.Yseed G s (lamC d) H ω = response d (P.seedPull s H) (P.Yseed G s (lamC d) H) ω := by
  have hlive := P.recLaw_pos_live s hpos
  unfold liveS at hlive
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
  have hgood := (P.histOf_card hs _ _ hst).1
  have hY : P.Yseed G s (lamC d) H ω = hcAngle G (lamC d) st.S st.x := by
    simp only [Yseed, curAngle, hst, stAngle]
  rw [hY, P.gibbs (lamC_pos hd).le hgood, response]
  congr 1
  funext k
  have hval : pullFn (P.seedPull s H) (P.Yseed G s (lamC d) H) k ω
      = stAngle G (lamC d) (P.child st k) := by
    simp only [pullFn, seedPull]
    by_cases hk : P.liveK s ω.1 ω.2.1 k = true
    · rw [dif_pos ⟨ht, hk⟩]
      simp only [Yseed, curAngle]
      rw [P.histOf_next s hinj (by omega) hst k (P.recLaw_pos_next s hpos hk)]
    · rw [dif_neg (fun h => hk h.2)]
      unfold liveK at hk
      rw [hst] at hk
      simp only [Option.bind_some] at hk
      rcases hc : P.child st k with _ | c
      · rfl
      · rw [hc] at hk; simp at hk
  rw [hval, clip02_of_mem (P.stAngle_mem hd fun s' h => P.child_good h)]

/-! ### Exact pushforward for next-time span functions -/

lemma sum_seedMu_slice {H : ℕ} (t : Fin (H + 1)) (F : P.SRecAll s H → ℝ) :
    ∑ ω, P.seedMu s H t ω * F ω
      = ∑ σ : P.Sd s t, ∑ ν : Fin d → P.Sd s (t + 1), P.recLaw s ⟨t, (σ, ν)⟩ * F ⟨t, (σ, ν)⟩ := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single t (fun b _ hb => ?_) (fun h => absurd (mem_univ _) h)]
  · rw [Fintype.sum_prod_type]
    simp [seedMu]
  · refine Finset.sum_eq_zero fun x _ => ?_
    have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
    simp [seedMu, this]

lemma sum_prod_kap (hd : 1 ≤ d) (t : ℕ) (σ : P.Sd s t) :
    ∑ ν : Fin d → P.Sd s (t + 1), ∏ k, P.kap s t σ k (ν k) = 1 :=
  Seeds.sum_pmass (μ := fun k => P.kap s t σ k) (fun k => P.sum_kap s hd t σ k)

/-- The weight of the current seeds `σ` and slot `k` against the next-time seeds `σ'`:
`wS σ · [σ live, k live, σ' decodes to the extended path] / nomLaw(extended path)`. -/
def nextW (t : ℕ) (σ' : P.Sd s (t + 1)) (k : Fin d) (σ : P.Sd s t) : ℝ :=
  P.wS s t σ * (if P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
      ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i
    then 1 / P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k) else 0)

/-- The key counting step: integrating the current seeds against the conditional next-time law
of each slot recovers the live indicator at time `t + 1`. -/
lemma next_mass (hd : 1 ≤ d) (hinj : P.PortInj) (t : ℕ) (σ' : P.Sd s (t + 1)) :
    (1 / (d : ℝ)) * ∑ k, ∑ σ, P.nextW s t σ' k σ
      = if P.liveS s (t + 1) σ' = true then 1 else 0 := by
  simp only [nextW]
  set Y := P.Xs s (t + 1) σ' with hY
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set c : Fin d → ℝ := fun k =>
    if P.nomMove (Y t) k = Y (t + 1) ∧ ((P.histOf s Y t).bind fun st => P.child st k).isSome
    then 1 / P.nomLaw (rootDart s) (t + 1) Y else 0 with hc
  -- the indicator factorizes
  have hT : ∀ k σ, (if P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
        ∀ i ≤ t + 1, Y i = P.extNext (P.Xs s t σ) t k i
      then 1 / P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k) else (0 : ℝ))
      = (if ∀ i ≤ t, P.Xs s t σ i = Y i then 1 else 0) * c k := by
    intro k σ
    by_cases hE : ∀ i ≤ t, P.Xs s t σ i = Y i
    · rw [if_pos hE, one_mul]
      have hh : P.histOf s (P.Xs s t σ) t = P.histOf s Y t := P.histOf_congr s t hE
      have hiff : (∀ i ≤ t + 1, Y i = P.extNext (P.Xs s t σ) t k i)
          ↔ P.nomMove (Y t) k = Y (t + 1) := by
        constructor
        · intro h
          have := h (t + 1) le_rfl
          simp only [extNext, show ¬ (t + 1 ≤ t) by omega, if_false] at this
          rw [this, hE t le_rfl]
        · intro h i hi
          rcases Nat.lt_or_ge t i with hlt | hge
          · rw [show i = t + 1 by omega]
            simp only [extNext, show ¬ (t + 1 ≤ t) by omega, if_false, hE t le_rfl, h]
          · simp only [extNext, hge, if_true, hE i hge]
      by_cases hcond : P.nomMove (Y t) k = Y (t + 1) ∧
          ((P.histOf s Y t).bind fun st => P.child st k).isSome
      · have hlaw : P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k)
            = P.nomLaw (rootDart s) (t + 1) Y :=
          P.nomLaw_congr _ fun i hi => ((hiff.mpr hcond.1) i hi).symm
        have hlS : P.liveS s t σ = true := by
          unfold liveS; rw [hh]
          rcases h' : P.histOf s Y t with _ | st
          · have := hcond.2; rw [h'] at this; simp at this
          · rfl
        have hlK : P.liveK s t σ k = true := by unfold liveK; rw [hh]; exact hcond.2
        rw [if_pos ⟨hlS, hlK, hiff.mpr hcond.1⟩, hlaw, hc]
        simp only
        rw [if_pos hcond]
      · rw [hc]
        simp only
        rw [if_neg hcond, if_neg]
        rintro ⟨-, hlK, hext⟩
        apply hcond
        refine ⟨hiff.mp hext, ?_⟩
        unfold liveK at hlK; rw [hh] at hlK; exact hlK
    · rw [if_neg hE, zero_mul, if_neg]
      rintro ⟨-, -, hext⟩
      apply hE
      intro i hi
      have := hext i (by omega)
      simp only [extNext, hi, if_true] at this
      exact this.symm
  simp_rw [hT]
  -- integrate the current seeds
  have hsum : ∀ k, ∑ σ, P.wS s t σ * ((if ∀ i ≤ t, P.Xs s t σ i = Y i then (1 : ℝ) else 0) * c k)
      = P.nomLaw (rootDart s) t Y * c k := by
    intro k
    have h := P.seed_nomPath_law hd (rootDart s) t Y
    unfold Seeds.pexp at h
    have e : ∑ σ, P.wS s t σ * (if ∀ i ≤ t, P.Xs s t σ i = Y i then (1 : ℝ) else 0)
        = P.nomLaw (rootDart s) t Y := h
    rw [← e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hsum]
  rw [← Finset.mul_sum]
  -- decoded paths have nominal steps
  have hstep : ∀ i < t + 1, ∃ k, P.nomMove (Y i) k = Y (i + 1) := P.decoded_step s hd (t + 1) σ'
  have hdart : ∀ {st : HState V d}, P.histOf s Y t = some st → Y t = some (st.x, st.inc) :=
    fun h => P.histOf_dart s (P.Xs_zero s (t + 1) σ') t (fun i hi => hstep i (by omega)) h
  by_cases hl : P.liveS s (t + 1) σ' = true
  · rw [if_pos hl]
    unfold liveS at hl
    rw [← hY] at hl
    simp only [histOf] at hl
    rcases h1 : P.histOf s Y t with _ | st
    · rw [h1] at hl; simp at hl
    · rw [h1] at hl
      simp only [Option.bind_some] at hl
      have hYt := hdart h1
      obtain ⟨k0, hk0⟩ := hstep t (by omega)
      rw [hYt] at hk0
      have hchild : P.histStep st (Y (t + 1)) = P.child st k0 := by
        rw [← hk0, P.histStep_nomMove hinj]
      rw [hchild] at hl
      -- the slot `k0` carries a neighbour
      obtain ⟨u, hu⟩ : ∃ u, P.slotNbr st k0 = some u := by
        rcases hu : P.slotNbr st k0 with _ | u
        · unfold child at hl; rw [hu] at hl; simp at hl
        · exact ⟨u, rfl⟩
      have hYsucc : Y (t + 1) = some (u, P.backPort u st.x) := by
        rw [← hk0]; simp only [nomMove]
        have hsl : P.slotNbr st k0 = P.nbr st.x (st.inc.succAbove k0) := rfl
        rw [← hsl, hu]; rfl
      have hsingle : ∑ k, c k = 1 / P.nomLaw (rootDart s) (t + 1) Y := by
        rw [Finset.sum_eq_single k0]
        · rw [hc]; simp only
          rw [if_pos ⟨by rw [hYt, hk0], by rw [h1]; simpa using hl⟩]
        · intro k _ hk
          rw [hc]; simp only
          rw [if_neg]
          rintro ⟨hm, -⟩
          apply hk
          rw [hYt, hYsucc] at hm
          have hku : P.slotNbr st k = some u := by
            simp only [nomMove] at hm
            have hsl : P.slotNbr st k = P.nbr st.x (st.inc.succAbove k) := rfl
            rw [← hsl] at hm
            rcases hk' : P.slotNbr st k with _ | u'
            · rw [hk'] at hm; simp at hm
            · rw [hk'] at hm
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
              rw [hm.1]
          exact Fin.succAbove_right_injective (hinj st.x _ _ u hku hu)
        · intro h; exact absurd (mem_univ _) h
      rw [hsingle, nomLaw_succ, hYt, hYsucc, P.nomStep_dart hinj st hu]
      have hpos : 0 < P.nomLaw (rootDart s) t Y := by
        have h2 := P.decoded_nomLaw_pos s (by omega) (t + 1) σ'
        rw [← hY, nomLaw_succ] at h2
        by_contra hn
        have hn' := le_of_not_gt hn
        have := P.nomStep_nonneg (Y t) (Y (t + 1))
        nlinarith
      field_simp
  · rw [if_neg hl]
    have hc0 : ∀ k, c k = 0 := by
      intro k
      rw [hc]; simp only
      rw [if_neg]
      rintro ⟨hm, hK⟩
      apply hl
      unfold liveS
      rw [← hY]
      simp only [histOf]
      rcases h1 : P.histOf s Y t with _ | st
      · rw [h1] at hK; simp at hK
      · simp only [Option.bind_some]
        rw [← hm, hdart h1, P.histStep_nomMove hinj]
        rw [h1] at hK
        simpa using hK
    simp [hc0]

/-- **Exact pushforward for next-time span functions** (the `push` field of `RegressionRun`):
for every `g` that depends only on the current seeds of time-`(t+1)` records,
`(1/d) Σ_k ‖g ∘ pull_k‖²_{µ_t} = ‖g‖²_{µ_{t+1}}`. -/
theorem seedPush (hd : 1 ≤ d) (hinj : P.PortInj) {H t : ℕ} (ht : t < H)
    (g : P.SRecAll s H → ℝ)
    (hg : ∀ (σ1 : P.Sd s (t + 1)) (ν ν' : Fin d → P.Sd s (t + 1 + 1)),
      g ⟨⟨t + 1, by omega⟩, (σ1, ν)⟩ = g ⟨⟨t + 1, by omega⟩, (σ1, ν')⟩) :
    pullSq (P.seedMu s H t) (P.seedPull s H) g = wnorm (P.seedMu s H (t + 1)) g ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hμ : ∀ t' ω, 0 ≤ P.seedMu s H t' ω := by
    intro t' ω
    unfold seedMu recLaw
    split_ifs
    · exact mul_nonneg (mul_nonneg
        (Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) _) (by norm_num))
        (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
    · exact mul_nonneg (mul_nonneg
        (Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) _) (by norm_num))
        (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
    · exact le_refl _
  set G1 : P.Sd s (t + 1) → ℝ :=
    fun σ1 => g ⟨⟨t + 1, by omega⟩, (σ1, fun _ => P.defaultSeed s _)⟩ with hG1
  -- right-hand side
  have hR : wnorm (P.seedMu s H (t + 1)) g ^ 2
      = ∑ σ1, P.wS s (t + 1) σ1 * (if P.liveS s (t + 1) σ1 = true then 1 else 0) * G1 σ1 ^ 2 := by
    rw [wnorm_sq (hμ (t + 1)), P.sum_seedMu_slice s (⟨t + 1, by omega⟩ : Fin (H + 1))]
    refine Finset.sum_congr rfl fun σ1 _ => ?_
    have hgν : ∀ ν : Fin d → P.Sd s (t + 1 + 1), g ⟨⟨t + 1, by omega⟩, (σ1, ν)⟩ = G1 σ1 :=
      fun ν => hg σ1 ν _
    have e : ∀ ν : Fin d → P.Sd s (t + 1 + 1),
        P.recLaw s ⟨⟨t + 1, by omega⟩, (σ1, ν)⟩ * g ⟨⟨t + 1, by omega⟩, (σ1, ν)⟩ ^ 2
          = (P.wS s (t + 1) σ1 * (if P.liveS s (t + 1) σ1 = true then 1 else 0) * G1 σ1 ^ 2)
            * ∏ k, P.kap s (t + 1) σ1 k (ν k) := by
      intro ν
      rw [hgν ν]
      simp only [recLaw]
      ring
    rw [Finset.sum_congr rfl fun ν _ => e ν, ← Finset.mul_sum, P.sum_prod_kap s hd (t + 1) σ1,
      mul_one]
  -- left-hand side, slot by slot
  have hpull : ∀ (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)) (k : Fin d),
      pullFn (P.seedPull s H) g k ⟨⟨t, by omega⟩, (σ, ν)⟩
        = if P.liveK s t σ k = true then G1 (ν k) else 0 := by
    intro σ ν k
    simp only [pullFn, seedPull]
    by_cases hk : P.liveK s t σ k = true
    · rw [dif_pos ⟨ht, hk⟩, if_pos hk]
    · rw [dif_neg (fun h => hk h.2), if_neg hk]
  have hL : ∀ k : Fin d, wnorm (P.seedMu s H t) (pullFn (P.seedPull s H) g k) ^ 2
      = ∑ σ, ∑ σ', P.wS s (t + 1) σ' * G1 σ' ^ 2 * P.nextW s t σ' k σ := by
    intro k
    rw [wnorm_sq (hμ t), P.sum_seedMu_slice s (⟨t, by omega⟩ : Fin (H + 1))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hpull, recLaw]
    -- integrate out the other slots
    have hcoord := Seeds.pexp_coord (μ := fun j => P.kap s t σ j) (fun j => P.sum_kap s hd t σ j) k
      (fun σ' => (if P.liveK s t σ k = true then G1 σ' else 0) ^ 2)
    unfold Seeds.pexp Seeds.pmass at hcoord
    simp only at hcoord
    have e1 : ∑ ν : Fin d → P.Sd s (t + 1), P.wS s t σ * (if P.liveS s t σ = true then 1 else 0)
          * (∏ j, P.kap s t σ j (ν j)) * (if P.liveK s t σ k = true then G1 (ν k) else 0) ^ 2
        = P.wS s t σ * (if P.liveS s t σ = true then 1 else 0)
          * ∑ σ', P.kap s t σ k σ' * (if P.liveK s t σ k = true then G1 σ' else 0) ^ 2 := by
      rw [← hcoord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    unfold nextW
    by_cases hlS : P.liveS s t σ = true <;> by_cases hlK : P.liveK s t σ k = true
    · unfold kap
      by_cases hx : ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i
      · have hc : P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
            ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i := ⟨hlS, hlK, hx⟩
        rw [if_pos hc, if_pos hlK, if_pos hlK, if_pos hx, if_pos hlS]
        field_simp
      · have hc : ¬ (P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
            ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i) := fun h => hx h.2.2
        rw [if_neg hc, if_pos hlK, if_neg hx, if_pos hlS]
        ring
    · have hc : ¬ (P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
          ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i) := fun h => hlK h.2.1
      rw [if_neg hc, if_neg hlK]; ring
    · have hc : ¬ (P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
          ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i) := fun h => hlS h.1
      rw [if_neg hc, if_neg hlS]; ring
    · have hc : ¬ (P.liveS s t σ = true ∧ P.liveK s t σ k = true ∧
          ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i = P.extNext (P.Xs s t σ) t k i) := fun h => hlS h.1
      rw [if_neg hc, if_neg hlS]; ring
  unfold pullSq
  simp_rw [hL]
  rw [hR]
  -- exchange the order of summation
  have hswap : ∑ k : Fin d, ∑ σ : P.Sd s t, ∑ σ' : P.Sd s (t + 1),
      P.wS s (t + 1) σ' * G1 σ' ^ 2 * P.nextW s t σ' k σ
      = ∑ σ' : P.Sd s (t + 1), P.wS s (t + 1) σ' * G1 σ' ^ 2 * ∑ k, ∑ σ, P.nextW s t σ' k σ := by
    calc ∑ k : Fin d, ∑ σ : P.Sd s t, ∑ σ' : P.Sd s (t + 1),
          P.wS s (t + 1) σ' * G1 σ' ^ 2 * P.nextW s t σ' k σ
        = ∑ k : Fin d, ∑ σ' : P.Sd s (t + 1), ∑ σ : P.Sd s t,
          P.wS s (t + 1) σ' * G1 σ' ^ 2 * P.nextW s t σ' k σ :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ σ' : P.Sd s (t + 1), ∑ k : Fin d, ∑ σ : P.Sd s t,
          P.wS s (t + 1) σ' * G1 σ' ^ 2 * P.nextW s t σ' k σ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ' _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  have hm := P.next_mass s hd hinj t σ'
  rw [← hm]
  field_simp

/-- The `push` field of `RegressionRun` for the seed records: if the next-time base tests read
only the current seeds of time-`(t+1)` records, the exact pushforward holds for every span
function. -/
theorem seed_push_field (hd : 1 ≤ d) (hinj : P.PortInj) {H : ℕ} {ι : Type*} [Fintype ι]
    (φ : ℕ → ι → P.SRecAll s H → ℝ)
    (hφ : ∀ t (ht : t < H) a (σ1 : P.Sd s (t + 1)) (ν ν' : Fin d → P.Sd s (t + 1 + 1)),
      φ (t + 1) a ⟨⟨t + 1, by omega⟩, (σ1, ν)⟩ = φ (t + 1) a ⟨⟨t + 1, by omega⟩, (σ1, ν')⟩) :
    ∀ t < H, ∀ c : ι → ℝ, pullSq (P.seedMu s H t) (P.seedPull s H) (fit (φ (t + 1)) c)
      = wnorm (P.seedMu s H (t + 1)) (fit (φ (t + 1)) c) ^ 2 := by
  intro t ht c
  refine P.seedPush s hd hinj ht _ fun σ1 ν ν' => ?_
  simp only [fit]
  exact Finset.sum_congr rfl fun a _ => by rw [hφ t ht a σ1 ν ν']

/-- **The record law at time `t` is the live law**: the `L²` norm of the current angle under
the seed records equals its norm under the true live law `trueLaw` of `Main.lean`. -/
theorem wnorm_seedMu_Yseed (hd : 1 ≤ d) (hinj : P.PortInj) (lam : ℝ) {H t : ℕ} (ht : t ≤ H) :
    wnorm (P.seedMu s H t) (P.Yseed G s lam H) = wnorm (P.trueLaw s H t) (P.Yrec G lam s H) := by
  have hsq := P.pexp_curAngle_sq hd hinj lam s ht (G := G)
  rw [wnorm_sq (P.trueLaw_nonneg s H t)] at hsq
  unfold wnorm
  congr 1
  rw [← hsq, P.sum_seedMu_slice s (⟨t, by omega⟩ : Fin (H + 1))]
  unfold Seeds.pexp
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ ν : Fin d → P.Sd s (t + 1),
      P.recLaw s ⟨⟨t, by omega⟩, (σ, ν)⟩ * P.Yseed G s lam H ⟨⟨t, by omega⟩, (σ, ν)⟩ ^ 2
        = (P.wS s t σ * (if P.liveS s t σ = true then 1 else 0)
            * P.curAngle G lam s t (P.Xs s t σ) ^ 2) * ∏ k, P.kap s t σ k (ν k) := by
    intro ν
    simp only [recLaw, Yseed]
    ring
  rw [Finset.sum_congr rfl fun ν _ => e ν, ← Finset.mul_sum, P.sum_prod_kap s hd t σ, mul_one]
  by_cases hl : P.liveS s t σ = true
  · rw [if_pos hl, mul_one]; rfl
  · rw [if_neg hl]
    have hnone : P.histOf s (P.Xs s t σ) t = none := by
      unfold liveS at hl
      exact Option.not_isSome_iff_eq_none.mp hl
    simp [curAngle, Xs, hnone, stAngle] at *

end Records

end PortNumbering

end CriticalCounting
