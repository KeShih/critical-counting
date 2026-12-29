import CritFPTAS.WalksBad
import CritFPTAS.WalksPairs

/-!
# The near-end bound for one launch (green.tex proof of `lem:upperflow`, eq. `nearend`)

Source: `paper/parts/green.tex` lines 182–190: "Each counted visit is at or after `T`. Conditional
through `T`, the expected number of visits by `T+4r_i` to this fixed retained set is at most
`C_d K`. Indeed, at the first hit at or after `T`, the expected number from that hit onward,
including the hit, is at most `(1+1/d)` times the sum in (retain) for the hit vertex. This uses the
comparison of an incoming dart with a fresh vertex start."

Fix a live prefix `τ` (the launch). The unrestricted walk started from the allowed departures of
`τ` is decomposed level by level along the live extensions of `τ`:

* `arrVec s`, `depVec s`: arrival and departure port masses of the live extensions of `τ` by `s`
  steps; `C arrVec s = depVec s` (`Cd_arrVec`), `arrVec (s+1) ≤ J depVec s` (`arrVec_le_J`): the
  difference is the failing mass at step `s+1` (total `Σ_{|l|=|τ|+s} π - Σ_{|l|=|τ|+s+1} π`);
* `arrVec` charges no vertex of `τ` (a live continuation never returns to `τ`);
* `occV F h p'`: expected visits to `F` within `h` steps from the arrival port `p'`;
  `occV_le` (occupation lemma, by induction on `h`, with the dart/vertex comparison
  `dart_le_vertex`): `occV ≤ (1+1/d) K'` when every `w ∈ F` has `Σ_{w' ∈ F} W(w,w') ≤ K'`;
* `nearend_tau`: `Σ_{t=1}^{L} ⟨1_F, K_t depVec 0⟩ ≤ (1+1/d) K' (π(τ) - Σ_{|l| = |τ|+L} π(l))`
  for `F ⊆ τ`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d)

/-! ### One step from an arrival port to the next arrival port -/

/-- `M = J C`. -/
noncomputable def Mstep : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ := σ.Jm * Cd V d

lemma KK_eq_pow (m : ℕ) : KK σ (m + 1) = Mstep σ ^ m * σ.Jm := by
  induction m with
  | zero => simp [KK_one]
  | succ m ih =>
    rw [KK_succ_left σ (by omega : 1 ≤ m + 1), ih, pow_succ', Mstep]
    simp only [Matrix.mul_assoc]

lemma Mstep_pow_succ (m : ℕ) : Mstep σ ^ (m + 1) = KK σ (m + 1) * Cd V d := by
  rw [KK_eq_pow, pow_succ, Mstep, Matrix.mul_assoc]

lemma Mstep_nonneg (hd : 1 ≤ d) (p q : V × Fin (d + 1)) : 0 ≤ Mstep σ p q := by
  unfold Mstep
  exact Finset.sum_nonneg fun r _ => mul_nonneg (Jm_nonneg_entries σ _ _) (Cd_nonneg_entries hd _ _)

lemma Mstep_col (hd : 1 ≤ d) (q : V × Fin (d + 1)) : ∑ p, Mstep σ p q = 1 := by
  unfold Mstep
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have hJ : ∀ r : V × Fin (d + 1), ∑ p, σ.Jm p r = 1 := by
    intro r
    simp only [SlotLabel.Jm]
    rw [Finset.sum_ite_eq]; simp
  simp only [← Finset.sum_mul, hJ, one_mul]
  have := Cd_sum (V := V) hd (Pi.single q 1)
  simpa [Matrix.mulVec_single_one] using this

/-- `C(q, p') ≤ (d+1)/d · [q.1 = p'.1]/(d+1)`: an incoming dart departs like a vertex start,
up to the factor `(d+1)/d`. -/
lemma Cd_le_startVec (hd : 1 ≤ d) (q p' : V × Fin (d + 1)) :
    Cd V d q p' ≤ (1 + 1 / (d : ℝ)) * startVec d p'.1 q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Cd_mulVec_eq (V := V) hd (Pi.single p' 1) q
  rw [Matrix.mulVec_single_one] at h
  simp only [Matrix.col_apply] at h
  rw [h]
  unfold startVec
  by_cases hq : q.1 = p'.1
  · rw [if_pos hq]
    have hle : ∑ p'' ∈ Finset.univ.erase q.2, (Pi.single p' (1 : ℝ) : V × Fin (d + 1) → ℝ)
        (q.1, p'') ≤ 1 := by
      calc ∑ p'' ∈ Finset.univ.erase q.2, (Pi.single p' (1 : ℝ) : V × Fin (d + 1) → ℝ) (q.1, p'')
          ≤ ∑ p'' : Fin (d + 1), (Pi.single p' (1 : ℝ) : V × Fin (d + 1) → ℝ) (q.1, p'') :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun x _ _ => by
              simp only [Pi.single_apply]; split_ifs <;> norm_num
        _ = 1 := by
            rw [Finset.sum_eq_single p'.2]
            · simp [hq]
            · intro b _ hb
              rw [Pi.single_apply, if_neg]
              intro h; apply hb; rw [← h]
            · simp
    have : (1 + 1 / (d : ℝ)) * (1 / ((d : ℝ) + 1)) = 1 / d := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hle hd0.le
  · rw [if_neg hq, mul_zero]
    apply le_of_eq
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun p'' _ => ?_
    rw [Pi.single_apply, if_neg]
    intro h; exact hq (by rw [← h])

/-- Mass of the ports at `F`. -/
lemma sum_ports_in (F : Finset V) (g : V × Fin (d + 1) → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), g p =
      ∑ w ∈ F, ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = w), g p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := F)
    (fun p hp => (Finset.mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun w hw => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨h ▸ hw, h⟩

/-- **Dart versus vertex start**: `Σ_{p at F} M^m(p, p') ≤ (1+1/d) Σ_{w' ∈ F} walkP m p'.1 w'`. -/
lemma dart_le_vertex (hd : 1 ≤ d) (F : Finset V) (m : ℕ) (p' : V × Fin (d + 1)) :
    ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), (Mstep σ ^ m) p p' ≤
      (1 + 1 / (d : ℝ)) * ∑ w' ∈ F, walkP σ m p'.1 w' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases m with _ | n
  · simp only [pow_zero, Matrix.one_apply]
    have hR : ∑ w' ∈ F, walkP σ 0 p'.1 w' = if p'.1 ∈ F then 1 else 0 := by
      simp only [walkP, if_true]; rw [Finset.sum_ite_eq]
    rw [hR]
    have hL : ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
        (if p = p' then (1 : ℝ) else 0) = if p'.1 ∈ F then 1 else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [hL]
    split_ifs
    · have : (0 : ℝ) ≤ 1 / d := by positivity
      linarith
    · norm_num
  · rw [Mstep_pow_succ]
    calc ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
          (KK σ (n + 1) * Cd V d) p p'
        ≤ ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
          (1 + 1 / (d : ℝ)) * (KK σ (n + 1) *ᵥ startVec d p'.1) p := by
          refine Finset.sum_le_sum fun p _ => ?_
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          calc KK σ (n + 1) p q * Cd V d q p' ≤
              KK σ (n + 1) p q * ((1 + 1 / (d : ℝ)) * startVec d p'.1 q) :=
                mul_le_mul_of_nonneg_left (Cd_le_startVec hd q p') (KK_nonneg σ hd _ p q)
            _ = _ := by ring
      _ = (1 + 1 / (d : ℝ)) * ∑ w' ∈ F, walkP σ (n + 1) p'.1 w' := by
          rw [← Finset.mul_sum, sum_ports_in]
          congr 1
          exact Finset.sum_congr rfl fun w' _ => (walkP_eq_port σ (by omega) p'.1 w').symm

/-! ### The occupation lemma -/

/-- Expected visits to `F` within `h` steps from the arrival port `p'` (counting time `0`). -/
noncomputable def occV (F : Finset V) (h : ℕ) (p' : V × Fin (d + 1)) : ℝ :=
  ∑ m ∈ Finset.range (h + 1), ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
    (Mstep σ ^ m) p p'

lemma occV_term_zero (F : Finset V) (p' : V × Fin (d + 1)) :
    ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), (Mstep σ ^ 0) p p' =
      if p'.1 ∈ F then 1 else 0 := by
  simp only [pow_zero, Matrix.one_apply]
  rw [Finset.sum_ite_eq']; simp

lemma occV_zero (F : Finset V) (p' : V × Fin (d + 1)) :
    occV σ F 0 p' = if p'.1 ∈ F then 1 else 0 := by
  rw [occV, zero_add, Finset.sum_range_one, occV_term_zero]

lemma occV_succ (F : Finset V) (h : ℕ) (p' : V × Fin (d + 1)) :
    occV σ F (h + 1) p' = (if p'.1 ∈ F then 1 else 0) + ∑ p'', Mstep σ p'' p' * occV σ F h p'' := by
  rw [occV, Finset.sum_range_succ', occV_term_zero, add_comm]
  congr 1
  simp only [occV, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p'' _ => by ring

/-- **Occupation lemma**: if every `w ∈ F` has `Σ_{w' ∈ F} Σ_{m ≤ L} walkP m w w' ≤ K'`, then from
any arrival port the expected number of visits to `F` within `h ≤ L` steps is `≤ (1+1/d) K'`. -/
lemma occV_le (hd : 1 ≤ d) (F : Finset V) {L : ℕ} {K' : ℝ} (hK : 0 ≤ K')
    (hret : ∀ w ∈ F, ∑ w' ∈ F, ∑ m ∈ Finset.range (L + 1), walkP σ m w w' ≤ K') :
    ∀ h, h ≤ L → ∀ p', occV σ F h p' ≤ (1 + 1 / (d : ℝ)) * K' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA : 0 ≤ (1 + 1 / (d : ℝ)) * K' := by positivity
  intro h
  induction h with
  | zero =>
    intro _ p'
    by_cases hp : p'.1 ∈ F
    · have := hret p'.1 hp
      rw [occV]
      refine le_trans (Finset.sum_le_sum fun m _ => dart_le_vertex σ hd F m p') ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ this) (by positivity)
      exact Finset.sum_le_sum fun w' _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun m _ _ => walkP_nonneg σ hd m _ _
    · rw [occV_zero, if_neg hp]; exact hA
  | succ h ih =>
    intro hh p'
    by_cases hp : p'.1 ∈ F
    · have := hret p'.1 hp
      rw [occV]
      refine le_trans (Finset.sum_le_sum fun m _ => dart_le_vertex σ hd F m p') ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ this) (by positivity)
      exact Finset.sum_le_sum fun w' _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun m _ _ => walkP_nonneg σ hd m _ _
    · rw [occV_succ, if_neg hp, zero_add]
      calc ∑ p'', Mstep σ p'' p' * occV σ F h p''
          ≤ ∑ p'', Mstep σ p'' p' * ((1 + 1 / (d : ℝ)) * K') :=
            Finset.sum_le_sum fun p'' _ =>
              mul_le_mul_of_nonneg_left (ih (by omega) p'') (Mstep_nonneg σ hd _ _)
        _ = (1 + 1 / (d : ℝ)) * K' := by rw [← Finset.sum_mul, Mstep_col σ hd, one_mul]

/-- Occupation of a port mass `μ`. -/
noncomputable def occ (F : Finset V) (h : ℕ) (μ : V × Fin (d + 1) → ℝ) : ℝ :=
  ∑ p', μ p' * occV σ F h p'

lemma occ_add (F : Finset V) (h : ℕ) (μ ν : V × Fin (d + 1) → ℝ) :
    occ σ F h (μ + ν) = occ σ F h μ + occ σ F h ν := by
  simp only [occ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma occ_succ (F : Finset V) (h : ℕ) (μ : V × Fin (d + 1) → ℝ) :
    occ σ F (h + 1) μ = ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), μ p +
      occ σ F h (Mstep σ *ᵥ μ) := by
  simp only [occ, occV_succ, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p'' _ => by ring

lemma occ_zero_eq (F : Finset V) (μ : V × Fin (d + 1) → ℝ) :
    occ σ F 0 μ = ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), μ p := by
  simp only [occ, occV_zero, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

lemma occ_le (F : Finset V) (h : ℕ) {μ : V × Fin (d + 1) → ℝ} (hμ : ∀ p, 0 ≤ μ p) {A : ℝ}
    (hV : ∀ p', occV σ F h p' ≤ A) : occ σ F h μ ≤ A * ∑ p, μ p := by
  rw [occ, Finset.mul_sum]
  exact Finset.sum_le_sum fun p' _ => by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_left (hV p') (hμ p')

lemma occ_eq_sum (F : Finset V) (h : ℕ) (μ : V × Fin (d + 1) → ℝ) :
    occ σ F h μ = ∑ m ∈ Finset.range (h + 1),
      ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F), (Mstep σ ^ m *ᵥ μ) p := by
  simp only [occ, occV, Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring

/-! ### Levels of the live continuation of a launch prefix -/

variable (G) in
/-- Live extensions of `τ` by exactly `s` steps. -/
noncomputable def levSet (a : V) (τ : List V) (s : ℕ) : Finset (List V) :=
  (liveSet G a).filter (fun l => τ <:+ l ∧ l.length = τ.length + s)

lemma mem_levSet {a : V} {τ l : List V} {s : ℕ} :
    l ∈ levSet G a τ s ↔ IsLive G a l ∧ τ <:+ l ∧ l.length = τ.length + s := by
  rw [levSet, Finset.mem_filter, mem_liveSet]

lemma levSet_zero {a : V} {τ : List V} (hτ : IsLive G a τ) : levSet G a τ 0 = {τ} := by
  ext l
  rw [mem_levSet, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hs, hlen⟩; exact (hs.eq_of_length (by omega)).symm
  · rintro rfl; exact ⟨hτ, List.suffix_refl _, by simp⟩

/-- Arrival port masses of the live extensions of `τ` by `s` steps. -/
noncomputable def arrVec (a : V) (τ : List V) (s : ℕ) (p : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ levSet G a τ s, if arrivesAt σ l p then liveWt d l else 0

/-- Departure port masses of the live extensions of `τ` by `s` steps. -/
noncomputable def depVec (a : V) (τ : List V) (s : ℕ) (q : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ levSet G a τ s, if l.head? = some q.1 then
    liveWt d l * (if allowedPort σ l q.2 then 1 else 0) /
      (if l.length ≤ 1 then (d : ℝ) + 1 else d) else 0

lemma arrVec_nonneg (a : V) (τ : List V) (s : ℕ) (p : V × Fin (d + 1)) :
    0 ≤ arrVec σ a τ s p :=
  Finset.sum_nonneg fun l _ => by split_ifs; exact liveWt_nonneg d l; exact le_rfl

lemma len_two_of_lev {a : V} {τ l : List V} {s : ℕ} (hτ : IsLive G a τ) (hs : 1 ≤ s)
    (hl : l ∈ levSet G a τ s) : 2 ≤ l.length := by
  have := List.length_pos_iff.2 (live_ne_nil hτ)
  have := (mem_levSet.1 hl).2.2
  omega

/-- `C arrVec s = depVec s` (`s ≥ 1`). -/
lemma Cd_arrVec (hd : 1 ≤ d) {a : V} {τ : List V} (hτ : IsLive G a τ) {s : ℕ} (hs : 1 ≤ s) :
    Cd V d *ᵥ arrVec σ a τ s = depVec σ a τ s := by
  funext q
  rw [Cd_mulVec_eq hd]
  unfold arrVec depVec
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h2 := len_two_of_lev hτ hs hl
  match l, h2 with
  | v :: u :: t, _ =>
    have hA : ∀ p'' : Fin (d + 1), arrivesAt σ (v :: u :: t) (q.1, p'') ↔
        v = q.1 ∧ σ.slot v u = p'' := fun p'' => Iff.rfl
    have hB : allowedPort σ (v :: u :: t) q.2 ↔ q.2 ≠ σ.slot v u := Iff.rfl
    simp only [hA, List.head?_cons, Option.some.injEq, hB, List.length_cons,
      show ¬ (t.length + 1 + 1 ≤ 1) by omega, if_false]
    by_cases hv : v = q.1
    · simp only [hv, true_and, if_true]
      rw [Finset.sum_ite_eq]
      by_cases hq : q.2 = σ.slot q.1 u
      · rw [if_neg (by rw [hq]; simp), if_neg (by simpa using hq)]; simp
      · rw [if_pos (by simp [Ne.symm hq]), if_pos hq]; ring
    · simp [hv]

/-- `arrVec (s+1) ≤ J depVec s`: the difference is the mass failing at step `s+1`. -/
lemma arrVec_le_J {a : V} {τ : List V} (s : ℕ) (p : V × Fin (d + 1)) :
    arrVec σ a τ (s + 1) p ≤ depVec σ a τ s (σ.jmap p) := by
  set A := (levSet G a τ (s + 1)).filter (fun l => arrivesAt σ l p)
  set F : List V → ℝ := fun l' => liveWt d l' * (if allowedPort σ l' (σ.jmap p).2 then 1 else 0) /
    (if l'.length ≤ 1 then (d : ℝ) + 1 else d)
  have hlhs : arrVec σ a τ (s + 1) p = ∑ l ∈ A, liveWt d l := by
    rw [arrVec, ← Finset.sum_filter]
  have hrhs : depVec σ a τ s (σ.jmap p) =
      ∑ l' ∈ (levSet G a τ s).filter (fun l' => l'.head? = some (σ.jmap p).1), F l' := by
    rw [depVec, ← Finset.sum_filter]
  rw [hlhs, hrhs]
  have key : ∀ l ∈ A, l.tail ∈ (levSet G a τ s).filter
      (fun l' => l'.head? = some (σ.jmap p).1) ∧ liveWt d l = F l.tail := by
    intro l hl
    simp only [A, Finset.mem_filter, mem_levSet] at hl
    obtain ⟨⟨hll, hsuf, hlen⟩, harr⟩ := hl
    match l, hll, harr, hsuf, hlen with
    | v :: u :: t, hll, ⟨hv, hs⟩, hsuf, hlen =>
      have hadj : G.Adj v u := (List.isChain_cons_cons.1 hll.2.2).1
      have hj : σ.jmap p = (u, σ.slot u v) := by
        rw [show p = (v, σ.slot v u) from Prod.ext hv.symm hs.symm]; exact σ.jmap_edge hadj
      have htl : IsLive G a (u :: t) := live_tail hll
      have hsuf' : τ <:+ u :: t := by
        rcases List.suffix_cons_iff.1 hsuf with h | h
        · rw [h] at hlen; simp at hlen
        · exact h
      refine ⟨Finset.mem_filter.2 ⟨mem_levSet.2 ⟨htl, hsuf', by simp at hlen ⊢; omega⟩,
        by simp [hj]⟩, ?_⟩
      simp only [List.tail_cons, F, hj]
      have hallow : allowedPort σ (u :: t) (σ.slot u v) := by
        match t, htl with
        | [], _ => trivial
        | x :: t', htl =>
          show σ.slot u v ≠ σ.slot u x
          intro h
          have hux : G.Adj u x := (List.isChain_cons_cons.1 htl.2.2).1
          have hvx := σ.inj hadj.symm hux h
          subst hvx
          exact (List.nodup_cons.1 hll.2.1).1 (by simp)
      rw [if_pos hallow, mul_one]
      cases t with
      | nil => simp [liveWt]
      | cons x t' =>
        rw [liveWt_cons_cons_cons]
        simp only [List.length_cons, show ¬ (t'.length + 1 + 1 ≤ 1) by omega, if_false]
  have hinj : Set.InjOn List.tail (A : Set (List V)) := by
    intro l hl l' hl' h
    simp only [A, Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
    match l, l', hl, hl' with
    | v :: u :: t, v' :: u' :: t', ⟨_, hv, _⟩, ⟨_, hv', _⟩ =>
      simp only [List.tail_cons] at h
      rw [h, show v = v' from hv.trans hv'.symm]
  have hF0 : ∀ l', 0 ≤ F l' := fun l' => by
    have := liveWt_nonneg d l'
    simp only [F]; split_ifs <;> positivity
  calc ∑ l ∈ A, liveWt d l = ∑ l ∈ A, F l.tail := Finset.sum_congr rfl fun l hl => (key l hl).2
    _ = ∑ l' ∈ A.image List.tail, F l' := (Finset.sum_image hinj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l' _ _ => hF0 l'
      intro l' hl'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
      exact (key l hl).1

lemma sum_arrVec {a : V} {τ : List V} (hτ : IsLive G a τ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ p, arrVec σ a τ s p = ∑ l ∈ levSet G a τ s, liveWt d l := by
  unfold arrVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h2 := len_two_of_lev hτ hs hl
  have := arrives_count σ (l := l)
  rw [if_pos h2] at this
  calc ∑ p, (if arrivesAt σ l p then liveWt d l else 0)
      = liveWt d l * ∑ p, (if arrivesAt σ l p then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    _ = liveWt d l := by rw [this, mul_one]

lemma sum_depVec (hd : 1 ≤ d) {a : V} {τ : List V} (s : ℕ) :
    ∑ q, depVec σ a τ s q = ∑ l ∈ levSet G a τ s, liveWt d l := by
  unfold depVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : l ≠ [] := live_ne_nil (mem_levSet.1 hl).1
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [Fintype.sum_prod_type]
  simp only [List.head?_cons, Option.some.injEq]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    rw [← Finset.sum_div, ← Finset.mul_sum, allowed_count σ (by simp : x :: t ≠ [])]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have : (if (x :: t).length ≤ 1 then (d : ℝ) + 1 else d) ≠ 0 := by
      split_ifs
      · positivity
      · exact hd0.ne'
    field_simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- A live continuation never returns to `τ`: `arrVec s` charges no port at a vertex of `τ`. -/
lemma arrVec_eq_zero {a : V} {τ : List V} {s : ℕ} (hs : 1 ≤ s) {p : V × Fin (d + 1)}
    (hp : p.1 ∈ τ) : arrVec σ a τ s p = 0 := by
  refine Finset.sum_eq_zero fun l hl => if_neg ?_
  intro harr
  obtain ⟨hll, hsuf, hlen⟩ := mem_levSet.1 hl
  obtain ⟨μ, rfl⟩ := hsuf
  have hμ : μ ≠ [] := by rintro rfl; simp at hlen; omega
  obtain ⟨x, μ', rfl⟩ := List.exists_cons_of_ne_nil hμ
  have hx : x = p.1 := by
    match μ', harr with
    | [], harr =>
      match τ, harr with
      | _ :: _, ⟨h1, _⟩ => exact h1
    | _ :: _, ⟨h1, _⟩ => exact h1
  have hnd := hll.2.1
  rw [List.cons_append, List.nodup_cons] at hnd
  exact hnd.1 (List.mem_append_right _ (hx ▸ hp))

/-- **Near-end bound for one launch** (green.tex eq. `nearend`): if `F ⊆ τ` and every `w ∈ F`
satisfies the retention bound `Σ_{w' ∈ F} Σ_{m ≤ L} walkP m w w' ≤ K'`, then the unrestricted
continuation of `τ` from its allowed departures visits `F` within `L` steps at most
`(1+1/d) K'` times the failing mass `π(τ) - Σ_{|l| = |τ|+L} π(l)`. -/
theorem nearend_tau (hd : 1 ≤ d) {a : V} {τ : List V} (hτ : IsLive G a τ) (F : Finset V)
    (hF : ∀ w ∈ F, w ∈ τ) {L : ℕ} (hL : 1 ≤ L) {K' : ℝ} (hK : 0 ≤ K')
    (hret : ∀ w ∈ F, ∑ w' ∈ F, ∑ m ∈ Finset.range (L + 1), walkP σ m w w' ≤ K') :
    ∑ t ∈ Finset.Ico 1 (L + 1), ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
      (KK σ t *ᵥ depVec σ a τ 0) p ≤
      (1 + 1 / (d : ℝ)) * K' * (liveWt d τ - ∑ l ∈ levSet G a τ L, liveWt d l) := by
  set A := (1 + 1 / (d : ℝ)) * K' with hA
  have hV : ∀ h, h ≤ L → ∀ p', occV σ F h p' ≤ A := occV_le σ hd F hK hret
  have hJ : ∀ (f : V × Fin (d + 1) → ℝ), ∑ p, (σ.Jm *ᵥ f) p = ∑ p, f p := fun f => by
    simp only [σ.Jm_mulVec]; exact sum_jmap σ f
  -- the failing mass at step `s+1`
  have hfail : ∀ s h, h ≤ L → occ σ F h (σ.Jm *ᵥ depVec σ a τ s) ≤
      occ σ F h (arrVec σ a τ (s + 1)) + A * (∑ l ∈ levSet G a τ s, liveWt d l -
        ∑ l ∈ levSet G a τ (s + 1), liveWt d l) := by
    intro s h hh
    set f := σ.Jm *ᵥ depVec σ a τ s - arrVec σ a τ (s + 1) with hf
    have hf0 : ∀ p, 0 ≤ f p := fun p => by
      simp only [hf, Pi.sub_apply, σ.Jm_mulVec, sub_nonneg]; exact arrVec_le_J σ s p
    have hsum : ∑ p, f p = ∑ l ∈ levSet G a τ s, liveWt d l -
        ∑ l ∈ levSet G a τ (s + 1), liveWt d l := by
      rw [hf]; simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      rw [hJ, sum_depVec σ hd, sum_arrVec σ hτ (by omega)]
    have e : σ.Jm *ᵥ depVec σ a τ s = arrVec σ a τ (s + 1) + f := by rw [hf]; abel
    rw [e, occ_add, ← hsum]
    exact add_le_add le_rfl (occ_le σ F h hf0 (hV h hh))
  have P : ∀ h, h ≤ L → ∀ s, 1 ≤ s → occ σ F h (arrVec σ a τ s) ≤
      A * (∑ l ∈ levSet G a τ s, liveWt d l - ∑ l ∈ levSet G a τ (s + h), liveWt d l) := by
    intro h
    induction h with
    | zero =>
      intro _ s hs
      rw [occ_zero_eq, Finset.sum_eq_zero fun p hp =>
        arrVec_eq_zero σ hs (hF p.1 (Finset.mem_filter.1 hp).2)]
      simp
    | succ h ih =>
      intro hh s hs
      rw [occ_succ, Finset.sum_eq_zero fun p hp =>
        arrVec_eq_zero σ hs (hF p.1 (Finset.mem_filter.1 hp).2), zero_add]
      have hM : Mstep σ *ᵥ arrVec σ a τ s = σ.Jm *ᵥ depVec σ a τ s := by
        rw [Mstep, ← Matrix.mulVec_mulVec, Cd_arrVec σ hd hτ hs]
      rw [hM]
      refine (hfail s h (by omega)).trans ?_
      have := ih (by omega) (s + 1) (by omega)
      rw [show s + 1 + h = s + (h + 1) by ring] at this
      linarith
  -- the link with the unrestricted walk
  have hlink : ∑ t ∈ Finset.Ico 1 (L + 1),
      ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
        (KK σ t *ᵥ depVec σ a τ 0) p = occ σ F (L - 1) (σ.Jm *ᵥ depVec σ a τ 0) := by
    rw [occ_eq_sum, Finset.sum_Ico_eq_sum_range, show L + 1 - 1 = L - 1 + 1 by omega]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mulVec_mulVec, ← KK_eq_pow, add_comm 1 m]
  rw [hlink]
  refine (hfail 0 (L - 1) (by omega)).trans ?_
  have h1 := P (L - 1) (by omega) 1 le_rfl
  rw [show 1 + (L - 1) = L by omega] at h1
  rw [levSet_zero hτ, Finset.sum_singleton] at *
  linarith

/-! ### Domination of the continuation by the unrestricted walk -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma take_append_drop_suffix {τ l : List V} {m : ℕ} (hs : τ <:+ l)
    (hlen : l.length = τ.length + m) : l = l.take m ++ τ := by
  have hdrop : l.drop m = τ := by
    rw [List.suffix_iff_eq_drop] at hs
    rw [hs]; congr 1; omega
  have := List.take_append_drop m l
  rw [hdrop] at this; exact this.symm

/-- The fresh path of a continuation: `σ' ↦ σ'.take m ++ [x]` is live from `x`, has length `m+1`,
the same head, and `π(σ') = (d+1) (π(τ)/den τ) π(σ'.take m ++ [x])`. -/
lemma ext_fresh {a x : V} {τ l : List V} (hτ : IsLive G a τ) (hh : τ.head? = some x) {m : ℕ}
    (hm : 1 ≤ m) (hl : l ∈ levSet G a τ m) :
    IsLive G x (l.take m ++ [x]) ∧ (l.take m ++ [x]).length = m + 1 ∧
      (l.take m ++ [x]).head? = l.head? ∧
      liveWt d l = ((d : ℝ) + 1) * (liveWt d τ / (if τ.length ≤ 1 then (d : ℝ) + 1 else d)) *
        liveWt d (l.take m ++ [x]) := by
  obtain ⟨hll, hsuf, hlen⟩ := mem_levSet.1 hl
  have hτne := live_ne_nil hτ
  have hτ1 : 1 ≤ τ.length := List.length_pos_iff.2 hτne
  have hdec := take_append_drop_suffix hsuf hlen
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ = x :: τ' := by
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hτne
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact ⟨t, by rw [hh]⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = l.take m := ⟨_, rfl⟩
  rw [← hμdef] at hdec ⊢
  have hμlen : μ.length = m := by rw [hμdef, List.length_take]; omega
  have hμ : μ ≠ [] := by rintro rfl; simp at hμlen; omega
  have hl' : l = μ ++ x :: τ' := by rw [hdec, hτ']
  have hpre : (μ ++ [x]) <+: l := ⟨τ', by rw [hl']; simp⟩
  refine ⟨⟨by simp, hll.2.1.sublist hpre.sublist, hll.2.2.infix hpre.isInfix⟩, by simp [hμlen],
    ?_, liveWt_couple hm hτ1 hlen (by simp [hμlen])⟩
  rw [hl']
  obtain ⟨y, μ', rfl⟩ := List.exists_cons_of_ne_nil hμ
  simp

/-- **Domination**: `Σ_{σ' ⊒ τ, |σ'| = |τ|+m, head w} π(σ') ≤ (1+1/d) π(τ) walkP m x w`. -/
lemma ext_head_le (hd : 1 ≤ d) {a x : V} {τ : List V} (hτ : IsLive G a τ)
    (hh : τ.head? = some x) {m : ℕ} (hm : 1 ≤ m) (w : V) :
    ∑ l ∈ (levSet G a τ m).filter (fun l => l.head? = some w), liveWt d l ≤
      (1 + 1 / (d : ℝ)) * liveWt d τ * walkP σ m x w := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set den : ℝ := if τ.length ≤ 1 then (d : ℝ) + 1 else d with hden
  have hden : (d : ℝ) ≤ den := by rw [hden]; split_ifs <;> linarith
  set φ : List V → List V := fun l => l.take m ++ [x] with hφ
  set X := (levSet G a τ m).filter (fun l => l.head? = some w)
  have hinj : Set.InjOn φ (X : Set (List V)) := by
    intro l hl l' hl' he
    have h1 := (mem_levSet.1 (Finset.mem_filter.1 hl).1)
    have h2 := (mem_levSet.1 (Finset.mem_filter.1 hl').1)
    have e1 := take_append_drop_suffix h1.2.1 h1.2.2
    have e2 := take_append_drop_suffix h2.2.1 h2.2.2
    have : l.take m = l'.take m := List.append_cancel_right he
    rw [e1, e2, this]
  have hwt : ∀ l ∈ X, liveWt d l = ((d : ℝ) + 1) * (liveWt d τ / den) * liveWt d (φ l) :=
    fun l hl => (ext_fresh hτ hh hm (Finset.mem_filter.1 hl).1).2.2.2
  have hsub : X.image φ ⊆ (liveSet G x).filter
      (fun lam => lam.length = m + 1 ∧ lam.head? = some w) := by
    intro lam hlam
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hlam
    obtain ⟨h1, h2, h3, -⟩ := ext_fresh (d := d) hτ hh hm (Finset.mem_filter.1 hl).1
    exact Finset.mem_filter.2 ⟨(mem_liveSet G).2 h1, h2, h3.trans (Finset.mem_filter.1 hl).2⟩
  have hc : 0 ≤ ((d : ℝ) + 1) * (liveWt d τ / den) :=
    mul_nonneg (by positivity) (div_nonneg (liveWt_nonneg d τ) (by linarith))
  calc ∑ l ∈ X, liveWt d l = ((d : ℝ) + 1) * (liveWt d τ / den) * ∑ l ∈ X, liveWt d (φ l) := by
        rw [Finset.sum_congr rfl hwt, Finset.mul_sum]
    _ = ((d : ℝ) + 1) * (liveWt d τ / den) * ∑ lam ∈ X.image φ, liveWt d lam := by
        rw [Finset.sum_image hinj]
    _ ≤ ((d : ℝ) + 1) * (liveWt d τ / den) * Ssurv G d m x w :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => liveWt_nonneg d _) hc
    _ ≤ ((d : ℝ) + 1) * (liveWt d τ / den) * walkP σ m x w :=
        mul_le_mul_of_nonneg_left (Ssurv_le_walkP σ hd m x w) hc
    _ ≤ (1 + 1 / (d : ℝ)) * liveWt d τ * walkP σ m x w := by
        have hw0 := walkP_nonneg σ hd m x w
        have hl0 := liveWt_nonneg d τ
        have : ((d : ℝ) + 1) * (liveWt d τ / den) ≤ (1 + 1 / (d : ℝ)) * liveWt d τ := by
          rw [show (1 + 1 / (d : ℝ)) * liveWt d τ = ((d : ℝ) + 1) * (liveWt d τ / d) by
            field_simp]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hl0 hd0 hden)
            (by positivity)
        exact mul_le_mul_of_nonneg_right this hw0

end Walks
end CritFPTAS
