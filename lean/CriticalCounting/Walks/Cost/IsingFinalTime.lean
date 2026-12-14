import CriticalCounting.Walks.Cost.IsingFinal
import CriticalCounting.Walks.Cost.IsingTableTime
import CriticalCounting.Walks.Cost.IsingBasePorts
import CriticalCounting.Walks.Ising.FinalSizes
import CriticalCounting.Walks.Ising.FinalParams

/-!
# Walks/Cost/IsingFinalTime: time of the Ising algorithm in terms of its parameters

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph:

> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`. The only other mixture weights use a bounded number of
> the input fractions and turn probabilities. The Gram calculations use at most `N` raw steps.
> Each transition has denominator at most `d`, so a common denominator for raw path
> probabilities divides `(d!)^N`. All arithmetic and comparisons therefore take polynomial bit
> time in the input size and `1/ε`. This proves the Ising FPTAS.

This file bounds the time of `isingAlgM` (`IsingFinal.lean`) by an explicit expression in the
parameters of the run; `IsingPoly.lean` turns it into a polynomial in the input size and `1/ε`.

## The instantiation of the generic table bound (`IsingTableTime.tblAuxM_time`)

For the network `rawNet G ok k` of the `k`-th insertion:
* oracle `rawOps ok k`, price `c = netCost W T` (`IsingNet.rawOps_timeLe`; `W = n + m + Δ + 2`,
  `T ≥ sizeQ t_e` for all edges);
* `NetBits` with `D0 = (Δ−1)!` (`IsingBasePorts.rawNet_netBits`);
* dart factors with the **uniform** witness `(tDen G, tDen G)`, `tDen G = ∏_e den(t_e)`
  (`wit_r_tDen`, from `rawNet_wit_r` and `rDen ∣ tDen`);
* at most `K = Δ − 1` departures (`FinalSizes.rawNet_departures_le`);
* the dart list `dartList n m Δ` (`D = dartCount n m Δ` darts, no repetitions), `nV = n Δ` ports,
  list lengths `≤ nV`.

## Main results

* `ansQM_time`, `mansQM_time`, `clipM_time`, `prodM_time` (with the size bounds `sizeQ_clip_le`,
  `sizeQ_prod_le`);
* `insHatM_time`: one insertion costs `≤ insCost n m Δ T M J (tDen G)`; `sizeQ_insHat_le`;
* **`isingAlgM_time_le`**: for `3 ≤ Δ`, `G.Fits Δ`, `|t_e| ≤ 1/(Δ−1)`, `0 < ε`:
  `time ≤ runCost …` (an explicit sum: input check, parameters, dart list, `m` insertions,
  clipping and the product).

## Deviations

* The bounds are crude upper bounds (no attempt at tight constants).
* The parameter `T` is any bound for the bit sizes of the edge parameters.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table CriticalCounting.Walks.Ising.Final
open CriticalCounting.Ising CriticalCounting.Ising.Proposal
open IsingNet Finset

/-! ## Answers, clipping, product -/

section Generic

variable {V D : Type} [DecidableEq V] [DecidableEq D] {o : NetOps V D} {N : TurnNet V D ℚ}
  {c : ℕ}

theorem ansQM_time (hc : o.TimeLe c) (x : V) (e : D) (L : SList D) :
    (ansQM o x e L).time ≤ (L.length + 1) * (3 * c + 2) := by
  induction L with
  | nil => simp [ansQM]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    have h1 := hc.head a
    have h2 := hc.eqV (o.head a).val x
    have h3 := hc.eqD e a
    simp only [ansQM, time_bind, time_ite, time_charge, List.length_cons]
    have e : (L.length + 1 + 1) * (3 * c + 2) = (L.length + 1) * (3 * c + 2) + (3 * c + 2) := by
      ring
    split_ifs <;> omega

theorem ansQ_wit (N : TurnNet V D ℚ) (L : SList D) (S : Finset V) (e : D) :
    Wit (ansQ N L S e) 1 1 := by
  induction L with
  | nil => exact (Wit.zero one_pos).mono (by omega)
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [ansQ]
    split_ifs
    · exact wit_sgnK σ
    · exact (Wit.zero one_pos).mono (by omega)
    · exact ih

theorem mansQM_time (hN : o.Computes N) (hc : o.TimeLe c) (F : Mix D) (x : V) (e : D)
    {nF ℓ DF BF : ℕ} (hDF : 0 < DF) (hn : F.length ≤ nF) (hw : ∀ p ∈ F, Wit p.1 DF BF)
    (hl : ∀ p ∈ F, p.2.length ≤ ℓ) :
    (mansQM o F x e).time ≤ nF * ((ℓ + 1) * (3 * c + 2) + (Nat.size BF + Nat.size DF + 3) ^ 2) +
      nF * (2 * (Nat.size (nF * BF) + Nat.size DF) + 1) ^ 2 := by
  have hW : ∀ p ∈ F, Wit ((do
      let s ← ansQM o x e p.2
      mulQ p.1 s : TimeM ℚ)).val DF BF := by
    intro p hp
    simp only [val_bind, ansQM_val hN, mulQ_val]
    have := (hw p hp).mul (ansQ_wit N p.2 {x} e)
    simpa using this
  have t1 := sumL_time_wit (fun p => (do
      let s ← ansQM o x e p.2
      mulQ p.1 s : TimeM ℚ)) F hDF hW
  have t2 : ∀ p ∈ F, ((do
      let s ← ansQM o x e p.2
      mulQ p.1 s : TimeM ℚ)).time ≤ (ℓ + 1) * (3 * c + 2) + (Nat.size BF + Nat.size DF + 3) ^ 2 := by
    intro p hp
    simp only [time_bind, mulQ_time, ansQM_val hN]
    have h1 := ansQM_time hc x e p.2
    have h2 : (p.2.length + 1) * (3 * c + 2) ≤ (ℓ + 1) * (3 * c + 2) :=
      Nat.mul_le_mul_right _ (by have := hl p hp; omega)
    have h3 := (hw p hp).sizeQ_le
    have h4 : sizeQ (ansQ N p.2 {x} e) ≤ 2 := by
      have := (ansQ_wit N p.2 {x} e).sizeQ_le; rw [size_one] at this; omega
    have h5 := Nat.pow_le_pow_left (show sizeQ p.1 + sizeQ (ansQ N p.2 {x} e) + 1 ≤
      Nat.size BF + Nat.size DF + 3 by omega) 2
    omega
  have t3 := sum_map_le_mul F _ _ t2
  have t4 : F.length * ((ℓ + 1) * (3 * c + 2) + (Nat.size BF + Nat.size DF + 3) ^ 2) ≤
      nF * ((ℓ + 1) * (3 * c + 2) + (Nat.size BF + Nat.size DF + 3) ^ 2) :=
    Nat.mul_le_mul_right _ hn
  have t5 : F.length * (2 * (Nat.size (F.length * BF) + Nat.size DF) + 1) ^ 2 ≤
      nF * (2 * (Nat.size (nF * BF) + Nat.size DF) + 1) ^ 2 := by
    have := size_mono (Nat.mul_le_mul_right BF hn)
    gcongr
  unfold mansQM
  omega

/-- The value of `mansQ` has the witness `(DF, nF BF)`. -/
theorem wit_mansQ (N : TurnNet V D ℚ) (F : Mix D) (S : Finset V) (e : D) {nF DF BF : ℕ}
    (hDF : 0 < DF) (hn : F.length ≤ nF) (hw : ∀ p ∈ F, Wit p.1 DF BF) :
    Wit (mansQ N F S e) DF (nF * BF) := by
  unfold mansQ
  have := Wit.list_sum hDF (l := F.map fun p => p.1 * ansQ N p.2 S e) (B := BF) fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    simpa using (hw p hp).mul (ansQ_wit N p.2 S e)
  refine this.mono ?_
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ hn

end Generic

theorem clipM_time (d : ℕ) (r : ℚ) : (clipM d r).time ≤ 6 * (sizeQ r + 4 * d + 23) ^ 2 := by
  have hd : sizeQ (d : ℚ) ≤ d + 1 := by rw [sizeQ_natCast]; have := size_le_self d; omega
  have hinv : sizeQ (1 / (d : ℚ)) ≤ d + 3 := by
    have := sizeQ_div_le 1 (d : ℚ); rw [sizeQ_one] at this; omega
  have hlo : sizeQ (1 - 1 / (d : ℚ)) ≤ 2 * d + 11 := by
    have := sizeQ_sub_le 1 (1 / (d : ℚ)); rw [sizeQ_one] at this; omega
  have hhi : sizeQ (1 + 1 / (d : ℚ)) ≤ 2 * d + 11 := by
    have := sizeQ_add_le 1 (1 / (d : ℚ)); rw [sizeQ_one] at this; omega
  simp only [clipM, time_bind, castQ, time_charge, val_charge, divQ_time, divQ_val, subQ_time,
    subQ_val, addQ_time, addQ_val, leQ_time, leQ_val, time_pure, sizeQ_one]
  set R := sizeQ r + 4 * d + 23 with hR
  have k1 : (2 + sizeQ (d : ℚ) + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k2 : (2 + sizeQ (1 / (d : ℚ)) + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k3 : (sizeQ (1 + 1 / (d : ℚ)) + sizeQ r + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k5 : (sizeQ (1 - 1 / (d : ℚ)) + sizeQ (1 + 1 / (d : ℚ)) + 1) ^ 2 ≤ R ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have k5' : (sizeQ (1 - 1 / (d : ℚ)) + sizeQ r + 1) ^ 2 ≤ R ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have k6 : sizeN d + 1 ≤ R ^ 2 := by
    have := size_le_self d
    have : R ≤ R ^ 2 := by nlinarith
    unfold sizeN; omega
  by_cases hb : (1 + 1 / (d : ℚ) ≤ r)
  · simp only [hb, decide_true, if_true]; omega
  · simp only [hb, decide_false, Bool.false_eq_true, if_false]; omega

theorem sizeQ_clip_le (d : ℕ) (r : ℚ) : sizeQ (clip d r) ≤ sizeQ r + 2 * d + 11 := by
  have hlo : sizeQ (1 - 1 / (d : ℚ)) ≤ 2 * d + 11 := by
    have h1 := sizeQ_sub_le 1 (1 / (d : ℚ))
    have h2 := sizeQ_div_le 1 (d : ℚ)
    rw [sizeQ_natCast] at h2
    have := size_le_self d
    rw [sizeQ_one] at h1 h2; omega
  have hhi : sizeQ (1 + 1 / (d : ℚ)) ≤ 2 * d + 11 := by
    have h1 := sizeQ_add_le 1 (1 / (d : ℚ))
    have h2 := sizeQ_div_le 1 (d : ℚ)
    rw [sizeQ_natCast] at h2
    have := size_le_self d
    rw [sizeQ_one] at h1 h2; omega
  unfold clip
  rcases le_total (1 - 1 / (d : ℚ)) (min (1 + 1 / (d : ℚ)) r) with h | h
  · rw [max_eq_right h]
    rcases le_total (1 + 1 / (d : ℚ)) r with h' | h'
    · rw [min_eq_left h']; omega
    · rw [min_eq_right h']; omega
  · rw [max_eq_left h]; omega

theorem sizeQ_prod_le (l : List ℚ) {S : ℕ} (h : ∀ a ∈ l, sizeQ a ≤ S) :
    sizeQ l.prod ≤ l.length * S + 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons]
    have h1 := sizeQ_mul_le a l.prod
    have h2 := h a List.mem_cons_self
    have h3 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    nlinarith

theorem prodM_time (l : List ℚ) {S : ℕ} (h : ∀ a ∈ l, sizeQ a ≤ S) :
    (prodM l).time ≤ l.length * ((l.length + 1) * S + 3) ^ 2 := by
  induction l with
  | nil => simp [prodM]
  | cons a l ih =>
    have h2 := h a List.mem_cons_self
    have h3 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have h4 := sizeQ_prod_le l fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [prodM, time_bind, mulQ_time, prodM_val, List.length_cons]
    have k1 : (sizeQ a + sizeQ l.prod + 1) ^ 2 ≤ ((l.length + 1 + 1) * S + 3) ^ 2 :=
      Nat.pow_le_pow_left (by nlinarith) 2
    have k2 : l.length * ((l.length + 1) * S + 3) ^ 2 ≤
        l.length * ((l.length + 1 + 1) * S + 3) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) 2)
    nlinarith

/-! ## The input-dependent witnesses -/

variable {n m Δ : ℕ}

/-- The product of the denominators of the edge parameters (a common denominator of all dart
factors `r_f`). -/
def tDen (G : QMultigraph (Fin n) (Fin m)) : ℕ := ∏ e, (G.t e).den

theorem tDen_pos (G : QMultigraph (Fin n) (Fin m)) : 0 < tDen G :=
  Finset.prod_pos fun e _ => (G.t e).den_pos

theorem rDen_dvd_tDen (G : QMultigraph (Fin n) (Fin m)) (f : XDart (Fin n) (Fin m) Δ) :
    rDen G f ∣ tDen G := by
  obtain ⟨p | e, σ⟩ := f
  · exact one_dvd _
  · exact Finset.dvd_prod_of_mem (fun e => (G.t e).den) (Finset.mem_univ e)

/-- **The uniform witness of the dart factors.** -/
theorem wit_r_tDen (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) (k : Fin m) (f : XDart (Fin n) (Fin m) Δ) :
    Wit ((rawNet G ok k).r f) (tDen G) (tDen G) := by
  have h := (rawNet_wit_r G ok hΔ ht k f).dvd (rDen_dvd_tDen G f) (tDen_pos G)
  rwa [Nat.mul_div_cancel' (rDen_dvd_tDen G f)] at h

/-! ## One insertion -/

/-- The price of one oracle call of the run. -/
def cRun (n m Δ T : ℕ) : ℕ := netCost (wordW n m Δ) T

/-- The bound of the stored table of one insertion. -/
def tableBd (n m Δ T M J P : ℕ) : ℕ :=
  (n * Δ - 1) * (2 * sizeN (n * Δ) + 1 + levelCost (dartCount n m Δ) (cRun n m Δ T)
    (Nat.factorial (Δ - 1)) M (Δ - 1) J (n * Δ) P (n * Δ)) +
    (2 * sizeN (n * Δ) + 1) + topCost (dartCount n m Δ) (cRun n m Δ T) P

/-- The size budget of the answer `[F̂_{b₀}({x})]_{c₀}`. -/
def ansZ (n m Δ M P : ℕ) : ℕ :=
  Nat.size (((Δ - 1) * M + 2) * fNum (dartCount n m Δ) M (Nat.factorial (Δ - 1)) P) +
    Nat.size (fDen (Nat.factorial (Δ - 1)) M P)

/-- The bound of the answer of the level-`1` mixture. -/
def mansBd (n m Δ T M P : ℕ) : ℕ :=
  ((Δ - 1) * M + 2) * ((n * Δ + 1) * (3 * cRun n m Δ T + 2) +
    (Nat.size (fNum (dartCount n m Δ) M (Nat.factorial (Δ - 1)) P) +
      Nat.size (fDen (Nat.factorial (Δ - 1)) M P) + 3) ^ 2) +
  ((Δ - 1) * M + 2) * (2 * ansZ n m Δ M P + 1) ^ 2

/-- **The bound of one insertion.** -/
def insCost (n m Δ T M J P : ℕ) : ℕ :=
  m + (sizeN (n * Δ) + 2) + tableBd n m Δ T M J P +
    (dartCount n m Δ * (cRun n m Δ T + 1) + 1) + cRun n m Δ T + mansBd n m Δ T M P +
    (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 1) ^ 2 +
    (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P + 3) ^ 2

/-- The size bound of one estimate `R̂_k`. -/
def insZ (n m Δ M P : ℕ) : ℕ := 2 * (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M P) + 5

variable (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ ht

/-- The level-`1` mixture `F̂_{b₀}` of the run: its size, weights and lists. -/
theorem run_F_props {M : ℕ} (hM : 1 ≤ M) (J : ℕ) (k : Fin m) :
    let F := tblF (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k) M J
      (dartList n m Δ) 1 (insDep G (by omega) k)
    F.length ≤ (Δ - 1) * M + 2 ∧
      (∀ p ∈ F, Wit p.1 (fDen (Nat.factorial (Δ - 1)) M (tDen G))
        (fNum (dartCount n m Δ) M (Nat.factorial (Δ - 1)) (tDen G))) ∧
      (∀ p ∈ F, p.2.length ≤ n * Δ) := by
  intro F
  refine ⟨length_tblF_le_KM (rawNet_departures_le G ok hΔ ht k) _ _ hM J (fun b => mem_dartList b)
    1 _, fun p hp => ?_, fun p hp => ?_⟩
  · have := wit_tblF (rawNet_netBits G ok (by omega) k) (wit_r_tDen G ok hΔ ht k) _ _ hM J
      (dartList n m Δ) 1 _ p hp
    rwa [length_dartList] at this
  · have := length_le_card_tblF (rawNet G ok k) _ _ M J (dartList n m Δ) 1 _ p hp
    simpa using this

/-- **Time of one insertion.** -/
theorem insHatM_time {T : ℕ} (hT : ∀ e, sizeQ (G.t e) ≤ T) {M : ℕ} (hM : 1 ≤ M) (J : ℕ)
    (k : Fin m) :
    (insHatM G ok (by omega) M J (dartList n m Δ) (n * Δ) k).time ≤
      insCost n m Δ T M J (tDen G) := by
  have hn : 1 ≤ n := (G.fst k).pos
  have hN := rawOps_computes ok k
  have hc := rawOps_timeLe ok k hT
  have hB := rawNet_netBits G ok (show 2 ≤ Δ by omega) k
  have hr := wit_r_tDen G ok hΔ ht k
  have hK := rawNet_departures_le G ok hΔ ht k
  have hnV : n * Δ = Fintype.card (Fin n × Fin Δ) := by simp
  -- the table
  have tT := tblAuxM_time hN hc hB (nodup_dartList n m Δ) mem_dartList hnV (insPort G (by omega) k)
    (insDep G (by omega) k) (J := J) hM hK (le_of_eq hnV.symm) hr (tDen_pos G) (n * Δ - 1) 1
    (by nlinarith) (by omega)
  rw [length_dartList] at tT
  have vT := tblAuxM_val hN (nodup_dartList n m Δ) mem_dartList hnV (insPort G (by omega) k)
    (insDep G (by omega) k) M J (n * Δ - 1) 1 (by omega)
  -- the lookup
  have tF := fetchM_time_le hc.eqD [] (tblAuxM (rawOps ok k) (n * Δ) (insPort G (by omega) k)
    (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val (insDep G (by omega) k)
  rw [vT, length_tblStored', length_dartList] at tF
  have vF : (fetchM (rawOps ok k).eqD [] (tblAuxM (rawOps ok k) (n * Δ) (insPort G (by omega) k)
      (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val
        (insDep G (by omega) k)).val =
      tblF (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k) M J
        (dartList n m Δ) 1 (insDep G (by omega) k) := by
    rw [fetchM_val hN.eqD, vT, fetch_tblStored _ _ _ _ _ (fun b => mem_dartList b)]
  obtain ⟨hFn, hFw, hFl⟩ := run_F_props G ok hΔ ht hM J k
  have hDF : 0 < fDen (Nat.factorial (Δ - 1)) M (tDen G) := by
    unfold fDen; have := tDen_pos G; have := Nat.factorial_pos (Δ - 1); positivity
  -- the answer
  have tA := mansQM_time hN hc (tblF (rawNet G ok k) (insPort G (by omega) k)
    (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
    (insPort G (by omega) k) (insArr k) hDF hFn hFw hFl
  have vA := mansQM_val hN (tblF (rawNet G ok k) (insPort G (by omega) k)
    (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
    (insPort G (by omega) k) (insArr k)
  have wA := wit_mansQ (rawNet G ok k) _ {insPort G (by omega) k} (insArr k) hDF hFn hFw
  have sA := wA.sizeQ_le
  have sQ := (hB.wit_Q (insArr k) (insDep G (by omega) k)).sizeQ_le
  have tQ := hc.Q (insArr k) (insDep G (by omega) k)
  have sQA := sizeQ_mul_le ((rawNet G ok k).Q (insArr k) (insDep G (by omega) k))
    (mansQ (rawNet G ok k) (tblF (rawNet G ok k) (insPort G (by omega) k)
      (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
      {insPort G (by omega) k} (insArr k))
  have hk : (k : ℕ) + 1 ≤ m := k.isLt
  have hsub : sizeN (n * Δ) + sizeN 1 + 1 ≤ sizeN (n * Δ) + 2 := by
    have : sizeN 1 = 1 := size_one; omega
  simp only [insHatM, time_bind, readF, time_charge, val_charge, subN, mulQ_time, addQ_time,
    mulQ_val]
  change (k : ℕ) + 1 + (sizeN (n * Δ) + sizeN 1 + 1 +
    ((tblAuxM (rawOps ok k) (n * Δ) (insPort G (by omega) k) (insDep G (by omega) k) M J
      (dartList n m Δ) (n * Δ - 1) 1).time +
    ((fetchM (rawOps ok k).eqD [] (tblAuxM (rawOps ok k) (n * Δ) (insPort G (by omega) k)
      (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val
        (insDep G (by omega) k)).time +
    (((rawOps ok k).Q (insArr k) (insDep G (by omega) k)).time +
    ((mansQM (rawOps ok k) (fetchM (rawOps ok k).eqD [] (tblAuxM (rawOps ok k) (n * Δ)
      (insPort G (by omega) k) (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val
        (insDep G (by omega) k)).val (insPort G (by omega) k) (insArr k)).time +
    ((sizeQ ((rawOps ok k).Q (insArr k) (insDep G (by omega) k)).val +
      sizeQ (mansQM (rawOps ok k) (fetchM (rawOps ok k).eqD [] (tblAuxM (rawOps ok k) (n * Δ)
      (insPort G (by omega) k) (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val
        (insDep G (by omega) k)).val (insPort G (by omega) k) (insArr k)).val + 1) ^ 2 +
    (sizeQ 1 + sizeQ (((rawOps ok k).Q (insArr k) (insDep G (by omega) k)).val *
      (mansQM (rawOps ok k) (fetchM (rawOps ok k).eqD [] (tblAuxM (rawOps ok k) (n * Δ)
      (insPort G (by omega) k) (insDep G (by omega) k) M J (dartList n m Δ) (n * Δ - 1) 1).val
        (insDep G (by omega) k)).val (insPort G (by omega) k) (insArr k)).val) + 1) ^ 2)))))) ≤ _
  rw [vF, vA, hN.Q, vT]
  have k1 : (sizeQ ((rawNet G ok k).Q (insArr k) (insDep G (by omega) k)) +
      sizeQ (mansQ (rawNet G ok k) (tblF (rawNet G ok k) (insPort G (by omega) k)
        (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
        {insPort G (by omega) k} (insArr k)) + 1) ^ 2 ≤
      (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M (tDen G) + 1) ^ 2 := by
    refine Nat.pow_le_pow_left ?_ 2
    unfold ansZ
    omega
  have k2 : (sizeQ 1 + sizeQ ((rawNet G ok k).Q (insArr k) (insDep G (by omega) k) *
      mansQ (rawNet G ok k) (tblF (rawNet G ok k) (insPort G (by omega) k)
        (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
        {insPort G (by omega) k} (insArr k)) + 1) ^ 2 ≤
      (2 * Nat.size (Nat.factorial (Δ - 1)) + ansZ n m Δ M (tDen G) + 3) ^ 2 := by
    refine Nat.pow_le_pow_left ?_ 2
    rw [sizeQ_one]
    unfold ansZ
    omega
  unfold insCost tableBd mansBd cRun
  unfold ansZ at k1 k2 ⊢
  omega

/-- **The size of one estimate** `R̂_k`. -/
theorem sizeQ_insHat_le {M : ℕ} (hM : 1 ≤ M) (J : ℕ) (k : Fin m) :
    sizeQ (insHat G ok (by omega) M J k) ≤ insZ n m Δ M (tDen G) := by
  obtain ⟨hFn, hFw, -⟩ := run_F_props G ok hΔ ht hM J k
  have hDF : 0 < fDen (Nat.factorial (Δ - 1)) M (tDen G) := by
    unfold fDen; have := tDen_pos G; have := Nat.factorial_pos (Δ - 1); positivity
  have hB := rawNet_netBits G ok (show 2 ≤ Δ by omega) k
  have wA := wit_mansQ (rawNet G ok k) _ {insPort G (by omega) k} (insArr k) hDF hFn hFw
  have sA := wA.sizeQ_le
  have sQ := (hB.wit_Q (insArr k) (insDep G (by omega) k)).sizeQ_le
  unfold insHat
  rw [fetch_tblStored _ _ _ _ _ (fun b => mem_dartList b)]
  have h1 := sizeQ_add_le 1 ((rawNet G ok k).Q (insArr k) (insDep G (by omega) k) *
    mansQ (rawNet G ok k) (tblF (rawNet G ok k) (insPort G (by omega) k)
      (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
      {insPort G (by omega) k} (insArr k))
  have h2 := sizeQ_mul_le ((rawNet G ok k).Q (insArr k) (insDep G (by omega) k))
    (mansQ (rawNet G ok k) (tblF (rawNet G ok k) (insPort G (by omega) k)
      (insDep G (by omega) k) M J (dartList n m Δ) 1 (insDep G (by omega) k))
      {insPort G (by omega) k} (insArr k))
  rw [sizeQ_one] at h1
  unfold insZ ansZ
  omega


/-! ## The whole run -/

omit hΔ ht

/-- The bound of the parameter computation (`paramsM_time`). -/
def paramsBd (n m Δ : ℕ) (ε : ℚ) : ℕ :=
  22 * (2 * sizeN (parBig n m Δ ε) + 1) ^ 2 + 3 * (sizeN (errDen n m Δ) + sizeQ ε + 2) ^ 2 +
    Δ * ((Δ + 1) * sizeN (kPar n m Δ ε) + 2) ^ 2 +
    (Nat.log 2 (kPar n m Δ ε) + 1) * (3 * (sizeN (kPar n m Δ ε) + 3) ^ 2)

/-- **The bound of the run on valid input.** -/
def runCost (n m Δ T : ℕ) (ε : ℚ) (P : ℕ) : ℕ :=
  paramsBd n m Δ ε + 30 * (n + m + Δ + 2) ^ 2 + (sizeN n + sizeN Δ + 1) ^ 2 + (sizeN Δ + 2) +
    (m + 1) * (sizeN m + 2) +
    (m * (insCost n m Δ T (Mpar n m Δ ε) (Jpar n m Δ ε) P +
      6 * (insZ n m Δ (Mpar n m Δ ε) P + 4 * (Δ - 1) + 23) ^ 2) + m + 1) +
    m * ((m + 1) * (insZ n m Δ (Mpar n m Δ ε) P + 2 * (Δ - 1) + 11) + 3) ^ 2

/-- The bound of the input check (`validM_time_le`). -/
def checkCost (n m Δ : ℕ) : ℕ :=
  2 * wordW n m Δ * (30 * wordW n m Δ ^ 2 + 3 * wordW n m Δ + 2) + 4 * wordW n m Δ + 4

/-- **The bound of the algorithm** (input check plus the run). -/
def isingCost (n m Δ T : ℕ) (ε : ℚ) (P : ℕ) : ℕ := checkCost n m Δ + runCost n m Δ T ε P

include hΔ ht in
/-- **Time of the run on valid input.** -/
theorem runM_time {T : ℕ} (hT : ∀ e, sizeQ (G.t e) ≤ T) {ε : ℚ} (hε : 0 < ε) :
    (runM G ok hΔ ε).time ≤ runCost n m Δ T ε (tDen G) := by
  have hv : (paramsM n m Δ ε).val = (Mpar n m Δ ε, Jpar n m Δ ε) := paramsM_val n m Δ ε
  have hds : (dartListM n m Δ).val = dartList n m Δ := dartListM_val n m Δ
  have tP := paramsM_time n m Δ ε
  have tD := dartListM_time n m Δ
  have hsΔ : sizeN (Δ - 1) ≤ sizeN Δ := size_mono (Nat.sub_le Δ 1)
  -- one insertion with clipping
  have tK : ∀ k : Fin m, ((do
      let r ← insHatM G ok (by omega) (paramsM n m Δ ε).val.1 (paramsM n m Δ ε).val.2
        (dartListM n m Δ).val (n * Δ) k
      clipM (Δ - 1) r : TimeM ℚ)).time ≤
      insCost n m Δ T (Mpar n m Δ ε) (Jpar n m Δ ε) (tDen G) +
        6 * (insZ n m Δ (Mpar n m Δ ε) (tDen G) + 4 * (Δ - 1) + 23) ^ 2 := by
    intro k
    have hn : 1 ≤ n := (G.fst k).pos
    have hM := Mpar_pos (m := m) hn hΔ hε
    rw [hv, hds]
    simp only [time_bind]
    have t1 := insHatM_time G ok hΔ ht hT hM (Jpar n m Δ ε) k
    have t2 := clipM_time (Δ - 1) (insHatM G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε)
      (dartList n m Δ) (n * Δ) k).val
    rw [insHatM_val] at t2
    rw [insHatM_val]
    have s1 := sizeQ_insHat_le G ok hΔ ht hM (Jpar n m Δ ε) k
    have t3 : 6 * (sizeQ (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k) +
        4 * (Δ - 1) + 23) ^ 2 ≤ 6 * (insZ n m Δ (Mpar n m Δ ε) (tDen G) + 4 * (Δ - 1) + 23) ^ 2 :=
      Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)
    omega
  -- the list of clipped estimates
  have hrs : (mapL (fun k => (do
      let r ← insHatM G ok (by omega) (paramsM n m Δ ε).val.1 (paramsM n m Δ ε).val.2
        (dartListM n m Δ).val (n * Δ) k
      clipM (Δ - 1) r : TimeM ℚ)) (List.finRange m)).val =
      (List.finRange m).map fun k =>
        clip (Δ - 1) (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k) := by
    simp only [mapL_val, val_bind, hv, hds, insHatM_val, clipM_val]
  have tmap := mapL_time (fun k => (do
      let r ← insHatM G ok (by omega) (paramsM n m Δ ε).val.1 (paramsM n m Δ ε).val.2
        (dartListM n m Δ).val (n * Δ) k
      clipM (Δ - 1) r : TimeM ℚ)) (List.finRange m)
  have tsum := sum_map_le_mul (List.finRange m) _ _ fun k _ => tK k
  rw [List.length_finRange] at tmap tsum
  -- the product
  have tprod := prodM_time ((List.finRange m).map fun k =>
      clip (Δ - 1) (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k))
    (S := insZ n m Δ (Mpar n m Δ ε) (tDen G) + 2 * (Δ - 1) + 11) (by
      intro a ha
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      have hn : 1 ≤ n := (G.fst k).pos
      have hM := Mpar_pos (m := m) hn hΔ hε
      have s1 := sizeQ_insHat_le G ok hΔ ht hM (Jpar n m Δ ε) k
      have s2 := sizeQ_clip_le (Δ - 1) (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k)
      omega)
  simp only [List.length_map, List.length_finRange] at tprod
  unfold runM
  simp only [time_bind, mulN, subN, finRangeM, time_charge, val_charge]
  rw [hrs]
  unfold runCost
  have hs1 : sizeN 1 = 1 := size_one
  unfold paramsBd
  omega

include ok in
/-- **Time of the Ising algorithm** (parametric form): for `3 ≤ Δ`, maximum degree at most `Δ`,
`|t_e| ≤ 1/(Δ−1)` and `0 < ε`, the mirror `isingAlgM` costs at most `isingCost`. -/
theorem isingAlgM_time_le (hΔ : 3 ≤ Δ) (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) {T : ℕ}
    (hT : ∀ e, sizeQ (G.t e) ≤ T) {ε : ℚ} (hε : 0 < ε) :
    (isingAlgM G Δ ε).time ≤ isingCost n m Δ T ε (tDen G) := by
  have hb : (certify (validM G Δ) (P := fun b => b = decide (3 ≤ Δ ∧ G.Fits Δ))
      (validM_val G Δ)).val.1 = true := by
    simp only [val_certify, validM_val, decide_eq_true_eq]; exact ⟨hΔ, ok⟩
  have tV := validM_time_le G Δ
  have tR := runM_time G ok hΔ ht hT hε
  unfold isingAlgM
  simp only [time_bind, time_certify]
  rw [dif_pos hb]
  unfold isingCost checkCost
  omega

end IsingRun

end CriticalCounting.Walks.Cost
