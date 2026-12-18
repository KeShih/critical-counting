import CriticalCounting.Walks.Prop31.Word.ShortP
import CriticalCounting.Walks.Prop31.Word.Second

/-!
# Walks Prop 3.1, lane L13: visits of the added word to the outer prior (B4.2.8, visit counts)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 792–795):

> For visits to `D_p` the expected remaining number from any raw prefix is bounded by `b(D_p)`
> before internal failure. Markov restarts thus give at most `P` such visits except on mass
> `e^{−cL⁴}`.

Blueprint B4.2.8(ii). On L11's raw word space `wordFilt d L`, the raw walk of the fresh word from
its start dart `σ₀` is *alive* at `t` while every site so far is present and not erased by the walk
itself (`aliveW`, residual `W_t = S_w ∖ D_{<t}`); `cV t` counts a visit of an alive site to the set
`A`. The potential `Ψ_t = Σ_{z ∈ A ∩ W_t} G_{W_t}(a_t, z)` satisfies `c_t + E[Ψ_{t+1} | ℱ_t] ≤ Ψ_t`
(`green_step` with its indicator term, slot averaging under `PortInj`), so the predicted remaining
number of visits is at most `Ψ_t ≤ b_{S_*}(A)`: this is the `hrem` input of L11's `khas_tail`.

## Main statements
* `slot_sum_le`: averaging over the `d` slots is at most the sum over the neighbours (`PortInj`).
* `psi_step`: the potential inequality at one departure.
* `sum_rem_le_psi`: `Σ_χ g·rem_t ≤ Σ_χ g·Ψ_t` for `ℱ_t`-measurable `g ≥ 0`.
* **`visits_tail`**: `P_raw(Σ_{t<L} c_t > 2kM) ≤ 2^{−k}` when `b_{S_*}(A) ≤ M`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt CriticalCounting.Walks.Prop31.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- Averaging a nonnegative function over the slot neighbours is at most `d⁻¹` times the sum over
all neighbours (`PortInj`: distinct slots have distinct neighbours). -/
lemma slot_sum_le (hinj : PortInj P) (β : Dart V d) (g : V → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ k : Fin d, (d : ℝ)⁻¹ * (match slotNb P β k with | none => 0 | some u => g u) ≤
      ∑ u ∈ G.neighborFinset β.1, (d : ℝ)⁻¹ * g u := by
  classical
  set T := (univ : Finset (Fin d)).filter fun k => (slotNb P β k).isSome
  set nb : Fin d → V := fun k => (slotNb P β k).getD β.1
  have hinjT : Set.InjOn nb T := by
    intro k hk k' hk' h
    simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.1 hk'
    simp only [nb, hz, hz', Option.getD_some] at h
    subst h
    exact Fin.succAbove_right_injective (hinj _ _ _ _ hz hz')
  have himg : T.image nb ⊆ G.neighborFinset β.1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
    simp only [T, mem_filter, mem_univ, true_and] at hk
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hk
    simp only [nb, hz, Option.getD_some]
    exact (SimpleGraph.mem_neighborFinset _ _ _).2 ((P.adj_iff _ _).2 ⟨_, hz⟩)
  calc ∑ k : Fin d, (d : ℝ)⁻¹ * (match slotNb P β k with | none => 0 | some u => g u)
      = ∑ k ∈ T, (d : ℝ)⁻¹ * g (nb k) := by
        rw [sum_filter]
        refine sum_congr rfl fun k _ => ?_
        rcases h : slotNb P β k with _ | z <;> simp [h, nb]
    _ = ∑ z ∈ T.image nb, (d : ℝ)⁻¹ * g z := (sum_image (f := fun z => (d : ℝ)⁻¹ * g z) hinjT).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg fun z _ _ => mul_nonneg (by positivity) (hg z)

/-! ### The raw walk of the fresh word and its potential -/

section Walk

variable (Sw A : Finset V) (σ₀ : Dart V d) {L : ℕ}

/-- The raw walk is alive through `t`: every site so far is present and not erased by the walk. -/
def aliveW (χ : Word d L) (t : ℕ) : Prop :=
  ∀ t' ≤ t, ∃ y, wPiv P σ₀ χ t' = some y ∧ y ∈ Sw \ emit P σ₀ χ t'

/-- A visit to `A` at departure `t` of the alive walk. -/
def cV (χ : Word d L) (t : ℕ) : ℝ := by
  classical exact if t < L ∧ aliveW P Sw σ₀ χ t ∧ ∃ y, wPiv P σ₀ χ t = some y ∧ y ∈ A then 1 else 0

/-- The potential `Ψ_t = Σ_{z ∈ A ∩ W_t} G_{W_t}(a_t, z)` (`0` once the walk has died). -/
def psiV (χ : Word d L) (t : ℕ) : ℝ := by
  classical exact if aliveW P Sw σ₀ χ t then
    ∑ z ∈ A.filter (· ∈ Sw \ emit P σ₀ χ t), phi0 G d z (wDart P σ₀ χ t) (Sw \ emit P σ₀ χ t) else 0

/-- The potential after the letter `k`, from the data of departure `t`. -/
def psiK (χ : Word d L) (t : ℕ) (k : Fin d) : ℝ := by
  classical exact
    if aliveW P Sw σ₀ χ t ∧ ∃ y, (nstep P (wDart P σ₀ χ t) k).map Prod.fst = some y ∧
        y ∈ (Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) k then
      ∑ z ∈ A.filter (· ∈ (Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) k),
        phi0 G d z (nstep P (wDart P σ₀ χ t) k) ((Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) k)
    else 0

lemma cV_nonneg (χ : Word d L) (t : ℕ) : 0 ≤ cV P Sw A σ₀ χ t := by
  unfold cV; split_ifs <;> norm_num

lemma psiV_nonneg (χ : Word d L) (t : ℕ) : 0 ≤ psiV P Sw A σ₀ χ t := by
  unfold psiV; split_ifs
  · exact sum_nonneg fun z _ => phi0_nonneg _ _ _
  · exact le_rfl

lemma psiK_nonneg (χ : Word d L) (t : ℕ) (k : Fin d) : 0 ≤ psiK P Sw A σ₀ χ t k := by
  unfold psiK; split_ifs
  · exact sum_nonneg fun z _ => phi0_nonneg _ _ _
  · exact le_rfl

lemma aliveW_succ (χ : Word d L) {t : ℕ} (ht : t < L) :
    aliveW P Sw σ₀ χ (t + 1) ↔ aliveW P Sw σ₀ χ t ∧
      ∃ y, (nstep P (wDart P σ₀ χ t) (χ ⟨t, ht⟩)).map Prod.fst = some y ∧
        y ∈ (Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) (χ ⟨t, ht⟩) := by
  have hw : wPiv P σ₀ χ (t + 1) = (nstep P (wDart P σ₀ χ t) (χ ⟨t, ht⟩)).map Prod.fst := by
    simp only [wPiv, wDart, drt_succ P _ χ ht]
  have he : Sw \ emit P σ₀ χ (t + 1) = (Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) (χ ⟨t, ht⟩) := by
    simp only [emit, erUp_succ, sdiff_union', stepEr_of_lt P _ χ ht]
  constructor
  · intro h
    refine ⟨fun t' ht' => h t' (by omega), ?_⟩
    obtain ⟨y, hy, hyW⟩ := h (t + 1) le_rfl
    exact ⟨y, hw ▸ hy, he ▸ hyW⟩
  · rintro ⟨h, y, hy, hyW⟩ t' ht'
    rcases Nat.lt_or_ge t' (t + 1) with h' | h'
    · exact h t' (by omega)
    · rw [show t' = t + 1 by omega]; exact ⟨y, hw ▸ hy, he ▸ hyW⟩

lemma psiV_succ (χ : Word d L) {t : ℕ} (ht : t < L) :
    psiV P Sw A σ₀ χ (t + 1) = psiK P Sw A σ₀ χ t (χ ⟨t, ht⟩) := by
  classical
  have hd : wDart P σ₀ χ (t + 1) = nstep P (wDart P σ₀ χ t) (χ ⟨t, ht⟩) := by
    simp only [wDart, drt_succ P _ χ ht]
  have he : Sw \ emit P σ₀ χ (t + 1) = (Sw \ emit P σ₀ χ t) \ erO P (wDart P σ₀ χ t) (χ ⟨t, ht⟩) := by
    simp only [emit, erUp_succ, sdiff_union', stepEr_of_lt P _ χ ht]
  unfold psiV psiK
  rw [show aliveW P Sw σ₀ χ (t + 1) = _ from propext (aliveW_succ P Sw σ₀ χ ht), hd, he]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- **The potential inequality** at one departure: `c_t + d⁻¹ Σ_k Ψ_{t+1}(k) ≤ Ψ_t`. -/
lemma psi_step (hinj : PortInj P) (hd : 0 < d) (χ : Word d L) (t : ℕ) :
    cV P Sw A σ₀ χ t + ∑ k : Fin d, (d : ℝ)⁻¹ * psiK P Sw A σ₀ χ t k ≤ psiV P Sw A σ₀ χ t := by
  classical
  by_cases hal : aliveW P Sw σ₀ χ t
  · obtain ⟨y, hy, hyW⟩ := hal t le_rfl
    rcases hβ : wDart P σ₀ χ t with _ | β
    · simp [wPiv, hβ] at hy
    have hyb : β.1 = y := by simpa [wPiv, hβ] using hy
    set W := Sw \ emit P σ₀ χ t
    set g : V → ℝ := fun u => ∑ z ∈ A.filter (· ∈ W),
      HardCore.Walk.green (Geom.onSet G (W.erase y)) d u z
    have hg0 : ∀ u, 0 ≤ g u := fun u => sum_nonneg fun _ _ => HardCore.Walk.green_nonneg _ _
    -- each continuation potential is bounded by the potential from the neighbour in `W ∖ y`
    have hK : ∀ k, psiK P Sw A σ₀ χ t k ≤ match slotNb P β k with | none => 0 | some u => g u := by
      intro k
      unfold psiK
      rw [hβ]
      split_ifs with h
      · obtain ⟨-, u, hu, -⟩ := h
        simp only [nstep, Sample.nom, slotNb] at hu ⊢
        rcases hn : P.nbr β.1 (β.2.succAbove k) with _ | u'
        · rw [hn] at hu; simp at hu
        · simp only [Option.map_some, phi0]
          refine (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ =>
            HardCore.Walk.green_nonneg _ _).trans (sum_le_sum fun z _ =>
              Geom.green_onSet_anti (fun x hx => ?_) _ _)
          · simp only [mem_filter, mem_sdiff] at hz ⊢
            exact ⟨hz.1, mem_sdiff.2 hz.2.1⟩
          · simp only [erO, mem_sdiff] at hx
            refine mem_erase.2 ⟨fun h' => hx.2 ?_, mem_sdiff.2 hx.1⟩
            rw [h', ← hyb]; exact mem_er_self P β k
      · rcases slotNb P β k with _ | u <;> simp [hg0]
    have h1 := (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK k)
      (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)).trans (slot_sum_le P hinj β g hg0)
    -- green_step at every `z ∈ A ∩ W`
    have hstep : ∀ z ∈ A.filter (· ∈ W), (if y = z then (1 : ℝ) else 0) +
        ∑ u ∈ G.neighborFinset y, (d : ℝ)⁻¹ * HardCore.Walk.green (Geom.onSet G (W.erase y)) d u z ≤
        HardCore.Walk.green (Geom.onSet G W) d y z := fun z hz =>
      green_step hd W hyW (mem_filter.1 hz).2
    have h2 := sum_le_sum hstep
    rw [sum_add_distrib, sum_comm] at h2
    have hcv : cV P Sw A σ₀ χ t ≤ ∑ z ∈ A.filter (· ∈ W), (if y = z then (1 : ℝ) else 0) := by
      unfold cV
      split_ifs with hc
      · obtain ⟨-, -, y', hy', hyA⟩ := hc
        rw [hy] at hy'; cases hy'
        rw [sum_ite_eq]; simp [hyA, hyW]
      · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hpsi : psiV P Sw A σ₀ χ t = ∑ z ∈ A.filter (· ∈ W),
        HardCore.Walk.green (Geom.onSet G W) d y z := by
      unfold psiV; rw [if_pos hal, hβ]; simp only [phi0, hyb]; rfl
    rw [hpsi]
    have h3 : ∑ u ∈ G.neighborFinset β.1, (d : ℝ)⁻¹ * g u = ∑ u ∈ G.neighborFinset y,
        ∑ z ∈ A.filter (· ∈ W), (d : ℝ)⁻¹ * HardCore.Walk.green (Geom.onSet G (W.erase y)) d u z := by
      rw [hyb]; simp only [g, mul_sum]
    linarith
  · have h0 : ∀ k, psiK P Sw A σ₀ χ t k = 0 := fun k => by
      unfold psiK; rw [if_neg (fun h => hal h.1)]
    have hc : cV P Sw A σ₀ χ t = 0 := by unfold cV; rw [if_neg (fun h => hal h.2.1)]
    simp [h0, hc, psiV_nonneg]

lemma aliveW_congr {χ χ' : Word d L} {t : ℕ} (h : ∀ i : Fin L, (i : ℕ) < t → χ i = χ' i) :
    aliveW P Sw σ₀ χ t ↔ aliveW P Sw σ₀ χ' t := by
  by_cases ht : t ≤ L
  · have hc : ∀ t' ≤ t, wPiv P σ₀ χ t' = wPiv P σ₀ χ' t' ∧ emit P σ₀ χ t' = emit P σ₀ χ' t' :=
      fun t' ht' => ⟨wPiv_congr P σ₀ (by omega) fun i hi => h i (by omega),
        emit_congr P σ₀ (by omega) fun i hi => h i (by omega)⟩
    unfold aliveW
    exact forall₂_congr fun t' ht' => by rw [(hc t' ht').1, (hc t' ht').2]
  · have : χ = χ' := funext fun i => h i (by omega)
    rw [this]

lemma psiK_meas (hd : 0 < d) (t : ℕ) (k : Fin d) :
    (wordFilt d L hd).Meas t (fun χ => psiK P Sw A σ₀ χ t k) := by
  intro χ χ' h
  have ha := aliveW_congr P Sw σ₀ (t := t) h
  by_cases ht : t ≤ L
  · show psiK P Sw A σ₀ χ t k = psiK P Sw A σ₀ χ' t k
    unfold psiK
    rw [wDart_congr P σ₀ ht h, emit_congr P σ₀ ht h,
      show aliveW P Sw σ₀ χ t = aliveW P Sw σ₀ χ' t from propext ha]
  · have : χ = χ' := funext fun i => h i (by omega)
    rw [this]

lemma cV_meas (hd : 0 < d) (t : ℕ) : (wordFilt d L hd).Meas t (fun χ => cV P Sw A σ₀ χ t) := by
  intro χ χ' h
  have ha := aliveW_congr P Sw σ₀ (t := t) h
  by_cases ht : t ≤ L
  · show cV P Sw A σ₀ χ t = cV P Sw A σ₀ χ' t
    unfold cV
    rw [wPiv_congr P σ₀ ht h, show aliveW P Sw σ₀ χ t = aliveW P Sw σ₀ χ' t from propext ha]
  · have : χ = χ' := funext fun i => h i (by omega)
    rw [this]

/-- **Expected remaining visits** (`hrem` form): `Σ_χ g·rem_t ≤ Σ_χ g·Ψ_t`. -/
theorem sum_rem_le_psi (hinj : PortInj P) (hd : 0 < d) :
    ∀ n t, L - t = n → ∀ g : Word d L → ℝ, (∀ χ, 0 ≤ g χ) → (wordFilt d L hd).Meas t g →
      ∑ χ, g χ * rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L t χ ≤ ∑ χ, g χ * psiV P Sw A σ₀ χ t := by
  classical
  intro n
  induction n with
  | zero =>
    intro t ht g hg _
    have hrem : ∀ χ : Word d L, rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L t χ = 0 := fun χ => by
      unfold rem; rw [Ico_eq_empty (by omega), sum_empty]
    simp only [hrem, mul_zero, sum_const_zero]
    exact sum_nonneg fun χ _ => mul_nonneg (hg χ) (psiV_nonneg P Sw A σ₀ χ t)
  | succ n ih =>
    intro t ht g hg hgm
    have htL : t < L := by omega
    set i : Fin L := ⟨t, htL⟩
    have hsplit : ∀ χ, rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L t χ =
        cV P Sw A σ₀ χ t + rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L (t + 1) χ := fun χ => by
      unfold rem; rw [sum_eq_sum_Ico_succ_bot htL]
    have hih := ih (t + 1) (by omega) g hg (hgm.mono (Nat.le_succ t))
    simp only [hsplit, mul_add, sum_add_distrib]
    -- slot averaging of `Ψ_{t+1}`
    have hfib : ∑ χ, g χ * psiV P Sw A σ₀ χ (t + 1) =
        ∑ χ, g χ * ∑ k : Fin d, (d : ℝ)⁻¹ * psiK P Sw A σ₀ χ t k := by
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hm : ∀ k, (wordFilt d L hd).Meas i (fun χ => g χ * psiK P Sw A σ₀ χ t k) :=
        fun k => hgm.mul (psiK_meas P Sw A σ₀ hd t k)
      calc ∑ χ, g χ * psiV P Sw A σ₀ χ (t + 1) = ∑ χ, g χ * psiK P Sw A σ₀ χ t (χ i) :=
            sum_congr rfl fun χ _ => by rw [psiV_succ P Sw A σ₀ χ htL]
        _ = ∑ χ, ∑ k : Fin d, (if χ i = k then g χ * psiK P Sw A σ₀ χ t k else 0) :=
            sum_congr rfl fun χ _ => by rw [sum_ite_eq]; simp
        _ = ∑ k : Fin d, ∑ χ, (if χ i = k then g χ * psiK P Sw A σ₀ χ t k else 0) := sum_comm
        _ = ∑ k : Fin d, (d : ℝ)⁻¹ * ∑ χ, g χ * psiK P Sw A σ₀ χ t k := by
            refine sum_congr rfl fun k _ => ?_
            have := nsmul_sum_fiber hd i (hm k) k
            rw [nsmul_eq_mul] at this
            rw [← this, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]
        _ = _ := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun χ _ => sum_congr rfl fun k _ => by ring
    have hpt : ∀ χ, g χ * cV P Sw A σ₀ χ t + g χ * ∑ k : Fin d, (d : ℝ)⁻¹ * psiK P Sw A σ₀ χ t k ≤
        g χ * psiV P Sw A σ₀ χ t := fun χ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (psi_step P Sw A σ₀ hinj hd χ t) (hg χ)
    have := sum_le_sum fun χ (_ : χ ∈ univ) => hpt χ
    rw [sum_add_distrib, ← hfib] at this
    linarith

/-- The potential is at most the cost `b_{S_*}(A)` (walk inside `S_*`). -/
lemma psiV_le (Sst : Finset V) (hSw : Sw ⊆ Sst) {M : ℝ} (hM : AccLe G d Sst (indS A) M) (hM0 : 0 ≤ M)
    (χ : Word d L) (t : ℕ) : psiV P Sw A σ₀ χ t ≤ M := by
  classical
  unfold psiV
  split_ifs with hal
  · obtain ⟨y, hy, hyW⟩ := hal t le_rfl
    rcases hβ : wDart P σ₀ χ t with _ | β
    · simp [wPiv, hβ] at hy
    have hyb : β.1 = y := by simpa [wPiv, hβ] using hy
    have hyS : y ∈ Sst := hSw (mem_sdiff.1 hyW).1
    have hb := hM y hyS
    simp only [indS, mul_ite, mul_one, mul_zero] at hb
    rw [← sum_filter] at hb
    refine le_trans ?_ hb
    simp only [phi0, hyb]
    refine (sum_le_sum fun z _ => Geom.green_onSet_anti (fun x hx => hSw (mem_sdiff.1 hx).1) _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (by intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
      fun z _ _ => HardCore.Walk.green_nonneg _ _
  · exact hM0

end Walk

end CriticalCounting.Walks.Prop31.Word
