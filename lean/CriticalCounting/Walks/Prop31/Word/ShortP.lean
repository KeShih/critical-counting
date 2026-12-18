import CriticalCounting.Walks.Prop31.Word.Short
import CriticalCounting.Walks.Prop31.Word.Extend
import CriticalCounting.Walks.Prop31.Word.GreenStep

/-!
# Walks Prop 3.1, lane L13: (eq:short) (B4.2.12)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 813–818):

> Put `H_{pt} = G_{V_0}(a_t, v)`. The probability of the stop (eq:source) is at most
> `τ_0^{−1}(R_0+1)H_{pt}` (eq:short). Indeed sum the short Green masses over stopping prefixes.
> Joining each prefix to its short path gives a simple path in `V_0`, with at most `R_0+1` choices
> of split.

Proof used here (equivalent, slightly sharper): along the raw continuation, the potential
`Φ_s = G_{V_s}(y_s, v)` (path matrix of the residual `V_s`) is a supermartingale before the stop —
by the first-step inequality `green_step` (a simple path from `y_s` is a step to a slot neighbour
followed by a simple path avoiding `y_s`; `PortInj` makes the `d` slot neighbours distinct, and the
next residual `V_s ∖ er(β_s, k)` lies in `V_s ∖ y_s`). At a source stop
`τ_0 ≤ G_{V_σ,≤R_0}(y_σ, v) ≤ Φ_σ`, so optional stopping gives
`P(source stop) ≤ τ_0^{−1} E Φ_σ ≤ τ_0^{−1} Φ_0 = τ_0^{−1} H_{pt} ≤ τ_0^{−1}(R_0+1)H_{pt}`.

## Main statements
* `phi_step`: the supermartingale inequality at one node.
* `E_Phi_sig_le`: `E_γ Φ_σ ≤ Φ_0 = H_{pt}` (needs `τ₀ ≤ 1`, `PortInj`).
* **`eq_short`**: `P(σ is a source stop) ≤ τ₀⁻¹(R₀+1)H_{pt}` — this is `ExtHyps.short`.

## Deviations
The bound obtained is `τ₀⁻¹ H_{pt}` (the factor `R₀ + 1` of the paper is not needed); hypotheses
`0 < τ₀ ≤ 1`, `PortInj P`, `H > |V|`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt CriticalCounting.Walks.Prop31.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

variable (G) (d) in
/-- The potential of an optional dart in the residual `R`: `G_R(y, v)` (`0` at a missing site). -/
def phi0 (v : V) : Option (Dart V d) → Finset V → ℝ
  | none, _ => 0
  | some β, R => HardCore.Walk.green (Geom.onSet G R) d β.1 v

lemma phi0_nonneg (v : V) (β : Option (Dart V d)) (R : Finset V) : 0 ≤ phi0 G d v β R := by
  cases β with
  | none => exact le_rfl
  | some β => exact HardCore.Walk.green_nonneg _ _

/-- **One step of the potential** (supermartingale inequality). -/
lemma phi_step (P : PortNumbering G d) (hinj : PortInj P) (hd : 0 < d) {v : V} {R : Finset V}
    {β : Dart V d} (hy : β.1 ∈ R) (hv : v ∈ R) (hyv : β.1 ≠ v) :
    ∑ k : Fin d, (d : ℝ)⁻¹ * phi0 G d v (nstep P (some β) k) (R \ erO P (some β) k) ≤
      phi0 G d v (some β) R := by
  classical
  set g : V → ℝ := fun z => HardCore.Walk.green (Geom.onSet G (R.erase β.1)) d z v
  have hg0 : ∀ z, 0 ≤ g z := fun z => HardCore.Walk.green_nonneg _ _
  -- each term is bounded by the step from `β.1` to its slot neighbour
  have hterm : ∀ k : Fin d, phi0 G d v (nstep P (some β) k) (R \ erO P (some β) k) ≤
      match slotNb P β k with
      | none => 0
      | some z => g z := by
    intro k
    simp only [nstep, Sample.nom, slotNb]
    rcases P.nbr β.1 (β.2.succAbove k) with _ | z
    · simp [phi0]
    · simp only [Option.map_some, phi0, g]
      refine Geom.green_onSet_anti (fun x hx => ?_) _ _
      simp only [erO, mem_sdiff] at hx
      exact mem_erase.2 ⟨fun h => hx.2 (h ▸ mem_er_self P β k), hx.1⟩
  -- the slot neighbours are distinct neighbours of `β.1`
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
  have hstep := green_step (G := G) hd R hy hv
  rw [if_neg hyv, zero_add] at hstep
  calc ∑ k : Fin d, (d : ℝ)⁻¹ * phi0 G d v (nstep P (some β) k) (R \ erO P (some β) k)
      ≤ ∑ k : Fin d, (d : ℝ)⁻¹ * (match slotNb P β k with | none => 0 | some z => g z) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (by positivity)
    _ = ∑ k ∈ T, (d : ℝ)⁻¹ * g (nb k) := by
        rw [sum_filter]
        refine sum_congr rfl fun k _ => ?_
        rcases h : slotNb P β k with _ | z <;> simp [h, nb]
    _ = ∑ z ∈ T.image nb, (d : ℝ)⁻¹ * g z := (sum_image (f := fun z => (d : ℝ)⁻¹ * g z) hinjT).symm
    _ ≤ ∑ z ∈ G.neighborFinset β.1, (d : ℝ)⁻¹ * g z :=
        sum_le_sum_of_subset_of_nonneg himg fun z _ _ => mul_nonneg (by positivity) (hg0 z)
    _ ≤ phi0 G d v (some β) R := hstep

lemma greenJ_zero_self (G' : SimpleGraph V) [DecidableRel G'.Adj] (v : V) :
    HardCore.Walk.greenJ G' d 0 v v = 1 := by
  rw [greenJ_eq_card]
  have : (HardCore.Walk.spaths G' 0 v).filter (fun p => p.head? = some v) = {[v]} := by
    ext p
    simp only [HardCore.Walk.spaths, HardCore.Walk.ext_zero, mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, rfl⟩
  rw [this]; simp

lemma shortG_le_green (W : Finset V) (R₀ : ℕ) (y v : V) :
    shortG G d W R₀ y v ≤ HardCore.Walk.green (Geom.onSet G W) d y v := by
  unfold shortG HardCore.Walk.green
  rw [← sum_range_add_sum_Ico _ (show min (R₀ + 1) (Fintype.card V) ≤ R₀ + 1 from min_le_left _ _)]
  have h0 : ∑ j ∈ Ico (min (R₀ + 1) (Fintype.card V)) (R₀ + 1),
      HardCore.Walk.greenJ (Geom.onSet G W) d j y v = 0 :=
    sum_eq_zero fun j hj => HardCore.Walk.greenJ_eq_zero_of_card_le
      (by
        obtain ⟨h1, h2⟩ := mem_Ico.1 hj
        rcases min_cases (R₀ + 1) (Fintype.card V) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h1 <;> omega)
      _ _
  rw [h0, add_zero]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (min_le_right _ _))
    fun j _ _ => HardCore.Walk.greenJ_nonneg _ _ _

namespace Ctx

variable (c : Ctx V d Ω) (P : PortNumbering G d) {L H : ℕ}

/-- The potential `Φ_s = G_{V_s}(y_s, v)` at the continuation node `s`. -/
abbrev Phi (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : ℝ :=
  phi0 G d (c.vT P) (c.cDart P χ t γ s) (c.cR P χ t γ s)

lemma cR_succ (χ : Word d L) (t : ℕ) (γ : Word d H) {s : ℕ} (hs : s < H) :
    c.cR P χ t γ (s + 1) = c.cR P χ t γ s \ erO P (c.cDart P χ t γ s) (γ ⟨s, hs⟩) := by
  simp only [cR, cRes, erUp_succ, sdiff_union', stepEr_of_lt P _ γ hs]

lemma cnode_congr (χ : Word d L) (t : ℕ) {γ γ' : Word d H} {s : ℕ}
    (h : ∀ i : Fin H, (i : ℕ) < s → γ i = γ' i) :
    c.cDart P χ t γ s = c.cDart P χ t γ' s ∧ c.cR P χ t γ s = c.cR P χ t γ' s := by
  by_cases hs : s ≤ H
  · refine ⟨drt_congr P _ s hs hs fun i hi _ his => h ⟨i, hi⟩ his, ?_⟩
    simp only [cR, cRes]
    rw [erUp_congr P _ hs hs fun i hi _ his => h ⟨i, hi⟩ his]
  · have : γ = γ' := funext fun i => h i (by omega)
    subst this; exact ⟨rfl, rfl⟩

lemma cStop_congr (χ : Word d L) (t : ℕ) {γ γ' : Word d H} {s : ℕ}
    (h : ∀ i : Fin H, (i : ℕ) < s → γ i = γ' i) :
    c.cStop P χ t γ s ↔ c.cStop P χ t γ' s := by
  have hn := c.cnode_congr P χ t h
  have hl : c.cList P χ t γ s = c.cList P χ t γ' s := by
    funext z
    simp only [cList]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := (c.cnode_congr P χ t (s := i + 1) fun k hk => h k (by have := mem_range.1 hi; omega)).1
    simp only [cSite, this]
  simp only [cStop, cSite, hn.1, hn.2, hl]

lemma lt_cSig_iff (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) :
    s < c.cSig P χ t γ ↔ s < H ∧ ∀ s' ≤ s, ¬ c.cStop P χ t γ s' := by
  classical
  unfold cSig hitTime
  rw [Nat.lt_find_iff]
  constructor
  · intro h
    refine ⟨?_, fun s' hs' hst => h s' hs' (Or.inr hst)⟩
    by_contra hH
    exact h H (by omega) (Or.inl rfl)
  · rintro ⟨hH, h⟩ m hm hm'
    rcases hm' with hm' | hm'
    · omega
    · exact h m hm hm'

/-- On `{s < σ}`, the node `s` has a live site different from `v` and `v` is alive. -/
lemma node_ok (χ : Word d L) (t : ℕ) (γ : Word d H) {s : ℕ} (hτ : c.τ₀ ≤ 1)
    (hs : s < c.cSig P χ t γ) : ∃ β : Dart V d, c.cDart P χ t γ s = some β ∧
      β.1 ∈ c.cR P χ t γ s ∧ c.vT P ∈ c.cR P χ t γ s ∧ β.1 ≠ c.vT P := by
  have h := ((c.lt_cSig_iff P χ t γ s).1 hs).2 s le_rfl
  simp only [cStop, Exc, not_or] at h
  obtain ⟨⟨hA, hB, hC⟩, -⟩ := h
  simp only [stopA, not_forall, not_not] at hA
  obtain ⟨z, hz, hzR⟩ := hA
  rcases hd : c.cDart P χ t γ s with _ | β
  · simp [cSite, hd] at hz
  · have hzb : β.1 = z := by simpa [cSite, hd] using hz
    refine ⟨β, rfl, hzb ▸ hzR, not_not.1 hB, fun hbv => hC ⟨z, hz, ?_⟩⟩
    rw [← hzb, hbv]
    calc c.τ₀ ≤ 1 := hτ
      _ = HardCore.Walk.greenJ (Geom.onSet G (c.cR P χ t γ s)) d 0 (c.vT P) (c.vT P) :=
          (greenJ_zero_self _ _).symm
      _ ≤ shortG G d (c.cR P χ t γ s) c.R₀ (c.vT P) (c.vT P) :=
          single_le_sum (f := fun j => HardCore.Walk.greenJ (Geom.onSet G (c.cR P χ t γ s)) d j
            (c.vT P) (c.vT P)) (fun j _ => HardCore.Walk.greenJ_nonneg _ _ _) (by simp)

/-- **Optional stopping for the potential**: `Σ_γ Φ_{min(s,σ)} ≤ d^H Φ_0` for every `s ≤ H`. -/
theorem sum_Phi_le (hd : 0 < d) (hinj : PortInj P) (hτ : c.τ₀ ≤ 1) (χ : Word d L) (t : ℕ) :
    ∀ s, s ≤ H → ∑ γ : Word d H, c.Phi P χ t γ (min s (c.cSig P χ t γ)) ≤
      (d : ℝ) ^ H * phi0 G d (c.vT P) (wDart P c.σ₀ χ t) (c.Rt P χ t) := by
  classical
  intro s
  induction s with
  | zero =>
    intro _
    simp only [Nat.zero_min, Phi, cDart, drt_zero, cR, cRes, erUp_zero, sdiff_empty, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_rfl
  | succ s ih =>
    intro hsH
    have hs : s < H := by omega
    refine le_trans ?_ (ih hs.le)
    set i : Fin H := ⟨s, hs⟩
    set g : Word d H → ℝ := fun γ => if s < c.cSig P χ t γ then 1 else 0
    set φ : Fin d → Word d H → ℝ := fun k γ =>
      phi0 G d (c.vT P) (nstep P (c.cDart P χ t γ s) k) (c.cR P χ t γ s \ erO P (c.cDart P χ t γ s) k)
    have hdec : ∀ γ : Word d H, c.Phi P χ t γ (min (s + 1) (c.cSig P χ t γ)) =
        c.Phi P χ t γ (min s (c.cSig P χ t γ)) + g γ * (φ (γ i) γ - c.Phi P χ t γ s) := by
      intro γ
      by_cases h : s < c.cSig P χ t γ
      · simp only [g, if_pos h, one_mul, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
        simp only [Phi, φ, cDart, drt_succ P _ γ hs, cR_succ c P χ t γ hs, i]
        ring
      · have h' : c.cSig P χ t γ ≤ s := not_lt.1 h
        simp only [g, if_neg h, zero_mul, add_zero, min_eq_right h', min_eq_right (h'.trans (Nat.le_succ s))]
    simp only [hdec, sum_add_distrib]
    suffices hsuf : ∑ γ : Word d H, g γ * φ (γ i) γ ≤ ∑ γ : Word d H, g γ * c.Phi P χ t γ s by
      have : ∑ γ : Word d H, g γ * (φ (γ i) γ - c.Phi P χ t γ s) ≤ 0 := by
        simp only [mul_sub, sum_sub_distrib]; linarith
      linarith
    -- measurability of the node `s` data
    have hmeas : ∀ k, (wordFilt d H hd).Meas i (fun γ => g γ * φ k γ) := by
      intro k γ γ' h
      have hn := c.cnode_congr P χ t (s := s) fun j hj => h j hj
      have hg : g γ = g γ' := by
        simp only [g, c.lt_cSig_iff P χ t]
        congr 1
        refine propext ⟨fun ⟨a, b⟩ => ⟨a, fun s' hs' => ?_⟩, fun ⟨a, b⟩ => ⟨a, fun s' hs' => ?_⟩⟩
        · have hi : ((i : Fin H) : ℕ) = s := rfl
          rw [← c.cStop_congr P χ t (s := s') fun j hj => h j (by omega)]; exact b s' hs'
        · have hi : ((i : Fin H) : ℕ) = s := rfl
          rw [c.cStop_congr P χ t (s := s') fun j hj => h j (by omega)]; exact b s' hs'
      simp only [hg, φ, hn.1, hn.2]
    have hfib : ∑ γ : Word d H, g γ * φ (γ i) γ =
        ∑ γ : Word d H, g γ * ∑ k : Fin d, (d : ℝ)⁻¹ * φ k γ := by
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      calc ∑ γ : Word d H, g γ * φ (γ i) γ
          = ∑ γ : Word d H, ∑ k : Fin d, (if γ i = k then g γ * φ k γ else 0) :=
            sum_congr rfl fun γ _ => by rw [sum_ite_eq]; simp
        _ = ∑ k : Fin d, ∑ γ : Word d H, (if γ i = k then g γ * φ k γ else 0) := sum_comm
        _ = ∑ k : Fin d, (d : ℝ)⁻¹ * ∑ γ : Word d H, g γ * φ k γ := by
            refine sum_congr rfl fun k _ => ?_
            have := nsmul_sum_fiber hd i (hmeas k) k
            rw [nsmul_eq_mul] at this
            rw [← this, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]
        _ = _ := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun γ _ => sum_congr rfl fun k _ => by ring
    rw [hfib]
    refine sum_le_sum fun γ _ => ?_
    by_cases h : s < c.cSig P χ t γ
    · simp only [g, if_pos h, one_mul]
      obtain ⟨β, hβ, hyR, hvR, hyv⟩ := c.node_ok P χ t γ hτ h
      have := phi_step P hinj hd hyR hvR hyv
      simp only [φ, Phi, hβ]
      exact this
    · simp [g, if_neg h]

/-- **(eq:short)** (B4.2.12): the probability that the continuation stops at a source is at most
`τ₀⁻¹ H_{pt} ≤ τ₀⁻¹(R₀+1)H_{pt}`. This is `ExtHyps.short`. -/
theorem eq_short (hd : 0 < d) (hinj : PortInj P) (hτ0 : 0 < c.τ₀) (hτ : c.τ₀ ≤ 1)
    (χ : Word d L) (t : ℕ) :
    (wordFilt d H hd).prob (fun γ => stopC G d (c.cR P χ t γ (c.cSig P χ t γ)) c.R₀ c.τ₀
      (c.cSite P χ t γ (c.cSig P χ t γ)) (c.vT P)) ≤ c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t := by
  classical
  have hσH : ∀ γ : Word d H, min H (c.cSig P χ t γ) = c.cSig P χ t γ := fun γ =>
    min_eq_right (by unfold cSig; exact hitTime_le _ _)
  have hmain := c.sum_Phi_le P hd hinj hτ χ t H le_rfl
  simp only [hσH] at hmain
  have hPhi0 : phi0 G d (c.vT P) (wDart P c.σ₀ χ t) (c.Rt P χ t) = c.Hpt P χ t := by
    unfold Hpt
    simp only [wPiv]
    rcases wDart P c.σ₀ χ t with _ | β <;> simp [phi0]
  rw [hPhi0] at hmain
  have hpt : ∀ γ : Word d H, (if stopC G d (c.cR P χ t γ (c.cSig P χ t γ)) c.R₀ c.τ₀
      (c.cSite P χ t γ (c.cSig P χ t γ)) (c.vT P) then ((d : ℝ)⁻¹) ^ H else 0) ≤
      ((d : ℝ)⁻¹) ^ H * (c.τ₀⁻¹ * c.Phi P χ t γ (c.cSig P χ t γ)) := by
    intro γ
    split_ifs with h
    · obtain ⟨z, hz, hzv⟩ := h
      rcases hdz : c.cDart P χ t γ (c.cSig P χ t γ) with _ | β
      · simp [cSite, hdz] at hz
      · have hzb : β.1 = z := by simpa [cSite, hdz] using hz
        have h1 : c.τ₀ ≤ c.Phi P χ t γ (c.cSig P χ t γ) := by
          simp only [Phi, hdz, phi0, hzb]
          exact hzv.trans (shortG_le_green _ _ _ _)
        have h2 : 1 ≤ c.τ₀⁻¹ * c.Phi P χ t γ (c.cSig P χ t γ) := by
          rw [le_inv_mul_iff₀ hτ0, mul_one]; exact h1
        have h3 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ H := by positivity
        nlinarith
    · exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 hτ0.le) (phi0_nonneg _ _ _))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ c.τ₀⁻¹ * c.Hpt P χ t := mul_nonneg (inv_nonneg.2 hτ0.le) (c.Hpt_nonneg P χ t)
  calc (wordFilt d H hd).prob _ ≤ ∑ γ : Word d H,
        ((d : ℝ)⁻¹) ^ H * (c.τ₀⁻¹ * c.Phi P χ t γ (c.cSig P χ t γ)) := by
        unfold FinFilt.prob
        simp only [wordFilt_p]
        exact sum_le_sum fun γ _ => hpt γ
    _ = ((d : ℝ)⁻¹) ^ H * c.τ₀⁻¹ * ∑ γ : Word d H, c.Phi P χ t γ (c.cSig P χ t γ) := by
        rw [mul_sum]; exact sum_congr rfl fun γ _ => by ring
    _ ≤ ((d : ℝ)⁻¹) ^ H * c.τ₀⁻¹ * ((d : ℝ) ^ H * c.Hpt P χ t) :=
        mul_le_mul_of_nonneg_left hmain (by have := inv_nonneg.2 hτ0.le; positivity)
    _ = c.τ₀⁻¹ * c.Hpt P χ t := by
        rw [show ((d : ℝ)⁻¹) ^ H * c.τ₀⁻¹ * ((d : ℝ) ^ H * c.Hpt P χ t) =
          (((d : ℝ)⁻¹) ^ H * (d : ℝ) ^ H) * (c.τ₀⁻¹ * c.Hpt P χ t) by ring, ← mul_pow,
          inv_mul_cancel₀ hd'.ne', one_pow, one_mul]
    _ ≤ c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t := by
        have : c.τ₀⁻¹ * c.Hpt P χ t * 1 ≤ c.τ₀⁻¹ * c.Hpt P χ t * (c.R₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg c.R₀ : (0 : ℝ) ≤ c.R₀)]) hR
        linarith

end Ctx

end CriticalCounting.Walks.Prop31.Word
