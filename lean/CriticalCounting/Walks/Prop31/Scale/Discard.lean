import CriticalCounting.Walks.Prop31.Scale.Lists

/-!
# Walks/Prop31/Scale/Discard: the discarded boundaries (B1 S8–S11)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "One scale"
(`paper/critical-counting-walks.tex`):

> Truncate the lists by the path bound [...] Discard endpoint data with any interval transition
> probability below `e^{-L²}`, at cost `O_Δ((n+2)² e^{-L²})` in original squared error, by summing
> over possible endpoints given the start. [...] If a conditional pass probability is below
> `e^{-L²}`, discard the passing data there. [...] Where this fails, its contribution is at most
> the threshold, and full paths violating the bound cost at most `e^{-L⁴}` before conditioning.
> We do not condition on the event.

Blueprint `B1-sec4.md` S8–S11.

## Notation (query `st` with predecessor `u₀`, `σ₀ = (st.x, st.inc)`, `S_* = {u₀} ∪ st.S`)

* `gq u = rd(concat u)` (the readout), `Fq b u = gq u · accI b u` (the truncated readout `g₁`).
* `bad u`: the concatenation is live and `b_{S_*}(A_full) > P₀`.
* `passInd b u = Π_a 1[pass_a]`, `Wind u = 1[live ∧ b_{S_*}(A_full) ≤ P₀]` (good legal witness);
  `massA b a = ν_{b,a}(pass_a)` (L2's `PW.mass`).

## Results

* **S8** `sum_nsq_sub_le`: `Σ_b π(b) ‖g_b − (g₁)_b‖² ≤ E_unif[bad]`; `unif_bad_le` (from I-51):
  `E_unif[bad] ≤ e^{-L⁴}` for `P₀ = C₀ L^{K₀}`.
* **S9** `sum_tr_le`: `Σ_b π(b) 1[∃ a, Q_a(b) < ε] ≤ m · #Dart⊥ · ε`.
* **S10** `sum_pa_le`: `Σ_b π(b) 1[∃ a, ν_{b,a}(pass) < ε] ‖(g₁)_b‖² ≤ ε`.
* **S11** `sum_wit_le`: `Σ_b π(b) 1[E_b(passInd · Wind) < ε] ‖(g₁)_b‖² ≤ ε + E_unif[bad]`.

## Deviations
* S10 is sharper than B1 (`ε` instead of `m ε`): a single bad block suffices per boundary.
* S11 discards on `E_{ν_b}[Π_a 1_{pass_a} 1_W] < ε` (unnormalized); on the kept boundaries this
  gives `ν^{pass}_b(W) ≥ ε` since `Π_a π_a ≤ 1` (B1 discards on `ν^{pass}_b(W) < ε`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {t : ℕ} (q : Part t) (hd : 0 < d) (st : HState V d) (u₀ : V)
  (f : (Fin d → ℂ) → ℂ) (P₀ : ℝ)

/-- Expectations only see the support. -/
lemma PW_E_le_of_supp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (ν : Anova.PW Ω) {g h : (∀ i, Ω i) → ℝ}
    (hgh : ∀ ω, ν.wt ω ≠ 0 → g ω ≤ h ω) : ν.E g ≤ ν.E h := by
  unfold Anova.PW.E
  refine sum_le_sum fun ω _ => ?_
  by_cases hω : ν.wt ω = 0
  · simp [hω]
  · simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hgh ω hω) (ν.wt_nonneg ω)

/-- The readout as a function of the blocks. -/
def gq (u : ∀ a : Fin q.m, Word d (q.len a)) : ℂ := rd P st t f (q.concat u)

/-- The truncated readout `g₁ = g · Π_a 1[b(A_a) ≤ P₀]` given boundary darts `b`. -/
def Fq (b : Fin (q.m + 1) → Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) : ℂ :=
  gq P q st f u * accI P q (insert u₀ st.S) P₀ b u

open scoped Classical in
/-- The bad event: live with `b_{S_*}(A_full) > P₀`. -/
def bad (u : ∀ a : Fin q.m, Word d (q.len a)) : ℝ :=
  if (P.runF st t (q.concat u)).isSome ∧ ¬ AccLe G d (insert u₀ st.S) (Afull P q st u) P₀
  then 1 else 0

open scoped Classical in
/-- The good-witness event: live with `b_{S_*}(A_full) ≤ P₀`. -/
def Wind (u : ∀ a : Fin q.m, Word d (q.len a)) : ℝ :=
  if (P.runF st t (q.concat u)).isSome ∧ AccLe G d (insert u₀ st.S) (Afull P q st u) P₀
  then 1 else 0

open scoped Classical in
/-- The passing events as Boolean tests (for L2's conditioning `PW.cond`). -/
def passEv (b : Fin (q.m + 1) → Option (Dart V d)) : ∀ a : Fin q.m, Word d (q.len a) → Bool :=
  fun a v => decide (passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) v)

/-- `Π_a 1[pass_a]`. -/
def passInd (b : Fin (q.m + 1) → Option (Dart V d)) (u : ∀ a : Fin q.m, Word d (q.len a)) : ℝ :=
  Anova.PW.indEv (passEv P q st u₀ P₀ b) u

/-- The pass probability of block `a`. -/
def massA (b : Fin (q.m + 1) → Option (Dart V d)) (a : Fin q.m) : ℝ :=
  (q.bridge P hd b).mass (passEv P q st u₀ P₀ b) a

lemma bad_nonneg (u : ∀ a : Fin q.m, Word d (q.len a)) : 0 ≤ bad P q st u₀ P₀ u := by
  unfold bad; split_ifs <;> norm_num

lemma Wind_nonneg (u : ∀ a : Fin q.m, Word d (q.len a)) : 0 ≤ Wind P q st u₀ P₀ u := by
  unfold Wind; split_ifs <;> norm_num

lemma passInd_nonneg (b) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    0 ≤ passInd P q st u₀ P₀ b u := by
  unfold passInd Anova.PW.indEv
  exact prod_nonneg fun a _ => by split_ifs <;> norm_num

lemma passInd_le_one (b) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    passInd P q st u₀ P₀ b u ≤ 1 := by
  unfold passInd Anova.PW.indEv
  exact prod_le_one (fun a _ => by split_ifs <;> norm_num) fun a _ => by split_ifs <;> norm_num

lemma massA_nonneg (b) (a : Fin q.m) : 0 ≤ massA P q hd st u₀ P₀ b a :=
  sum_nonneg fun v _ => by split_ifs <;> [exact (q.bridge P hd b).nonneg a v; exact le_rfl]

lemma massA_le_one (b) (a : Fin q.m) : massA P q hd st u₀ P₀ b a ≤ 1 := by
  unfold massA Anova.PW.mass
  calc (∑ x, if passEv P q st u₀ P₀ b a x then (q.bridge P hd b).p a x else 0)
      ≤ ∑ x, (q.bridge P hd b).p a x :=
        sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact (q.bridge P hd b).nonneg a x]
    _ = 1 := (q.bridge P hd b).sum_one a

lemma E_passInd (b) : (q.bridge P hd b).E (passInd P q st u₀ P₀ b) = ∏ a, massA P q hd st u₀ P₀ b a := by
  unfold passInd Anova.PW.indEv massA Anova.PW.mass
  have h := Anova.PW.E_prod_coord (q.bridge P hd b)
    (fun a v => if passEv P q st u₀ P₀ b a v then (1 : ℝ) else 0)
  refine h.trans (prod_congr rfl fun a _ => sum_congr rfl fun v _ => ?_)
  split_ifs <;> simp

/-- `|g| ≤ 1`. -/
lemma norm_gq_le (hd2 : 2 ≤ d) (hs : P.Good st) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    (u : ∀ a : Fin q.m, Word d (q.len a)) : ‖gq P q st f u‖ ≤ 1 :=
  norm_rd_le P st hd2 hs hU hf1 _

lemma accI_bool (b) (u : ∀ a : Fin q.m, Word d (q.len a)) :
    accI P q (insert u₀ st.S) P₀ b u = 0 ∨ accI P q (insert u₀ st.S) P₀ b u = 1 := by
  classical
  unfold accI
  exact Anova.prod_bool01 univ (fun a (u : ∀ a : Fin q.m, Word d (q.len a)) =>
    if AccLe G d (insert u₀ st.S) (nbhdListO P (b a.castSucc) (u a)) P₀ then (1 : ℂ) else 0)
    (fun a _ x => by split_ifs <;> simp) u

/-! ### S8 -/

/-- Pointwise: `|g − g₁|² ≤ 1[bad]` at the boundary darts of `u`. -/
lemma normSq_sub_le (hu : P.nbr st.x st.inc = some u₀) (hg1 : ∀ u, ‖gq P q st f u‖ ≤ 1)
    (u : ∀ a : Fin q.m, Word d (q.len a)) :
    Complex.normSq (gq P q st f u - Fq P q st u₀ f P₀ (q.bdry P (some (st.x, st.inc)) u) u) ≤
      bad P q st u₀ P₀ u := by
  classical
  unfold Fq bad
  by_cases hg : (P.runF st t (q.concat u)).isSome
  · by_cases hA : AccLe G d (insert u₀ st.S) (Afull P q st u) P₀
    · have h1 : accI P q (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u = 1 := by
        unfold accI
        refine prod_eq_one fun a _ => ?_
        rw [if_pos (hA.mono (Aw_le_Afull P q st u₀ u hu a) le_rfl)]
      rw [h1, mul_one, sub_self, Complex.normSq_zero]
      split_ifs <;> norm_num
    · rw [if_pos ⟨hg, hA⟩]
      rcases accI_bool P q st u₀ P₀ (q.bdry P (some (st.x, st.inc)) u) u with h | h <;> rw [h]
      · rw [mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
        have := hg1 u
        nlinarith [norm_nonneg (gq P q st f u)]
      · simp
  · have : gq P q st f u = 0 := by simp [gq, rd, hg]
    rw [this, zero_mul, sub_zero, Complex.normSq_zero]
    split_ifs <;> norm_num

/-- **S8** (first half): the truncation error is bounded by the bad event. -/
theorem sum_nsq_sub_le (hu : P.nbr st.x st.inc = some u₀) (hg1 : ∀ u, ‖gq P q st f u‖ ≤ 1) :
    ∑ b, q.bLaw P (some (st.x, st.inc)) b *
        (q.bridge P hd b).nsq (fun u => gq P q st f u - Fq P q st u₀ f P₀ b u) ≤
      (q.unif hd).E (bad P q st u₀ P₀) := by
  have h := q.disint P hd (some (st.x, st.inc)) (M := ℝ)
    (fun b u => Complex.normSq (gq P q st f u - Fq P q st u₀ f P₀ b u))
  simp only [smul_eq_mul] at h
  unfold Anova.PW.nsq
  rw [h]
  exact Anova.PW.E_mono _ fun u => normSq_sub_le P q st u₀ f P₀ hu hg1 u

open scoped Classical in
/-- **S8** (second half): the bad event has uniform mass `≤ e^{-L⁴}` (I-51). -/
theorem unif_bad_le (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀) {L : ℝ}
    (hbound : ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        Geom.SimpleAlive P st.x st.inc u₀ (insert u₀ st.S) t w ∧ ∃ y ∈ insert u₀ st.S, P₀ <
          ∑ z, green (Geom.onSet G (insert u₀ st.S)) d y z *
            Geom.nbW G (Geom.nomPath P st.x st.inc u₀ t w) z).card : ℝ) ≤ Real.exp (-(L ^ 4))) :
    (q.unif hd).E (bad P q st u₀ P₀) ≤ Real.exp (-(L ^ 4)) := by
  classical
  have hu0 : u₀ ∉ st.S := hs.2 u₀ hu
  let Φ : Word d t → ℝ := fun w =>
    if (P.runF st t w).isSome ∧ ¬ AccLe G d (insert u₀ st.S) (nbhdList P (st.x, st.inc) w) P₀
    then 1 else 0
  have hE : (q.unif hd).E (bad P q st u₀ P₀) = (q.unif hd).E (fun u => Φ (q.concat u)) := rfl
  rw [hE, q.unif_E hd]
  simp only [smul_eq_mul, ← mul_sum]
  rw [inv_pow]
  refine le_trans ?_ hbound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hΦ : ∑ w, Φ w = ((univ.filter fun w : Word d t => (P.runF st t w).isSome ∧
      ¬ AccLe G d (insert u₀ st.S) (nbhdList P (st.x, st.inc) w) P₀).card : ℝ) := by
    simp only [Φ]; rw [sum_boole]
  rw [hΦ]
  refine Nat.cast_le.2 (card_le_card ?_)
  · intro w hw
    rw [mem_filter] at hw ⊢
    obtain ⟨-, hlive, hA⟩ := hw
    have hL : Live P st.S (some (st.x, st.inc)) w := (runF_isSome_iff P st.S st.x st.inc w).1 hlive
    obtain ⟨hSA, hnb⟩ := simpleAlive_of_live P hu hs.1 hu0 hL
    refine ⟨mem_univ _, hSA, ?_⟩
    unfold AccLe at hA
    push Not at hA
    obtain ⟨y, hy, hlt⟩ := hA
    refine ⟨y, hy, lt_of_lt_of_le hlt (le_of_eq ?_)⟩
    refine sum_congr rfl fun z _ => ?_
    rw [hnb z]; rfl

/-! ### S9 -/

include hd in
open scoped Classical in
/-- **S9**: the boundaries with a small interval transition have mass `≤ m · #Dart⊥ · ε`. -/
theorem sum_tr_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ b, q.bLaw P (some (st.x, st.inc)) b *
        (if ∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then 1 else 0) ≤
      q.m * (Fintype.card (Option (Dart V d)) * ε) := by
  -- union bound over the blocks
  have hunion : ∀ b : Fin (q.m + 1) → Option (Dart V d),
      (if ∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then (1 : ℝ) else 0) ≤
        ∑ a : Fin q.m, if Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then 1 else 0 := by
    intro b
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      calc (1 : ℝ) = if Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then 1 else 0 := by
            rw [if_pos ha]
        _ ≤ _ := single_le_sum (f := fun a => if Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε
            then (1 : ℝ) else 0) (fun a _ => by split_ifs <;> norm_num) (mem_univ a)
    · exact sum_nonneg fun a _ => by split_ifs <;> norm_num
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hunion b)
    (q.bLaw_nonneg P _ b)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  rw [show (q.m : ℝ) * (Fintype.card (Option (Dart V d)) * ε) =
    ∑ _a : Fin q.m, (Fintype.card (Option (Dart V d)) * ε) by simp]
  refine sum_le_sum fun a _ => ?_
  -- one block: disintegrate and integrate out the block
  have h := q.disint P hd (some (st.x, st.inc)) (M := ℝ)
    (fun b _ => if Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then (1 : ℝ) else 0)
  simp only [Anova.PW.E_const, smul_eq_mul] at h
  rw [h, ← Anova.PW.E_intOut _ a]
  refine le_trans (Anova.PW.E_mono _ (h := fun _ => Fintype.card (Option (Dart V d)) * ε)
    fun u => ?_) (le_of_eq (Anova.PW.E_const _ _))
  unfold Anova.PW.intOut
  simp only [smul_eq_mul]
  have hb : ∀ v : Word d (q.len a),
      q.bdry P (some (st.x, st.inc)) (Function.update u a v) a.succ =
        dEnd P (q.bdry P (some (st.x, st.inc)) u a.castSucc) v := by
    intro v
    rw [q.bdry_succ, q.bdry_update_castSucc, Function.update_self]
  simp only [q.bdry_update_castSucc, hb]
  have hpush := Part.sum_mul_trans P (q.len a) (q.bdry P (some (st.x, st.inc)) u a.castSucc)
    (fun β' => if Part.trans P (q.len a) (q.bdry P (some (st.x, st.inc)) u a.castSucc) β' < ε
      then (1 : ℝ) else 0)
  simp only [Part.unif]
  rw [← hpush]
  calc ∑ β', Part.trans P (q.len a) (q.bdry P (some (st.x, st.inc)) u a.castSucc) β' *
        (if Part.trans P (q.len a) (q.bdry P (some (st.x, st.inc)) u a.castSucc) β' < ε then 1 else 0)
      ≤ ∑ _β' : Option (Dart V d), ε := sum_le_sum fun β' _ => by
        split_ifs with h
        · linarith
        · simp only [mul_zero]
          exact hε
    _ = _ := by simp

/-! ### S10, S11 -/

/-- On the support of `π(b) ν_b`, `|g₁|² ≤ Π_a 1[pass_a]`, and more precisely
`|g₁|² ≤ Π_a 1[pass_a] 1[W] + 1[bad]`. -/
lemma normSq_Fq_le (hd2 : 2 ≤ d) (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    {b : Fin (q.m + 1) → Option (Dart V d)} (hb : 0 < q.bLaw P (some (st.x, st.inc)) b)
    {u : ∀ a : Fin q.m, Word d (q.len a)} (hwu : (q.bridge P hd b).wt u ≠ 0) :
    Complex.normSq (Fq P q st u₀ f P₀ b u) ≤ passInd P q st u₀ P₀ b u ∧
      Complex.normSq (Fq P q st u₀ f P₀ b u) ≤
        passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u + bad P q st u₀ P₀ u := by
  classical
  have hbu := q.bdry_eq_of_pos P hd hb hwu
  subst hbu
  unfold Fq gq
  rw [g1_eq P q u st hs hu f P₀]
  have hgv : ‖gvirt P q (insert u₀ st.S) f u₀ (q.bdry P (some (st.x, st.inc)) u) u‖ ≤ 1 :=
    norm_readSet_le P hd2 hU hf1 _ _ _
  by_cases hpsi : psi P q st.S (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u = 0
  · rw [hpsi, zero_mul, Complex.normSq_zero]
    exact ⟨passInd_nonneg P q st u₀ P₀ _ u, add_nonneg (mul_nonneg (passInd_nonneg P q st u₀ P₀ _ u)
      (Wind_nonneg P q st u₀ P₀ u)) (bad_nonneg P q st u₀ P₀ u)⟩
  · -- `ψ = 1`: all unary and binary tests pass, so the concatenation is live
    have hall : ∀ a, passW P st.S (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u a.castSucc)
        (u a) := by
      intro a
      by_contra ha
      apply hpsi
      unfold psi
      rw [prod_eq_zero (s := univ) (i := a) (mem_univ _) (by simp [ha]), zero_mul]
    have hch : ∀ a a' : Fin q.m, a < a' → ChW P (q.bdry P (some (st.x, st.inc)) u a.castSucc)
        (q.bdry P (some (st.x, st.inc)) u a'.castSucc) (u a) (u a') := by
      intro a a' haa'
      by_contra hc
      apply hpsi
      unfold psi
      rw [prod_eq_zero (s := univ) (i := (a, a')) (mem_univ _) (by simp [haa', hc]), mul_zero]
    have hpsi1 : psi P q st.S (insert u₀ st.S) P₀ (q.bdry P (some (st.x, st.inc)) u) u = 1 := by
      unfold psi
      rw [prod_eq_one (fun a _ => by simp [hall a]), one_mul]
      exact prod_eq_one fun aa _ => by split_ifs with h1 h2 <;> simp_all
    have hglob : (P.runF st t (q.concat u)).isSome :=
      (glob_iff P q u st hs hu).2 ⟨fun a => (hall a).1, hch⟩
    have hpi : passInd P q st u₀ P₀ (q.bdry P (some (st.x, st.inc)) u) u = 1 := by
      unfold passInd Anova.PW.indEv passEv
      exact prod_eq_one fun a _ => by simp [hall a]
    rw [hpsi1, one_mul, hpi]
    have hn : Complex.normSq (gvirt P q (insert u₀ st.S) f u₀ (q.bdry P (some (st.x, st.inc)) u) u)
        ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (gvirt P q (insert u₀ st.S) f u₀
        (q.bdry P (some (st.x, st.inc)) u) u)]
    refine ⟨hn, ?_⟩
    unfold Wind bad
    by_cases hA : AccLe G d (insert u₀ st.S) (Afull P q st u) P₀
    · rw [if_pos ⟨hglob, hA⟩, if_neg (fun h => h.2 hA)]; linarith
    · rw [if_neg (fun h => hA h.2), if_pos ⟨hglob, hA⟩]; linarith

open scoped Classical in
/-- **S10**: boundaries with a small pass probability. -/
theorem sum_pa_le (hd2 : 2 ≤ d) (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ b, q.bLaw P (some (st.x, st.inc)) b *
        (if ∃ a, massA P q hd st u₀ P₀ b a < ε then
          (q.bridge P hd b).nsq (Fq P q st u₀ f P₀ b) else 0) ≤ ε := by
  calc _ ≤ ∑ b, q.bLaw P (some (st.x, st.inc)) b * ε := by
        refine sum_le_sum fun b _ => ?_
        rcases (q.bLaw_nonneg P _ b).lt_or_eq with hb | hb
        · refine mul_le_mul_of_nonneg_left ?_ hb.le
          split_ifs with h
          · obtain ⟨a₀, ha₀⟩ := h
            refine le_trans (PW_E_le_of_supp _ (h := passInd P q st u₀ P₀ b) fun u hwu =>
              (normSq_Fq_le P q hd st u₀ f P₀ hd2 hs hu hU hf1 hb hwu).1) ?_
            rw [E_passInd, ← mul_prod_erase univ _ (mem_univ a₀)]
            calc massA P q hd st u₀ P₀ b a₀ * ∏ a ∈ univ.erase a₀, massA P q hd st u₀ P₀ b a
                ≤ massA P q hd st u₀ P₀ b a₀ * 1 :=
                  mul_le_mul_of_nonneg_left (prod_le_one (fun a _ => massA_nonneg P q hd st u₀ P₀ b a)
                    (fun a _ => massA_le_one P q hd st u₀ P₀ b a)) (massA_nonneg P q hd st u₀ P₀ b a₀)
              _ ≤ ε := by rw [mul_one]; exact ha₀.le
          · exact hε
        · rw [← hb]; simp
    _ = ε := by rw [← sum_mul, q.sum_bLaw P hd, one_mul]

open scoped Classical in
/-- **S11**: boundaries without a good legal witness. -/
theorem sum_wit_le (hd2 : 2 ≤ d) (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ b, q.bLaw P (some (st.x, st.inc)) b *
        (if (q.bridge P hd b).E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε then
          (q.bridge P hd b).nsq (Fq P q st u₀ f P₀ b) else 0) ≤
      ε + (q.unif hd).E (bad P q st u₀ P₀) := by
  have hdis := q.disint P hd (some (st.x, st.inc)) (M := ℝ) (fun _ u => bad P q st u₀ P₀ u)
  simp only [smul_eq_mul] at hdis
  rw [← hdis]
  calc _ ≤ ∑ b, q.bLaw P (some (st.x, st.inc)) b * (ε + (q.bridge P hd b).E (bad P q st u₀ P₀)) := by
        refine sum_le_sum fun b _ => ?_
        rcases (q.bLaw_nonneg P _ b).lt_or_eq with hb | hb
        · refine mul_le_mul_of_nonneg_left ?_ hb.le
          split_ifs with h
          · refine le_trans (PW_E_le_of_supp _ (h := fun u => passInd P q st u₀ P₀ b u *
              Wind P q st u₀ P₀ u + bad P q st u₀ P₀ u) fun u hwu =>
              (normSq_Fq_le P q hd st u₀ f P₀ hd2 hs hu hU hf1 hb hwu).2) ?_
            rw [Anova.PW.E_add]
            linarith
          · exact add_nonneg hε (Anova.PW.E_nonneg _ fun u => bad_nonneg P q st u₀ P₀ u)
        · rw [← hb]; simp
    _ = ε + ∑ b, q.bLaw P (some (st.x, st.inc)) b * (q.bridge P hd b).E (bad P q st u₀ P₀) := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, q.sum_bLaw P hd, one_mul]

end CriticalCounting.Walks.Prop31.Scale
