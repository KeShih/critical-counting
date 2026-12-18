import CriticalCounting.Walks.Prop31.Word.Concrete
import CriticalCounting.Walks.Prop31.Word.Marg

/-!
# Walks Prop 3.1, lane L13: the continuation of a word node (B4.2.8, B4.2.13)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 787–791, 813–815):

> From `a_t` continue the raw word to sites `y_s` with `y_0 = a_t`. Let `V_s` be the graph with
> `D_p, D_{<t}` and all earlier continuation emissions removed. Stop on a fixed failure common to
> both queries, when `v` has already been erased, or when `G_{V_s,≤R_0}(y_s, v) ≥ τ_0`. [...] Also
> stop at the path cutoff [...] for the fresh prefix together with its continuation.
> [...] From each ordinary `t` restart the nominal continuation `γ` with its incoming dart. Use the
> same stops but remove the time limit of the word. This only increases `Q_t`.

Blueprint B4.2.8 (continuation, stops (a)–(d)) and B4.2.13 ("Given `ℱ_t` the future raw slots of
the word are uniform, i.e. the word's future is the continuation `γ` from `ν_t`; along it the nodes,
`Z`, `M`, `b'` coincide with the continuation's (same sites, same priors `A_t ∪ C_{<s} = A_{t+s}`).
Every run end other than `ℓ_j` is one of the stops (a)–(d), so `σ₀ − t ≤ σ` and `Q_t ≤ Q̂_t`"),
with Rep-4 (the cutoff is part of the run end; here: part of `oC`).

## Objects (for a word `χ : Word d L`, a departure `t`, a continuation word `γ : Word d H`)
`cDart` (darts `drt P β_t γ s`), `cSite` (`y_s`), `cR` (`ω`-independent residual `R_t ∖ C_{<s}`),
`cWf` (residual with vacancies), `cList` (list of the fresh prefix through `t` plus `y_1..y_s`),
`cStop` ((a) ∨ (b) ∨ (c) ∨ (d)), `cSig` (`σ = ` first stop, or `H`), `cM` (`M^γ_s`), `cB` (`b'^γ_s`),
`cZ` (`‖Z_s‖ = ‖W̃_s u‖`), `Qhat` (`Q̂_t = E_γ Σ_{s<σ}(M_t + M^γ_s)^{r−2}(b'^γ_s)²`).

## Main statements
* `erUp_shift`, `wDart_cont`, `emit_cont`, `Wf_cont`, `Rt_cont`, `preL_cont`: node coincidence
  (word node `t + s` = continuation node `s` when `γ` reads the word from `t`).
* `oC_cont`, `μC_cont`, `βC_cont`.
* **`predQ_le_Qhat`**: `Q_t ≤ Q̂_t` on every run (L11's `predQ` on the raw word space), for any
  horizon `H ≥ L − t`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

section Shift

variable (P : PortNumbering G d)

/-- Erasures of a sub-block. -/
lemma erUp_shift (β : Option (Dart V d)) {T ℓ p : ℕ} (w : Word d T) (v : Word d ℓ)
    (hp : p + ℓ ≤ T) (hv : ∀ i (h : i < ℓ), v ⟨i, h⟩ = w ⟨p + i, by omega⟩) (i : ℕ) (hi : i ≤ ℓ) :
    erUp P β w (p + i) = erUp P β w p ∪ erUp P (drt P β w p) v i := by
  induction i with
  | zero => simp [erUp_zero]
  | succ i ih =>
    rw [← add_assoc, erUp_succ, ih (by omega), erUp_succ, stepEr_shift P β w v hp hv (by omega),
      union_assoc]

end Shift

namespace Ctx

variable (c : Ctx V d Ω) (P : PortNumbering G d) {L H : ℕ}

/-- Continuation darts from the word dart `β_t`. -/
abbrev cDart (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : Option (Dart V d) :=
  drt P (wDart P c.σ₀ χ t) γ s

/-- Continuation sites `y_s`. -/
abbrev cSite (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : Option V :=
  (c.cDart P χ t γ s).map Prod.fst

/-- `ω`-independent residual `V_s = R_t ∖ C_{<s}` of the continuation node `s`. -/
def cR (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : Finset V :=
  cRes P (c.Rt P χ t) (wDart P c.σ₀ χ t) γ s

/-- Residual map (with vacancies) of the continuation node `s`. -/
def cWf (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : Lift.Asg Ω → Finset V := fun a =>
  cRes P (c.Wf P χ t a) (wDart P c.σ₀ χ t) γ s

/-- The list of the fresh prefix through `t` plus the continuation sites `y_1, …, y_s`. -/
def cList (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) (z : V) : ℝ :=
  c.preL P χ t z + ∑ i ∈ range s, nbO G (c.cSite P χ t γ (i + 1)) z

/-- The stops (a)–(d) at the continuation node `s`. -/
def cStop (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : Prop :=
  Exc G d (c.cR P χ t γ s) c.R₀ c.τ₀ (c.cSite P χ t γ s) (c.vT P) ∨
    ¬ AccLe G d c.Sst (c.cList P χ t γ s) c.Scut

/-- The stopping time `σ` of the continuation (`H` if it never stops). -/
def cSig (χ : Word d L) (t : ℕ) (γ : Word d H) : ℕ := by
  classical exact hitTime H (c.cStop P χ t γ)

/-- `M^γ_s`. -/
def cM (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : ℝ :=
  Mnode P c.ρw c.α c.s c.sg c.κ₀ c.b (c.vT P) (c.cWf P χ t γ s) (c.cDart P χ t γ s) c.u

/-- `b'^γ_s`. -/
def cB (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : ℝ :=
  c.bp (c.vT P) (c.cWf P χ t γ s) (c.cDart P χ t γ s)

/-- `‖Z^γ_s‖ = ‖W̃_s u‖`. -/
def cZ (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) : ℝ :=
  nrm c.ρw c.s (lift c.ρw c.α c.s c.sg
    (nodeW G d c.κ₀ c.b (c.vT P) (c.cWf P χ t γ s) (c.cSite P χ t γ s)) c.u)

/-- `Q̂_t = E_γ Σ_{s<σ} (M_t + M^γ_s)^{r−2} (b'^γ_s)²` (uniform continuation words of length `H`). -/
def Qhat (H : ℕ) (r : ℝ) (χ : Word d L) (t : ℕ) : ℝ :=
  ((d : ℝ)⁻¹) ^ H * ∑ γ : Word d H, ∑ s ∈ range (c.cSig P χ t γ),
    (c.μC P χ t + c.cM P χ t γ s) ^ (r - 2) * c.cB P χ t γ s ^ 2

/-! ### Node coincidence -/

section Coinc

variable {χ χ' : Word d L} {t : ℕ} {γ : Word d H}

/-- The word's letters from `t` on. -/
def suffix (χ' : Word d L) (t : ℕ) : Word d (L - t) := fun i => χ' ⟨t + i, by omega⟩

lemma suffix_eq {χ' : Word d L} {t : ℕ} (ht : t ≤ L) (i : ℕ) (h : i < L - t) :
    suffix χ' t ⟨i, h⟩ = χ' ⟨t + i, by omega⟩ := rfl

variable (hfib : χ' ∈ prefSet L t χ) (hcont : Cont t χ' γ) (ht : t ≤ L)
include hfib hcont ht

lemma pre_agree : ∀ i : Fin L, (i : ℕ) < t → χ i = χ' i := fun i hi =>
  ((mem_filter.1 hfib).2 i hi).symm

lemma wDart_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    wDart P c.σ₀ χ' (t + s) = c.cDart P χ t γ s := by
  rw [wDart, drt_shift P _ χ' (suffix χ' t) (by omega) (fun i h => rfl) s hs]
  rw [← wDart, ← wDart_congr P c.σ₀ ht (pre_agree hfib hcont ht)]
  refine drt_congr P _ s hs hsH fun i hi hi' his => ?_
  exact (hcont ⟨i, hi'⟩ (show t + i < L by omega)).symm

lemma emit_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    emit P c.σ₀ χ' (t + s) = emit P c.σ₀ χ t ∪ erUp P (wDart P c.σ₀ χ t) γ s := by
  rw [emit, erUp_shift P _ χ' (suffix χ' t) (by omega) (fun i h => rfl) s hs, ← emit,
    ← emit_congr P c.σ₀ ht (pre_agree hfib hcont ht), ← wDart,
    ← wDart_congr P c.σ₀ ht (pre_agree hfib hcont ht)]
  congr 1
  refine erUp_congr P _ hs hsH fun i hi hi' his => ?_
  exact (hcont ⟨i, hi'⟩ (show t + i < L by omega)).symm

lemma Wf_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) (a : Lift.Asg Ω) :
    c.Wf P χ' (t + s) a = c.cWf P χ t γ s a := by
  simp only [Wf, wResF, wRes, cWf, cRes, emit_cont c P hfib hcont ht hs hsH, sdiff_union']

lemma Rt_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    c.Rt P χ' (t + s) = c.cR P χ t γ s := by
  simp only [Rt, wRes, cR, cRes, emit_cont c P hfib hcont ht hs hsH, sdiff_union']

lemma wPiv_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    wPiv P c.σ₀ χ' (t + s) = c.cSite P χ t γ s := by
  simp only [wPiv, cSite, wDart_cont c P hfib hcont ht hs hsH]

lemma preL_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    c.preL P χ' (t + s) = c.cList P χ t γ s := by
  funext z
  simp only [preL, cList]
  rw [show t + s + 1 = (t + 1) + s by omega, sum_range_add, ← add_assoc]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [wPiv_congr P c.σ₀ (t := i) (by have := mem_range.1 hi; omega)
      (fun k hk => (pre_agree hfib hcont ht k (by have := mem_range.1 hi; omega)).symm)]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [show t + 1 + i = t + (i + 1) by omega, wPiv_cont c P hfib hcont ht (by omega) (by omega)]

lemma μC_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    c.μC P χ' (t + s) = c.cM P χ t γ s := by
  simp only [μC, cM, wDart_cont c P hfib hcont ht hs hsH]
  congr 1
  funext a
  exact Wf_cont c P hfib hcont ht hs hsH a

lemma βC_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    c.βC P χ' (t + s) = c.cB P χ t γ s := by
  simp only [βC, cB, wDart_cont c P hfib hcont ht hs hsH]
  congr 1
  funext a
  exact Wf_cont c P hfib hcont ht hs hsH a

lemma oC_cont {s : ℕ} (hs : s ≤ L - t) (hsH : s ≤ H) :
    c.oC P χ' (t + s) ↔ t + s < L ∧ ¬ c.cStop P χ t γ s := by
  simp only [oC, cStop, Rt_cont c P hfib hcont ht hs hsH, wPiv_cont c P hfib hcont ht hs hsH,
    preL_cont c P hfib hcont ht hs hsH, not_or, not_not]

end Coinc

/-! ### `Q_t ≤ Q̂_t` -/

lemma lt_hitTime {T : ℕ} {Q : ℕ → Prop} [DecidablePred Q] {s : ℕ} (hsT : s < T)
    (h : ∀ s' ≤ s, ¬ Q s') : s < hitTime T Q := by
  unfold hitTime
  rw [Nat.lt_find_iff]
  intro m hm hm'
  rcases hm' with hm' | hm'
  · omega
  · exact h m hm hm'

/-- **`Q_t ≤ Q̂_t`** (B4.2.13): on every run, L11's conditional prediction `Q_t` on the raw word
space is at most the continuation average `Q̂_t` (no time limit, horizon `H ≥ L − t`). -/
theorem predQ_le_Qhat (hd : 0 < d) {r : ℝ} (χ : Word d L) {k₀ t : ℕ} (hk : k₀ ≤ t)
    (htτ : t < tauR (fun t χ => c.oC P χ t) k₀ χ) (hH : L - t ≤ H) :
    (wordFilt d L hd).predQ (tauR (fun t χ => c.oC P χ t) k₀) (fun t χ => c.βC P χ t)
      (fun t χ => c.μC P χ t) r t χ ≤ c.Qhat P H r χ t := by
  classical
  have htL : t ≤ L := (lt_of_mem_tauR htτ).le
  unfold FinFilt.predQ Qhat
  refine condE_le_cont hd htL hH _ _ χ fun χ' hfib γ hcont => ?_
  -- the run of `χ'` from `t` stays inside the continuation before its stop
  have hsame : (wordFilt d L hd).same t χ χ' := fun i hi => ((mem_filter.1 hfib).2 i hi).symm
  have hstop := runEnd_isStop (ℓ := L) hd (o := fun t χ => c.oC P χ t) (fun t => c.meas_oC P hd t) k₀
  have htτ' : t < tauR (fun t χ => c.oC P χ t) k₀ χ' := (hstop.lt_iff hsame).1 htτ
  set τ' := tauR (fun t χ => c.oC P χ t) k₀ χ'
  have hτL : τ' ≤ L := runEnd_le k₀
  have hμt : c.μC P χ' t = c.μC P χ t := (c.meas_μC P hd t χ χ' hsame).symm
  have hIco : Ico t τ' = (range (τ' - t)).map (addLeftEmbedding t) := by
    ext x; simp only [mem_Ico, mem_map, mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - t, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [hIco, sum_map]
  have hterm : ∀ s ∈ range (τ' - t), (c.μC P χ' t + c.μC P χ' (t + s)) ^ (r - 2) *
      c.βC P χ' (t + s) ^ 2 = (c.μC P χ t + c.cM P χ t γ s) ^ (r - 2) * c.cB P χ t γ s ^ 2 := by
    intro s hs
    have hs' := mem_range.1 hs
    rw [hμt, μC_cont c P hfib hcont htL (by omega) (by omega),
      βC_cont c P hfib hcont htL (by omega) (by omega)]
  simp only [addLeftEmbedding_apply]
  rw [sum_congr rfl hterm]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => ?_)
  · have hs' := mem_range.1 hs
    refine mem_range.2 ?_
    unfold cSig
    refine lt_hitTime (by omega) fun s' hs'' hstop' => ?_
    have ho : c.oC P χ' (t + s') := ord_of_mem_tauR (o := fun t χ => c.oC P χ t) (k₀ := k₀)
      (by omega) (by omega)
    exact ((oC_cont c P hfib hcont htL (by omega) (by omega)).1 ho).2 hstop'
  · have h1 : 0 ≤ c.μC P χ t + c.cM P χ t γ s :=
      add_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _)) ((Real.sqrt_nonneg _).trans (le_max_left _ _))
    exact mul_nonneg (Real.rpow_nonneg h1 _) (sq_nonneg _)

end Ctx

end CriticalCounting.Walks.Prop31.Word
