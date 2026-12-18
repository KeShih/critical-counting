import CriticalCounting.Walks.Prop31.Scale.MainCase

/-!
# Walks/Prop31/Scale/OneScale: the single-scale tail bound (B1 S16)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "One scale"
(`paper/critical-counting-walks.tex`):

> Hence it suffices to bound by `e^{-5L}` the squared mass with more than `P` active intervals at
> any one scale. [...] Conditional on these endpoints, the intervals are independent [...] Adding
> the discarded parts, the squared mass at one scale above order `k + r` is at most `e^{-5L}`.

Blueprint `B1-sec4.md` S16 (with R-B1 MINOR 2: `k ≥ L` by `k = max(L, ⌈2e^{11} L P₄⌉)`).

## Result

**`oneScale`** (`2 ≤ d`, `U ⊇ [0,A₀]^d`, Lemma 4.1 in the form `I41 d U`): there are `C, K` such
that for every graph `G` on `n` vertices with an injective port numbering, every good directed
query `st` with predecessor `u₀`, every depth `t`, every `f` analytic on `U` with `|f| ≤ 1` there,
every integer `L ≥ C + log(n+2)` and **every** partition `q` of `[0, t]` into consecutive intervals:
`Tail_{>⌊C L^K⌋}(rd; q) = Σ_b π(b) τ^{ν_b}_{>⌊C L^K⌋}(rd ∘ concat) ≤ e^{-5L}`.

The path bound I-51 is not a hypothesis: it is proved (`i51`, from L3).

Proof (B1 S16): `τ_b(g) ≤ 2τ_b(g₁) + 2‖g_b − (g₁)_b‖²`; the second sums to `≤ e^{-L⁴}` (S8 + I-51);
split the boundaries into small transitions (S9), small pass probabilities (S10), no good witness
(S11) and the kept ones (`main_case`); then `final_arith`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.Walks.Prop31.Anova

lemma tail_zero_fun {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (ν : PW Ω) (r : ℕ) : ν.tail r (fun _ => 0) = 0 := by
  unfold PW.tail
  refine sum_eq_zero fun A _ => ?_
  rw [ν.anova_zero]
  simp [PW.nsq, PW.E]

set_option maxHeartbeats 1000000 in
/-- **S16 (OneScale)**. -/
theorem oneScale {d : ℕ} (hd2 : 2 ≤ d) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (h41 : I41 d U) :
    ∃ (C : ℝ) (K : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (P : PortNumbering G d) (st : HState V d), PortInj P → P.Good st →
      ∀ u₀ : V, P.nbr st.x st.inc = some u₀ →
      ∀ (t : ℕ) (f : (Fin d → ℂ) → ℂ), DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
      ∀ L : ℕ, C + Real.log ((Fintype.card V : ℝ) + 2) ≤ L → ∀ q : Part t,
        q.condTail P (lt_of_lt_of_le (by norm_num) hd2) (some (st.x, st.inc)) (rd P st t f)
          ⌊C * (L : ℝ) ^ K⌋₊ ≤ Real.exp (-(5 * (L : ℝ))) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hd2
  obtain ⟨C₀, K₀, h51⟩ := i51 hd2
  set C0 := max C₀ 1 with hC0def
  have hC0 : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₄, K₄, hC₄, h41'⟩ := h41 (20 * C0) (K₀ + 4) (by positivity)
  set A := 2 + 2 * Real.exp 11 * C₄ with hA
  set C := max (max C0 C₄) (max (8 + Real.log (6 * ((d : ℝ) + 2))) (max 12 (257 * A))) with hCdef
  refine ⟨C, K₄ + 2, ?_⟩
  intro V _ _ G _ P st hP hs u₀ hu t f hfd hf1 L hLC q
  -- the lower bounds on `L`
  have hlog0 : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _); linarith)
  have hCge : ∀ x, x ≤ C → x + Real.log ((Fintype.card V : ℝ) + 2) ≤ L := fun x hx => by linarith
  have hL12 : (12 : ℝ) ≤ L := by
    have := hCge 12 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith
  have hL4 : 4 ≤ L := by exact_mod_cast (show (4 : ℝ) ≤ L by linarith)
  have hLC0 : C0 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L :=
    hCge _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLC₀ : C₀ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L :=
    le_trans (by linarith [le_max_left C₀ 1]) hLC0
  have hLC₄ : C₄ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L :=
    hCge _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hLd : 8 + Real.log (6 * ((d : ℝ) + 2)) ≤ L := by
    have := hCge _ (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have hn : (Fintype.card V : ℝ) + 2 ≤ Real.exp L := by
    rw [← Real.exp_log (show (0 : ℝ) < Fintype.card V + 2 by positivity)]
    exact Real.exp_le_exp.2 (by linarith [le_trans hC0.le (le_max_left C0 C₄)])
  -- the parameters
  set P₀ := C0 * (L : ℝ) ^ K₀ with hP₀
  set ε := Real.exp (-(L : ℝ) ^ 2) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set k := max L ⌈2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄)⌉₊ with hk
  have hkL : L ≤ k := le_max_left _ _
  have hk2 : 2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄) ≤ k := by
    have h1 : ⌈2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄)⌉₊ ≤ k := le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
  set Kt := k + 16 * (10 * L + 2 * k * (L + 1) + 2) with hKt
  -- the order bound
  have hKtle : Kt ≤ ⌊C * (L : ℝ) ^ (K₄ + 2)⌋₊ := by
    refine Nat.le_floor ?_
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (K₄ + 1) := one_le_pow₀ hL1
    have hLLp : (L : ℝ) ≤ (L : ℝ) ^ (K₄ + 1) := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
    have hkA : (k : ℝ) ≤ A * (L : ℝ) ^ (K₄ + 1) := by
      have h1 : (k : ℝ) ≤ L + (2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄) + 1) := by
        have hX0 : 0 ≤ 2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄) := by positivity
        rw [hk, Nat.cast_max]
        refine max_le (by linarith) ?_
        have := Nat.ceil_lt_add_one hX0
        linarith
      have h2 : 2 * Real.exp 11 * L * (C₄ * (L : ℝ) ^ K₄) = 2 * Real.exp 11 * C₄ * (L : ℝ) ^ (K₄ + 1) := by
        rw [pow_succ]; ring
      rw [h2] at h1
      rw [hA]; nlinarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hsum : ((Kt : ℕ) : ℝ) ≤ 257 * k * L := by
      rw [hKt]; push_cast; nlinarith
    calc ((Kt : ℕ) : ℝ) ≤ 257 * k * L := hsum
      _ ≤ 257 * (A * (L : ℝ) ^ (K₄ + 1)) * L := by nlinarith
      _ = 257 * A * (L : ℝ) ^ (K₄ + 2) := by rw [pow_succ _ (K₄ + 1)]; ring
      _ ≤ C * (L : ℝ) ^ (K₄ + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  -- reduce to the order `Kt`
  have hmono : q.condTail P hd (some (st.x, st.inc)) (rd P st t f) ⌊C * (L : ℝ) ^ (K₄ + 2)⌋₊ ≤
      q.condTail P hd (some (st.x, st.inc)) (rd P st t f) Kt := by
    unfold Part.condTail
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (PW.tail_mono hKtle _) (q.bLaw_nonneg P _ b)
  refine hmono.trans ?_
  -- no live word: nothing to prove
  by_cases ht : t < Fintype.card V
  swap
  · have hz : (fun u : ∀ a : Fin q.m, Word d (q.len a) => rd P st t f (q.concat u)) = fun _ => 0 := by
      funext u
      simp only [rd]
      rw [if_neg]
      intro h
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 h
      exact ht (lt_of_lt_of_le (P.runF_lt_card hs hs') (card_le_univ _))
    unfold Part.condTail
    rw [hz]
    simp only [tail_zero_fun, mul_zero, sum_const_zero]
    exact (Real.exp_pos _).le
  have hmn : q.m ≤ Fintype.card V := (q.m_le).trans ht.le
  have hg1 : ∀ u, ‖gq P q st f u‖ ≤ 1 := fun u => norm_gq_le P q st f hd2 hs hU hf1 u
  -- the bad event
  have hbad : (q.unif hd).E (bad P q st u₀ P₀) ≤ Real.exp (-((L : ℝ) ^ 4)) := by
    refine unif_bad_le P q hd st u₀ P₀ hs hu ?_
    have h := h51 V G P hP st.x st.inc u₀ (insert u₀ st.S) hu (mem_insert_of_mem hs.1) L hLC₀ t
    refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun w hw => ?_)) (by positivity)
    rw [mem_filter] at hw ⊢
    obtain ⟨-, hSA, y, hy, hlt⟩ := hw
    refine ⟨mem_univ _, hSA, y, hy, lt_of_le_of_lt ?_ hlt⟩
    rw [hP₀]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- per boundary
  have hper : ∀ b : Fin (q.m + 1) → Option (Dart V d),
      q.bLaw P (some (st.x, st.inc)) b * (q.bridge P hd b).tail Kt (gq P q st f) ≤
        2 * (q.bLaw P (some (st.x, st.inc)) b *
          (if ∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then 1 else 0)) +
        2 * (q.bLaw P (some (st.x, st.inc)) b * (if ∃ a, massA P q hd st u₀ P₀ b a < ε then
          (q.bridge P hd b).nsq (Fq P q st u₀ f P₀ b) else 0)) +
        2 * (q.bLaw P (some (st.x, st.inc)) b *
          (if (q.bridge P hd b).E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε then
            (q.bridge P hd b).nsq (Fq P q st u₀ f P₀ b) else 0)) +
        2 * (q.bLaw P (some (st.x, st.inc)) b * (2 * Real.exp (-(10 * (L : ℝ))))) +
        2 * (q.bLaw P (some (st.x, st.inc)) b *
          (q.bridge P hd b).nsq (fun u => gq P q st f u - Fq P q st u₀ f P₀ b u)) := by
    intro b
    set π := q.bLaw P (some (st.x, st.inc)) b
    set ν := q.bridge P hd b
    have hπ0 : 0 ≤ π := q.bLaw_nonneg P _ b
    have hsplit : ν.tail Kt (gq P q st f) ≤ 2 * ν.tail Kt (Fq P q st u₀ f P₀ b) +
        2 * ν.nsq (fun u => gq P q st f u - Fq P q st u₀ f P₀ b u) := by
      have h := ν.tail_add_le Kt (Fq P q st u₀ f P₀ b) (fun u => gq P q st f u - Fq P q st u₀ f P₀ b u)
      simp only [add_sub_cancel] at h
      exact h.trans (by linarith [ν.tail_le_nsq Kt (fun u => gq P q st f u - Fq P q st u₀ f P₀ b u)])
    have hnsq1 : ν.nsq (Fq P q st u₀ f P₀ b) ≤ 1 := by
      refine le_trans (ν.E_mono (h := fun _ => 1) fun u => ?_) (le_of_eq (ν.E_const 1))
      rw [Complex.normSq_eq_norm_sq, Fq, norm_mul]
      have h1 := hg1 u
      have h2 := norm_accI_le P q (insert u₀ st.S) P₀ b u
      have : ‖gq P q st f u‖ * ‖accI P q (insert u₀ st.S) P₀ b u‖ ≤ 1 := by
        nlinarith [norm_nonneg (gq P q st f u), norm_nonneg (accI P q (insert u₀ st.S) P₀ b u)]
      nlinarith [norm_nonneg (gq P q st f u), norm_nonneg (accI P q (insert u₀ st.S) P₀ b u),
        mul_nonneg (norm_nonneg (gq P q st f u)) (norm_nonneg (accI P q (insert u₀ st.S) P₀ b u))]
    have hτ : ν.tail Kt (Fq P q st u₀ f P₀ b) ≤ ν.nsq (Fq P q st u₀ f P₀ b) := ν.tail_le_nsq _ _
    have hτ0 : 0 ≤ ν.tail Kt (Fq P q st u₀ f P₀ b) := ν.tail_nonneg _ _
    have hnsq0 : 0 ≤ ν.nsq (Fq P q st u₀ f P₀ b) := ν.nsq_nonneg _
    -- the classification of the boundary
    have hcls : π * ν.tail Kt (Fq P q st u₀ f P₀ b) ≤
        π * (if ∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε then 1 else 0) +
        π * (if ∃ a, massA P q hd st u₀ P₀ b a < ε then ν.nsq (Fq P q st u₀ f P₀ b) else 0) +
        π * (if ν.E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε then
            ν.nsq (Fq P q st u₀ f P₀ b) else 0) +
        π * (2 * Real.exp (-(10 * (L : ℝ)))) := by
      rcases hπ0.lt_or_eq with hbpos | hbz
      · have hnn : ∀ (c : Prop) [Decidable c] (x : ℝ), 0 ≤ x → 0 ≤ π * (if c then x else 0) :=
          fun c _ x hx => mul_nonneg hπ0 (by split_ifs <;> [exact hx; exact le_rfl])
        have he : 0 ≤ π * (2 * Real.exp (-(10 * (L : ℝ)))) := by positivity
        by_cases hTr : ∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε
        · have h1 : π * ν.tail Kt (Fq P q st u₀ f P₀ b) ≤ π * 1 :=
            mul_le_mul_of_nonneg_left (hτ.trans hnsq1) hπ0
          rw [if_pos hTr]
          linarith [hnn (∃ a, massA P q hd st u₀ P₀ b a < ε) _ hnsq0,
            hnn (ν.E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε) _ hnsq0]
        by_cases hPa : ∃ a, massA P q hd st u₀ P₀ b a < ε
        · rw [if_pos hPa]
          have h1 : π * ν.tail Kt (Fq P q st u₀ f P₀ b) ≤ π * ν.nsq (Fq P q st u₀ f P₀ b) :=
            mul_le_mul_of_nonneg_left hτ hπ0
          linarith [hnn (∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε) 1
            zero_le_one, hnn (ν.E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε) _ hnsq0]
        by_cases hWi : ν.E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε
        · rw [if_pos hWi]
          have h1 : π * ν.tail Kt (Fq P q st u₀ f P₀ b) ≤ π * ν.nsq (Fq P q st u₀ f P₀ b) :=
            mul_le_mul_of_nonneg_left hτ hπ0
          linarith [hnn (∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε) 1
            zero_le_one, hnn (∃ a, massA P q hd st u₀ P₀ b a < ε) _ hnsq0]
        · push Not at hTr hPa hWi
          have hmain := main_case (b := b) (f := f) (hd := hd) hd2 hP hs hu hU hfd hf1 hC0 hC₄ h41'
            hL4 hLC₄ hn hkL hk2 hP₀ hbpos hTr hPa hWi
          have h1 : π * ν.tail Kt (Fq P q st u₀ f P₀ b) ≤ π * (2 * Real.exp (-(10 * (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left hmain hπ0
          linarith [hnn (∃ a : Fin q.m, Part.trans P (q.len a) (b a.castSucc) (b a.succ) < ε) 1
            zero_le_one, hnn (∃ a, massA P q hd st u₀ P₀ b a < ε) _ hnsq0,
            hnn (ν.E (fun u => passInd P q st u₀ P₀ b u * Wind P q st u₀ P₀ u) < ε) _ hnsq0]
      · rw [← hbz]; simp
    have := mul_le_mul_of_nonneg_left hsplit hπ0
    nlinarith [this, hcls]
  -- sum over the boundaries
  have hsum := sum_le_sum fun b (_ : b ∈ univ) => hper b
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hS9 := sum_tr_le P q hd st (le_of_lt hε0)
  have hS10 := sum_pa_le P q hd st u₀ f P₀ hd2 hs hu hU hf1 (le_of_lt hε0)
  have hS11 := sum_wit_le P q hd st u₀ f P₀ hd2 hs hu hU hf1 (le_of_lt hε0)
  have hS8 := sum_nsq_sub_le P q hd st u₀ f P₀ hu hg1
  have hπsum : ∑ b, q.bLaw P (some (st.x, st.inc)) b * (2 * Real.exp (-(10 * (L : ℝ)))) =
      2 * Real.exp (-(10 * (L : ℝ))) := by
    rw [← sum_mul, q.sum_bLaw P hd, one_mul]
  have hcond : q.condTail P hd (some (st.x, st.inc)) (rd P st t f) Kt =
      ∑ b, q.bLaw P (some (st.x, st.inc)) b * (q.bridge P hd b).tail Kt (gq P q st f) := rfl
  rw [hcond]
  -- the final arithmetic
  have hX : ((q.m : ℝ) * (Fintype.card (Option (Dart V d)) : ℝ) + 2) ≤
      ((d : ℝ) + 2) * Real.exp (2 * (L : ℝ)) := by
    have hcardO : (Fintype.card (Option (Dart V d)) : ℝ) = Fintype.card V * (d + 1) + 1 := by
      simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hm : (q.m : ℝ) ≤ Fintype.card V := by exact_mod_cast hmn
    have hn2 : ((Fintype.card V : ℝ) + 2) ^ 2 ≤ Real.exp (2 * (L : ℝ)) := by
      rw [show 2 * (L : ℝ) = (2 : ℕ) * L by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hn 2
    rw [hcardO]
    have hV0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h1 : (q.m : ℝ) * (Fintype.card V * (d + 1) + 1) ≤
        (Fintype.card V : ℝ) * (Fintype.card V * (d + 1) + 1) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have h2 : ((d : ℝ) + 2) * ((Fintype.card V : ℝ) + 2) ^ 2 -
        ((Fintype.card V : ℝ) * (Fintype.card V * (d + 1) + 1) + 2) =
        (Fintype.card V : ℝ) ^ 2 + (4 * d + 7) * Fintype.card V + 4 * d + 6 := by ring
    have h3 : 0 ≤ (Fintype.card V : ℝ) ^ 2 + (4 * d + 7) * Fintype.card V + 4 * d + 6 := by
      positivity
    have h4 := mul_le_mul_of_nonneg_left hn2 (show (0 : ℝ) ≤ (d : ℝ) + 2 by positivity)
    linarith only [h1, h2, h3, h4]
  have hfin := final_arith (d := d) (L := (L : ℝ)) (by linarith) hLd
    (X := (q.m : ℝ) * (Fintype.card (Option (Dart V d)) : ℝ) + 2) (by positivity) hX
  have hb4 := hbad
  linarith only [hsum, hS9, hS10, hS11, hS8, hπsum, hfin, hb4]

end CriticalCounting.Walks.Prop31.Scale
