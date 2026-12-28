import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node RESTART: exponential tail of the running maximum by restarts

Source: `proof/walks.md` line 17 ("When an estimate uses only an increasing sequence of crossing
times, a uniform expected future increase bound and bounded overshoot likewise give an exponential
tail by Markov's inequality and restart") and line 320 ("Starting at `Y(P_0)=0`, restart each time
the value first exceeds its value at the previous restart by `2C_d` … At each restart the
conditional probability of another one is at most `1/2` and the overshoot is bounded."). Frozen
statement: `RestartStmt` (`WalksT2Stmts.lean`), template `restart_node` (`WalksT2Sub.lean`).

## Proof (list model, unnormalized masses)

Fix `C, J ≥ 0`, put `A = 2C + 1`, `Δ = A + J = 2C + J + 1`, `c = log(3/2)/Δ`, `K = 6 e^{cJ}`.

* `w15bRestart_tail`: for every live prefix `τ` and every `k`,
  `Σ_{l ⊒ τ} Pr(P = l) 1{supFrom Y τ l ≥ Y τ + kΔ} ≤ 2^{-k} π(τ)`. Induction on `k` (for all `τ`
  at once). The first prefixes `σ ⊒ τ` with `Y σ ≥ Y τ + A` form an antichain `H`; by the exact law
  of total probability `sum_disp_ext` and Markov with the (29)-hypothesis,
  `Σ_{σ ∈ H} π(σ) ≤ π(τ)/2`. The overshoot is `Y σ < Y τ + A + J` (the last step into `σ` is a
  fresh step from a prefix still below the level; jump bound). A display reaching `Y τ + (k+1)Δ`
  passes through a first crossing `σ ∈ H` and from there reaches `Y σ + kΔ`.
* `restart_proof`: on a live display `supPref Y = supFrom Y [a]`
  (`w15bRestart_supPref_eq_supFrom`), and
  `e^{cZ} ≤ Σ_k 1{Z ≥ kΔ} (3/2)^{k+1}` (`Z = supFrom Y [a] − Y [a]`, finitely many `k`), so
  `stopE ≤ e^{cJ} Σ_k (3/2)^{k+1} 2^{-k} ≤ 6 e^{cJ}`.

## Reused (exact names)

`Walks.sum_disp_ext` (exact law of total probability), `Walks.disp_nonneg`, `Walks.sufCls`,
`Walks.mem_sufCls`, `Walks.sufCls_start`, `Walks.exists_fresh_of_suffix`, `Walks.live_of_suffix`,
`Walks.live_ne_nil`, `Walks.suffix_start`, `Walks.singleton_live`, `Walks.mem_liveSet`,
`Walks.liveWt_nonneg`, `Walks.liveWt_singleton`, `Walks.supPref_attained`, `Walks.le_supPref`, `Walks.supPref_mono`
(WalksT2Help); core `List.suffix_or_suffix_of_suffix`, `List.suffix_of_suffix_length_le`,
`List.suffix_cons_iff`, `List.IsSuffix.eq_of_length`; Mathlib `geom_sum_Ico_le_of_lt_one`,
`Real.exp_nat_mul`, `Finset.exists_min_image`, `Finset.sum_biUnion`, `Nat.floor_le`,
`Nat.lt_floor_add_one`.
Pattern only: `CriticalCounting.Walks.Prop31.Predict.CrossingMain.crossings_tail` (level-by-level
`2^{-j}` tail); its `FinFilt` martingale framework is not needed on the list model.

No hypotheses beyond those of the frozen statement; the proof is complete (standard axioms only).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-! ### `supFrom`: domination, attainment, and the start -/

section supfrom

variable {W : Type*} [DecidableEq W]

lemma w15bRestart_supFrom_unfold (F : List W → ℝ) (τ l : List W) :
    supFrom F τ l = supPref (fun σ => if τ <:+ σ then F σ else 0) l := rfl

/-- Every value `F ρ` with `τ ⊑ ρ ⊑ l`, `ρ ≠ []`, is at most `supFrom F τ l`. -/
lemma w15bRestart_le_supFrom (F : List W → ℝ) {τ ρ l : List W} (h1 : τ <:+ ρ) (h2 : ρ <:+ l)
    (hne : ρ ≠ []) : F ρ ≤ supFrom F τ l := by
  obtain ⟨x, ρ', rfl⟩ := List.exists_cons_of_ne_nil hne
  have h : (if τ <:+ x :: ρ' then F (x :: ρ') else 0) ≤
      supPref (fun σ => if τ <:+ σ then F σ else 0) (x :: ρ') :=
    le_supPref (fun σ => if τ <:+ σ then F σ else 0) x ρ'
  rw [if_pos h1] at h
  exact h.trans (supPref_mono _ h2)

/-- A positive `supFrom F τ l` (with `F ≥ 0`) is attained at some `ρ` with `τ ⊑ ρ ⊑ l`. -/
lemma w15bRestart_supFrom_attained {F : List W → ℝ} (hF : ∀ l, 0 ≤ F l) {τ l : List W}
    (hpos : 0 < supFrom F τ l) : ∃ ρ, ρ <:+ l ∧ τ <:+ ρ ∧ ρ ≠ [] ∧ supFrom F τ l = F ρ := by
  have hl : l ≠ [] := by
    rintro rfl
    exact absurd hpos (lt_irrefl 0)
  have hF' : ∀ σ, 0 ≤ (fun σ => if τ <:+ σ then F σ else 0) σ := fun σ => by
    dsimp only
    split_ifs
    · exact hF σ
    · exact le_refl 0
  obtain ⟨σ, hs, hne, he⟩ := supPref_attained (F := fun σ => if τ <:+ σ then F σ else 0) hF' l hl
  have he' : supFrom F τ l = (if τ <:+ σ then F σ else 0) := he
  by_cases hτσ : τ <:+ σ
  · refine ⟨σ, hs, hτσ, hne, ?_⟩
    rw [he', if_pos hτσ]
  · rw [he', if_neg hτσ] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- If every nonempty suffix of `l` extends `τ`, then `supPref F l = supFrom F τ l`. -/
lemma w15bRestart_supPref_eq_supFrom (F : List W → ℝ) (τ : List W) :
    ∀ l : List W, (∀ σ, σ <:+ l → σ ≠ [] → τ <:+ σ) → supPref F l = supFrom F τ l
  | [], _ => rfl
  | x :: l, h => by
    have h1 : τ <:+ x :: l := h _ (List.suffix_refl _) (List.cons_ne_nil x l)
    have h2 := w15bRestart_supPref_eq_supFrom F τ l
      (fun σ hs hne => h σ (hs.trans (List.suffix_cons x l)) hne)
    show max (F (x :: l)) (supPref F l) =
      max (if τ <:+ x :: l then F (x :: l) else 0) (supFrom F τ l)
    rw [if_pos h1, h2]

end supfrom

/-! ### The restart argument on the list model -/

section restart

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- The last step of a live prefix `σ` that properly extends a live prefix `τ`:
`σ = x :: σ'` with `τ ⊑ σ'`, `σ'` live and `x` a fresh neighbour of the head of `σ'`. -/
lemma w15bRestart_last_step {a : V} {τ σ : List V} (hτ : IsLive G a τ) (hσ : IsLive G a σ)
    (hs : τ <:+ σ) (hne : σ ≠ τ) :
    ∃ x σ', σ = x :: σ' ∧ τ <:+ σ' ∧ IsLive G a σ' ∧ x ∈ freshNbrs G σ' := by
  obtain ⟨x, σ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hσ)
  have hτσ' : τ <:+ σ' := by
    rcases List.suffix_cons_iff.1 hs with h | h
    · exact absurd h.symm hne
    · exact h
  have hσ'ne : σ' ≠ [] := by
    rintro rfl
    exact live_ne_nil hτ (List.suffix_nil.1 hτσ')
  have hσ' : IsLive G a σ' := live_of_suffix hσ (List.suffix_cons x σ') hσ'ne
  obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hσ' hσ (List.suffix_cons x σ')
    (fun h => by have := congrArg List.length h; simp at this)
  have hux : u :: σ' = x :: σ' := hsu.eq_of_length (by simp)
  refine ⟨x, σ', rfl, hτσ', hσ', ?_⟩
  rw [List.cons.injEq] at hux
  rw [← hux.1]
  exact hu

/-- **Restart tail** (walks.md line 320). Under the jump bound and the unnormalized (29)-bound `C`
at every live prefix, from every live prefix `τ`:
`Σ_{l ⊒ τ} Pr(P = l) 1{supFrom Y τ l ≥ Y τ + kΔ} ≤ 2^{-k} π(τ)`, `Δ = 2C + J + 1`. -/
theorem w15bRestart_tail (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (Y : List V → ℝ)
    (hY0 : ∀ l, 0 ≤ Y l) {C J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hjump : ∀ τ ∈ liveSet G a, ∀ u ∈ freshNbrs G τ, Y (u :: τ) ≤ Y τ + J)
    (hinc : ∀ τ ∈ liveSet G a,
      ∑ l ∈ sufCls G a τ, disp G d l * (supFrom Y τ l - Y τ) ≤ C * liveWt d τ) :
    ∀ k : ℕ, ∀ τ ∈ liveSet G a,
      ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + (k : ℝ) * (2 * C + J + 1) ≤ supFrom Y τ l),
        disp G d l ≤ (1 / 2 : ℝ) ^ k * liveWt d τ := by
  classical
  set Δ : ℝ := 2 * C + J + 1 with hΔ
  set A : ℝ := 2 * C + 1 with hA
  have hA0 : 0 < A := by rw [hA]; linarith
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hΔA : Δ = A + J := by rw [hΔ, hA]; ring
  have hdisp0 : ∀ l ∈ liveSet G a, 0 ≤ disp G d l := fun l hl => disp_nonneg a hd hdeg hl
  have hsufLive : ∀ {τ l : List V}, l ∈ sufCls G a τ → l ∈ liveSet G a :=
    fun h => (mem_sufCls.1 h).1
  -- Markov at level `A`
  have hmarkov : ∀ τ ∈ liveSet G a,
      ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + A ≤ supFrom Y τ l), disp G d l ≤
        liveWt d τ / 2 := by
    intro τ hτ
    have hτne : τ ≠ [] := live_ne_nil ((mem_liveSet G).1 hτ)
    set S := ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + A ≤ supFrom Y τ l), disp G d l
      with hSdef
    have h1 : A * S ≤ ∑ l ∈ sufCls G a τ, disp G d l * (supFrom Y τ l - Y τ) := by
      rw [hSdef, Finset.mul_sum]
      calc ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + A ≤ supFrom Y τ l), A * disp G d l
          ≤ ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + A ≤ supFrom Y τ l),
              disp G d l * (supFrom Y τ l - Y τ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
            have := hdisp0 l (hsufLive hl1)
            nlinarith
        _ ≤ ∑ l ∈ sufCls G a τ, disp G d l * (supFrom Y τ l - Y τ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun l hl _ => ?_
            have hs := (mem_sufCls.1 hl).2
            exact mul_nonneg (hdisp0 l (hsufLive hl))
              (sub_nonneg.2 (w15bRestart_le_supFrom Y (List.suffix_refl τ) hs hτne))
    have h2 := h1.trans (hinc τ hτ)
    have hL := liveWt_nonneg d τ
    have hS : 0 ≤ S := Finset.sum_nonneg fun l hl =>
      hdisp0 l (hsufLive (Finset.mem_filter.1 hl).1)
    rw [hA] at h2
    nlinarith
  intro k
  induction k with
  | zero =>
    intro τ hτ
    have h := sum_disp_ext (G := G) (d := d) a τ ((mem_liveSet G).1 hτ)
    rw [pow_zero, one_mul, ← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l hl _ => hdisp0 l (hsufLive hl)
  | succ k ih =>
    intro τ hτ
    have hτl := (mem_liveSet G).1 hτ
    -- the first crossings of the level `Y τ + A` after `τ`
    set H := (sufCls G a τ).filter (fun σ => Y τ + A ≤ Y σ ∧
      ∀ ρ ∈ sufCls G a τ, ρ <:+ σ → ρ ≠ σ → Y ρ < Y τ + A) with hHdef
    have hHmem : ∀ σ ∈ H, σ ∈ liveSet G a ∧ τ <:+ σ ∧ Y τ + A ≤ Y σ ∧
        ∀ ρ ∈ sufCls G a τ, ρ <:+ σ → ρ ≠ σ → Y ρ < Y τ + A := by
      intro σ hσ
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hσ
      exact ⟨(mem_sufCls.1 h1).1, (mem_sufCls.1 h1).2, h2, h3⟩
    -- they form an antichain
    have hanti : ∀ σ₁ ∈ H, ∀ σ₂ ∈ H, ∀ l : List V, σ₁ <:+ l → σ₂ <:+ l → σ₁ = σ₂ := by
      have key : ∀ σ₁ ∈ H, ∀ σ₂ ∈ H, σ₁ <:+ σ₂ → σ₁ = σ₂ := by
        intro σ₁ h₁ σ₂ h₂ hs
        by_contra hne
        obtain ⟨hl₁, hτ₁, hY₁, -⟩ := hHmem σ₁ h₁
        obtain ⟨-, -, -, hmin₂⟩ := hHmem σ₂ h₂
        have := hmin₂ σ₁ (mem_sufCls.2 ⟨hl₁, hτ₁⟩) hs hne
        linarith
      intro σ₁ h₁ σ₂ h₂ l hs₁ hs₂
      rcases List.suffix_or_suffix_of_suffix hs₁ hs₂ with h | h
      · exact key σ₁ h₁ σ₂ h₂ h
      · exact (key σ₂ h₂ σ₁ h₁ h).symm
    -- bounded overshoot
    have hover : ∀ σ ∈ H, Y σ < Y τ + Δ := by
      intro σ hσ
      obtain ⟨hl, hτσ, hYσ, hmin⟩ := hHmem σ hσ
      have hne : σ ≠ τ := by
        intro h
        rw [h] at hYσ
        linarith
      obtain ⟨x, σ', hσeq, hτσ', hσ'l, hx⟩ :=
        w15bRestart_last_step hτl ((mem_liveSet G).1 hl) hτσ hne
      have h1 := hjump σ' ((mem_liveSet G).2 hσ'l) x hx
      have h2 := hmin σ' (mem_sufCls.2 ⟨(mem_liveSet G).2 hσ'l, hτσ'⟩)
        (hσeq ▸ List.suffix_cons x σ')
        (fun h => by
          have := congrArg List.length (h.trans hσeq)
          simp at this)
      rw [hσeq] at ⊢
      rw [hΔA]
      linarith
    -- the crossing mass is at most one half
    have hdisjS : Set.PairwiseDisjoint (H : Set (List V)) (fun σ => sufCls G a σ) := by
      intro σ₁ h₁ σ₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl₁ hl₂
      exact hne (hanti σ₁ h₁ σ₂ h₂ l (mem_sufCls.1 hl₁).2 (mem_sufCls.1 hl₂).2)
    have hHwt : ∑ σ ∈ H, liveWt d σ ≤ liveWt d τ / 2 := by
      calc ∑ σ ∈ H, liveWt d σ = ∑ σ ∈ H, ∑ l ∈ sufCls G a σ, disp G d l := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            exact (sum_disp_ext a σ ((mem_liveSet G).1 (hHmem σ hσ).1)).symm
        _ = ∑ l ∈ H.biUnion (fun σ => sufCls G a σ), disp G d l :=
            (Finset.sum_biUnion hdisjS).symm
        _ ≤ ∑ l ∈ (sufCls G a τ).filter (fun l => Y τ + A ≤ supFrom Y τ l), disp G d l := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun l hl _ => hdisp0 l (hsufLive (Finset.mem_filter.1 hl).1)
            intro l hl
            obtain ⟨σ, hσ, hlσ⟩ := Finset.mem_biUnion.1 hl
            obtain ⟨hσl, hτσ, hYσ, -⟩ := hHmem σ hσ
            obtain ⟨hll, hσsl⟩ := mem_sufCls.1 hlσ
            refine Finset.mem_filter.2 ⟨mem_sufCls.2 ⟨hll, hτσ.trans hσsl⟩, ?_⟩
            exact hYσ.trans
              (w15bRestart_le_supFrom Y hτσ hσsl (live_ne_nil ((mem_liveSet G).1 hσl)))
        _ ≤ liveWt d τ / 2 := hmarkov τ hτ
    -- a display reaching `Y τ + (k+1)Δ` passes a first crossing and then gains `kΔ`
    have hincl : (sufCls G a τ).filter
          (fun l => Y τ + ((k + 1 : ℕ) : ℝ) * Δ ≤ supFrom Y τ l) ⊆
        H.biUnion (fun σ => (sufCls G a σ).filter
          (fun l => Y σ + (k : ℝ) * Δ ≤ supFrom Y σ l)) := by
      intro l hl
      obtain ⟨hlτ, hlY⟩ := Finset.mem_filter.1 hl
      obtain ⟨hll, hτl⟩ := mem_sufCls.1 hlτ
      have hkΔ : 0 ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ0.le
      have e : ((k + 1 : ℕ) : ℝ) * Δ = (k : ℝ) * Δ + Δ := by push_cast; ring
      rw [e] at hlY
      have hpos : 0 < supFrom Y τ l := by
        have := hY0 τ
        linarith
      obtain ⟨ρ₀, hρ₀l, hτρ₀, hρ₀ne, hρ₀Y⟩ := w15bRestart_supFrom_attained hY0 hpos
      set Cand := (sufCls G a τ).filter (fun ρ => ρ <:+ l ∧ Y τ + A ≤ Y ρ) with hCand
      have hρ₀C : ρ₀ ∈ Cand := by
        refine Finset.mem_filter.2 ⟨mem_sufCls.2 ⟨(mem_liveSet G).2
          (live_of_suffix ((mem_liveSet G).1 hll) hρ₀l hρ₀ne), hτρ₀⟩, hρ₀l, ?_⟩
        rw [← hρ₀Y]
        rw [hΔA] at hlY
        linarith
      obtain ⟨σ, hσC, hσmin⟩ := Finset.exists_min_image Cand List.length ⟨ρ₀, hρ₀C⟩
      obtain ⟨hστ, hσl, hYσ⟩ := Finset.mem_filter.1 hσC
      have hσH : σ ∈ H := by
        refine Finset.mem_filter.2 ⟨hστ, hYσ, fun ρ hρ hρσ hne => ?_⟩
        by_contra hY'
        have hY : Y τ + A ≤ Y ρ := not_lt.1 hY'
        have hρC : ρ ∈ Cand := Finset.mem_filter.2 ⟨hρ, hρσ.trans hσl, hY⟩
        have h1 := hσmin ρ hρC
        exact hne (hρσ.eq_of_length (le_antisymm hρσ.length_le h1))
      have hσρ₀ : σ <:+ ρ₀ := List.suffix_of_suffix_length_le hσl hρ₀l (hσmin ρ₀ hρ₀C)
      refine Finset.mem_biUnion.2 ⟨σ, hσH, Finset.mem_filter.2 ⟨mem_sufCls.2 ⟨hll, hσl⟩, ?_⟩⟩
      have h1 := w15bRestart_le_supFrom Y hσρ₀ hρ₀l hρ₀ne
      have h2 := hover σ hσH
      linarith
    calc ∑ l ∈ (sufCls G a τ).filter
            (fun l => Y τ + ((k + 1 : ℕ) : ℝ) * Δ ≤ supFrom Y τ l), disp G d l
        ≤ ∑ l ∈ H.biUnion (fun σ => (sufCls G a σ).filter
            (fun l => Y σ + (k : ℝ) * Δ ≤ supFrom Y σ l)), disp G d l := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hincl fun l hl _ => ?_
          obtain ⟨σ, -, hl'⟩ := Finset.mem_biUnion.1 hl
          exact hdisp0 l (hsufLive (Finset.mem_filter.1 hl').1)
      _ = ∑ σ ∈ H, ∑ l ∈ (sufCls G a σ).filter
            (fun l => Y σ + (k : ℝ) * Δ ≤ supFrom Y σ l), disp G d l := by
          refine Finset.sum_biUnion ?_
          intro σ₁ h₁ σ₂ h₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro l hl₁ hl₂
          exact hne (hanti σ₁ h₁ σ₂ h₂ l (mem_sufCls.1 (Finset.mem_filter.1 hl₁).1).2
            (mem_sufCls.1 (Finset.mem_filter.1 hl₂).1).2)
      _ ≤ ∑ σ ∈ H, (1 / 2 : ℝ) ^ k * liveWt d σ :=
          Finset.sum_le_sum fun σ hσ => ih σ (hHmem σ hσ).1
      _ = (1 / 2 : ℝ) ^ k * ∑ σ ∈ H, liveWt d σ := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ k * (liveWt d τ / 2) :=
          mul_le_mul_of_nonneg_left hHwt (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * liveWt d τ := by rw [pow_succ]; ring

end restart

/-! ### The node -/

/-- **RESTART** (walks.md line 17: "a uniform expected future increase bound and bounded overshoot
likewise give an exponential tail by Markov's inequality and restart"; line 320: "restart each time
the value first exceeds its value at the previous restart by `2C_d` … At each restart the
conditional probability of another one is at most `1/2` and the overshoot is bounded"). The type is
the frozen `RestartStmt` (template `restart_node`, `WalksT2Sub.lean`). Constants:
`c = log(3/2)/(2C+J+1)`, `K = 6 e^{cJ}`. -/
theorem restart_proof : RestartStmt := by
  intro C J hC hJ
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 2 * C + J + 1 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (3 / 2) / Δ := ⟨_, rfl⟩
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by rw [hc]; exact div_pos hlog hΔ0
  refine ⟨c, 6 * Real.exp (c * J), hc0, ?_⟩
  intro d hd V _ _ G _ hdeg a Y hY0 hYa hjump hinc
  have htail := w15bRestart_tail hd hdeg a Y hY0 hC hJ hjump hinc
  rw [← hΔ] at htail
  have hd0 : ∀ l ∈ liveSet G a, 0 ≤ disp G d l := fun l hl => disp_nonneg a hd hdeg hl
  have ha_ne : ([a] : List V) ≠ [] := List.cons_ne_nil a []
  set N : ℕ := (liveSet G a).sup (fun l => ⌊(supFrom Y [a] l - Y [a]) / Δ⌋₊ + 1) with hN
  -- pointwise: `e^{c sup} ≤ e^{cJ} Σ_k (3/2)^{k+1} 1{Y[a] + kΔ ≤ supFrom Y [a]}`
  have hpt : ∀ l ∈ liveSet G a, disp G d l * Real.exp (c * supPref Y l) ≤
      Real.exp (c * J) * ∑ k ∈ Finset.range N, (3 / 2 : ℝ) ^ (k + 1) *
        (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0) := by
    intro l hl
    have hll := (mem_liveSet G).1 hl
    have hsa : [a] <:+ l := suffix_start hll
    have hsup : supPref Y l = supFrom Y [a] l :=
      w15bRestart_supPref_eq_supFrom Y [a] l
        (fun σ hs hne => suffix_start (live_of_suffix hll hs hne))
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = supFrom Y [a] l - Y [a] := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by
      rw [hZ]; exact sub_nonneg.2 (w15bRestart_le_supFrom Y (List.suffix_refl _) hsa ha_ne)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊Z / Δ⌋₊ := ⟨_, rfl⟩
    have hmN : m < N := by
      have : m + 1 ≤ N := by
        rw [hm, hZ]
        exact Finset.le_sup (f := fun l => ⌊(supFrom Y [a] l - Y [a]) / Δ⌋₊ + 1) hl
      omega
    have hm1 : (m : ℝ) * Δ ≤ Z := by
      have := Nat.floor_le (div_nonneg hZ0 hΔ0.le)
      rw [← hm, le_div_iff₀ hΔ0] at this
      exact this
    have hm2 : Z < ((m : ℝ) + 1) * Δ := by
      have := Nat.lt_floor_add_one (Z / Δ)
      rw [← hm, div_lt_iff₀ hΔ0] at this
      exact this
    have hexp : Real.exp (c * supPref Y l) ≤ Real.exp (c * J) * (3 / 2 : ℝ) ^ (m + 1) := by
      have e1 : (3 / 2 : ℝ) ^ (m + 1) = Real.exp (c * (((m : ℝ) + 1) * Δ)) := by
        have : c * (((m : ℝ) + 1) * Δ) = ((m + 1 : ℕ) : ℝ) * Real.log (3 / 2) := by
          rw [hc]
          push_cast
          field_simp
        rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [e1, ← Real.exp_add, Real.exp_le_exp, hsup, ← mul_add]
      have : supFrom Y [a] l ≤ J + ((m : ℝ) + 1) * Δ := by linarith
      exact mul_le_mul_of_nonneg_left this hc0.le
    have hterm : (3 / 2 : ℝ) ^ (m + 1) *
        (if Y [a] + (m : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0) =
          (3 / 2 : ℝ) ^ (m + 1) * disp G d l := by
      rw [if_pos (by linarith)]
    have hsingle := Finset.single_le_sum (s := Finset.range N)
      (f := fun k : ℕ => (3 / 2 : ℝ) ^ (k + 1) *
        (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0))
      (fun k _ => mul_nonneg (by positivity) (by
        split_ifs
        · exact hd0 l hl
        · exact le_refl 0)) (Finset.mem_range.2 hmN)
    rw [hterm] at hsingle
    calc disp G d l * Real.exp (c * supPref Y l)
        ≤ disp G d l * (Real.exp (c * J) * (3 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hexp (hd0 l hl)
      _ = Real.exp (c * J) * ((3 / 2 : ℝ) ^ (m + 1) * disp G d l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
  -- the tail at the start
  have htail0 : ∀ k : ℕ, ∑ l ∈ liveSet G a,
      (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have h := htail k [a] (singleton_live a)
    rw [sufCls_start, Finset.sum_filter, liveWt_singleton, mul_one] at h
    exact h
  have h4 : (3 / 4 : ℝ) ^ 0 / (1 - 3 / 4) = 4 := by norm_num
  have hgeom := geom_sum_Ico_le_of_lt_one (x := (3 / 4 : ℝ)) (m := 0) (n := N) (by norm_num)
    (by norm_num)
  rw [h4, ← Finset.range_eq_Ico] at hgeom
  unfold stopE
  calc ∑ l ∈ liveSet G a, disp G d l * Real.exp (c * supPref Y l)
      ≤ ∑ l ∈ liveSet G a, Real.exp (c * J) * ∑ k ∈ Finset.range N, (3 / 2 : ℝ) ^ (k + 1) *
          (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0) :=
        Finset.sum_le_sum hpt
    _ = Real.exp (c * J) * ∑ k ∈ Finset.range N, (3 / 2 : ℝ) ^ (k + 1) *
          ∑ l ∈ liveSet G a,
            (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ Real.exp (c * J) * ∑ k ∈ Finset.range N, (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Real.exp_pos _).le
        calc (3 / 2 : ℝ) ^ (k + 1) * ∑ l ∈ liveSet G a,
              (if Y [a] + (k : ℝ) * Δ ≤ supFrom Y [a] l then disp G d l else 0)
            ≤ (3 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (htail0 k) (by positivity)
          _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
              rw [show (3 / 4 : ℝ) = 3 / 2 * (1 / 2) by norm_num, mul_pow, pow_succ]
              ring
    _ ≤ Real.exp (c * J) * 6 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← Finset.mul_sum]
        linarith
    _ = 6 * Real.exp (c * J) := mul_comm _ _

/-- The template name of `WalksT2Sub.lean` (same type `RestartStmt`), for the assembly
`w15bFinal.lean`. Never import this file together with `WalksT2Sub.lean` (duplicate name). -/
theorem restart_node : RestartStmt := restart_proof

end W15b
end Walks
end CritFPTAS
