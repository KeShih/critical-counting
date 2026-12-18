import CriticalCounting.Walks.Prop31.Lift.Inst

/-!
# Walks Prop 3.1, lane L18 (Final): counting bounds for the error terms of (eq:one)

Blueprint B4.4 ("terms `δ` summed over lengths, indices and word types cost `e^{O(L)} δ`").

## Main statements
* `sum_prefTree_mu_le`: the total weight of the outer prefix tree is at most `n + 1`.
* `len_lt_card`: every word type has length `ℓ_j < |S_*| ≤ n` (its law has a live word in its
  support, and live words from a start with alive set `S_* ∖ {q_j}` are shorter than that set).
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- **The outer prefix tree has total weight `≤ n + 1`.** -/
lemma sum_prefTree_mu_le (hd : 0 < d) (st : HState V d) :
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 ≤ (Fintype.card V : ℝ) + 1 := by
  unfold prefTree
  rw [sum_sigma]
  calc ∑ t ∈ range (st.S.card + 1), ∑ w ∈ univ.filter (fun w : Word d t => (P.runF st t w).isSome),
        Hist.mu P st t w
      ≤ ∑ _t ∈ range (st.S.card + 1), (1 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        refine le_trans ?_ (Hist.sum_mu_le_one P st hd t)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun w _ _ => Hist.mu_nonneg P st t w)
    _ = (st.S.card : ℝ) + 1 := by simp
    _ ≤ (Fintype.card V : ℝ) + 1 := by
        have := card_le_univ st.S
        have : (st.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast this
        linarith

/-- **Word lengths are below `|S_*|`.** -/
lemma len_lt_card {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ} {σ : Fin m → Dart V d}
    {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hW3 : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) (j : Fin m) :
    ℓ j < Sst.card := by
  obtain ⟨v, hv⟩ : ∃ v, ρ.p j v ≠ 0 := by
    by_contra h
    push Not at h
    have := ρ.sum_one j
    rw [sum_eq_zero fun v _ => h v] at this
    exact zero_ne_one this
  obtain ⟨hx, hxq, hlive⟩ := hW3 j v hv
  have hgood : P.Good ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ := by
    refine ⟨mem_erase.2 ⟨hxq, hx⟩, fun u hu => ?_⟩
    have : u = q j := Option.some_injective _ (hu.symm.trans (hq j))
    subst this
    exact notMem_erase _ _
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hlive
  have h1 := P.runF_lt_card hgood hs'
  have h2 : (Sst.erase (q j)).card ≤ Sst.card := card_erase_le
  simp only at h1
  omega

end CriticalCounting.Walks.Prop31.Final
