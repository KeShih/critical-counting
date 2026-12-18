import CriticalCounting.Walks.Prop31.Predict.All

/-!
# Walks Prop 3.1, lane L13: conditional expectations on the raw word space and continuation words

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, "Extending the
prediction", tex 813–815):

> From each ordinary `t` restart the nominal continuation `γ` with its incoming dart. Use the same
> stops but remove the time limit of the word. This only increases `Q_t`.

Blueprint B4.2.13 ("Given `ℱ_t` the future raw slots of the word are uniform, i.e. the word's future
is the continuation `γ` from `ν_t`"). This file proves the probabilistic part of that sentence on
L11's raw word space `wordFilt d L`: the conditional expectation given the first `t` slots of a
function of the word is at most the uniform average over continuation words `γ` of any longer
length `H ≥ L − t` of a function dominating it whenever `γ` continues the word.

## Main statement
* `condE_le_cont`: if `X(χ') ≤ Y(γ)` whenever `χ'` agrees with `χ` before `t` and `γ` reads the
  slots of `χ'` from `t` on (`γ_i = χ'_{t+i}` for `t + i < L`), then
  `E[X | ℱ_t](χ) ≤ d^{−H} Σ_γ Y(γ)`.
* `card_prefix`: `#{f : Fin n → Fin d | f = g before k} = d^{n−k}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ}

/-- Words agreeing with `g` before `k`. -/
def prefSet (n k : ℕ) (g : Fin n → Fin d) : Finset (Fin n → Fin d) :=
  univ.filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = g i

/-- Splicing: the prefix of `g` before `k`, then the letters of `h`. -/
def splice {n : ℕ} (k : ℕ) (g : Fin n → Fin d) (h : Fin (n - k) → Fin d) : Fin n → Fin d :=
  fun i => if hi : (i : ℕ) < k then g i else h ⟨i - k, by omega⟩

lemma card_prefix {n k : ℕ} (hk : k ≤ n) (g : Fin n → Fin d) :
    (prefSet n k g).card = d ^ (n - k) := by
  classical
  have e : (prefSet n k g) = (univ : Finset (Fin (n - k) → Fin d)).image (splice k g) := by
    ext f
    simp only [prefSet, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hf
      refine ⟨fun j => f ⟨k + j, by omega⟩, funext fun i => ?_⟩
      unfold splice
      split_ifs with hi
      · exact (hf i hi).symm
      · exact congrArg f (Fin.ext (by simp only; omega))
    · rintro ⟨h, rfl⟩ i hi
      simp [splice, hi]
  rw [e, card_image_of_injective]
  · simp
  · intro h h' hh
    funext j
    have := congrFun hh ⟨k + j, by omega⟩
    simp only [splice, show ¬ (k + j : ℕ) < k by omega, dif_neg, not_false_eq_true] at this
    convert this using 2 <;> ext <;> simp

variable {L H : ℕ} (hd : 0 < d)

/-- The continuation relation: `γ` reads the slots of `χ'` from `t` on. -/
def Cont (t : ℕ) (χ' : Fin L → Fin d) (γ : Fin H → Fin d) : Prop :=
  ∀ i : Fin H, ∀ h : t + (i : ℕ) < L, γ i = χ' ⟨t + i, h⟩

lemma condE_wordFilt (t : ℕ) (X : (Fin L → Fin d) → ℝ) (χ : Fin L → Fin d) :
    (wordFilt d L hd).condE t X χ =
      (∑ χ' ∈ prefSet L t χ, X χ') / ((prefSet L t χ).card : ℝ) := by
  classical
  have hsame : ∀ χ', (wordFilt d L hd).same t χ χ' ↔ χ' ∈ prefSet L t χ := by
    intro χ'
    simp only [prefSet, mem_filter, mem_univ, true_and]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hp : ((d : ℝ)⁻¹) ^ L ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hnum : (∑ χ', if (wordFilt d L hd).same t χ χ' then (wordFilt d L hd).p χ' * X χ' else 0)
      = ((d : ℝ)⁻¹) ^ L * ∑ χ' ∈ prefSet L t χ, X χ' := by
    rw [mul_sum, prefSet, sum_filter]
    refine sum_congr rfl fun χ' _ => ?_
    have hs := hsame χ'
    simp only [prefSet, mem_filter, mem_univ, true_and] at hs
    by_cases h : ∀ i : Fin L, (i : ℕ) < t → χ' i = χ i
    · rw [if_pos (hs.2 h), if_pos h, wordFilt_p]
    · rw [if_neg (fun h' => h (hs.1 h')), if_neg h]
  have hden : (∑ χ', if (wordFilt d L hd).same t χ χ' then (wordFilt d L hd).p χ' else 0)
      = ((d : ℝ)⁻¹) ^ L * ((prefSet L t χ).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, prefSet, sum_filter]
    refine sum_congr rfl fun χ' _ => ?_
    have hs := hsame χ'
    simp only [prefSet, mem_filter, mem_univ, true_and] at hs
    by_cases h : ∀ i : Fin L, (i : ℕ) < t → χ' i = χ i
    · rw [if_pos (hs.2 h), if_pos h, wordFilt_p]; simp
    · rw [if_neg (fun h' => h (hs.1 h')), if_neg h]
  unfold FinFilt.condE FinFilt.mass
  rw [hnum, hden, mul_div_mul_left _ _ hp]

/-- **The future of the word is a continuation word** (B4.2.13, probabilistic part). -/
theorem condE_le_cont {t : ℕ} (htL : t ≤ L) (hH : L - t ≤ H) (X : (Fin L → Fin d) → ℝ)
    (Y : (Fin H → Fin d) → ℝ) (χ : Fin L → Fin d)
    (hXY : ∀ χ' ∈ prefSet L t χ, ∀ γ, Cont t χ' γ → X χ' ≤ Y γ) :
    (wordFilt d L hd).condE t X χ ≤ ((d : ℝ)⁻¹) ^ H * ∑ γ, Y γ := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [condE_wordFilt hd]
  -- the continuation words of `χ'` are the words with a prescribed prefix of length `L − t`
  set K := L - t
  let pre : (Fin L → Fin d) → (Fin H → Fin d) := fun χ' i =>
    if h : t + (i : ℕ) < L then χ' ⟨t + i, h⟩ else ⟨0, hd⟩
  have hext : ∀ χ' : Fin L → Fin d,
      (univ.filter fun γ : Fin H → Fin d => Cont t χ' γ) = prefSet H K (pre χ') := by
    intro χ'
    ext γ
    rw [mem_filter, prefSet, mem_filter]
    simp only [mem_univ, true_and, pre]
    unfold Cont
    constructor
    · intro h i hi
      rw [dif_pos (by omega)]
      exact h i (by omega)
    · intro h i hi
      have := h i (by omega)
      rwa [dif_pos hi] at this
  have hcardE : ∀ χ' : Fin L → Fin d,
      ((univ.filter fun γ : Fin H → Fin d => Cont t χ' γ).card : ℝ) = (d : ℝ) ^ (H - K) := by
    intro χ'; rw [hext, card_prefix hH]; push_cast; rfl
  -- each continuation word continues exactly one word of the fiber
  have hpart : ∀ γ : Fin H → Fin d,
      ((prefSet L t χ).filter fun χ' => Cont t χ' γ).card = 1 := by
    intro γ
    rw [card_eq_one]
    refine ⟨fun i => if hi : (i : ℕ) < t then χ i else γ ⟨i - t, by omega⟩, ?_⟩
    ext χ'
    rw [mem_filter, prefSet, mem_filter, mem_singleton]
    simp only [mem_univ, true_and]
    unfold Cont
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      split_ifs with hi
      · exact h1 i hi
      · have := h2 ⟨i - t, by omega⟩ (by simp; omega)
        rw [this]; congr 1; ext; simp; omega
    · rintro rfl
      refine ⟨fun i hi => by simp [hi], fun i hi => ?_⟩
      simp only [show ¬ (t + (i : ℕ)) < t by omega, dif_neg, not_false_eq_true]
      congr 1; ext; simp
  have hsum : ∑ χ' ∈ prefSet L t χ, ∑ γ ∈ univ.filter (fun γ => Cont t χ' γ), Y γ = ∑ γ, Y γ := by
    calc ∑ χ' ∈ prefSet L t χ, ∑ γ ∈ univ.filter (fun γ => Cont t χ' γ), Y γ
        = ∑ χ' ∈ prefSet L t χ, ∑ γ, (if Cont t χ' γ then Y γ else 0) :=
          sum_congr rfl fun _ _ => sum_filter _ _
      _ = ∑ γ, ∑ χ' ∈ prefSet L t χ, (if Cont t χ' γ then Y γ else 0) := sum_comm
      _ = ∑ γ, Y γ := sum_congr rfl fun γ _ => by
          rw [← sum_filter, sum_const, hpart γ, one_smul]
  have hX : ∀ χ' ∈ prefSet L t χ, X χ' * (d : ℝ) ^ (H - K) ≤
      ∑ γ ∈ univ.filter (fun γ => Cont t χ' γ), Y γ := by
    intro χ' hχ'
    rw [← hcardE χ', mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun γ hγ => hXY χ' hχ' γ (mem_filter.1 hγ).2
  have hcF : ((prefSet L t χ).card : ℝ) = (d : ℝ) ^ K := by
    rw [card_prefix htL]; push_cast; rfl
  have hdK : (0 : ℝ) < (d : ℝ) ^ (H - K) := by positivity
  rw [hcF, div_le_iff₀ (by positivity)]
  have h1 : (∑ χ' ∈ prefSet L t χ, X χ') * (d : ℝ) ^ (H - K) ≤ ∑ γ, Y γ := by
    rw [sum_mul, ← hsum]
    exact sum_le_sum hX
  have hHK : (d : ℝ) ^ H = (d : ℝ) ^ (H - K) * (d : ℝ) ^ K := by
    rw [← pow_add]; congr 1; omega
  have hinv : ((d : ℝ)⁻¹) ^ H * (d : ℝ) ^ H = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hd'.ne', one_pow]
  calc ∑ χ' ∈ prefSet L t χ, X χ'
      = ((d : ℝ)⁻¹) ^ H * (d : ℝ) ^ H * ∑ χ' ∈ prefSet L t χ, X χ' := by rw [hinv, one_mul]
    _ = ((d : ℝ)⁻¹) ^ H * ((∑ χ' ∈ prefSet L t χ, X χ') * (d : ℝ) ^ (H - K)) * (d : ℝ) ^ K := by
        rw [hHK]; ring
    _ ≤ ((d : ℝ)⁻¹) ^ H * (∑ γ, Y γ) * (d : ℝ) ^ K := by gcongr

end CriticalCounting.Walks.Prop31.Word
