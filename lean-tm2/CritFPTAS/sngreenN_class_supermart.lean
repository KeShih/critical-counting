import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [FC-CLASS] `class_supermart` (obligation `sngreen`)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:315` (v2); hypothesis form `class_supermart_of`,
`frozen-snapshots/sngreen/PlanCheck.lean:386`. Proved here as `class_supermart_of` (signature copied
verbatim from the PlanCheck stub) and `class_supermart_proof` (same type, alias). The two explicit
hypotheses are the frozen statements of the assumed nodes [FC-TOWER] `condE_wpre_mul` and
[FC-MARG] `sum_mass_wpre` (plan §11.3).

Source (forest.md line 82): "Split starting times into `ℓ+1` residue classes, … iterate along each
class"; (levels.md line 22): "On each residue class modulo `s` the next such start reveals the
current variable. Exponentiating … and subtracting … at each start gives a supermartingale".

Proof (strong induction on the terminal horizon `N`).
* If `N = s + ℓ` with `s ≡ c (mod ℓ+1)` (the start `s` is the last member of the class whose
  reward ends by `N`): every other member `s'` of the class with `s' + ℓ ≤ N` has `s' + ℓ < s`
  (`class_supermart_split`), so `classSum_N(w) = g(w|_s) + X_N(w) - A_s(w|_s)`, where `g` is the
  earlier part of the class sum, read on the prefix of length `s`. By `nomE_condE` at `N = s + ℓ`
  and `h_condE_wpre_mul` the factor `exp(g - A_s)` leaves the conditional expectation from `s`,
  `hXA` bounds what remains by `exp(A_s)`, and the expectation drops to
  `Σ_{|u|=s} mass·exp(g(u))` (`class_supermart_step`). For `s = 0` this is `1`; for `s = s₀ + 1`,
  `g(u) = classSum_{s₀}(u|_{s₀})`, so `h_sum_mass_wpre` and the induction hypothesis at `s₀` give
  `≤ 1`.
* Otherwise no reward ends exactly at `N`: for `N = 0` the class sum is empty, and for
  `N = N₀ + 1` it equals `classSum_{N₀}(w|_{N₀})`; `h_sum_mass_wpre` and the induction hypothesis
  at `N₀` conclude.

Reused (exact names): `CritFPTAS.nomE`, `CritFPTAS.nomE_condE` (ScaleDefs), `CritFPTAS.condE`,
`CritFPTAS.mass`, `SCGreen.wpre`, `SCGreen.preVal`, `SCGreen.classSum` (SCGreenDefs); Mathlib
`Nat.modEq_iff_dvd'`, `Nat.le_of_dvd`, `Finset.sum_ite_eq_of_mem'`, `Finset.sum_subset`,
`Finset.range_subset_range`, `Real.exp_add`, `Real.exp_pos`, `Nat.strong_induction_on`.
Helpers are named `class_supermart_…` (all node files are imported together by `sngreenFinal`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section forecast

variable {d : ℕ}

/-- The prefix of full length is the word itself. -/
theorem class_supermart_wpre_self {N : ℕ} (w : Word d N) (h : N ≤ N) : wpre w N h = w := by
  funext i
  simp only [wpre, Nat.sub_self, Nat.add_zero]

/-- A prefix of a prefix is a prefix. -/
theorem class_supermart_wpre_wpre {N a b : ℕ} (w : Word d N) (ha : a ≤ N) (hb : b ≤ a) :
    wpre (wpre w a ha) b hb = wpre w b (hb.trans ha) := by
  funext i
  simp only [wpre]
  congr 1
  ext
  simp only
  omega

/-- Values read on a prefix of length `m ≤ j` do not see the truncation to length `j`. -/
theorem class_supermart_preVal_wpre (F : Fn d) {N j m : ℕ} (w : Word d N) (hj : j ≤ N)
    (hm : m ≤ j) : preVal F (wpre w j hj) m = preVal F w m := by
  unfold preVal
  rw [dif_pos hm, dif_pos (hm.trans hj), class_supermart_wpre_wpre]

/-- The class sum of a prefix, written on the whole word. -/
theorem class_supermart_classSum_wpre (ℓ c : ℕ) (X A : Fn d) {N j : ℕ} (w : Word d N)
    (hj : j ≤ N) :
    classSum ℓ c X A j (wpre w j hj) =
      ∑ s ∈ range (N + 1),
        if s % (ℓ + 1) = c ∧ s + ℓ ≤ j then preVal X w (s + ℓ) - preVal A w s else 0 := by
  unfold classSum
  have h1 : ∀ s ∈ range (j + 1),
      (if s % (ℓ + 1) = c ∧ s + ℓ ≤ j then
        preVal X (wpre w j hj) (s + ℓ) - preVal A (wpre w j hj) s else 0) =
      (if s % (ℓ + 1) = c ∧ s + ℓ ≤ j then preVal X w (s + ℓ) - preVal A w s else 0) := by
    intro s _
    split_ifs with h
    · rw [class_supermart_preVal_wpre X w hj h.2,
        class_supermart_preVal_wpre A w hj (by omega)]
    · rfl
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
  intro s _ hs
  rw [if_neg]
  rintro ⟨_, h⟩
  exact hs (Finset.mem_range.2 (by omega))

/-- Two starts of the same residue class modulo `ℓ + 1` are at distance at least `ℓ + 1`. -/
theorem class_supermart_gap {ℓ s s' : ℕ} (hlt : s' < s)
    (hmod : s' % (ℓ + 1) = s % (ℓ + 1)) : s' + ℓ + 1 ≤ s := by
  have hdvd : (ℓ + 1) ∣ s - s' := (Nat.modEq_iff_dvd' hlt.le).1 hmod
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **The last start of the class.** If `s ≡ c (mod ℓ+1)`, the class sum at horizon `s + ℓ` is
the part over the earlier starts (rewards ending before `s`) plus the reward started at `s`. -/
theorem class_supermart_split (ℓ c : ℕ) (X A : Fn d) {s : ℕ} (hs : s % (ℓ + 1) = c)
    (w : Word d (s + ℓ)) :
    classSum ℓ c X A (s + ℓ) w =
      (∑ s' ∈ range (s + ℓ + 1),
        if s' % (ℓ + 1) = c ∧ s' + ℓ + 1 ≤ s then preVal X w (s' + ℓ) - preVal A w s' else 0)
      + (X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ))) := by
  have hv : preVal X w (s + ℓ) - preVal A w s =
      X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ)) := by
    unfold preVal
    rw [dif_pos le_rfl, dif_pos (Nat.le_add_right s ℓ), class_supermart_wpre_self]
  have hmem : s ∈ range (s + ℓ + 1) := Finset.mem_range.2 (by omega)
  rw [← hv, ← Finset.sum_ite_eq_of_mem' (range (s + ℓ + 1)) s
    (fun s' => preVal X w (s' + ℓ) - preVal A w s') hmem, ← Finset.sum_add_distrib]
  unfold classSum
  refine Finset.sum_congr rfl fun s' _ => ?_
  by_cases he : s' = s
  · subst he
    rw [if_pos ⟨hs, le_rfl⟩, if_neg (fun h => absurd h.2 (by omega)), if_pos rfl, zero_add]
  · have hiff : (s' % (ℓ + 1) = c ∧ s' + ℓ ≤ s + ℓ) ↔ (s' % (ℓ + 1) = c ∧ s' + ℓ + 1 ≤ s) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, class_supermart_gap (by omega) (h1.trans hs.symm)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [if_neg he, add_zero]
    exact if_congr hiff rfl rfl

/-- **One step of the supermartingale.** If the exponent at horizon `s + ℓ` is an `𝓕_s`-measurable
part `g` plus `X_{s+ℓ} - A_s`, the expectation at horizon `s + ℓ` is at most that of `exp g` at
horizon `s`. -/
theorem class_supermart_step
    (h_condE_wpre_mul : ∀ (k t : ℕ) (f : Word d t → ℝ) (F : Fn d) (t' : ℕ) (u : Word d t')
      (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u)
    (ℓ : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (S : Fn d) (s : ℕ) (g : Word d s → ℝ)
    (hS : ∀ w : Word d (s + ℓ), S (s + ℓ) w =
      g (wpre w s (Nat.le_add_right s ℓ)) + (X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ)))) :
    nomE (fun t w => Real.exp (S t w)) (s + ℓ) ≤ ∑ u : Word d s, mass d s * Real.exp (g u) := by
  have hF : nomE (fun t w => Real.exp (S t w)) (s + ℓ) =
      nomE (fun m w => (if h : s ≤ m then (fun u => Real.exp (g u - A s u)) (wpre w s h) else 0) *
        (fun m w' => Real.exp (X m w')) m w) (s + ℓ) := by
    simp only [nomE]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dif_pos (Nat.le_add_right s ℓ), hS w, ← Real.exp_add]
    congr 2
    ring
  rw [hF, nomE_condE]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [h_condE_wpre_mul ℓ s (fun u => Real.exp (g u - A s u)) (fun m w' => Real.exp (X m w')) s u
    le_rfl, class_supermart_wpre_self]
  have hm : 0 ≤ mass d s := by unfold mass; positivity
  refine mul_le_mul_of_nonneg_left ?_ hm
  calc Real.exp (g u - A s u) * condE (fun m w' => Real.exp (X m w')) ℓ s u
      ≤ Real.exp (g u - A s u) * Real.exp (A s u) :=
        mul_le_mul_of_nonneg_left (hXA s u) (Real.exp_pos _).le
    _ = Real.exp (g u) := by rw [← Real.exp_add]; congr 1; ring

/-- **[FC-CLASS] One residue class**, from the assumed nodes [FC-TOWER] `condE_wpre_mul` and
[FC-MARG] `sum_mass_wpre` (signature verbatim from `frozen-snapshots/sngreen/PlanCheck.lean:386`). -/
theorem class_supermart_of
    (h_condE_wpre_mul : ∀ (k t : ℕ) (f : Word d t → ℝ) (F : Fn d) (t' : ℕ) (u : Word d t')
      (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u)
    (h_sum_mass_wpre : ∀ (N j : ℕ) (hj : j ≤ N) (f : Word d j → ℝ),
      ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u)
    (hd : 2 ≤ d) (ℓ c : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N ≤ 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  by_cases hI : ∃ s, N = s + ℓ ∧ s % (ℓ + 1) = c
  · obtain ⟨s, rfl, hs⟩ := hI
    rcases s with _ | s₀
    · -- the first start of the class: nothing earlier
      refine (class_supermart_step h_condE_wpre_mul ℓ X A hXA (classSum ℓ c X A) 0
        (fun _ => 0) ?_).trans ?_
      · intro w
        rw [class_supermart_split ℓ c X A hs w]
        congr 1
        exact Finset.sum_eq_zero fun s' _ => if_neg fun h => absurd h.2 (by omega)
      · simp [mass]
    · -- a later start: the earlier part is the class sum at horizon `s₀`
      refine (class_supermart_step h_condE_wpre_mul ℓ X A hXA (classSum ℓ c X A) (s₀ + 1)
        (fun u => classSum ℓ c X A s₀ (wpre u s₀ (Nat.le_succ s₀))) ?_).trans ?_
      · intro w
        rw [class_supermart_split ℓ c X A hs w, class_supermart_wpre_wpre,
          class_supermart_classSum_wpre]
        congr 1
        refine Finset.sum_congr rfl fun s' _ => ?_
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      · have h := h_sum_mass_wpre (s₀ + 1) s₀ (Nat.le_succ s₀)
          (fun v => Real.exp (classSum ℓ c X A s₀ v))
        rw [h]
        exact ih s₀ (by omega)
  · rcases N with _ | N₀
    · -- horizon `0`: no reward has ended
      have h0 : ∀ w : Word d 0, classSum ℓ c X A 0 w = 0 := by
        intro w
        unfold classSum
        refine Finset.sum_eq_zero fun s' hs' => if_neg ?_
        rintro ⟨h1, h2⟩
        have hs'0 : s' = 0 := by simpa using hs'
        subst hs'0
        exact hI ⟨0, by omega, h1⟩
      simp [nomE, h0, mass]
    · -- no reward ends at `N₀ + 1`
      have h1 : ∀ w : Word d (N₀ + 1),
          classSum ℓ c X A (N₀ + 1) w = classSum ℓ c X A N₀ (wpre w N₀ (Nat.le_succ N₀)) := by
        intro w
        rw [class_supermart_classSum_wpre]
        unfold classSum
        refine Finset.sum_congr rfl fun s' _ => if_congr ?_ rfl rfl
        refine and_congr_right fun h => ⟨fun h2 => ?_, fun h2 => by omega⟩
        by_contra hne
        exact hI ⟨s', by omega, h⟩
      have h := h_sum_mass_wpre (N₀ + 1) N₀ (Nat.le_succ N₀)
        (fun v => Real.exp (classSum ℓ c X A N₀ v))
      simp only [nomE, h1]
      rw [h]
      exact ih N₀ (by omega)

/-- **[FC-CLASS]** under the name requested by the workflow task (same type as
`class_supermart_of`). -/
theorem class_supermart_proof
    (h_condE_wpre_mul : ∀ (k t : ℕ) (f : Word d t → ℝ) (F : Fn d) (t' : ℕ) (u : Word d t')
      (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u)
    (h_sum_mass_wpre : ∀ (N j : ℕ) (hj : j ≤ N) (f : Word d j → ℝ),
      ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u)
    (hd : 2 ≤ d) (ℓ c : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N ≤ 1 :=
  class_supermart_of h_condE_wpre_mul h_sum_mass_wpre hd ℓ c X A hXA N

end forecast

end SCGreen
end CritFPTAS
