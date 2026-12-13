import CriticalCounting.Fourier.SwitchPrefix
import CriticalCounting.Fourier.SwitchBudget
import CriticalCounting.Fourier.SwitchCharge

open scoped BigOperators
open Finset

namespace CriticalCounting.Fourier.Switch

theorem PrefixWitness.mass_ratio {n : ℕ} {F : Formula n} {r : Restriction n} {j : ℕ}
    (w : PrefixWitness F r j) :
    restrictionMass (1/128) r =
      (2/127 : ℝ) ^ recordSize w.records *
        restrictionMass (1/128) (writePatch r w.zs.flatten) := by
  classical
  have hr := restrictionMass_fill_ratio (1/128) (by norm_num) r (writePatch r w.zs.flatten)
    (w.zs.flatten.map Prod.fst).toFinset
  have hf (i : Fin n) (hi : i ∈ (w.zs.flatten.map Prod.fst).toFinset) : r i = none :=
    w.trace.fresh i (List.mem_toFinset.mp hi)
  have ht (i : Fin n) (hi : i ∈ (w.zs.flatten.map Prod.fst).toFinset) :
      ∃ b, writePatch r w.zs.flatten i = some b := by
    cases h : writePatch r w.zs.flatten i with
    | none => exact False.elim ((patchValue_none_iff w.zs.flatten i).1
        (writePatch_none h).1 (List.mem_toFinset.mp hi))
    | some b => exact ⟨b,rfl⟩
  have hs (i : Fin n) (hi : i ∉ (w.zs.flatten.map Prod.fst).toFinset) :
      r i = writePatch r w.zs.flatten i :=
    (writePatch_of_notMem r w.zs.flatten i (fun hm => hi (List.mem_toFinset.mpr hm))).symm
  have ha := hr hf ht hs
  rw [List.toFinset_card_of_nodup w.noRepeat, List.length_map, ← w.exactSize] at ha
  convert ha using 3; norm_num

theorem bad_exact_charge {n : ℕ} (F : Formula n) (j : Restriction n → ℕ)
    (w : ∀ r, PrefixWitness F r (j r)) (S : Finset (Restriction n)) (l : ℕ)
    (hl : ∀ r ∈ S, recordSize (w r).records = l) :
    (∑ r ∈ S, restrictionMass (1/128) r) ≤ (1/4 : ℝ)^l := by
  classical
  let enc (r : Restriction n) : Restriction n × (Fin l → Tag) :=
    if h : recordSize (w r).records = l then
      (writePatch r (w r).zs.flatten, tagVector l (w r).records h)
    else (r, fun _ => (false,false,false))
  have he (r : Restriction n) (hr : r ∈ S) :
      enc r = (writePatch r (w r).zs.flatten, tagVector l (w r).records (hl r hr)) := by
    simp only [enc, dif_pos (hl r hr)]
  have hinj : Set.InjOn enc (S : Set (Restriction n)) := by
    intro a ha b hb eq
    rw [he a ha,he b hb] at eq
    have hrec : (w a).records = (w b).records :=
      tagVector_inj l _ _ (hl a ha) (hl b hb) (w a).wellFormed (w b).wellFormed
        (congrArg Prod.snd eq)
    have heq : writePatch a (w a).zs.flatten = writePatch b (w b).zs.flatten :=
      congrArg (fun z : Restriction n × (Fin l → Tag) => z.1) eq
    exact Option.some.inj (calc
      some a = decodeOriginal F (writePatch a (w a).zs.flatten) (w a).records :=
        (w a).trace.leftInverse.symm
      _ = decodeOriginal F (writePatch b (w b).zs.flatten) (w b).records := by rw [heq, hrec]
      _ = some b := (w b).trace.leftInverse)
  have h := switching_charge S enc (restrictionMass (1/128)) (restrictionMass (1/128))
    ((2/127 : ℝ)^l) (by positivity) (mass_nonneg (by norm_num) (by norm_num))
    hinj (fun a ha => by
      rw [he a ha]
      change restrictionMass (1/128) a = (2/127 : ℝ)^l *
        restrictionMass (1/128) (writePatch a (w a).zs.flatten)
      rw [← hl a ha]
      exact (w a).mass_ratio)
  rw [tagVector_card, mass_sum_one, mul_one, Nat.cast_pow, ← mul_pow] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) (by norm_num) l)

theorem canonical_depth_tail {n : ℕ} (F : Formula n) (hwidth : ∀ c ∈ F, c.length ≤ 2)
    (j : ℕ) :
    (∑ r : Restriction n, if j ≤ (twoCNFTree F r).depth then restrictionMass (1/128) r else 0)
      ≤ 2 * (1/4 : ℝ)^j := by
  classical
  let A := normalize F
  let target (r : Restriction n) := min j (twoCNFTree F r).depth
  let w (r : Restriction n) : PrefixWitness A r (target r) :=
    Classical.choice (canonical_prefix A (normalize_wellFormed F hwidth) n r _
      (Nat.min_le_right _ _))
  let S (l : ℕ) := (Finset.univ : Finset (Restriction n)).filter
    (fun r => j ≤ (twoCNFTree F r).depth ∧ recordSize (w r).records = l)
  have hb (l : ℕ) : (∑ r ∈ S l, restrictionMass (1/128) r) ≤ (1/4 : ℝ)^l :=
    bad_exact_charge A target w (S l) l (fun r hr => (Finset.mem_filter.mp hr).2.2)
  have hsplit :
      (∑ r : Restriction n, if j ≤ (twoCNFTree F r).depth then restrictionMass (1/128) r else 0) =
        (∑ r ∈ S j, restrictionMass (1/128) r) + (∑ r ∈ S (j+1), restrictionMass (1/128) r) := by
    simp only [S, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hd : j ≤ (twoCNFTree F r).depth
    · have hlo := (w r).lower
      have hhi := (w r).upper
      have ht : target r = j := Nat.min_eq_left hd
      have e : recordSize (w r).records = j ∨ recordSize (w r).records = j+1 := by omega
      rcases e with e | e <;> simp [hd,e]
    · simp [hd]
  rw [hsplit]
  refine (add_le_add (hb j) (hb (j+1))).trans ?_
  rw [pow_succ]
  have hz : (0 : ℝ) ≤ (1/4 : ℝ)^j := by positivity
  linarith

/-- The Boolean 2-CNF case of Appendix B, with explicit constants. -/
theorem twoCNF_exponential_Walsh_tail : BooleanTail := by
  refine ⟨4,Real.log (129/128),by norm_num,Real.log_pos (by norm_num),?_⟩
  intro n F k hwidth
  exact tail_le_of_ternaryDepthTail (indicator F) k (twoCNFTree F)
    (fun r => twoCNFTree_depth F r hwidth)
    (fun r x => twoCNFTree_eval F r hwidth x)
    (canonical_depth_tail F hwidth)

end CriticalCounting.Fourier.Switch
