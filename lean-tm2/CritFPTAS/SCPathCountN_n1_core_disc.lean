import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1CB] `n1_core_disc`: core pairs, lag-discounted

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source:
`proof/levels.md` §1: "For a simple alternative on a segment of length `h` starting at `a`, follow
the first `k` common steps and then the detour up to first return to this segment. It returns
further ahead since the path is simple. The remaining suffix has bounded total weight by first
arrival. Hence the sum for the two endpoints is at most `C Σ_{k+s ≤ h, s ≥ 1} d^{-k} J_{a+k,s}`.
Summation with `e^{-ηh}` proves the result on core vertices."

The frozen statement is `N1CBStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_core_disc d hd)` of `SCPathCountNodes.lean:79` (sha256 `80ab0201…`). The node has
no `may_assume` hypothesis: `n1_core_disc_proof` is unconditional.

Proof (for fixed `η > 0`, `q = e^{-η}`; the constant `C = 2√B/(1-q)²` with `B` of
`Walks.green_square_sum` is fixed before `V, G, P`):
* `detour_decomp` (lists): a simple path `π ≠ S` from the head to the last vertex of a nodup list
  `S` splits as `π = S.take (k+1) ++ D.tail ++ U.tail`, where the detour `D` leaves `S` at `S[k]`
  (first deviation, `D[1] ≠ S[k+1]`), has interior outside `S` and returns at `S[q]`, `q > k`
  ("it returns further ahead since the path is simple"); `U` is the remaining suffix.
* `pair_bound`: for core indices `i < j`, `T_{ij} ≤ √B Σ_{a,s} 1{i ≤ a, a+s ≤ j} J_{a,s}`
  (`a = i+k`; `d^{-k} ≤ 1`; the suffix weight is at most `G(X_{a+s}, X_j) ≤ √B` by
  `Walks.greenFn_eq_pl`, `Walks.green_le_sqrt`). `Ttot_core_symm` gives the case `i > j`.
* `coef_bound`: `Σ_{i ≠ j} 1{min ≤ a, a+s ≤ max} q^{|i-j|} ≤ 2 q^s/(1-q)²` (two geometric series).

Reused: `Walks.first_hit` (the first return), `Walks.pl`, `Walks.mem_pl`, `Walks.pl_reverse`,
`Walks.wd`, `Walks.wd_nonneg`, `Walks.ne_nil_of_head`, `Walks.greenFn_eq_pl`, `Walks.green_le_sqrt`,
`Walks.green_square_sum` (root); `Jalt_nonneg` (`SCPathCountBasic`); Mathlib
`geom_sum_Ico_le_of_lt_one`, `Finset.sum_range_reflect`, `Finset.sum_Ico_eq_sum_range`,
`Finset.sum_image_le_of_nonneg`, `Finset.sum_sigma`, `Finset.image_erase`, `List.IsChain.infix`.

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1CBAux

/-! ### Lists: first deviation and first return -/

section lists

variable {V : Type*} [DecidableEq V]

lemma getLast?_cons_of_ne_nil {x : V} {l : List V} (h : l ≠ []) :
    (x :: l).getLast? = l.getLast? := by
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil h
  simp

/-- **Detour decomposition** (levels.md §1: "follow the first `k` common steps and then the detour
up to first return to this segment. It returns further ahead since the path is simple."). For a
nodup list `π ≠ S` with the head and the last element of the nodup list `S`: `k` common steps, the
detour `D` from `S[k]` to `S[q]` (`q > k`) whose second vertex is not `S[k+1]` and whose interior
avoids `S`, and the remaining suffix `U` from `S[q]`. -/
lemma detour_decomp : ∀ (π S : List V), S.Nodup → π.Nodup → S ≠ [] → π.head? = S.head? →
    π.getLast? = S.getLast? → π ≠ S →
    ∃ (k q : ℕ) (D U : List V), k < q ∧ q < S.length ∧
      π = S.take (k + 1) ++ D.tail ++ U.tail ∧
      D.head? = S[k]? ∧ D.getLast? = S[q]? ∧ D[1]? ≠ S[k + 1]? ∧
      (∀ z ∈ D.tail.dropLast, z ∉ S) ∧ U.head? = S[q]? ∧ U.getLast? = π.getLast? ∧
      D <:+: π ∧ U <:+ π := by
  intro π
  induction π with
  | nil =>
    intro S _ _ hS hh _ _
    obtain ⟨b, S', rfl⟩ := List.exists_cons_of_ne_nil hS
    simp at hh
  | cons x π' ih =>
    intro S hSn hπn hS hh hl hne
    obtain ⟨y, S', rfl⟩ := List.exists_cons_of_ne_nil hS
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxπ' : x ∉ π' := (List.nodup_cons.1 hπn).1
    have hxS' : x ∉ S' := (List.nodup_cons.1 hSn).1
    have hπ'ne : π' ≠ [] := by
      rintro rfl
      by_cases hS' : S' = []
      · exact hne (by rw [hS'])
      · rw [getLast?_cons_of_ne_nil hS'] at hl
        exact hxS' (List.mem_of_getLast? (by simpa using hl.symm))
    have hS'ne : S' ≠ [] := by
      rintro rfl
      rw [getLast?_cons_of_ne_nil hπ'ne] at hl
      exact hxπ' (List.mem_of_getLast? (by simpa using hl))
    have hl' : π'.getLast? = S'.getLast? := by
      rw [getLast?_cons_of_ne_nil hπ'ne, getLast?_cons_of_ne_nil hS'ne] at hl
      exact hl
    by_cases hhead : π'.head? = S'.head?
    · -- common step: recurse
      have hne' : π' ≠ S' := fun h => hne (by rw [h])
      obtain ⟨k, q, D, U, hkq, hqS, hπ, hDh, hDl, hD1, hDint, hUh, hUl, hDinf, hUsuf⟩ :=
        ih S' (List.nodup_cons.1 hSn).2 (List.nodup_cons.1 hπn).2 hS'ne hhead hl' hne'
      refine ⟨k + 1, q + 1, D, U, by omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.take_succ_cons, hπ]; simp
      · simpa using hDh
      · simpa using hDl
      · simpa using hD1
      · intro z hz hzS
        rcases List.mem_cons.1 hzS with rfl | h'
        · exact hxπ' (hDinf.subset (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)))
        · exact hDint z hz h'
      · simpa using hUh
      · rw [hUl, getLast?_cons_of_ne_nil hπ'ne]
      · exact List.infix_cons hDinf
      · exact hUsuf.trans (List.suffix_cons x π')
    · -- first deviation: the detour runs to the first return to `S`
      obtain ⟨w, hw⟩ : ∃ w, π'.getLast? = some w := by
        cases h : π'.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 h) hπ'ne
        | some w => exact ⟨w, rfl⟩
      have hwπ' : w ∈ π' := List.mem_of_getLast? hw
      have hwS : w ∈ x :: S' := List.mem_cons_of_mem _ (List.mem_of_getLast? (hl' ▸ hw))
      obtain ⟨D₀, z, U', hsplit, hzS, hD₀⟩ := first_hit (t := π') (x :: S') ⟨w, hwπ', hwS⟩
      have hzπ' : z ∈ π' := by rw [hsplit]; simp
      have hzx : z ≠ x := fun h => hxπ' (h ▸ hzπ')
      have hzS' : z ∈ S' := by
        rcases List.mem_cons.1 hzS with h | h
        · exact absurd h hzx
        · exact h
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hzS'
      have hnlt : n < S'.length := (List.getElem?_eq_some_iff.1 hn).1
      refine ⟨0, n + 1, x :: (D₀ ++ [z]), z :: U', by omega, by simp; omega, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [hsplit]; simp
      · simp
      · rw [List.getLast?_cons, List.getLast?_append]; simp [hn]
      · -- `D[1]? = π'.head? ≠ S'.head? = S[1]?`
        have h1 : (x :: (D₀ ++ [z]))[1]? = π'.head? := by
          rw [hsplit]; cases D₀ <;> simp
        rw [h1]
        simpa [List.head?_eq_getElem?] using hhead
      · intro u hu
        have hu' : u ∈ D₀ := by simpa using hu
        exact hD₀ u hu'
      · simp [hn]
      · rw [getLast?_cons_of_ne_nil hπ'ne, hsplit, List.getLast?_append]
        cases h : (z :: U').getLast? with
        | none => simp at h
        | some w => rfl
      · refine ⟨[], U', ?_⟩
        rw [hsplit]; simp
      · refine ⟨x :: D₀, ?_⟩
        rw [hsplit]; simp

end lists

/-! ### Backbone segments -/

section seg

variable {V : Type*}

lemma seg_of_le (P : List V) {i j : ℕ} (hij : i ≤ j) : seg P i j = (P.drop i).take (j + 1 - i) := by
  unfold seg; rw [if_pos hij]

lemma seg_getElem? (P : List V) {i j t : ℕ} (hij : i ≤ j) (ht : t ≤ j - i) :
    (seg P i j)[t]? = P[i + t]? := by
  rw [seg_of_le P hij, List.getElem?_take, if_pos (by omega), List.getElem?_drop]

lemma seg_getElem?_lt (P : List V) {i j t : ℕ} (hij : i ≤ j) {z : V}
    (h : (seg P i j)[t]? = some z) : t ≤ j - i := by
  rw [seg_of_le P hij, List.getElem?_take] at h
  by_contra hc
  rw [if_neg (by omega)] at h
  simp at h

lemma seg_length (P : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    (seg P i j).length = j + 1 - i := by
  rw [seg_of_le P hij, List.length_take, List.length_drop]; omega

lemma seg_nodup {P : List V} (hP : P.Nodup) {i j : ℕ} (hij : i ≤ j) : (seg P i j).Nodup := by
  rw [seg_of_le P hij]
  exact hP.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- A sub-segment lies in the segment. -/
lemma mem_seg_mono (P : List V) {i j a b : ℕ} (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) {z : V}
    (hz : z ∈ seg P a b) : z ∈ seg P i j := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hz
  have htle := seg_getElem?_lt P hab ht
  rw [seg_getElem? P hab htle] at ht
  refine List.mem_iff_getElem?.2 ⟨a - i + t, ?_⟩
  rw [seg_getElem? P (hia.trans (hab.trans hbj)) (by omega)]
  rw [show i + (a - i + t) = a + t by omega]
  exact ht

lemma seg_swap (P : List V) {i j : ℕ} (hij : i ≠ j) : seg P j i = (seg P i j).reverse := by
  unfold seg
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_neg (by omega), if_pos h.le]
  · rw [if_pos h.le, if_neg (by omega), List.reverse_reverse]

end seg

/-! ### The pair bound -/

section pair

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The paths counted by `J_{a,s}` (`Jalt`). -/
noncomputable def Jset (P : List V) (a s : ℕ) : Finset (List V) :=
  match P[a]?, P[a + s]? with
  | some x, some y => (pl G x y).filter (fun π => π ≠ seg P a (a + s) ∧
      ∀ z ∈ π.tail.dropLast, z ∉ seg P a (a + s))
  | _, _ => ∅

/-- The suffixes from `X_m` to `w`. -/
noncomputable def Uset (P : List V) (m : ℕ) (w : V) : Finset (List V) :=
  match P[m]? with
  | some y => pl G y w
  | none => ∅

lemma Jalt_eq (d : ℕ) (P : List V) (a s : ℕ) : Jalt G d P a s = ∑ π ∈ Jset G P a s, wd d π := by
  unfold Jalt Jset
  cases P[a]? <;> cases P[a + s]? <;> rfl

lemma ne_nil_of_mem_Jset {P : List V} {a s : ℕ} {D : List V} (h : D ∈ Jset G P a s) : D ≠ [] := by
  unfold Jset at h
  split at h
  · exact ne_nil_of_head (mem_pl.1 (Finset.mem_filter.1 h).1).1
  · simp at h

lemma ne_nil_of_mem_Uset {P : List V} {m : ℕ} {w : V} {U : List V} (h : U ∈ Uset G P m w) :
    U ≠ [] := by
  unfold Uset at h
  split at h
  · exact ne_nil_of_head (mem_pl.1 h).1
  · simp at h

lemma sum_Uset_le (d : ℕ) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (P : List V) (m : ℕ)
    (w : V) : ∑ U ∈ Uset G P m w, wd d U ≤ Real.sqrt B := by
  unfold Uset
  split
  · rename_i y _
    rw [← greenFn_eq_pl]
    exact green_le_sqrt hB y w
  · rw [Finset.sum_empty]
    exact Real.sqrt_nonneg B

lemma Ttot_core (d : ℕ) (P : List V) (i j : ℕ) :
    Ttot G d P (i, none) (j, none) =
      match P[i]?, P[j]? with
      | some x, some y => ∑ π ∈ (pl G x y).filter (fun π => π ≠ seg P i j), wd d π
      | _, _ => 0 := by
  unfold Ttot img natRoute
  simp only [Option.toList, List.nil_append, List.append_nil]
  cases P[i]? <;> cases P[j]? <;> rfl

/-- `T_{ij} = T_{ji}` for core labels (reversal). -/
lemma Ttot_core_symm (d : ℕ) (P : List V) {i j : ℕ} (hij : i ≠ j) :
    Ttot G d P (i, none) (j, none) = Ttot G d P (j, none) (i, none) := by
  rw [Ttot_core, Ttot_core, seg_swap P hij]
  cases P[i]? with
  | none => cases P[j]? <;> rfl
  | some x =>
  cases P[j]? with
  | none => rfl
  | some y =>
    refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨pl_reverse hπ.1, fun h => hπ.2 (List.reverse_inj.1 h)⟩
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨pl_reverse hπ.1, fun h => hπ.2 ?_⟩
      rw [← h, List.reverse_reverse]
    · intro π _; simp
    · intro π _; simp
    · intro π _; simp [wd]

/-- **Pair bound** (levels.md §1: "Hence the sum for the two endpoints is at most
`C Σ_{k+s ≤ h, s ≥ 1} d^{-k} J_{a+k,s}`"), with `a = i + k`, `d^{-k} ≤ 1` and the suffix weight
`≤ G(X_{a+s}, X_j) ≤ √B` ("The remaining suffix has bounded total weight by first arrival"). -/
lemma pair_bound {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    {P : List V} (hP : IsSimplePath G P) {i j : ℕ} (hij : i < j) (hj : j < P.length) :
    Ttot G d P (i, none) (j, none) ≤ Real.sqrt B * ∑ a ∈ range P.length,
      ∑ s ∈ Icc 1 (Fintype.card V), if i ≤ a ∧ a + s ≤ j then Jalt G d P a s else 0 := by
  have hi : i < P.length := hij.trans hj
  have hLn : P.length ≤ Fintype.card V := hP.1.length_le_card
  set xi := P[i] with hxi_def
  set xj := P[j] with hxj_def
  have hPi : P[i]? = some xi := List.getElem?_eq_getElem hi
  have hPj : P[j]? = some xj := List.getElem?_eq_getElem hj
  rw [Ttot_core, hPi, hPj]
  simp only
  set S := seg P i j with hS_def
  have hSlen : S.length = j + 1 - i := seg_length P hij.le hj
  have hSget : ∀ t, t ≤ j - i → S[t]? = P[i + t]? := fun t ht => seg_getElem? P hij.le ht
  have hSnd : S.Nodup := seg_nodup hP.1 hij.le
  have hSne : S ≠ [] := by
    intro h; rw [h] at hSlen; simp at hSlen; omega
  have hShead : S.head? = some xi := by
    rw [List.head?_eq_getElem?, hSget 0 (Nat.zero_le _), Nat.add_zero, hPi]
  have hSlast : S.getLast? = some xj := by
    rw [List.getLast?_eq_getElem?, hSlen, hSget _ (by omega), show i + (j + 1 - i - 1) = j by omega,
      hPj]
  set n := Fintype.card V
  set A := ((range P.length ×ˢ Icc 1 n).filter (fun as : ℕ × ℕ => i ≤ as.1 ∧ as.1 + as.2 ≤ j))
  set Sg := A.sigma (fun as => Jset G P as.1 as.2 ×ˢ Uset G P (as.1 + as.2) xj)
  set ψ : (Σ _ : ℕ × ℕ, List V × List V) → List V :=
    fun x => (P.drop i).take (x.1.1 - i + 1) ++ x.2.1.tail ++ x.2.2.tail
  -- every alternative is a concatenation (prefix, detour, suffix)
  have hsub : (pl G xi xj).filter (fun π => π ≠ S) ⊆ Sg.image ψ := by
    intro π hπ
    obtain ⟨hπpl, hπS⟩ := Finset.mem_filter.1 hπ
    obtain ⟨hπh, hπl, hπnd, hπch⟩ := mem_pl.1 hπpl
    obtain ⟨k, q, D, U, hkq, hqS, hπeq, hDh, hDl, hD1, hDint, hUh, hUl, hDinf, hUsuf⟩ :=
      detour_decomp π S hSnd hπnd hSne (hπh.trans hShead.symm) (hπl.trans hSlast.symm) hπS
    have hqle : q ≤ j - i := by omega
    set a := i + k with ha
    set s := q - k with hs
    have has : a + s = i + q := by omega
    have hPa : P[a]? = S[k]? := (hSget k (by omega)).symm
    have hPas : P[a + s]? = S[q]? := by rw [has]; exact (hSget q hqle).symm
    obtain ⟨xa, hxa⟩ : ∃ xa, S[k]? = some xa :=
      ⟨S[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ya, hya⟩ : ∃ ya, S[q]? = some ya := ⟨S[q], List.getElem?_eq_getElem hqS⟩
    have hDnd : D.Nodup := hπnd.sublist hDinf.sublist
    have hDch : D.IsChain G.Adj := hπch.infix hDinf
    have hUnd : U.Nodup := hπnd.sublist hUsuf.isInfix.sublist
    have hUch : U.IsChain G.Adj := hπch.infix hUsuf.isInfix
    have hDJ : D ∈ Jset G P a s := by
      unfold Jset
      rw [hPa, hPas, hxa, hya]
      simp only
      refine Finset.mem_filter.2 ⟨mem_pl.2 ⟨hDh.trans hxa, hDl.trans hya, hDnd, hDch⟩, ?_, ?_⟩
      · intro hDseg
        apply hD1
        rw [hDseg, seg_getElem? P (by omega) (by omega), hSget (k + 1) (by omega)]
        rw [show i + (k + 1) = a + 1 by omega]
      · intro z hz hzseg
        exact hDint z hz (mem_seg_mono P (by omega) (by omega) (by omega) hzseg)
    have hUU : U ∈ Uset G P (a + s) xj := by
      unfold Uset
      rw [hPas, hya]
      exact mem_pl.2 ⟨hUh.trans hya, hUl.trans hπl, hUnd, hUch⟩
    refine Finset.mem_image.2 ⟨⟨(a, s), (D, U)⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.2 ⟨?_, Finset.mem_product.2 ⟨hDJ, hUU⟩⟩
      show (a, s) ∈ A
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, by omega, by omega⟩
    · simp only [ψ]
      rw [hπeq, hS_def, seg_of_le P hij.le, List.take_take,
        show min (k + 1) (j + 1 - i) = k + 1 by omega, show a - i + 1 = k + 1 by omega]
  have hwd0 : ∀ l : List V, 0 ≤ wd d l := fun l => wd_nonneg d l
  calc ∑ π ∈ (pl G xi xj).filter (fun π => π ≠ S), wd d π
      ≤ ∑ π ∈ Sg.image ψ, wd d π :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hwd0 l
    _ ≤ ∑ x ∈ Sg, wd d (ψ x) := Finset.sum_image_le_of_nonneg fun l _ => hwd0 l
    _ = ∑ as ∈ A, ∑ DU ∈ Jset G P as.1 as.2 ×ˢ Uset G P (as.1 + as.2) xj,
          wd d (ψ ⟨as, DU⟩) := Finset.sum_sigma _ _ _
    _ ≤ ∑ as ∈ A, ∑ DU ∈ Jset G P as.1 as.2 ×ˢ Uset G P (as.1 + as.2) xj,
          wd d DU.1 * wd d DU.2 := by
        refine Finset.sum_le_sum fun as has => Finset.sum_le_sum fun DU hDU => ?_
        obtain ⟨hD, hU⟩ := Finset.mem_product.1 hDU
        have hD0 := ne_nil_of_mem_Jset G hD
        have hU0 := ne_nil_of_mem_Uset G hU
        have hDl : 1 ≤ DU.1.length := List.length_pos_iff.2 hD0
        have hUl : 1 ≤ DU.2.length := List.length_pos_iff.2 hU0
        have hlen : (ψ ⟨as, DU⟩).length = min (as.1 - i + 1) (P.length - i) +
            (DU.1.length - 1) + (DU.2.length - 1) := by
          simp only [ψ, List.length_append, List.length_take, List.length_drop, List.length_tail]
        have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
        have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
        unfold wd
        rw [← pow_add]
        exact pow_le_pow_of_le_one hd0 hd1 (by rw [hlen]; omega)
    _ = ∑ as ∈ A, (∑ D ∈ Jset G P as.1 as.2, wd d D) *
          (∑ U ∈ Uset G P (as.1 + as.2) xj, wd d U) := by
        refine Finset.sum_congr rfl fun as _ => ?_
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ ∑ as ∈ A, Jalt G d P as.1 as.2 * Real.sqrt B := by
        refine Finset.sum_le_sum fun as _ => ?_
        rw [Jalt_eq]
        exact mul_le_mul_of_nonneg_left (sum_Uset_le G d hB P _ xj)
          (Finset.sum_nonneg fun l _ => hwd0 l)
    _ = Real.sqrt B * ∑ a ∈ range P.length, ∑ s ∈ Icc 1 n,
          if i ≤ a ∧ a + s ≤ j then Jalt G d P a s else 0 := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring

/-- The pair bound for both orders (`Ttot_core_symm`). -/
lemma pair_bound' {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    {P : List V} (hP : IsSimplePath G P) {i j : ℕ} (hij : i ≠ j) (hi : i < P.length)
    (hj : j < P.length) :
    Ttot G d P (i, none) (j, none) ≤ Real.sqrt B * ∑ a ∈ range P.length,
      ∑ s ∈ Icc 1 (Fintype.card V),
        if min i j ≤ a ∧ a + s ≤ max i j then Jalt G d P a s else 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact pair_bound G hd hB hP h hj
  · rw [min_eq_right h.le, max_eq_left h.le, Ttot_core_symm G d P hij]
    exact pair_bound G hd hB hP h hi

end pair

/-! ### Geometric sums -/

section geom

variable {q : ℝ}

lemma geom_range_le (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ t ∈ range N, q ^ t ≤ 1 / (1 - q) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq0 hq1
  rw [pow_zero] at h
  rw [Finset.range_eq_Ico]
  exact h

lemma sum_left_le (hq0 : 0 ≤ q) (hq1 : q < 1) (L a : ℕ) :
    ∑ i ∈ range L, (if i ≤ a then q ^ (a - i) else 0) ≤ 1 / (1 - q) := by
  rw [← Finset.sum_filter]
  calc ∑ i ∈ (range L).filter (· ≤ a), q ^ (a - i)
      ≤ ∑ i ∈ range (a + 1), q ^ (a - i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hq0 _
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
    _ = ∑ i ∈ range (a + 1), q ^ i := by
        have := Finset.sum_range_reflect (fun t => q ^ t) (a + 1)
        simpa using this
    _ ≤ 1 / (1 - q) := geom_range_le hq0 hq1 _

lemma sum_right_le (hq0 : 0 ≤ q) (hq1 : q < 1) (L m : ℕ) :
    ∑ j ∈ range L, (if m ≤ j then q ^ (j - m) else 0) ≤ 1 / (1 - q) := by
  rw [← Finset.sum_filter]
  have hfil : (range L).filter (m ≤ ·) = Ico m L := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfil, Finset.sum_Ico_eq_sum_range]
  simpa using geom_range_le hq0 hq1 (L - m)

/-- One-sided coefficient: `Σ_{i<j} 1{i ≤ a, a+s ≤ j} q^{j-i} ≤ q^s/(1-q)²`. -/
lemma coef_one_side (hq0 : 0 ≤ q) (hq1 : q < 1) (L a s : ℕ) :
    ∑ i ∈ range L, ∑ j ∈ range L,
      (if i < j ∧ i ≤ a ∧ a + s ≤ j then q ^ (j - i) else 0) ≤ q ^ s / (1 - q) ^ 2 := by
  have hpt : ∀ i j : ℕ, (if i < j ∧ i ≤ a ∧ a + s ≤ j then q ^ (j - i) else 0) ≤
      q ^ s * ((if i ≤ a then q ^ (a - i) else 0) * (if a + s ≤ j then q ^ (j - (a + s)) else 0)) := by
    intro i j
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · rw [show j - i = s + ((a - i) + (j - (a + s))) by omega, pow_add, pow_add]
    · omega
    · omega
    · omega
    · positivity
    · simp
    · simp
    · simp
  have h1q : 0 < 1 - q := by linarith
  calc ∑ i ∈ range L, ∑ j ∈ range L, (if i < j ∧ i ≤ a ∧ a + s ≤ j then q ^ (j - i) else 0)
      ≤ ∑ i ∈ range L, ∑ j ∈ range L, q ^ s * ((if i ≤ a then q ^ (a - i) else 0) *
          (if a + s ≤ j then q ^ (j - (a + s)) else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = q ^ s * ((∑ i ∈ range L, (if i ≤ a then q ^ (a - i) else 0)) *
          (∑ j ∈ range L, (if a + s ≤ j then q ^ (j - (a + s)) else 0))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ q ^ s * ((1 / (1 - q)) * (1 / (1 - q))) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
        refine mul_le_mul (sum_left_le hq0 hq1 L a) (sum_right_le hq0 hq1 L (a + s)) ?_ ?_
        · exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        · positivity
    _ = q ^ s / (1 - q) ^ 2 := by field_simp

/-- **Coefficient bound**: `Σ_{i ≠ j} 1{min ≤ a, a+s ≤ max} q^{|i-j|} ≤ 2 q^s/(1-q)²`. -/
lemma coef_bound (hq0 : 0 ≤ q) (hq1 : q < 1) (L a s : ℕ) :
    ∑ i ∈ range L, ∑ j ∈ (range L).erase i,
      (if min i j ≤ a ∧ a + s ≤ max i j then q ^ (Int.natAbs ((i : ℤ) - j)) else 0) ≤
      2 * (q ^ s / (1 - q) ^ 2) := by
  set g : ℕ → ℕ → ℝ := fun i j => if i < j ∧ i ≤ a ∧ a + s ≤ j then q ^ (j - i) else 0 with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j => by simp only [hg]; split_ifs <;> positivity
  have hpt : ∀ i j, i ≠ j →
      (if min i j ≤ a ∧ a + s ≤ max i j then q ^ (Int.natAbs ((i : ℤ) - j)) else 0) ≤
        g i j + g j i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hg2 : g j i = 0 := by simp only [hg]; rw [if_neg (by omega)]
      rw [hg2, add_zero, min_eq_left h.le, max_eq_right h.le]
      simp only [hg]
      have habs : Int.natAbs ((i : ℤ) - j) = j - i := by omega
      rw [habs]
      split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega)
    · have hg1 : g i j = 0 := by simp only [hg]; rw [if_neg (by omega)]
      rw [hg1, zero_add, min_eq_right h.le, max_eq_left h.le]
      simp only [hg]
      have habs : Int.natAbs ((i : ℤ) - j) = i - j := by omega
      rw [habs]
      split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega)
  calc ∑ i ∈ range L, ∑ j ∈ (range L).erase i,
        (if min i j ≤ a ∧ a + s ≤ max i j then q ^ (Int.natAbs ((i : ℤ) - j)) else 0)
      ≤ ∑ i ∈ range L, ∑ j ∈ (range L).erase i, (g i j + g j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          hpt i j (Finset.ne_of_mem_erase hj).symm
    _ ≤ ∑ i ∈ range L, ∑ j ∈ range L, (g i j + g j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ => add_nonneg (hg0 i j) (hg0 j i)
    _ = 2 * ∑ i ∈ range L, ∑ j ∈ range L, g i j := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => g j i)]
        ring
    _ ≤ 2 * (q ^ s / (1 - q) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact coef_one_side hq0 hq1 L a s

end geom

/-! ### Reindexing the core pairs -/

section reindex

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma corePairDisc_eq (d : ℕ) (η : ℝ) (P : List V) :
    corePairDisc G d η P = ∑ i ∈ range P.length, ∑ j ∈ (range P.length).erase i,
      Real.exp (-η) ^ (Int.natAbs ((i : ℤ) - j)) * Ttot G d P (i, none) (j, none) := by
  have hinj : Function.Injective (fun i : ℕ => ((i, none) : Label V)) := by
    intro i j h; simpa using h
  unfold corePairDisc pairDiscOn coreLabels
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.image_erase hinj, Finset.sum_image (fun x _ y _ h => hinj h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  simp only [hDist]
  ring

end reindex

end N1CBAux

open N1CBAux in
/-- **[N1CB] Core pairs, lag-discounted** (levels.md §1): "For a simple alternative on a segment of
length `h` starting at `a`, follow the first `k` common steps and then the detour up to first
return to this segment. It returns further ahead since the path is simple. The remaining suffix has
bounded total weight by first arrival. Hence the sum for the two endpoints is at most
`C Σ_{k+s ≤ h, s ≥ 1} d^{-k} J_{a+k,s}`. Summation with `e^{-ηh}` proves the result on core
vertices." `η` precedes `C`; here `C = 2√B/(1-e^{-η})²` with `B` of `Walks.green_square_sum`. -/
theorem n1_core_disc_proof {d : ℕ} (hd : 2 ≤ d) : N1CBStmt d := by
  intro η hη
  obtain ⟨B, hB⟩ := green_square_sum.{0} d hd
  set q : ℝ := Real.exp (-η) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h1q : 0 < 1 - q := by linarith
  refine ⟨2 * Real.sqrt B / (1 - q) ^ 2, by positivity, ?_⟩
  intro V _ _ G _ hdeg P hP
  have hd1 : 1 ≤ d := by omega
  have hBG := hB V G hdeg
  set L := P.length
  set n := Fintype.card V
  set J : ℕ → ℕ → ℝ := fun a s => Jalt G d P a s with hJ
  have hJ0 : ∀ a s, 0 ≤ J a s := fun a s => Jalt_nonneg P a s
  -- the coefficient of `J_{a,s}`
  set F : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a s =>
    if min i j ≤ a ∧ a + s ≤ max i j then q ^ (Int.natAbs ((i : ℤ) - j)) else 0 with hF
  have hF0 : ∀ i j a s, 0 ≤ F i j a s := fun i j a s => by
    simp only [hF]; split_ifs <;> positivity
  have hstep : ∀ i ∈ range L, ∀ j ∈ (range L).erase i,
      q ^ (Int.natAbs ((i : ℤ) - j)) * Ttot G d P (i, none) (j, none) ≤
        Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n, F i j a s * J a s := by
    intro i hi j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hb := pair_bound' G hd1 hBG hP hij (Finset.mem_range.1 hi)
      (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
    have hqp : 0 ≤ q ^ (Int.natAbs ((i : ℤ) - j)) := pow_nonneg hq0 _
    calc q ^ (Int.natAbs ((i : ℤ) - j)) * Ttot G d P (i, none) (j, none)
        ≤ q ^ (Int.natAbs ((i : ℤ) - j)) * (Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n,
            if min i j ≤ a ∧ a + s ≤ max i j then Jalt G d P a s else 0) :=
          mul_le_mul_of_nonneg_left hb hqp
      _ = Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n, F i j a s * J a s := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [hF, hJ]
          split_ifs <;> ring
  rw [corePairDisc_eq]
  calc ∑ i ∈ range L, ∑ j ∈ (range L).erase i,
        Real.exp (-η) ^ (Int.natAbs ((i : ℤ) - j)) * Ttot G d P (i, none) (j, none)
      ≤ ∑ i ∈ range L, ∑ j ∈ (range L).erase i,
          Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n, F i j a s * J a s :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
    _ = Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n,
          (∑ i ∈ range L, ∑ j ∈ (range L).erase i, F i j a s) * J a s := by
        simp only [← Finset.mul_sum]
        congr 1
        -- swap `(i, j)` past `(a, s)`
        calc ∑ i ∈ range L, ∑ j ∈ (range L).erase i, ∑ a ∈ range L, ∑ s ∈ Icc 1 n,
              F i j a s * J a s
            = ∑ i ∈ range L, ∑ a ∈ range L, ∑ j ∈ (range L).erase i, ∑ s ∈ Icc 1 n,
                F i j a s * J a s := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a ∈ range L, ∑ i ∈ range L, ∑ j ∈ (range L).erase i, ∑ s ∈ Icc 1 n,
                F i j a s * J a s := Finset.sum_comm
          _ = ∑ a ∈ range L, ∑ i ∈ range L, ∑ s ∈ Icc 1 n, ∑ j ∈ (range L).erase i,
                F i j a s * J a s :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a ∈ range L, ∑ s ∈ Icc 1 n, ∑ i ∈ range L, ∑ j ∈ (range L).erase i,
                F i j a s * J a s := Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a ∈ range L, ∑ s ∈ Icc 1 n,
                (∑ i ∈ range L, ∑ j ∈ (range L).erase i, F i j a s) * J a s := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
    _ ≤ Real.sqrt B * ∑ a ∈ range L, ∑ s ∈ Icc 1 n, (2 * (q ^ s / (1 - q) ^ 2)) * J a s := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg B)
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => ?_
        exact mul_le_mul_of_nonneg_right (coef_bound hq0 hq1 L a s) (hJ0 a s)
    _ = 2 * Real.sqrt B / (1 - q) ^ 2 * jCharge G d η P := by
        unfold jCharge Jsum
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show Real.exp (-η * (s : ℝ)) = q ^ s by
          rw [hq, ← Real.exp_nat_mul]; ring_nf]
        simp only [hJ]
        ring

end SCPathCount
end CritFPTAS
