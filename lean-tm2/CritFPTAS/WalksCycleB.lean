import CritFPTAS.WalksCycleC

/-!
# walks.md (16)–(18): splicing and the distinct path pairs

Source: `proof/walks.md` §2.1 (lines 129–162), `paper/parts/green.tex` §`sec:splice`
(eq. `eq:splice`, Lemma `lem:distinct`).

* `splice_sq` ((16), summed against the doubled prefix weight): with `B = max_x Σ_y G(x,y)²`,
  `Σ_v G(a,v) Σ_{σ : v → y} d^{-2|σ|} ≤ 2B G(a,y)`. Given simple paths `a → v` and `v → y`, let `z`
  be the first vertex of the first path on the second; keep `a → z` and `z → y`; the discarded arms
  `z → v` cost `Σ_v G(z,v)² ≤ B`, and the splice sits `k` steps before the end at the extra cost
  `d^{-k}` of the second path, which sums to at most `2`.
* `Hc_le` ((17)): `H(v) ≤ 16 B Σ_{y} Σ_{π : v → y} d^{-2|π|} D(y)`. A pair of distinct paths from
  `v` with a common end decomposes into the common initial portion `π` (paid twice), a simple cycle
  through its end (`s`, with the first meeting point at position `i`), and two remaining portions
  to the common end (summing to at most `B`). Since `|C| ≤ 4r`, `Σ_{r : 4r ≥ |C|} 1/r ≤ 8/|C|`.
* `sum_green_Hc_le` ((18)): `Σ_v G(a,v) H(v) ≤ 32 B² Σ_y G(a,y) D(y)`.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### List facts -/

section lists

variable {W : Type*}

lemma head?_append_cons_eq (A : List W) (z : W) (l l' : List W) :
    (A ++ z :: l).head? = (A ++ z :: l').head? := by
  cases A <;> rfl

lemma getLast?_append_cons_eq (A : List W) (z : W) (l : List W) :
    (A ++ z :: l).getLast? = (z :: l).getLast? :=
  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)

lemma getD_append_cons (A : List W) (z w : W) (l : List W) : (A ++ z :: l).getD A.length w = z := by
  simp

end lists

omit [Fintype V] [DecidableEq V] in
lemma getLastD_of_head {l : List V} {x a b : V} (h : l.head? = some x) :
    l.getLastD a = l.getLastD b := by
  have hne := ne_nil_of_head h
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  rfl

lemma getLastD_of_mem_pl {l : List V} {x y a : V} (h : l ∈ pl G x y) : l.getLastD a = y :=
  (getLastD_eq_iff (ne_nil_of_head (mem_pl.1 h).1)).2 (mem_pl.1 h).2.1

/-- Sums over `pfrom` with a summand depending on the end. -/
lemma sum_pfrom' (x a : V) (f : V → List V → ℝ) :
    ∑ l ∈ pfrom G x, f (l.getLastD a) l = ∑ y, ∑ l ∈ pl G x y, f y l := by
  rw [sum_pfrom]
  exact sum_congr rfl fun y _ => sum_congr rfl fun l hl => by rw [getLastD_of_mem_pl hl]

/-- `Σ_x G(z,x)² ≤ B`, written over pairs of paths from `z` with a common end. -/
lemma sum_rows_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (z a : V) :
    ∑ ρ ∈ pfrom G z, wd d ρ * ∑ ρ' ∈ pl G z (ρ.getLastD a), wd d ρ' ≤ B := by
  rw [sum_pfrom' z a (fun y ρ => wd d ρ * ∑ ρ' ∈ pl G z y, wd d ρ')]
  refine le_trans (le_of_eq ?_) (hB z)
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← greenFn_eq_pl, sq]

/-! ### (16): splicing -/

lemma pow_inv_le_half (hd : 2 ≤ d) (n : ℕ) : ((d : ℝ)⁻¹) ^ n ≤ (1 / 2) ^ n := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact pow_le_pow_left₀ (by positivity)
    (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith) n

lemma pow_inv_le_one (hd : 2 ≤ d) (n : ℕ) : ((d : ℝ)⁻¹) ^ n ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact pow_le_one₀ (by positivity) (by rw [inv_le_one₀ (by positivity)]; linarith)

omit [Fintype V] [DecidableEq V] in
lemma splice_weight (hd : 2 ≤ d) (ρ α β : List V) (t : ℕ) (ht : t < ρ.length) (hα : α ≠ [])
    (hβ : β ≠ []) :
    wd d (ρ.take t ++ α) * wd d (β.reverse ++ ρ.drop (t + 1)) ^ 2 ≤
      wd d ρ * (1 / 2 : ℝ) ^ (ρ.length - 1 - t) * (wd d α * wd d β) := by
  have hα1 := List.length_pos_iff.2 hα
  have hβ1 := List.length_pos_iff.2 hβ
  unfold wd
  rw [List.length_append, List.length_append, List.length_take, List.length_reverse,
    List.length_drop, min_eq_left ht.le]
  generalize ρ.length = n at ht ⊢
  generalize α.length = na at hα1 ⊢
  generalize β.length = nb at hβ1 ⊢
  obtain ⟨r, rfl⟩ : ∃ r, n = t + 1 + r := ⟨n - t - 1, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A, na = A + 1 := ⟨na - 1, by omega⟩
  obtain ⟨Bb, rfl⟩ : ∃ Bb, nb = Bb + 1 := ⟨nb - 1, by omega⟩
  rw [show t + (A + 1) - 1 = t + A by omega, show Bb + 1 + (t + 1 + r - (t + 1)) - 1 = Bb + r by omega,
    show t + 1 + r - 1 - t = r by omega, show t + 1 + r - 1 = t + r by omega,
    show A + 1 - 1 = A by omega, show Bb + 1 - 1 = Bb by omega]
  set a : ℝ := (d : ℝ)⁻¹
  have ha0 : 0 ≤ a := by positivity
  have e : a ^ (t + A) * (a ^ (Bb + r)) ^ 2 = (a ^ (t + r) * (a ^ A * a ^ Bb)) * (a ^ Bb * a ^ r) := by
    ring
  rw [e]
  have h1 : a ^ Bb * a ^ r ≤ 1 * (1 / 2) ^ r :=
    mul_le_mul (pow_inv_le_one hd Bb) (pow_inv_le_half hd r) (by positivity) (by norm_num)
  have h2 : 0 ≤ a ^ (t + r) * (a ^ A * a ^ Bb) := by positivity
  calc (a ^ (t + r) * (a ^ A * a ^ Bb)) * (a ^ Bb * a ^ r)
      ≤ (a ^ (t + r) * (a ^ A * a ^ Bb)) * (1 * (1 / 2) ^ r) := mul_le_mul_of_nonneg_left h1 h2
    _ = a ^ (t + r) * (1 / 2) ^ r * (a ^ A * a ^ Bb) := by ring

lemma sum_half_reflect_le (n : ℕ) : ∑ t ∈ range n, (1 / 2 : ℝ) ^ (n - 1 - t) ≤ 2 := by
  rw [Finset.sum_range_reflect (fun k => (1 / 2 : ℝ) ^ k) n]
  have h := geom_half_le n
  rw [← mul_sum] at h
  linarith

/-- **(16)**, in the form used for (18): `Σ_v G(a,v) Σ_{σ : v → y} d^{-2|σ|} ≤ 2B G(a,y)`. -/
theorem splice_sq (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a y : V) :
    ∑ v, greenFn G d a v * ∑ σ ∈ pl G v y, wd d σ ^ 2 ≤ 2 * B * greenFn G d a y := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB a)
  set S := dp (pfrom G a) (fun π => pl G (π.getLastD a) y)
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp (pl G a y) (fun ρ => range ρ.length))
      (fun q => pfrom G (q.1.getD q.2 a))) (fun q => pl G (q.1.1.getD q.1.2 a) (q.2.getLastD a)) :=
    ⟨_, rfl⟩
  have eL : ∑ v, greenFn G d a v * ∑ σ ∈ pl G v y, wd d σ ^ 2 =
      ∑ p ∈ S, wd d p.1 * wd d p.2 ^ 2 := by
    rw [sum_dp, sum_pfrom' a a (fun v π => ∑ σ ∈ pl G v y, wd d π * wd d σ ^ 2)]
    refine sum_congr rfl fun v _ => ?_
    rw [greenFn_eq_pl, sum_mul]
    exact sum_congr rfl fun π _ => by rw [mul_sum]
  rw [eL]
  refine (sum_le_of_surj (T := T) (g := fun q => wd d q.1.1.1 *
      (1 / 2 : ℝ) ^ (q.1.1.1.length - 1 - q.1.1.2) * (wd d q.1.2 * wd d q.2))
    (fun q => (q.1.1.1.take q.1.1.2 ++ q.1.2, q.2.reverse ++ q.1.1.1.drop (q.1.1.2 + 1)))
    (fun p => mul_nonneg (wd_nonneg d _) (sq_nonneg _)) ?_ ?_).trans ?_
  · -- every pair is a splice
    intro p hp
    rw [mem_dp] at hp
    obtain ⟨hπ, hσ⟩ := hp
    obtain ⟨π, σ⟩ := p
    simp only at hπ hσ
    rw [mem_pfrom] at hπ
    obtain ⟨hπ1, hπ2, hπ3⟩ := hπ
    obtain ⟨hσ1, hσ2, hσ3, hσ4⟩ := mem_pl.1 hσ
    have hvπ : π.getLastD a ∈ π :=
      List.mem_of_getLast? ((getLastD_eq_iff (ne_nil_of_head hπ1)).1 rfl)
    have hvσ : π.getLastD a ∈ σ := List.mem_of_mem_head? hσ1
    obtain ⟨A, z, πr, hπe, hzσ, hA⟩ := first_hit σ ⟨_, hvπ, hvσ⟩
    obtain ⟨Bl, z', σr, hσe, hz', hBl⟩ := first_hit [z] ⟨z, hzσ, List.mem_singleton_self z⟩
    rw [List.mem_singleton] at hz'
    subst hz' hπe hσe
    have hlast : (A ++ z' :: πr).getLastD a = (z' :: πr).getLastD a := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, getLast?_append_cons_eq]
    refine ⟨(((A ++ z' :: σr, A.length), z' :: πr), z' :: Bl.reverse), ?_, ?_⟩
    · rw [hT, mem_dp, mem_dp, mem_dp]
      simp only
      rw [getD_append_cons]
      have hπnd := hπ2
      rw [List.nodup_append] at hπnd
      have hσnd := hσ3
      rw [List.nodup_append] at hσnd
      refine ⟨⟨⟨?_, by simp⟩, ?_⟩, ?_⟩
      · rw [mem_pl]
        refine ⟨by rw [head?_append_cons_eq A z' σr πr]; exact hπ1, ?_, ?_, ?_⟩
        · rw [getLast?_append_cons_eq, ← getLast?_append_cons_eq Bl]; exact hσ2
        · rw [List.nodup_append]
          refine ⟨hπnd.1, hσnd.2.1, fun b hb c hc => ?_⟩
          rintro rfl
          exact hA b hb (List.mem_append_right _ hc)
        · rw [List.isChain_append] at hπ3 hσ4 ⊢
          refine ⟨hπ3.1, hσ4.2.1, fun b hb c hc => ?_⟩
          exact hπ3.2.2 b hb c (by simpa using hc)
      · rw [mem_pfrom]
        exact ⟨rfl, hπnd.2.1, (List.isChain_append.1 hπ3).2.1⟩
      · rw [mem_pl]
        have hpre : (Bl ++ [z']).Nodup ∧ (Bl ++ [z']).IsChain G.Adj := by
          have e : Bl ++ z' :: σr = (Bl ++ [z']) ++ σr := by simp
          rw [e] at hσ3 hσ4
          exact ⟨hσ3.of_append_left, hσ4.left_of_append⟩
        have e2 : z' :: Bl.reverse = (Bl ++ [z']).reverse := by simp
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [e2, List.getLast?_reverse, head?_append_cons_eq Bl z' [] σr, hσ1, hlast]
        · rw [e2]; exact List.nodup_reverse.2 hpre.1
        · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [List.take_left' rfl]
      · rw [show A ++ z' :: σr = (A ++ [z']) ++ σr by simp, List.drop_left' (by simp)]
        simp
  · -- the weights
    intro q hq
    rw [hT, mem_dp, mem_dp, mem_dp] at hq
    obtain ⟨⟨⟨hρ, ht⟩, hα⟩, hβ⟩ := hq
    rw [mem_range] at ht
    exact splice_weight hd _ _ _ _ ht (ne_nil_of_head (mem_pfrom.1 hα).1)
      (ne_nil_of_head (mem_pl.1 hβ).1)
  · -- the sum over splices
    rw [hT, sum_dp, sum_dp, sum_dp, greenFn_eq_pl, mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    calc ∑ t ∈ range ρ.length, ∑ α ∈ pfrom G (ρ.getD t a), ∑ β ∈ pl G (ρ.getD t a) (α.getLastD a),
          wd d ρ * (1 / 2 : ℝ) ^ (ρ.length - 1 - t) * (wd d α * wd d β)
        ≤ ∑ t ∈ range ρ.length, wd d ρ * (1 / 2 : ℝ) ^ (ρ.length - 1 - t) * B := by
          refine sum_le_sum fun t _ => ?_
          simp_rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by have := wd_nonneg d ρ; positivity)
          exact sum_rows_le hB (ρ.getD t a) a
      _ = wd d ρ * B * ∑ t ∈ range ρ.length, (1 / 2 : ℝ) ^ (ρ.length - 1 - t) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      _ ≤ wd d ρ * B * 2 := mul_le_mul_of_nonneg_left (sum_half_reflect_le _)
          (mul_nonneg (wd_nonneg d ρ) hB0)
      _ = 2 * B * wd d ρ := by ring

/-! ### (17): distinct path pairs -/

/-- `Σ_{2 ≤ j < N, |C| ≤ 2^{j+2}} 2^{-j} ≤ 8/|C|` (walks.md: `Σ_{r : 4r ≥ |C|} 2|C|/r ≤ 16`). -/
lemma sum_scales_le (N m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Ico 2 N, (if m ≤ 2 ^ (j + 2) then (1 / 2 : ℝ) ^ j else 0) ≤ 8 / m := by
  have hex : ∃ j, m ≤ 2 ^ (j + 2) := by
    refine ⟨m, ?_⟩
    have h1 := Nat.lt_two_pow_self (n := m)
    have h2 : 2 ^ m ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hj0 : m ≤ 2 ^ (Nat.find hex + 2) := Nat.find_spec hex
  have h1 : ∑ j ∈ Ico 2 N, (if m ≤ 2 ^ (j + 2) then (1 / 2 : ℝ) ^ j else 0) ≤
      ∑ j ∈ range N, (if Nat.find hex ≤ j then (1 / 2 : ℝ) ^ j else 0) := by
    calc _ ≤ ∑ j ∈ range N, (if m ≤ 2 ^ (j + 2) then (1 / 2 : ℝ) ^ j else 0) :=
          sum_le_sum_of_subset_of_nonneg
            (fun j hj => by rw [mem_Ico] at hj; rw [mem_range]; omega)
            (fun j _ _ => by split_ifs <;> positivity)
      _ ≤ _ := sum_le_sum fun j _ => by
          split_ifs with ha hb
          · exact le_rfl
          · exact absurd (Nat.find_min' hex ha) hb
          · positivity
          · exact le_rfl
  refine h1.trans ((geom_tail_le (Nat.find hex) N).trans ?_)
  have hm' : (m : ℝ) ≤ 2 ^ (Nat.find hex + 2) := by exact_mod_cast hj0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hmpos]
  have e : (1 / 2 : ℝ) ^ Nat.find hex * 2 ^ (Nat.find hex + 2) = 4 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Nat.find hex := by positivity
  nlinarith

omit [Fintype V] [DecidableEq V] in
lemma pair_weight (π s ρ ρ' : List V) (i : ℕ) (hi : i < s.length) (hπ : π ≠ []) (hρ : ρ ≠ [])
    (hρ' : ρ' ≠ []) :
    wd d (π ++ s.take i ++ ρ) * wd d (π ++ (s.drop (i + 1)).reverse ++ ρ') =
      wd d π ^ 2 * cw d s * (wd d ρ * wd d ρ') := by
  have h1 := List.length_pos_iff.2 hπ
  have h2 := List.length_pos_iff.2 hρ
  have h3 := List.length_pos_iff.2 hρ'
  unfold wd cw
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_take, List.length_reverse, List.length_drop, min_eq_left hi.le]
  generalize π.length = P at h1 ⊢
  generalize ρ.length = R at h2 ⊢
  generalize ρ'.length = R' at h3 ⊢
  generalize s.length = S at hi ⊢
  have e : P + i + R - 1 + (P + (S - (i + 1)) + R' - 1) = 2 * (P - 1) + (S + 1) + (R - 1) + (R' - 1) := by
    omega
  rw [← pow_add, e]
  ring

lemma pair_split {v x : V} {c c' : List V} (hc : c ∈ pl G v x) (hc' : c' ∈ pl G v x)
    (hne : c ≠ c') :
    ∃ π s i ρ ρ', π ∈ pfrom G v ∧ s ∈ OC G (π.getLastD v) ∧ i < s.length ∧
      ρ ∈ pfrom G (s.getD i v) ∧ ρ' ∈ pl G (s.getD i v) (ρ.getLastD v) ∧ ρ.getLastD v = x ∧
      c = π ++ s.take i ++ ρ ∧ c' = π ++ (s.drop (i + 1)).reverse ++ ρ' := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := mem_pl.1 hc
  obtain ⟨hc1', hc2', hc3', hc4'⟩ := mem_pl.1 hc'
  obtain ⟨π, t, t', hπ, rfl, rfl, hht⟩ :=
    common_prefix c c' hne (hc1.trans hc1'.symm) (ne_nil_of_head hc1)
  have ht : t ≠ [] := by
    rintro rfl
    have ht' : t' ≠ [] := by rintro rfl; exact hht rfl
    simp only [List.append_nil] at hc2
    rw [List.getLast?_append_of_ne_nil _ ht'] at hc2'
    exact (List.nodup_append.1 hc3').2.2 x (List.mem_of_getLast? hc2) x
      (List.mem_of_getLast? hc2') rfl
  have ht' : t' ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hc2'
    rw [List.getLast?_append_of_ne_nil _ ht] at hc2
    exact (List.nodup_append.1 hc3).2.2 x (List.mem_of_getLast? hc2') x
      (List.mem_of_getLast? hc2) rfl
  rw [List.getLast?_append_of_ne_nil _ ht] at hc2
  rw [List.getLast?_append_of_ne_nil _ ht'] at hc2'
  have hxt : x ∈ t := List.mem_of_getLast? hc2
  have hxt' : x ∈ t' := List.mem_of_getLast? hc2'
  have hπt := (List.nodup_append.1 hc3).2.2
  have hπt' := (List.nodup_append.1 hc3').2.2
  have htnd := hc3.of_append_right
  have htnd' := hc3'.of_append_right
  have htch := hc4.right_of_append
  have htch' := hc4'.right_of_append
  have hjunc := (List.isChain_append.1 hc4).2.2
  have hjunc' := (List.isChain_append.1 hc4').2.2
  obtain ⟨A, z, ρt, rfl, hzt', hA⟩ := first_hit t' ⟨x, hxt, hxt'⟩
  obtain ⟨Bl, z', ρt', rfl, hz', hBl⟩ := first_hit [z] ⟨z, hzt', List.mem_singleton_self z⟩
  rw [List.mem_singleton] at hz'
  subst z'
  have hlastπ : π.getLast? = some (π.getLastD v) :=
    (getLastD_eq_iff hπ).1 rfl
  have hyπ : π.getLastD v ∈ π := List.mem_of_getLast? hlastπ
  have hBz : ∀ b ∈ Bl, b ≠ z := fun b hb h => hBl b hb (by rw [h]; exact List.mem_singleton_self z)
  have e2 : z :: Bl.reverse = (Bl ++ [z]).reverse := by simp
  have hpre : (Bl ++ [z]).Nodup ∧ (Bl ++ [z]).IsChain G.Adj := by
    have e : Bl ++ z :: ρt' = (Bl ++ [z]) ++ ρt' := by simp
    rw [e] at htnd' htch'
    exact ⟨htnd'.of_append_left, htch'.left_of_append⟩
  refine ⟨π, A ++ z :: Bl.reverse, A.length, z :: ρt, z :: ρt', ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_pfrom]
    refine ⟨?_, hc3.of_append_left, hc4.left_of_append⟩
    rw [← List.head?_append_of_ne_nil π (l₂ := A ++ z :: ρt) hπ]; exact hc1
  · rw [mem_OC]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : A ≠ [] ∨ Bl ≠ [] := by
        rcases A with _ | ⟨a0, A'⟩
        · rcases Bl with _ | ⟨b0, Bl'⟩
          · exact absurd rfl hht
          · exact Or.inr (List.cons_ne_nil _ _)
        · exact Or.inl (List.cons_ne_nil _ _)
      simp only [List.length_append, List.length_cons, List.length_reverse]
      rcases this with h | h
      · have := List.length_pos_iff.2 h; omega
      · have := List.length_pos_iff.2 h; omega
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hy
        rw [List.mem_append, List.mem_cons, List.mem_reverse] at hy
        rcases hy with hy | hy | hy
        · exact hπt _ hyπ _ (List.mem_append_left _ hy) rfl
        · exact hπt _ hyπ z (List.mem_append_right _ List.mem_cons_self) (hy ▸ rfl)
        · exact hπt' _ hyπ _ (List.mem_append_left _ hy) rfl
      · rw [List.nodup_append]
        refine ⟨htnd.of_append_left, ?_, ?_⟩
        · rw [e2]; exact List.nodup_reverse.2 hpre.1
        · intro a ha b hb
          rw [List.mem_cons, List.mem_reverse] at hb
          rintro rfl
          rcases hb with hb | hb
          · exact hA a ha (hb ▸ hzt')
          · exact hA a ha (List.mem_append_left _ hb)
    · rw [List.isChain_append]
      refine ⟨(htch.left_of_append), ?_, ?_⟩
      · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
      · intro a ha b hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        exact (List.isChain_append.1 htch).2.2 a ha z (by simp)
    · intro u hu
      rw [head?_append_cons_eq A z Bl.reverse ρt] at hu
      exact hjunc _ hlastπ u hu
    · intro u hu
      rw [getLast?_append_cons_eq, e2, List.getLast?_reverse,
        head?_append_cons_eq Bl z [] ρt'] at hu
      exact (hjunc' _ hlastπ u hu).symm
  · rw [getD_append_cons, mem_pfrom]
    exact ⟨rfl, htnd.of_append_right, htch.right_of_append⟩
  · rw [getD_append_cons, mem_pl]
    refine ⟨rfl, ?_, htnd'.of_append_right, htch'.right_of_append⟩
    rw [getLast?_append_cons_eq] at hc2 hc2'
    rw [hc2', (getLastD_eq_iff (List.cons_ne_nil _ _)).2 hc2]
  · rw [getLast?_append_cons_eq] at hc2
    exact (getLastD_eq_iff (List.cons_ne_nil _ _)).2 hc2
  · rw [List.take_left' rfl]; simp
  · rw [show A ++ z :: Bl.reverse = (A ++ [z]) ++ Bl.reverse by simp, List.drop_left' (by simp)]
    simp

/-- **(17)**: `H(v) ≤ 16 B Σ_y Σ_{π : v → y} d^{-2|π|} D(y)`. -/
theorem Hc_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (v : V) :
    Hc G d v ≤ 16 * B * ∑ y, ∑ π ∈ pl G v y, wd d π ^ 2 * cycD G d y := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB v)
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp (dp (pfrom G v) (fun π => OC G (π.getLastD v)))
      (fun q => range q.2.length)) (fun q => pfrom G (q.1.2.getD q.2 v)))
      (fun q => pl G (q.1.1.2.getD q.1.2 v) (q.2.getLastD v)) := ⟨_, rfl⟩
  set g : (((List V × List V) × ℕ) × List V) × List V → ℝ := fun q =>
    wd d q.1.1.1.1 ^ 2 * cw d q.1.1.1.2 * (wd d q.1.2 * wd d q.2) with hg
  set R : (((List V × List V) × ℕ) × List V) × List V → (V × List V) × List V := fun q =>
    ((q.1.2.getLastD v, q.1.1.1.1 ++ q.1.1.1.2.take q.1.1.2 ++ q.1.2),
      q.1.1.1.1 ++ (q.1.1.1.2.drop (q.1.1.2 + 1)).reverse ++ q.2) with hR
  have hg0 : ∀ q, 0 ≤ g q := fun q => by
    simp only [hg]
    have := wd_nonneg d q.1.1.1.1; have := cw_nonneg d q.1.1.1.2
    have := wd_nonneg d q.1.2; have := wd_nonneg d q.2
    positivity
  -- each scale is covered by the decompositions with `|C| ≤ 4r`
  have step1 : ∀ j ∈ Ico 2 (Fintype.card V), offJ G d j v ≤
      ∑ q ∈ T.filter (fun q => q.1.1.1.2.length + 1 ≤ 2 ^ (j + 2)), g q := by
    intro j _
    rw [offJ_eq]
    have e : ∑ x, ∑ c ∈ pJ G j v x, ∑ c' ∈ (pJ G j v x).erase c, wd d c * wd d c' =
        ∑ p ∈ dp (dp univ (pJ G j v)) (fun p => (pJ G j v p.1).erase p.2),
          wd d p.1.2 * wd d p.2 := by
      rw [sum_dp, sum_dp]
    rw [e]
    refine sum_le_of_surj R (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_
    · intro p hp
      rw [mem_dp, mem_dp] at hp
      obtain ⟨⟨-, hc⟩, hc'⟩ := hp
      obtain ⟨⟨x, c⟩, c'⟩ := p
      simp only at hc hc'
      rw [mem_erase] at hc'
      obtain ⟨hne, hc'⟩ := hc'
      rw [pJ, mem_filter] at hc hc'
      obtain ⟨hcp, hcJ⟩ := hc
      obtain ⟨hcp', hcJ'⟩ := hc'
      obtain ⟨π, s, i, ρ, ρ', hπ, hs, hi, hρ, hρ', hx, rfl, rfl⟩ := pair_split hcp hcp' (Ne.symm hne)
      refine ⟨((((π, s), i), ρ), ρ'), ?_, ?_⟩
      · rw [mem_filter, hT, mem_dp, mem_dp, mem_dp, mem_dp]
        refine ⟨⟨⟨⟨⟨hπ, hs⟩, by simpa using hi⟩, hρ⟩, hρ'⟩, ?_⟩
        have h1 := hcJ.2
        have h2 := hcJ'.2
        have l1 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hπ).1)
        have l2 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hρ).1)
        have l3 := List.length_pos_iff.2 (ne_nil_of_head (mem_pl.1 hρ').1)
        simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
          min_eq_left hi.le] at h1 h2
        have h4 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
        simp only
        omega
      · simp only [hR, hx]
    · intro q hq
      rw [mem_filter, hT, mem_dp, mem_dp, mem_dp, mem_dp] at hq
      obtain ⟨⟨⟨⟨⟨hπ, hs⟩, hi⟩, hρ⟩, hρ'⟩, -⟩ := hq
      simp only [hR, hg]
      rw [pair_weight _ _ _ _ _ (mem_range.1 hi) (ne_nil_of_head (mem_pfrom.1 hπ).1)
        (ne_nil_of_head (mem_pfrom.1 hρ).1) (ne_nil_of_head (mem_pl.1 hρ').1)]
  -- summing the scales
  have step2 : Hc G d v ≤ ∑ q ∈ T, g q * (8 / ((q.1.1.1.2.length + 1 : ℕ) : ℝ)) := by
    calc Hc G d v ≤ ∑ j ∈ Ico 2 (Fintype.card V), (1 / 2 : ℝ) ^ j *
          ∑ q ∈ T.filter (fun q => q.1.1.1.2.length + 1 ≤ 2 ^ (j + 2)), g q :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (step1 j hj) (by positivity)
      _ = ∑ q ∈ T, g q * ∑ j ∈ Ico 2 (Fintype.card V),
            (if q.1.1.1.2.length + 1 ≤ 2 ^ (j + 2) then (1 / 2 : ℝ) ^ j else 0) := by
          simp_rw [sum_filter, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ ≤ _ := sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (sum_scales_le _ _ (by omega)) (hg0 q)
  -- summing the decompositions
  have step3 : ∑ q ∈ T, g q * (8 / ((q.1.1.1.2.length + 1 : ℕ) : ℝ)) ≤
      ∑ π ∈ pfrom G v, wd d π ^ 2 * (16 * B * cycD G d (π.getLastD v)) := by
    rw [hT, sum_dp, sum_dp, sum_dp, sum_dp]
    refine sum_le_sum fun π _ => ?_
    rw [cycD_eq, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun s _ => ?_
    simp only [hg]
    have hs1 : (0 : ℝ) < ((s.length + 1 : ℕ) : ℝ) := by positivity
    have hcoef : 0 ≤ wd d π ^ 2 * cw d s * (8 / ((s.length + 1 : ℕ) : ℝ)) := by
      have := wd_nonneg d π; have := cw_nonneg d s; positivity
    calc ∑ i ∈ range s.length, ∑ ρ ∈ pfrom G (s.getD i v),
          ∑ ρ' ∈ pl G (s.getD i v) (ρ.getLastD v),
            wd d π ^ 2 * cw d s * (wd d ρ * wd d ρ') * (8 / ((s.length + 1 : ℕ) : ℝ))
        = ∑ i ∈ range s.length, wd d π ^ 2 * cw d s * (8 / ((s.length + 1 : ℕ) : ℝ)) *
            ∑ ρ ∈ pfrom G (s.getD i v), wd d ρ * ∑ ρ' ∈ pl G (s.getD i v) (ρ.getLastD v), wd d ρ' := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun ρ' _ => by ring
      _ ≤ ∑ i ∈ range s.length, wd d π ^ 2 * cw d s * (8 / ((s.length + 1 : ℕ) : ℝ)) * B :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_rows_le hB _ v) hcoef
      _ = wd d π ^ 2 * cw d s * B * (8 * ((s.length : ℝ) / ((s.length + 1 : ℕ) : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ wd d π ^ 2 * cw d s * B * (8 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (by have := wd_nonneg d π; have := cw_nonneg d s; positivity)
          rw [div_le_one hs1]; push_cast; linarith
      _ = wd d π ^ 2 * (16 * B * (1 / 2 * cw d s)) := by ring
  calc Hc G d v ≤ _ := step2
    _ ≤ _ := step3
    _ = 16 * B * ∑ y, ∑ π ∈ pl G v y, wd d π ^ 2 * cycD G d y := by
        rw [sum_pfrom' v v (fun y π => wd d π ^ 2 * (16 * B * cycD G d y)), mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun π _ => by ring

/-- **(18)**: `Σ_v G(a,v) H(v) ≤ 32 B² Σ_y G(a,y) D(y)`. -/
theorem sum_green_Hc_le (hd : 2 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a : V) :
    ∑ v, greenFn G d a v * Hc G d v ≤ 32 * B ^ 2 * ∑ y, greenFn G d a y * cycD G d y := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB a)
  calc ∑ v, greenFn G d a v * Hc G d v
      ≤ ∑ v, greenFn G d a v * (16 * B * ∑ y, ∑ π ∈ pl G v y, wd d π ^ 2 * cycD G d y) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Hc_le hB v) (greenFn_nonneg G d a v)
    _ = 16 * B * ∑ y, cycD G d y * ∑ v, greenFn G d a v * ∑ π ∈ pl G v y, wd d π ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => sum_congr rfl fun π _ => by ring
    _ ≤ 16 * B * ∑ y, cycD G d y * (2 * B * greenFn G d a y) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (splice_sq hd hB a y) (cycD_nonneg d y)
    _ = 32 * B ^ 2 * ∑ y, greenFn G d a y * cycD G d y := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring

end Walks
end CritFPTAS
