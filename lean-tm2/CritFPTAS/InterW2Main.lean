import CritFPTAS.InterW2Count

/-!
# `walk_lemma2`, part 5: assembly

* `Dn_eq_M`: for vertex-simple `P`, `Q` the record matrix of `Q` is `D = M + I` of `(8)` for the
  chosen decomposition (`pi_lt_iff`, `opp_iff`, `recs_decomp`);
* `bad_of_gen`: if the walk generated from slots `x` and coins `ω` is a simple path in the bad
  event of `walk_lemma2`, then `ω` is in the bad event of Lemma 2 for the strategy `strat x`
  (at most three exceptional steps, `countP_exc_le`);
* `card_sets`: the product set of slots and coins generating a simple path with `k` records has
  `2^k` elements;
* `walk_lemma2_gen`: `|bad| · 2^k ≤ #{(x, ω) : walk ∈ bad} = Σ_x #{ω : walk ∈ bad}
  ≤ d^{l-1} · C e^{-cδ²k} 2^k`, i.e. the walk mass of the bad event is at most `C e^{-cδ²k}`
  (`intersection.md` §4: the online hypotheses of Lemma 2 hold for `(8)` along the walk, with at most
  three exceptions; the slot sequence is a mixture component of the randomised environment).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.W2

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.FewCh Finset

section Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The record matrix is `M + I`.** -/
theorem Dn_eq_M {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) (hPn : P.Nodup) (hQn : Q.Nodup)
    (i j : Fin (decomp P Q).k) :
    Dn P (recs P Q) i j = ((decomp P Q).sk.M + 1) i j := by
  obtain ⟨hv, hjP, -⟩ := decomp_spec (exists_decomp P Q hP hQ hPn hQn)
  obtain ⟨hlen, hget⟩ := recs_decomp hP hQ hPn hQn
  have hi : (i : ℕ) < (recs P Q).length := by rw [hlen]; exact i.2
  have hj : (j : ℕ) < (recs P Q).length := by rw [hlen]; exact j.2
  obtain ⟨ei1, ei2⟩ := hget i i.2 hi
  obtain ⟨ej1, -⟩ := hget j j.2 hj
  set ri := (recs P Q)[(i : ℕ)] with hri
  set rj := (recs P Q)[(j : ℕ)] with hrj
  have hri' : (recs P Q)[(i : ℕ)]? = some ri := List.getElem?_eq_getElem hi
  have hrj' : (recs P Q)[(j : ℕ)]? = some rj := List.getElem?_eq_getElem hj
  have hmi : ri.1 ∈ (decomp P Q).mrk i :=
    (mem_mkAlong_true _ _).1 (List.mem_of_getElem? ei1.symm)
  have hmj : rj.1 ∈ (decomp P Q).mrk j :=
    (mem_mkAlong_true _ _).1 (List.mem_of_getElem? ej1.symm)
  unfold Dn
  rw [hri', hrj']
  simp only
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Matrix.add_apply, Matrix.one_apply_eq]
    have hl2 := hv.mkAlong_len true i
    have hopp := opp_iff hv i (by omega) (by omega)
    rw [hjP] at hopp
    have e0 : (decomp P Q).mkAlong true i = (decomp P Q).mkAlong true ⟨i, i.2⟩ := rfl
    have g0 : ((decomp P Q).mkAlong true i)[0]'(by omega) = ri.1 := by
      have := ei1.symm; rw [← e0, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have g1 : ((decomp P Q).mkAlong true i)[1]'(by omega) = ri.2.1 := by
      have := ei2.symm; rw [← e0, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [g0, g1] at hopp
    unfold cmpB Skel.M pos
    simp only [if_true]
    by_cases ho : (decomp P Q).sk.opp i = true
    · rw [if_pos (hopp.1 ho), if_pos ho]
    · rw [if_neg (fun h => ho (hopp.2 h)), if_neg ho]
  · have hijv : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rw [if_neg hijv, Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]
    have hpi := pi_lt_iff hv hij hmi hmj
    have hpj := pi_lt_iff hv (Ne.symm hij) hmj hmi
    rw [hjP] at hpi hpj
    unfold cmpB Skel.M pos
    rw [if_neg hij]
    by_cases hlt : i < j
    · rw [if_pos (show (i : ℕ) < j from hlt), if_pos hlt]
      by_cases hp : (decomp P Q).sk.π i < (decomp P Q).sk.π j
      · rw [if_pos (hpi.1 hp), if_pos hp]
      · rw [if_neg (fun h => hp (hpi.2 h)), if_neg hp]
    · rw [if_neg (show ¬ (i : ℕ) < j from hlt), if_neg hlt]
      by_cases hp : (decomp P Q).sk.π j < (decomp P Q).sk.π i
      · rw [if_pos (hpj.1 hp), if_pos hp]
      · rw [if_neg (fun h => hp (hpj.2 h)), if_neg hp]

theorem add_one_add_one {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : M + 1 + 1 = M := by
  ext i j
  simp only [Matrix.add_apply]
  rw [add_assoc, zmod2_add_self, add_zero]

end Matrix

section Bad

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V)

/-- **A bad simple path from slots and coins gives a bad coin vector for Lemma 2.** -/
theorem bad_of_gen (hP : IsSPath G P) (u₀ u₁ : V) (l k : ℕ) (x : ℕ → ℕ) (ω : Fin k → Bool)
    (Q : List V) (hgen : (genL G P u₀ u₁ x (pad ω) (l - 1)).reverse = Q) (hQ : IsSPath G Q)
    (hk : (decomp P Q).k = k) (C δ : ℝ)
    (hbad : (bcut ((decomp P Q).sk.M + 1) : ℝ) > C * (surplus (decomp P Q).sk.M + 3 + δ * k)) :
    ∃ A ex, runOnline (strat G P u₀ u₁ l x) (pad ω) k = some (A, ex) ∧ ex ≤ 3 ∧
      (bcut (toMat A k) : ℝ) > C * (surplus (toMat A k + 1) + ((3 : ℕ) : ℝ) + δ * k) := by
  have hrs : recT G P u₀ u₁ x (pad ω) (l - 1) = recs P Q := by unfold recT; rw [hgen]
  obtain ⟨hlen, -⟩ := recs_decomp hP.1 hQ.1 hP.2.1 hQ.2.1
  have hk' : (recT G P u₀ u₁ x (pad ω) (l - 1)).length = k := by rw [hrs, hlen, hk]
  obtain ⟨A, hA, hAD⟩ := runOnline_strat G P hP.2.1 u₀ u₁ l x (pad ω) k (by rw [hk'])
  refine ⟨A, _, hA, ?_, ?_⟩
  · rw [List.take_of_length_le (by omega), hrs]; exact countP_exc_le P hQ.2.1
  · subst hk
    have hmat : toMat A (decomp P Q).k = (decomp P Q).sk.M + 1 := by
      ext i j
      show A i j = _
      rw [hAD i j i.2 j.2, hrs]
      exact Dn_eq_M hP.1 hQ.1 hP.2.1 hQ.2.1 i j
    rw [hmat, add_one_add_one, Nat.cast_ofNat]
    exact hbad

end Bad

section Card

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P : List V}

theorem card_slotSet {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hP : IsSPath G P)
    (u₀ : V) {Q : List V} (hQ : IsSPath G Q) {t : ℕ} (ht : t + 2 < Q.length) :
    (slotSet G P hd u₀ Q t).card =
      if CoinC P (Q.getD t u₀) (Q.getD (t + 1) u₀) (Q.getD (t + 2) u₀) then 2 else 1 := by
  unfold slotSet
  split_ifs with hco
  · apply Finset.card_pair
    have huv : G.Adj (Q.getD t u₀) (Q.getD (t + 1) u₀) := by
      have hch := List.isChain_iff_getElem.1 hQ.2.2 t (by omega)
      rw [getD_eq_get u₀ (show t < Q.length by omega),
        getD_eq_get u₀ (show t + 1 < Q.length by omega)]
      exact hch
    have hfw := fwd_mem_nbr hP hco.1 hco.2.1
    have hbw := bwd_mem_nbr hP hco.1 hco.2.1
    intro h
    have h' := congrArg Fin.val h
    rw [slotF_val G hd hdeg huv hfw, slotF_val G hd hdeg huv hbw] at h'
    exact fwdV_ne_bwdV hP.2.1 hco.2.1
      ((List.idxOf_inj ((mem_nbL G).2 hfw)).1 h')
  · exact Finset.card_singleton _

omit [Fintype V] in
theorem countP_ord_add_exc (l : List (V × V × Bool)) :
    l.countP (fun r => !r.2.2) + l.countP (fun r => r.2.2) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases a.2.2 <;> simp <;> omega

/-- The number of coin steps of `Q` is its number of ordinary records. -/
theorem prod_coin_steps (u₀ : V) (Q : List V) : ∀ n, n + 2 ≤ Q.length →
    ∏ t ∈ range n,
      (if CoinC P (Q.getD t u₀) (Q.getD (t + 1) u₀) (Q.getD (t + 2) u₀) then 2 else 1) =
      2 ^ (recs P (Q.take (n + 2))).countP (fun r => !r.2.2) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [prod_range_zero, take_two_more u₀ h, List.take_zero, List.nil_append, recs_pair]
    split_ifs <;> simp
  | succ n ih =>
    intro h
    rw [prod_range_succ, ih (by omega), show n + 1 + 2 = (n + 2) + 1 by omega,
      take_succ_getD u₀ (show n + 2 < Q.length by omega), take_two_more u₀ (by omega : n + 2 ≤ Q.length),
      recs_snoc2, List.countP_append, pow_add]
    congr 1
    set a := Q.getD n u₀
    set b := Q.getD (n + 1) u₀
    set c := Q.getD (n + 2) u₀
    by_cases h1 : ¬ PE P a b ∧ PE P b c
    · rw [if_pos h1]
      by_cases h2 : IsInt P b
      · rw [if_pos (show CoinC P a b c from ⟨h1.1, h2, h1.2⟩)]; simp [h2]
      · rw [if_neg (show ¬ CoinC P a b c from fun h => h2 h.2.1)]; simp [h2]
    · rw [if_neg h1, if_neg (show ¬ CoinC P a b c from fun h => h1 ⟨h.1, h.2.2⟩)]; simp

theorem prod_coinSet : ∀ (rs : List (V × V × Bool)),
    ∏ i ∈ range rs.length, (coinSet P rs i).card = 2 ^ rs.countP (fun r => r.2.2) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton rs a ih =>
    rw [List.length_append, List.length_singleton, prod_range_succ, List.countP_append, pow_add]
    have e1 : ∀ i ∈ range rs.length, (coinSet P (rs ++ [a]) i).card = (coinSet P rs i).card := by
      intro i hi
      rw [mem_range] at hi
      unfold coinSet
      rw [List.getElem?_append_left hi]
    rw [prod_congr rfl e1, ih]
    congr 1
    unfold coinSet
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    simp only [List.getElem?_cons_zero, List.countP_singleton]
    cases a.2.2 <;> simp

/-- **The product set has `2^k` elements.** -/
theorem card_sets {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hP : IsSPath G P)
    (u₀ : V) {l k : ℕ} {Q : List V} (hQ : IsSPath G Q) (hlen : Q.length = l + 1) (hl : 1 ≤ l)
    (hk : (recs P Q).length = k) :
    (Fintype.piFinset (fun t : Fin (l - 1) => slotSet G P hd u₀ Q t.val) ×ˢ
      Fintype.piFinset (fun i : Fin k => coinSet P (recs P Q) i.val)).card = 2 ^ k := by
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
    Fin.prod_univ_eq_prod_range (fun t => (slotSet G P hd u₀ Q t).card) (l - 1),
    Fin.prod_univ_eq_prod_range (fun i => (coinSet P (recs P Q) i).card) k]
  have e1 : ∀ t ∈ range (l - 1), (slotSet G P hd u₀ Q t).card =
      if CoinC P (Q.getD t u₀) (Q.getD (t + 1) u₀) (Q.getD (t + 2) u₀) then 2 else 1 := by
    intro t ht
    rw [mem_range] at ht
    exact card_slotSet hd hdeg hP u₀ hQ (by omega)
  rw [prod_congr rfl e1, prod_coin_steps u₀ Q (l - 1) (by omega),
    show l - 1 + 2 = Q.length by omega, List.take_length, ← hk, prod_coinSet, ← pow_add,
    countP_ord_add_exc]

end Card

/-! ### The walk version of Lemma 2 -/

/-- **`walk_lemma2`** from Lemma 2 (`hL2`, the statement of `IntersectionBound.lemma2` for
`e = 3`). -/
theorem walk_lemma2_gen (d : ℕ) (hd : 2 ≤ d) (c C : ℝ)
    (hL2 : ∀ (σ : Strategy) (k : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
      (Nat.card {ω : Fin k → Bool // ∃ A ex, runOnline σ (pad ω) k = some (A, ex) ∧ ex ≤ 3 ∧
        (bcut (toMat A k) : ℝ) > C * (surplus (toMat A k + 1) + ((3 : ℕ) : ℝ) + δ * k)} : ℝ) ≤
        C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (hP : IsSPath G P) (u₀ u₁ : V) (l k : ℕ)
    (δ : ℝ) (hl : 1 ≤ l) (hδ : 0 < δ) (hδ1 : δ < 1) :
    walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
      (bcut ((decomp P Q).sk.M + 1) : ℝ) > C * (surplus (decomp P Q).sk.M + 3 + δ * k)) ≤
      C * Real.exp (-c * δ ^ 2 * k) := by
  have hd0 : 0 < d := by omega
  set B := (wbase G u₀ u₁ l).filter (fun Q => (decomp P Q).k = k ∧
      (bcut ((decomp P Q).sk.M + 1) : ℝ) > C * (surplus (decomp P Q).sk.M + 3 + δ * k)) with hB
  have hW : walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
      (bcut ((decomp P Q).sk.M + 1) : ℝ) > C * (surplus (decomp P Q).sk.M + 3 + δ * k)) =
      B.card * ((d : ℝ)⁻¹) ^ (l - 1) := by
    rw [walkMass_eq, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [hW]
  classical
  -- the walk generated from slots and coins
  set gen : (Fin (l - 1) → Fin d) × (Fin k → Bool) → List V :=
    fun p => (genL G P u₀ u₁ (xN p.1) (pad p.2) (l - 1)).reverse with hgen
  set S := (univ : Finset ((Fin (l - 1) → Fin d) × (Fin k → Bool))).filter (fun p => gen p ∈ B)
    with hS
  -- step A: every bad path has `2^k` preimages
  have hA : B.card * 2 ^ k ≤ S.card := by
    rw [card_eq_sum_card_fiberwise (f := gen) (s := S) (t := B)
        (fun p hp => (mem_filter.1 (Finset.mem_coe.1 hp)).2),
      ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun Q hQB => ?_
    obtain ⟨hQw, hkQ, -⟩ := mem_filter.1 hQB
    obtain ⟨hQ, h01, hpl⟩ := mem_wbase.1 hQw
    have hlen : Q.length = l + 1 := by unfold plen at hpl; omega
    have hrk : (recs P Q).length = k := by
      rw [(recs_decomp hP.1 hQ.1 hP.2.1 hQ.2.1).1, hkQ]
    rw [← card_sets hd0 hdeg hP u₀ hQ hlen hl hrk]
    apply card_le_card
    intro p hp
    rw [mem_product] at hp
    have hg : gen p = Q := by
      rw [hgen]
      simp only
      rw [genL_of_sets hd0 hdeg hP hQ hlen h01 hrk p.1 hp.1 p.2 hp.2 (l - 1) le_rfl,
        List.reverse_reverse, show l - 1 + 2 = Q.length by omega, List.take_length]
    rw [mem_filter, hS, mem_filter]
    exact ⟨⟨mem_univ _, by rw [hg]; exact hQB⟩, hg⟩
  -- step B: for fixed slots, a bad walk gives a bad coin vector of Lemma 2
  set Bad2 := fun (x : Fin (l - 1) → Fin d) (ω : Fin k → Bool) =>
    ∃ A ex, runOnline (strat G P u₀ u₁ l (xN x)) (pad ω) k = some (A, ex) ∧ ex ≤ 3 ∧
      (bcut (toMat A k) : ℝ) > C * (surplus (toMat A k + 1) + ((3 : ℕ) : ℝ) + δ * k) with hBad2
  have hB2 : S.card ≤ ∑ x : Fin (l - 1) → Fin d, (univ.filter (fun ω => Bad2 x ω)).card := by
    rw [hS, card_filter, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [card_filter]
    refine sum_le_sum fun ω _ => ?_
    by_cases hb : gen (x, ω) ∈ B
    · rw [if_pos hb]
      obtain ⟨hQw, hkQ, hbad⟩ := mem_filter.1 hb
      obtain ⟨hQ, -, -⟩ := mem_wbase.1 hQw
      have := bad_of_gen G P hP u₀ u₁ l k (xN x) ω (gen (x, ω)) rfl hQ hkQ C δ hbad
      rw [if_pos this]
    · rw [if_neg hb]; positivity
  -- step C: Lemma 2 for each slot sequence
  have hC : ∀ x : Fin (l - 1) → Fin d, ((univ.filter (fun ω => Bad2 x ω)).card : ℝ) ≤
      C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k := by
    intro x
    have := hL2 (strat G P u₀ u₁ l (xN x)) k δ hδ hδ1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  have hX : (Fintype.card (Fin (l - 1) → Fin d) : ℝ) = (d : ℝ) ^ (l - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have htot : (B.card : ℝ) * 2 ^ k ≤ (d : ℝ) ^ (l - 1) * (C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k) := by
    have h1 : ((B.card * 2 ^ k : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hA
    have h2 : (S.card : ℝ) ≤ ∑ x : Fin (l - 1) → Fin d, ((univ.filter (fun ω => Bad2 x ω)).card : ℝ) := by
      exact_mod_cast hB2
    have h3 : ∑ x : Fin (l - 1) → Fin d, ((univ.filter (fun ω => Bad2 x ω)).card : ℝ) ≤
        ∑ _x : Fin (l - 1) → Fin d, C * Real.exp (-c * δ ^ 2 * k) * 2 ^ k :=
      sum_le_sum fun x _ => hC x
    rw [sum_const, card_univ, nsmul_eq_mul, hX] at h3
    push_cast at h1
    linarith
  have hdpos : (0 : ℝ) < (d : ℝ) ^ (l - 1) := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hdpos]
  have : (B.card : ℝ) ≤ (d : ℝ) ^ (l - 1) * (C * Real.exp (-c * δ ^ 2 * k)) := by
    have h' : (B.card : ℝ) * 2 ^ k ≤ ((d : ℝ) ^ (l - 1) * (C * Real.exp (-c * δ ^ 2 * k))) * 2 ^ k := by
      linarith [htot]
    exact le_of_mul_le_mul_right h' h2k
  linarith

end CritFPTAS.W2
