import CritFPTAS.CompCN_prR_contr

/-!
# COMP-C node `cutsQ_ok` (proof)

Frozen statement: `CompCNodes.lean` (`CompC.cutsQ_ok`), frozen copy
`frozen/compc/CompCNodes.lean`.  Source: compress.md §4.4 Lemma D and
Theorem SEL ("`I − Q` the orthogonal projection onto `span(b_1, …)`, the `b_i` nonzero, rational and
pairwise orthogonal").  Restated verbatim below as `CompC.N.cutsQ_ok`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC.N

open Finset Matrix
open CritFPTAS.KLA CritFPTAS.KEnum

variable {d : ℕ}

/-! ## The column selection returns a nonzero column -/

theorem bestCol_fold_ne {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    ∀ (l : List (Fin r)) (acc : Option (Fin r)),
      (∀ k, acc = some k → colOf A k ⬝ᵥ colOf A k ≠ 0) →
      ∀ k, l.foldl (fun acc k =>
        if colOf A k ⬝ᵥ colOf A k = 0 then acc else
          match acc with
          | none => some k
          | some k' => if rayQ A (colOf A k') < rayQ A (colOf A k) then some k else some k')
        acc = some k → colOf A k ⬝ᵥ colOf A k ≠ 0
  | [], acc, h, k, hk => h k hk
  | k₁ :: l, acc, h, k, hk => by
    rw [List.foldl_cons] at hk
    refine bestCol_fold_ne A l _ (fun k' hk' => ?_) k hk
    split_ifs at hk' with h0
    · exact h k' hk'
    · cases acc with
      | none => cases hk'; exact h0
      | some k'' =>
        simp only at hk'
        split_ifs at hk'
        · cases hk'; exact h0
        · cases hk'; exact h _ rfl

theorem bestCol_ne {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} {k : Fin r} (h : bestCol A = some k) :
    colOf A k ⬝ᵥ colOf A k ≠ 0 :=
  bestCol_fold_ne A _ none (fun _ h => by cases h) k h

/-! ## The rounded column has entries in `[−1, 1]` -/

theorem supNorm_fold_ge {r : ℕ} (c : Fin r → ℚ) :
    ∀ (l : List (Fin r)) (a : ℚ), a ≤ l.foldl (fun m i => max m |c i|) a ∧
      ∀ i ∈ l, |c i| ≤ l.foldl (fun m i => max m |c i|) a
  | [], a => ⟨le_rfl, fun i hi => absurd hi List.not_mem_nil⟩
  | i₁ :: l, a => by
    obtain ⟨h1, h2⟩ := supNorm_fold_ge c l (max a |c i₁|)
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (le_max_right _ _).trans h1
    · exact h2 i hi

theorem abs_le_supNorm {r : ℕ} (c : Fin r → ℚ) (i : Fin r) : |c i| ≤ supNorm c :=
  (supNorm_fold_ge c (List.finRange r) 0).2 i (List.mem_finRange i)

theorem abs_gridRound_le {r : ℕ} (N : ℕ) (c : Fin r → ℚ) (i : Fin r) :
    |gridRound N ((supNorm c)⁻¹ • c) i| ≤ 1 := by
  unfold gridRound
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hx : |((supNorm c)⁻¹ • c) i| ≤ 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rcases eq_or_lt_of_le (abs_nonneg (c i)) with h0 | h0
    · rw [← h0, mul_zero]; norm_num
    · have hs : 0 < supNorm c := h0.trans_le (abs_le_supNorm c i)
      rw [abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs, mul_one]
      exact abs_le_supNorm c i
  have hx' := abs_le.1 hx
  set y := ((supNorm c)⁻¹ • c) i
  have h1 : (-(N : ℤ) : ℚ) ≤ (⌊(N : ℚ) * y⌋ : ℚ) := by
    have : ((-(N : ℤ)) : ℚ) ≤ (N : ℚ) * y := by push_cast; nlinarith
    exact_mod_cast Int.le_floor.2 (by exact_mod_cast this)
  have h2 : (⌊(N : ℚ) * y⌋ : ℚ) ≤ (N : ℚ) := (Int.floor_le _).trans (by nlinarith)
  rw [abs_div, abs_of_pos hN', div_le_one hN', abs_le]
  push_cast at h1
  exact ⟨h1, h2⟩

/-! ## The loop invariant -/

/-- The invariant of SEL-HS: `Q = 1 − Σ rk1 bs` with `CutOK`-style kept vectors. -/
def SelInv {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)) : Prop :=
  (∀ b ∈ bs, 0 < b ⬝ᵥ b ∧ b ⬝ᵥ b ≤ r) ∧ bs.Pairwise (fun b b' => b ⬝ᵥ b' = 0) ∧
    Q = 1 - (bs.map rk1).sum

theorem rk1_mulVec {r : ℕ} (b y : Fin r → ℚ) : rk1 b *ᵥ y = ((b ⬝ᵥ y) / (b ⬝ᵥ b)) • b := by
  ext i
  show ∑ j, rk1 b i j * y j = (b ⬝ᵥ y) / (b ⬝ᵥ b) * b i
  simp only [rk1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct]
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `Π b' = b'` for a kept vector `b'` of an orthogonal list. -/
theorem sum_rk1_mulVec_mem {r : ℕ} : ∀ (bs : List (Fin r → ℚ)), (∀ b ∈ bs, 0 < b ⬝ᵥ b) →
    bs.Pairwise (fun b b' => b ⬝ᵥ b' = 0) → ∀ b' ∈ bs, (bs.map rk1).sum *ᵥ b' = b'
  | [], _, _, b', hb' => absurd hb' List.not_mem_nil
  | b :: bs, hpos, hpw, b', hb' => by
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.sum_cons, Matrix.add_mulVec]
    have hzero : ∀ y, (∀ b'' ∈ bs, b'' ⬝ᵥ y = 0) → (bs.map rk1).sum *ᵥ y = 0 := by
      intro y hy
      clear hpw hb' hpos
      induction bs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_mulVec, rk1_mulVec]
        rw [hy c List.mem_cons_self, zero_div, zero_smul, zero_add]
        exact ih fun b'' hb'' => hy b'' (List.mem_cons_of_mem _ hb'')
    rcases List.mem_cons.1 hb' with rfl | hb'
    · rw [rk1_mulVec, div_self (hpos _ List.mem_cons_self).ne', one_smul,
        hzero _ fun b'' hb'' => by rw [dotProduct_comm]; exact hpw.1 b'' hb'', add_zero]
    · rw [rk1_mulVec, hpw.1 b' hb', zero_div, zero_smul, zero_add]
      exact sum_rk1_mulVec_mem bs (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) hpw.2 b' hb'

/-- `xᵀ Π x ≥ 0` for the sum of rank-one projectors. -/
theorem dot_sum_rk1_nonneg {r : ℕ} : ∀ (bs : List (Fin r → ℚ)), (∀ b ∈ bs, 0 < b ⬝ᵥ b) →
    ∀ x, 0 ≤ x ⬝ᵥ ((bs.map rk1).sum *ᵥ x)
  | [], _, x => by simp
  | b :: bs, hpos, x => by
    simp only [List.map_cons, List.sum_cons, Matrix.add_mulVec, dotProduct_add, rk1_mulVec,
      dotProduct_smul, smul_eq_mul]
    have h1 := dot_sum_rk1_nonneg bs (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) x
    have h2 : 0 ≤ (b ⬝ᵥ x) / (b ⬝ᵥ b) * (x ⬝ᵥ b) := by
      rw [dotProduct_comm x b, div_mul_eq_mul_div]
      exact div_nonneg (mul_self_nonneg _) (hpos b List.mem_cons_self).le
    linarith

theorem dot_self_nonneg {r : ℕ} (x : Fin r → ℚ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- One step keeps the invariant. -/
theorem selStep_inv {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ)
    {Q : Matrix (Fin r) (Fin r) ℚ} {bs : List (Fin r → ℚ)} (hI : SelInv Q bs) {b : Fin r → ℚ}
    (hb : selStep C θ N Q = some b) : SelInv (matA (projRankOne Q b)) (bs ++ [b]) := by
  obtain ⟨hpos, hpw, hQ⟩ := hI
  have hpos' : ∀ b ∈ bs, 0 < b ⬝ᵥ b := fun b hb => (hpos b hb).1
  obtain ⟨hsP, hiP⟩ := sum_rk1_symm_idem bs hpos' hpw
  set Pm := (bs.map rk1).sum with hPm
  -- unfold the step
  unfold selStep at hb
  simp only [matA_eq] at hb
  split_ifs at hb with htr
  split at hb
  · cases hb
  · rename_i k hk
    simp only [vecA_eq] at hb
    split_ifs at hb with h0
    cases hb
    set xt := gridRound N ((supNorm (colOf (Q * C * Q) k))⁻¹ • colOf (Q * C * Q) k) with hxt
    set b := Q *ᵥ xt with hbdef
    have hx1 : ∀ i, |xt i| ≤ 1 := fun i => abs_gridRound_le N _ i
    -- Q is symmetric
    have hQs : ∀ i j, Q i j = Q j i := by
      intro i j; rw [hQ]; simp only [Matrix.sub_apply, Matrix.one_apply, hsP i j]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]
    have hQt : Qᵀ = Q := by ext i j; exact hQs j i
    -- `Q b' = 0` for kept `b'`
    have hQb' : ∀ b' ∈ bs, Q *ᵥ b' = 0 := by
      intro b' hb'
      rw [hQ, Matrix.sub_mulVec, Matrix.one_mulVec, sum_rk1_mulVec_mem bs hpos' hpw b' hb',
        sub_self]
    -- orthogonality of the new vector
    have horth : ∀ b' ∈ bs, b' ⬝ᵥ b = 0 := by
      intro b' hb'
      rw [hbdef, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, hQb' b' hb',
        zero_dotProduct]
    -- `bᵀb ≤ xtᵀxt ≤ r`
    have hQQ : Q * Q = Q := by
      rw [hQ]
      have : (1 - Pm) * (1 - Pm) = 1 - Pm - Pm + Pm * Pm := by noncomm_ring
      rw [this, hiP]; abel
    have hbb : b ⬝ᵥ b = xt ⬝ᵥ xt - xt ⬝ᵥ (Pm *ᵥ xt) := by
      have e1 : b ⬝ᵥ b = xt ⬝ᵥ (Q *ᵥ xt) := by
        rw [hbdef, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt,
          Matrix.mulVec_mulVec, hQQ, dotProduct_comm]
      rw [e1, hQ, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hxx : xt ⬝ᵥ xt ≤ r := by
      calc xt ⬝ᵥ xt = ∑ i, xt i * xt i := rfl
        _ ≤ ∑ _i : Fin r, (1 : ℚ) := Finset.sum_le_sum fun i _ => by
            have := hx1 i
            nlinarith [abs_le.1 this, abs_nonneg (xt i)]
        _ = r := by simp
    have hbr : b ⬝ᵥ b ≤ r := by
      rw [hbb]; linarith [dot_sum_rk1_nonneg bs hpos' xt]
    have hb0 : 0 < b ⬝ᵥ b := lt_of_le_of_ne (dot_self_nonneg b) (Ne.symm h0)
    refine ⟨fun b'' hb'' => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hb'' with h | h
      · exact hpos b'' h
      · rw [List.mem_singleton.1 h]; exact ⟨hb0, hbr⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun b' hb' b'' hb'' => by
        rw [List.mem_singleton.1 hb'']; exact horth b' hb'⟩
    · rw [matA_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      ext i j
      simp only [projRankOne, rk1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul, hQ]
      have : (∑ k, b k * b k) = b ⬝ᵥ b := rfl
      rw [this]
      field_simp
      ring

/-- SEL-HS keeps the invariant. -/
theorem selHS_inv {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ) :
    ∀ (F : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)), SelInv Q bs →
      SelInv (selHS C θ N F Q bs).1 (selHS C θ N F Q bs).2
  | 0, Q, bs, h => h
  | F + 1, Q, bs, h => by
    simp only [selHS]
    split
    · exact h
    · rename_i b hb
      exact selHS_inv C θ N F _ _ (selStep_inv C θ N h hb)

/-- One cut has the structure `CutOK`. -/
theorem cutStep_ok (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : KEnum.SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ) : CutOK (cutStep cit kc P 𝔗 sE X f cs s) := by
  have h0 : SelInv (1 : Matrix (Fin f.r) (Fin f.r) ℚ) [] :=
    ⟨fun b hb => absurd hb List.not_mem_nil, List.Pairwise.nil, by simp⟩
  exact selHS_inv _ _ _ _ _ _ h0

/-- **Node `cutsQ_ok`** (verbatim restatement of the frozen node). -/
theorem cutsQ_ok (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d)
    (j : ℕ) : CutsOK (cutsQ cit kc P 𝔗 sE X f j) := by
  induction j with
  | zero => intro c hc; exact absurd hc List.not_mem_nil
  | succ j ih =>
    intro c hc
    simp only [cutsQ] at hc
    rcases List.mem_append.1 hc with h | h
    · exact ih c h
    · rw [List.mem_singleton.1 h]; exact cutStep_ok cit kc P 𝔗 sE X f _ _

end CritFPTAS.CompC.N
