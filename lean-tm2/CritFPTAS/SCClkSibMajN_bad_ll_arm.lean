import CritFPTAS.SCClkSibMajDefs

/-!
# BAD-L helper (private split of `bad_ll`): arm algebra

The long–long majorant `L⁺ = sibMajL` and its good–good part `L^{+,gg} = sibMajLgg` written over the
same matched arm pairs (SIBMAJ-design.md §2 decision 2, §4 "BAD-T/S/L": "First prove
`Q = Σ(matched arm pairs)` … and `K = F^g + F^b`"): a kept arm in matrix form (`rdnLU1`, `rdnLU2`)
is the restricted arm path sum `armSumK` of `armChain` (`badll_armSumK_append`), so
`0 ≤ L⁺ − L^{+,gg} ≤ Σ (F₁^b K₂ + K₁ F₂^b)` record by record (`badll_Q_bounds`).
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section armalg

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The end of a descent path is its target. -/
theorem badll_pieceEnd_opathsN {ord : Finset V → V → List V} (z : V) :
    ∀ (n : ℕ) (R : Finset V) (x : V) (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R x z →
      pieceEnd x Γ = z := by
  intro n
  induction n with
  | zero => intro R x Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R x Γ h
    change Γ ∈ (if x = z then [[]] else (SCGen.kids (R.erase x) (ord R x)).flatMap
      (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ))) at h
    by_cases hxz : x = z
    · subst hxz; rw [if_pos rfl, List.mem_singleton] at h; subst h; rfl
    · rw [if_neg hxz, List.mem_flatMap] at h
      obtain ⟨p, -, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨γ, hγ, rfl⟩ := hΓ
      have := ih p.1 p.2 γ hγ
      unfold pieceEnd at this ⊢
      simp only [List.map_cons, List.getLastD_cons]
      exact this

/-- Arm path data have one piece per chain entry. -/
theorem badll_armPaths_length : ∀ (L : List (DescCfg V × ℕ)) (x z : V)
    (ps : List (List (Finset V × V))), ps ∈ armPaths L x z → ps.length = L.length
  | [], x, z, ps, h => by
    simp only [armPaths] at h
    split_ifs at h
    · rw [List.mem_singleton] at h; subst h; rfl
    · simp at h
  | q :: L, x, z, ps, h => by
    simp only [armPaths] at h
    split_ifs at h with hx
    · rw [List.mem_flatMap] at h
      obtain ⟨y, -, hy⟩ := h
      rw [List.mem_flatMap] at hy
      obtain ⟨Γ, -, hrest⟩ := hy
      rw [List.mem_map] at hrest
      obtain ⟨ps', hps', rfl⟩ := hrest
      simp [badll_armPaths_length L y z ps' hps']
    · simp at h

theorem badll_filter_map_sum {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) : ((l.filter (fun a => decide (P a))).map f).sum =
      (l.map (fun a => if P a then f a else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem badll_mainStart_cons (x : V) (Γ : List (Finset V × V)) {ps : List (List (Finset V × V))}
    (hps : ps ≠ []) : mainStart x (Γ :: ps) = mainStart (pieceEnd x Γ) ps := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hps
  unfold mainStart
  rw [List.dropLast_cons_cons]
  rfl

open Classical in
/-- **A kept arm in matrix form is the restricted arm path sum** (SIBMAJ-design.md §2 decision 2:
"`L⁺`: `rdnLRec`, with `keep` = …"): the chain `L` followed by one main piece `q` whose start
satisfies `keep`. -/
theorem badll_armSumK_append (keep : V → Prop) : ∀ (L : List (DescCfg V × ℕ))
    (q : DescCfg V × ℕ) (x z : V),
    armSumK G d (fun ps => keep (mainStart x ps)) (L ++ [q]) x z =
      ∑ w, rdChainK G d L x w * (if keep w then rdIntRowT G d q.1 q.2 w z else 0)
  | [], q, x, z => by
    unfold armSumK
    rw [badll_filter_map_sum]
    have hms : ∀ ps ∈ armPaths ([] ++ [q]) x z, mainStart x ps = x := by
      intro ps hps
      have hl := badll_armPaths_length ([] ++ [q]) x z ps hps
      obtain ⟨Γ, rfl⟩ : ∃ Γ, ps = [Γ] := by
        match ps, hl with
        | [Γ], _ => exact ⟨Γ, rfl⟩
      rfl
    rw [List.map_congr_left (fun ps hps => by rw [hms ps hps])]
    have hK : rdChainK G d ([] : List (DescCfg V × ℕ)) = 1 := by simp [rdChainK]
    rw [hK]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    by_cases hk : keep x
    · simp only [hk, if_true]
      have h1 := sib_chainK_eq G d [q] x z
      have h2 : rdChainK G d [q] = rdIntRowT G d q.1 q.2 := by simp [rdChainK]
      rw [h2] at h1
      rw [h1]
      rfl
    · simp [hk]
  | p :: L, q, x, z => by
    have hK : rdChainK G d (p :: L) = rdIntRowT G d p.1 p.2 * rdChainK G d L := by
      simp only [rdChainK, List.map_cons, List.prod_cons]
    rw [hK]
    simp only [Matrix.mul_apply, sum_mul]
    rw [Finset.sum_comm]
    unfold armSumK
    rw [badll_filter_map_sum]
    simp only [List.cons_append, armPaths]
    by_cases hx : x ∈ p.1.T
    · rw [if_pos hx, rdn_term_sum_flatMap, Finset.sum_map_toList]
      refine sum_congr rfl fun y _ => ?_
      rw [rdn_term_sum_flatMap]
      have ih := badll_armSumK_append keep L q y z
      unfold armSumK at ih
      rw [badll_filter_map_sum] at ih
      have e1 : ∀ Γ ∈ (SCGen.opaths p.1.ord p.1.T x y).filter (fun Γ => Γ.length = p.2),
          (((armPaths (L ++ [q]) y z).map (fun ps => Γ :: ps)).map (fun ps =>
            if keep (mainStart x ps) then armWt G d (p :: (L ++ [q])) ps else 0)).sum =
          intW G d (bDisc p.1.b p.1.τ) Γ *
            ∑ w, rdChainK G d L y w * (if keep w then rdIntRowT G d q.1 q.2 w z else 0) := by
        intro Γ hΓ
        rw [← ih, List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun ps hps => ?_
        have hne : ps ≠ [] := by
          intro h0
          have := badll_armPaths_length (L ++ [q]) y z ps hps
          rw [h0] at this; simp at this
        have hend : pieceEnd x Γ = y :=
          badll_pieceEnd_opathsN y _ _ x Γ (List.mem_filter.mp hΓ).1
        simp only [Function.comp, badll_mainStart_cons x Γ hne, hend, armWt]
        split_ifs <;> ring
      rw [List.map_congr_left e1, List.sum_map_mul_right]
      unfold rdIntRowT intRow
      rw [if_pos hx, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    · rw [if_neg hx]
      simp only [List.map_nil, List.sum_nil]
      symm
      refine sum_eq_zero fun y _ => ?_
      unfold rdIntRowT
      simp [hx]

end armalg

section qform

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j C₁ D D' : ℕ)

/-- The common record-weighted matched-pair functional of `L⁺` and `L^{+,gg}` (the shape of
`sibMajLgg`, `SCClkSibMajDefs.lean` §3), applied to an integrand `f`. -/
def badllN (f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → V → ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε * (rdCR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ m₁ ∈ range (Fintype.card V + 1),
        ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k, ∑ m₂ ∈ range (Fintype.card V + 1),
          ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
            ∑ z, f k r σ₁ m₁ σ₂ m₂ z))

/-- The keep predicate of the first (small-source) arm at step `k`, main length `m`. -/
def badllK1 (k m : ℕ) : V → Prop := fun w =>
  cutL α δ (j + 1) k < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w

/-- The keep predicate of the second (long) arm at step `k`, main length `m`. -/
def badllK2 (k m : ℕ) : V → Prop := fun _ => cutL α δ (j + 1) k < m

variable {G T b α δ d A M' j C₁ D D'}

theorem badllN_sub (f g : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllN G T b α δ d j f - badllN G T b α δ d j g =
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => f k r σ₁ m₁ σ₂ m₂ z - g k r σ₁ m₁ σ₂ m₂ z) := by
  unfold badllN
  simp only [← sum_sub_distrib, ← mul_sub]

theorem badllN_mono (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f g : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h : ∀ k r, r ∈ (rdM G T b δ j).recs k → ∀ σ₁ m₁ σ₂ m₂ z,
      f k r σ₁ m₁ σ₂ m₂ z ≤ g k r σ₁ m₁ σ₂ m₂ z) :
    badllN G T b α δ d j f ≤ badllN G T b α δ d j g := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  have hc : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε (by linarith [one_le_rdCA d])
  unfold badllN
  refine sum_le_sum fun k _ => sum_le_sum fun r hr => ?_
  refine mul_le_mul_of_nonneg_left ?_ (SCClock.ClockData.recordProb_nonneg hM r)
  refine mul_le_mul_of_nonneg_left ?_ hε
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine sum_le_sum fun σ₁ _ => sum_le_sum fun m₁ _ => sum_le_sum fun σ₂ _ =>
    sum_le_sum fun m₂ _ => ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h k r hr σ₁ m₁ σ₂ m₂ z) (by positivity)

theorem badllN_nonneg (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h : ∀ k r, r ∈ (rdM G T b δ j).recs k → ∀ σ₁ m₁ σ₂ m₂ z, 0 ≤ f k r σ₁ m₁ σ₂ m₂ z) :
    0 ≤ badllN G T b α δ d j f := by
  have h0 : badllN G T b α δ d j (fun _ _ _ _ _ _ _ => (0 : ℝ)) = 0 := by
    unfold badllN; simp
  rw [← h0]
  exact badllN_mono hb hδ h

/-- `L⁺` in the functional form. -/
theorem badll_majL_eq (v x : V) :
    sibMajL G T b α δ d A M' j v x = badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z =>
      rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z * rdnLU2 G T b α δ d j x r σ₂ m₂ z) := by
  rw [sibMajL_eq_rec]
  unfold badllN
  refine sum_congr rfl fun k _ => sum_congr rfl fun r hr => ?_
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  unfold rdnLRec rdnLX
  rw [hlen]

/-- `L^{+,gg}` in the functional form. -/
theorem badll_majLgg_eq (v x : V) :
    sibMajLgg G T b α δ d A M' j C₁ D D' v x = badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z =>
      armGoodOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r v z *
        armGoodOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r x z) := rfl

/-- The first kept arm is `F^g + F^b`. -/
theorem badll_U1_eq {k : ℕ} {r : List (Finset V)} (hr : r.length = k) (σ : List (ℕ × ℕ)) (m : ℕ)
    (v z : V) :
    rdnLU1 G T b α δ d A M' j v r σ m z =
      armGoodOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m) σ m r v z +
        armBadOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m) σ m r v z := by
  classical
  rw [armGood_add_bad]
  unfold armChain
  rw [badll_armSumK_append]
  unfold rdnLU1 badllK1
  rw [hr]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  split_ifs <;> rfl

/-- The second kept arm is `F^g + F^b`. -/
theorem badll_U2_eq {k : ℕ} {r : List (Finset V)} (hr : r.length = k) (σ : List (ℕ × ℕ)) (m : ℕ)
    (x z : V) :
    rdnLU2 G T b α δ d j x r σ m z =
      armGoodOne G T b δ d j C₁ D D' (badllK2 α δ j k m) σ m r x z +
        armBadOne G T b δ d j C₁ D D' (badllK2 α δ j k m) σ m r x z := by
  classical
  rw [armGood_add_bad]
  unfold armChain
  rw [badll_armSumK_append]
  unfold rdnLU2 badllK2
  rw [hr]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  split_ifs <;> rfl

theorem badll_armSumK_nonneg (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ)
    (P : List (List (Finset V × V)) → Prop) (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ)
    (x z : V) : 0 ≤ armSumK G d P (armChain G T b δ j σ r m) x z := by
  classical
  unfold armSumK
  refine List.sum_nonneg fun y hy => ?_
  rw [List.mem_map] at hy
  obtain ⟨ps, -, rfl⟩ := hy
  refine armWt_nonneg G d _ (fun q hq v => ?_) ps
  unfold armChain at hq
  rcases List.mem_append.mp hq with h | h
  · exact ((rdn_lls_ch_good hb hδ r σ q h).1 v).1
  · rw [List.mem_singleton] at h; subst h; exact (hb v).1

/-- **The rest of `L⁺` lies between `0` and the sum of the pairs with a failed test**
(pathpairs.tex "A failed test": `(g₁+b₁)(g₂+b₂) − g₁g₂ = b₁(g₂+b₂) + g₁b₂ ≤ b₁K₂ + K₁b₂`). -/
theorem badll_Q_bounds (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (v x : V) :
    0 ≤ sibMajL G T b α δ d A M' j v x - sibMajLgg G T b α δ d A M' j C₁ D D' v x ∧
    sibMajL G T b α δ d A M' j v x - sibMajLgg G T b α δ d A M' j C₁ D D' v x ≤
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z =>
        armBadOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r v z *
            rdnLU2 G T b α δ d j x r σ₂ m₂ z +
          rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z *
            armBadOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r x z) := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  rw [badll_majL_eq, badll_majLgg_eq, badllN_sub]
  have key : ∀ k r, r ∈ (rdM G T b δ j).recs k → ∀ σ₁ m₁ σ₂ m₂ z,
      0 ≤ rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z * rdnLU2 G T b α δ d j x r σ₂ m₂ z -
          armGoodOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r v z *
            armGoodOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r x z ∧
      rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z * rdnLU2 G T b α δ d j x r σ₂ m₂ z -
          armGoodOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r v z *
            armGoodOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r x z ≤
        armBadOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r v z *
            rdnLU2 G T b α δ d j x r σ₂ m₂ z +
          rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z *
            armBadOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r x z := by
    intro k r hr σ₁ m₁ σ₂ m₂ z
    have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    rw [badll_U1_eq (C₁ := C₁) (D := D) (D' := D') hlen, badll_U2_eq (C₁ := C₁) (D := D) (D' := D') hlen]
    have g1 := badll_armSumK_nonneg (G := G) (T := T) (j := j) hb hδ
      (fun ps => badllK1 G α δ d A M' j k m₁ (mainStart v ps) ∧
        ArmGood G (armPass G T d v (armSz σ₁ (dyScale m₁)) D D') (armR C₁ (armSz σ₁ (dyScale m₁))) v ps)
      σ₁ r m₁ v z
    have b1 := badll_armSumK_nonneg (G := G) (T := T) (j := j) hb hδ
      (fun ps => badllK1 G α δ d A M' j k m₁ (mainStart v ps) ∧
        ¬ ArmGood G (armPass G T d v (armSz σ₁ (dyScale m₁)) D D') (armR C₁ (armSz σ₁ (dyScale m₁))) v ps)
      σ₁ r m₁ v z
    have g2 := badll_armSumK_nonneg (G := G) (T := T) (j := j) hb hδ
      (fun ps => badllK2 α δ j k m₂ (mainStart x ps) ∧
        ArmGood G (armPass G T d x (armSz σ₂ (dyScale m₂)) D D') (armR C₁ (armSz σ₂ (dyScale m₂))) x ps)
      σ₂ r m₂ x z
    have b2 := badll_armSumK_nonneg (G := G) (T := T) (j := j) hb hδ
      (fun ps => badllK2 α δ j k m₂ (mainStart x ps) ∧
        ¬ ArmGood G (armPass G T d x (armSz σ₂ (dyScale m₂)) D D') (armR C₁ (armSz σ₂ (dyScale m₂))) x ps)
      σ₂ r m₂ x z
    unfold armGoodOne armBadOne at *
    constructor
    · nlinarith [mul_nonneg b1 g2, mul_nonneg b1 b2, mul_nonneg g1 b2]
    · nlinarith [mul_nonneg b1 g2, mul_nonneg b1 b2, mul_nonneg g1 b2]
  exact ⟨badllN_nonneg hb0 hδ fun k r hr σ₁ m₁ σ₂ m₂ z => (key k r hr σ₁ m₁ σ₂ m₂ z).1,
    badllN_mono hb0 hδ fun k r hr σ₁ m₁ σ₂ m₂ z => (key k r hr σ₁ m₁ σ₂ m₂ z).2⟩

end qform

end SM
end SCClkSib
end CritFPTAS
