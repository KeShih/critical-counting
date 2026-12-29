import CritFPTAS.ScaleL2WL

/-!
# Lemma 2 (round 6): depth in a marked tree, and the clean/late split (L2-SPLIT)

At a far launch (`Ball st n`), `InTree st b k x` says that `x` is the end of a slot path `b :: p`
with `|p| = k` (depth `k` in the tree of the root slot `b`). `Far st b m x` says that `x` is not in
that tree at depth `< m`.

* `l2_nbr`: an `S`-neighbour `x ≠ v` of a vertex at depth `k` (`k + 2 ≤ n`) is at depth `k ± 1`;
* `l2_far_step`: `Far (m+1)` at `x` gives `Far m` at every `S`-neighbour of `x` (`x ≠ v`): the depth
  is `1`-Lipschitz along moves of the walk;
* `l2_far_entry`: the target of a move from outside `inner st a B` is `Far B` in every tree `b ≠ a`;
* `l2_split_far`: from a row whose vertex is `Far m` in the tree of `b`, the first arrival at the
  root `z` of that tree splits into "exactly `m` moves later" and "at least `m + 1` moves later";
* `l2_split_proof`: **L2-SPLIT** (`l2_split` in `ScaleL2Geo`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `x` is at depth `k` of the tree of the root slot `b` of the launch state `st`. -/
def InTree (st : WalkState V) (b : Fin d) (k : ℕ) (x : V) : Prop :=
  ∃ p : List (Fin d), p.length = k ∧ P.Xat st (b :: p) x

/-- `x` is not in the tree of `b` at a depth `< m`. -/
def Far (st : WalkState V) (b : Fin d) (m : ℕ) (x : V) : Prop :=
  ∀ k, k < m → ¬ P.InTree st b k x

theorem l2_nbr {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b : Fin d} {k : ℕ} (hk : k + 2 ≤ n)
    {y x : V} (hy : P.InTree st b k y) (hx : x ∈ P.S) (hxv : x ≠ st.cur) (hadj : P.G.Adj y x) :
    (1 ≤ k ∧ P.InTree st b (k - 1) x) ∨ P.InTree st b (k + 1) x := by
  obtain ⟨p, hp, hX⟩ := hy
  rcases P.en_nbr hb (List.cons_ne_nil b p) (by simp; omega) hX hx hadj with h | ⟨i, h⟩
  · by_cases hp0 : p = []
    · subst hp0
      simp only [List.dropLast_singleton] at h
      exact absurd ((P.en_Xat_nil st x).1 h) hxv
    · rw [List.dropLast_cons_of_ne_nil hp0] at h
      left
      have : 1 ≤ p.length := List.length_pos_iff.2 hp0
      exact ⟨by omega, p.dropLast, by simp; omega, h⟩
  · right
    exact ⟨p ++ [i], by simp; omega, by simpa using h⟩

/-- **The depth is 1-Lipschitz along moves.** -/
theorem l2_far_step {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b : Fin d} {m : ℕ}
    (hm : m + 1 ≤ n) {x y : V} (hx : P.Far st b (m + 1) x) (hxS : x ∈ P.S) (hxv : x ≠ st.cur)
    (hadj : P.G.Adj x y) : P.Far st b m y := by
  intro k hk hy
  rcases P.l2_nbr hb (by omega) hy hxS hxv hadj.symm with ⟨_, h⟩ | h
  · exact hx (k - 1) (by omega) h
  · exact hx (k + 1) (by omega) h

theorem l2_inTree_inner {st : WalkState V} {a b : Fin d} (hba : b ≠ a) {k B : ℕ} (hkB : k ≤ B)
    {x : V} (h : P.InTree st b k x) : x ∈ P.inner st a B := by
  obtain ⟨p, hp, hX⟩ := h
  exact ⟨b, hba, p, by omega, hX⟩

/-- **The entry vertex is at depth `≥ B`.** The target of a move from a vertex outside
`inner st a B` (not the launch vertex) is not at depth `< B` in any tree `b ≠ a`. -/
theorem l2_far_entry {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {a b : Fin d} (hba : b ≠ a)
    {B : ℕ} (hBn : B + 1 ≤ n) {x y : V} (hx : x ∉ P.inner st a B) (hxS : x ∈ P.S)
    (hxv : x ≠ st.cur) (hadj : P.G.Adj x y) : P.Far st b B y := by
  intro k hk hy
  rcases P.l2_nbr hb (by omega) hy hxS hxv hadj.symm with ⟨_, h⟩ | h
  · exact hx (P.l2_inTree_inner hba (by omega) h)
  · exact hx (P.l2_inTree_inner hba (by omega) h)

theorem l2_root_inTree {st : WalkState V} {b : Fin d} {z : V} (hz : P.slots st.cur st.pred b = some z)
    (hzR : z ∈ st.R) : P.InTree st b 0 z :=
  ⟨[], rfl, by unfold Xat; simp [seen, hz, hzR]⟩

/-! ## Value-function lemmas -/

theorem preW_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (Mk : Set V) (E : ℕ → Fn d)
    (hE : ∀ k t w, 0 ≤ E k t w) : ∀ (k t' : ℕ) (w' : Word d t'), 0 ≤ P.preW g Mk E k t' w'
  | 0, _, _ => le_rfl
  | k + 1, t', w' => by
    classical
    simp only [preW]
    split
    · exact le_rfl
    · split_ifs
      · exact hE _ _ _
      · exact am_avgL_nonneg fun ℓ => mul_nonneg (hg _ _ _) (preW_nonneg hg Mk E hE k _ _)


theorem lFac_nonneg (hd : 2 ≤ d) (R M : ℕ) : ∀ t (w : Word d t) ℓ, 0 ≤ (P.toTree hd).lFac R M t w ℓ :=
  fun _ w ℓ => P.ab_lW_nonneg hd R M w ℓ

theorem atW_nonneg {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (Tgt : Set V) {F : Fn d}
    (hF : ∀ t w, 0 ≤ F t w) : ∀ (m t' : ℕ) (w' : Word d t'), 0 ≤ P.atW g Tgt F m t' w'
  | 0, t', w' => by
    classical
    simp only [atW]
    split
    · exact le_rfl
    · split_ifs
      · exact hF _ _
      · exact le_rfl
  | m + 1, t', w' => by
    simp only [atW]
    split
    · exact le_rfl
    · exact am_avgL_nonneg fun ℓ => mul_nonneg (hg _ _ _) (atW_nonneg hg Tgt hF m _ _)


theorem arrWeight_dead (hd : 2 ≤ d) (g : Factor d) (z : V) (k : ℕ) {t : ℕ} (w : Word d t)
    (h : ¬ P.live w) : P.arrWeight hd g z k t w = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [arrWeight, P.l2_run_none _ h]

theorem atW_dead (g : Factor d) (Tgt : Set V) (F : Fn d) (m : ℕ) {t : ℕ} (w : Word d t)
    (h : ¬ P.live w) : P.atW g Tgt F m t w = 0 := by
  cases m with
  | zero => simp only [atW, P.l2_run_none _ h]
  | succ m => simp only [atW, P.l2_run_none _ h]

theorem lateW_dead (g : Factor d) (z : V) (F : Fn d) (e k : ℕ) {t : ℕ} (w : Word d t)
    (h : ¬ P.live w) : P.lateW g z F e k t w = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [lateW, P.l2_run_none _ h]

theorem preW_dead (g : Factor d) (Mk : Set V) (E : ℕ → Fn d) (k : ℕ) {t : ℕ} (w : Word d t)
    (h : ¬ P.live w) : P.preW g Mk E k t w = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [preW, P.l2_run_none _ h]

/-- The `√p`-terminal arrival is dominated by the `1`-terminal arrival at offsets `≥ 0`. -/
theorem arrWeight_le_lateW (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (z : V) :
    ∀ (k t : ℕ) (w : Word d t), P.arrWeight hd g z k t w ≤ P.lateW g z (fun _ _ => 1) 0 k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    simp only [arrWeight, lateW]
    cases P.run w with
    | none => exact le_rfl
    | some st =>
      simp only
      split_ifs
      · exact Real.sqrt_le_one.mpr (P.occ_mem hd w).2
      · exact am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left
          (arrWeight_le_lateW hd hg z k _ _) (hg _ _ _)

/-- **Split at a `Far m` row.** -/
theorem l2_split_far (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) {b : Fin d} {z : V} (hz : P.InTree st b 0 z) :
    ∀ (m : ℕ), m + 1 ≤ n → ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V),
      P.run w' = some st' → st.cur ∉ st'.R → P.Far st b m st'.cur →
        P.arrWeight hd g z k t' w' ≤
          P.atW g {z} (P.sqrtOccF hd) m t' w' + P.lateW g z (fun _ _ => 1) (m + 1) k t' w' := by
  intro m
  induction m with
  | zero =>
    intro _ k t' w' st' hr _ _
    cases k with
    | zero =>
      simp only [arrWeight, lateW, add_zero]
      exact P.atW_nonneg hg _ (fun _ _ => Real.sqrt_nonneg _) 0 _ _
    | succ k =>
      simp only [arrWeight, atW, lateW, hr, Set.mem_singleton_iff]
      by_cases hzc : st'.cur = z
      · simp [hzc, sqrtOccF]
      · simp only [if_neg hzc, zero_add, Nat.sub_self]
        exact am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left
          (P.arrWeight_le_lateW hd hg z k _ _) (hg _ _ _)
  | succ m ih =>
    intro hm k t' w' st' hr hv hfar
    have I := P.run_inv w' st' hr
    have hzc : st'.cur ≠ z := fun h => hfar 0 (by omega) (h ▸ hz)
    cases k with
    | zero =>
      simp only [arrWeight, lateW, add_zero]
      exact P.atW_nonneg hg _ (fun _ _ => Real.sqrt_nonneg _) _ _ _
    | succ k =>
      simp only [arrWeight, atW, lateW, hr, if_neg hzc]
      rw [show m + 1 + 1 - 1 = m + 1 by omega, ← am_avgL_add]
      refine am_avgL_mono fun ℓ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
      by_cases hl : P.live (ext w' ℓ)
      · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hr] at hst''; exact hst''
        obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
        have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
          hv (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
        have hcv : st'.cur ≠ st.cur := fun h => hv (h ▸ I.cur_mem)
        have hfar' : P.Far st b m u :=
          P.l2_far_step hb (by omega) hfar (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1
        exact ih (by omega) k (t' + 1) (ext w' ℓ) _ hst'' hv' hfar'
      · rw [P.arrWeight_dead hd g z k _ hl, P.atW_dead _ _ _ m _ hl, P.lateW_dead _ _ _ _ k _ hl,
          add_zero]

/-- The pre-entry part of the split. -/
theorem l2_split_pre (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) {a b : Fin d} (hba : b ≠ a) {B : ℕ} (hB1 : 1 ≤ B)
    (hBn : B + 1 ≤ n) {z : V} (hz : P.InTree st b 0 z) (t : ℕ) :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Pre st a B t w' st' →
      P.arrWeight hd g z k t' w' ≤
        P.preW g (P.inner st a B) (fun _ => P.atW g {z} (P.sqrtOccF hd) B) k t' w' +
          P.preW g (P.inner st a B) (fun k => P.lateW g z (fun _ _ => 1) (B + 1) k) k t' w' := by
  classical
  have hzI : z ∈ P.inner st a B := P.l2_inTree_inner hba (Nat.zero_le _) hz
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [arrWeight, preW]
  | succ k ih =>
    intro t' w' st' hP
    have I := P.run_inv w' st' hP.run
    have hzc : st'.cur ≠ z := fun h => hP.out (h ▸ hzI)
    simp only [arrWeight, preW, hP.run, if_neg hzc, if_neg hP.out]
    rw [← am_avgL_add]
    refine am_avgL_mono fun ℓ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
    by_cases hl : P.live (ext w' ℓ)
    · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hP.run] at hst''; exact hst''
      by_cases hin : st''.cur ∈ P.inner st a B
      · -- the first entry
        have hcv : st'.cur ≠ st.cur := fun h => hP.vout (h ▸ I.cur_mem)
        obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
        have hfar : P.Far st b B u :=
          P.l2_far_entry hb hba hBn hP.out (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1
        have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
          hP.vout (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
        have hsp := P.l2_split_far hd hg hb hz B hBn k (t' + 1) (ext w' ℓ) _ hst'' hv' hfar
        cases k with
        | zero =>
          simp only [arrWeight, preW, add_zero]
          exact le_rfl
        | succ k =>
          simp only [preW, hst'', if_pos hin]
          exact hsp
      · exact ih (t' + 1) (ext w' ℓ) st'' (P.en_pre_step hb a hB1 hBn hP ℓ hstep hin)
    · rw [P.arrWeight_dead hd g z k _ hl, P.preW_dead _ _ _ k _ hl, P.preW_dead _ _ _ k _ hl, add_zero]

/-- **L2-SPLIT, proof.** -/
theorem l2_split_proof (hd : 2 ≤ d) (R M B Nf : ℕ) (hB1 : 1 ≤ B) (hN : 2 * B + 4 ≤ Nf / 3)
    {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) (ℓ : Letter d) (b : Fin d)
    (hb : b ≠ ℓ.1 ℓ.2) {z : V} (hz : P.slots st.cur st.pred b = some z) :
    P.arrWeight hd ((P.toTree hd).lFac R M) z P.S.card (t + 1) (ext w ℓ) ≤
      P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b + P.lateL B ((P.toTree hd).lFac R M) w ℓ b := by
  have hball := P.en_ball hd Nf w st hst hfar
  have hg := P.lFac_nonneg hd R M
  -- the target is present before the launch
  obtain ⟨N', hN'⟩ : ∃ N', Nf = N' + 1 := ⟨Nf - 1, by omega⟩
  have hzR : z ∈ st.R := by
    subst hN'
    have hl : P.live (ext w (firstLetter hd b)) := (hfar (firstLetter hd b)).1
    obtain ⟨st', h'⟩ := (P.en_live_iff _).1 hl
    rw [P.run_ext, hst] at h'
    obtain ⟨u, hu, huR, -⟩ := P.step_eq_some h'
    rw [en_firstLetter_sel, hz] at hu
    cases hu; exact huR
  have hzT := P.l2_root_inTree hz hzR
  unfold cleanL lateL
  rw [hst]
  simp only [hz]
  by_cases hl : P.live (ext w ℓ)
  · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl
    have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
    have hpre := P.en_pre_launch hball (B := B) (by omega) w hst ℓ st₁ hstep
    exact P.l2_split_pre hd hg hball hb hB1 (by omega) hzT t P.S.card (t + 1)
      (ext w ℓ) st₁ hpre
  · rw [P.arrWeight_dead hd _ z _ _ hl, P.preW_dead _ _ _ _ _ hl, P.preW_dead _ _ _ _ _ hl, add_zero]

end DirectedProblem

end CritFPTAS
