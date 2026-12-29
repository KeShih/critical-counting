import CritFPTAS.CA1V2_P19_Shifted
import CritFPTAS.CA1V2_P15
import CritFPTAS.CA1V2_P15_Agreement
import CritFPTAS.CA1V2_P15_Routes

/-!
# CA-1 v2, P16 (`altAgy`). Shifted Per-Level `(N15)` Base Infrastructure (§1–§4)

Provides the four foundational blocks consumed by `CA1V2_P16_alt_agy_ShiftedN15.lean`:

1. **Shannon entropy subadditivity (`entR_comp_equiv`, `entR_pair_le`, `entR_pi_le`)** and
   **`wordsLe`** counting (`card_wordsLe_le : (wordsLe d g).card ≤ 2 * (d + 1) ^ g`).
2. **Auxiliary shifted test (`retainedAux`, `firstAux`)**: matches `D8.retained` / `D8.first` on
   all non-`stat` physical rows, is `x.P.S`-local, and satisfies
   `4 * (1 + (g + pad)) + D0.firstTest hd ≤ SCStops.Ng (plan hd Q ε h).M (D4.firstLevel _) g`
   for all `pad ≤ (plan hd Q ε h).block.Dc`.
3. **Shifted cut agreement & short-slab `TreePairOK` (`shifted_half_eq`, `shifted_trunc_eq`,
   `shifted_short_pair`, `shifted_rowS_eq_reg`)**.
4. **Short-slab shifted label system (`shortSys`, `shortSys_ok`, `shortSys_on_S`,
   `shortSys_retained_iff`)**: indexed by `(y₁, ℓ) ∈ wordsLe d reach ×ˢ P19S.listSet d reach`,
   satisfying `LabLevelOK` at `D0.geometry hd`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.ShiftedN15

open Finset Real AH ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open CritFPTAS.CA1V2J
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Shannon entropy subadditivity and `wordsLe` counting -/

section EntropyWords

/-- Entropy is invariant under post-composition by an equivalence of record types. -/
theorem entR_comp_equiv {Ω ρ₁ ρ₂ : Type*} [Fintype Ω] [Fintype ρ₁] [DecidableEq ρ₁]
    [Fintype ρ₂] [DecidableEq ρ₂] (ν : Ω → ℝ) (R : Ω → ρ₁) (e : ρ₁ ≃ ρ₂) :
    SCProb.entR ν (fun ω => e (R ω)) = SCProb.entR ν R := by
  unfold SCProb.entR
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun r₂ => ?_
  have hf : univ.filter (fun ω => e (R ω) = r₂) = univ.filter (fun ω => R ω = e.symm r₂) := by
    ext ω; simp [e.eq_symm_apply.symm]
  rw [hf]

/-- Subadditivity of Shannon entropy for a pair of records:
`H_ν(R₁, R₂) ≤ H_ν(R₁) + H_ν(R₂)`. -/
theorem entR_pair_le {Ω ρ₁ ρ₂ : Type*} [Fintype Ω] [Fintype ρ₁] [DecidableEq ρ₁]
    [Fintype ρ₂] [DecidableEq ρ₂] (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1)
    (R₁ : Ω → ρ₁) (R₂ : Ω → ρ₂) :
    SCProb.entR ν (fun ω => (R₁ ω, R₂ ω)) ≤ SCProb.entR ν R₁ + SCProb.entR ν R₂ := by
  let p : ρ₁ × ρ₂ → ℝ := fun ab => ∑ ω ∈ univ.filter (fun ω => (R₁ ω, R₂ ω) = ab), ν ω
  let p₁ : ρ₁ → ℝ := fun a => ∑ ω ∈ univ.filter (fun ω => R₁ ω = a), ν ω
  let p₂ : ρ₂ → ℝ := fun b => ∑ ω ∈ univ.filter (fun ω => R₂ ω = b), ν ω
  let q : ρ₁ × ρ₂ → ℝ := fun ab => p₁ ab.1 * p₂ ab.2
  have hp0 : ∀ ab, 0 ≤ p ab := fun _ => sum_nonneg fun ω _ => hν ω
  have hp1_0 : ∀ a, 0 ≤ p₁ a := fun _ => sum_nonneg fun ω _ => hν ω
  have hp2_0 : ∀ b, 0 ≤ p₂ b := fun _ => sum_nonneg fun ω _ => hν ω
  have hq0 : ∀ ab, 0 ≤ q ab := fun ab => mul_nonneg (hp1_0 ab.1) (hp2_0 ab.2)
  have hmarg1 : ∀ a, ∑ b : ρ₂, p (a, b) = p₁ a := by
    intro a
    dsimp only [p, p₁]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => R₁ ω = a))
      (t := (univ : Finset ρ₂)) (g := R₂) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun b _ => sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp
  have hmarg2 : ∀ b, ∑ a : ρ₁, p (a, b) = p₂ b := by
    intro b
    dsimp only [p, p₂]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => R₂ ω = b))
      (t := (univ : Finset ρ₁)) (g := R₁) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun a _ => sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp [and_comm]
  have hp1_sum : ∑ a : ρ₁, p₁ a = 1 := by
    dsimp only [p₁]
    rw [← hν1, ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := (univ : Finset ρ₁))
      (g := R₁) (fun _ _ => mem_univ _)]
  have hp2_sum : ∑ b : ρ₂, p₂ b = 1 := by
    dsimp only [p₂]
    rw [← hν1, ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := (univ : Finset ρ₂))
      (g := R₂) (fun _ _ => mem_univ _)]
  have hp_sum : ∑ ab : ρ₁ × ρ₂, p ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hmarg1]; exact hp1_sum
  have hq_sum : ∑ ab : ρ₁ × ρ₂, q ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [q, ← Finset.mul_sum, hp2_sum, mul_one]; exact hp1_sum
  have hac : ∀ ab : ρ₁ × ρ₂, q ab = 0 → p ab = 0 := by
    intro ⟨a, b⟩ hq
    rcases mul_eq_zero.mp hq with ha | hb
    · have hle : p (a, b) ≤ p₁ a := by
        rw [← hmarg1 a]
        exact single_le_sum (fun b' _ => hp0 (a, b')) (mem_univ b)
      linarith [hp0 (a, b)]
    · have hle : p (a, b) ≤ p₂ b := by
        rw [← hmarg2 b]
        exact single_le_sum (fun a' _ => hp0 (a', b)) (mem_univ a)
      linarith [hp0 (a, b)]
  have hkl : 0 ≤ SCProb.kl p q :=
    SCProb.kl_nonneg_of_le p q hp0 hq0 hac (by rw [hq_sum, hp_sum])
  have hkl_eq : SCProb.kl p q =
      SCProb.entR ν R₁ + SCProb.entR ν R₂ - SCProb.entR ν (fun ω => (R₁ ω, R₂ ω)) := by
    unfold SCProb.kl SCProb.entR
    have hpt : ∀ ab : ρ₁ × ρ₂,
        p ab * Real.log (p ab / q ab) =
          p ab * Real.log (p ab) - p ab * Real.log (p₁ ab.1) - p ab * Real.log (p₂ ab.2) := by
      intro ab
      rcases (hp0 ab).eq_or_lt with h0 | hpos
      · rw [← h0]; ring
      · have hqpos : 0 < q ab := lt_of_le_of_ne (hq0 ab) (fun h => hpos.ne' (hac ab h.symm))
        have hp1p : 0 < p₁ ab.1 := lt_of_le_of_ne (hp1_0 ab.1) (fun h => by
          have : q ab = 0 := by dsimp [q]; rw [← h, zero_mul]
          linarith)
        have hp2p : 0 < p₂ ab.2 := lt_of_le_of_ne (hp2_0 ab.2) (fun h => by
          have : q ab = 0 := by dsimp [q]; rw [← h, mul_zero]
          linarith)
        rw [Real.log_div hpos.ne' hqpos.ne', Real.log_mul hp1p.ne' hp2p.ne']
        ring
    simp_rw [hpt, sum_sub_distrib]
    have hs1 : ∑ ab : ρ₁ × ρ₂, p ab * Real.log (p₁ ab.1) = ∑ a : ρ₁, p₁ a * Real.log (p₁ a) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul, hmarg1 a]
    have hs2 : ∑ ab : ρ₁ × ρ₂, p ab * Real.log (p₂ ab.2) = ∑ b : ρ₂, p₂ b * Real.log (p₂ b) := by
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul, hmarg2 b]
    rw [hs1, hs2]
    ring
  linarith

/-- Subadditivity of Shannon entropy for a finite dependent tuple of records. -/
theorem entR_pi_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {ρ : ι → Type*} [∀ u, Fintype (ρ u)] [∀ u, DecidableEq (ρ u)]
    (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1)
    (R : ∀ u : ι, Ω → ρ u) :
    SCProb.entR ν (fun ω u => R u ω) ≤ ∑ u : ι, SCProb.entR ν (R u) := by
  suffices h : ∀ s : Finset ι,
      SCProb.entR ν (fun ω (u : ↥s) => R u.1 ω) ≤ ∑ u ∈ s, SCProb.entR ν (R u) by
    let e : (∀ u : ↥(univ : Finset ι), ρ u.1) ≃ (∀ u : ι, ρ u) :=
      { toFun := fun f u => f ⟨u, mem_univ u⟩
        invFun := fun f u => f u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp := entR_comp_equiv ν (fun ω (u : ↥(univ : Finset ι)) => R u.1 ω) e
    exact hcomp.le.trans (h univ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    unfold SCProb.entR
    let f0 : ∀ u : ↥(∅ : Finset ι), ρ u.1 := fun u => False.elim (Finset.notMem_empty u.1 u.2)
    have huniq : ∀ f : ∀ u : ↥(∅ : Finset ι), ρ u.1, f = f0 :=
      fun f => funext fun u => False.elim (Finset.notMem_empty u.1 u.2)
    rw [Finset.sum_eq_single f0 (fun f _ hf => (hf (huniq f)).elim) (fun h => (h (mem_univ _)).elim)]
    have hf : univ.filter (fun ω : Ω => (fun u : ↥(∅ : Finset ι) => R u.1 ω) = f0) = univ := by
      ext ω; simp only [mem_filter, mem_univ, true_and, iff_true]; exact huniq _
    rw [hf, hν1, Real.log_one, mul_zero, neg_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    let e : (ρ a × (∀ u : ↥s, ρ u.1)) ≃ (∀ u : ↥(insert a s), ρ u.1) :=
      { toFun := fun p u =>
          if hu : u.1 = a then Eq.ndrec (motive := ρ) p.1 hu.symm
          else p.2 ⟨u.1, (mem_insert.mp u.2).resolve_left hu⟩
        invFun := fun f => (f ⟨a, mem_insert_self a s⟩, fun u => f ⟨u.1, mem_insert_of_mem u.2⟩)
        left_inv := fun ⟨xa, fs⟩ => Prod.ext (by simp) (funext fun u => by
          have hne : u.1 ≠ a := fun h => ha (h ▸ u.2)
          simp [hne])
        right_inv := fun f => funext fun ⟨u, hu'⟩ => by
          by_cases hu : u = a
          · subst hu; simp
          · simp [hu] }
    have hEq : (fun ω (u : ↥(insert a s)) => R u.1 ω) =
        (fun ω => e (R a ω, fun u : ↥s => R u.1 ω)) := by
      funext ω ⟨u, hu'⟩
      by_cases hu : u = a
      · subst hu; simp [e]
      · simp [e, hu]
    rw [hEq, entR_comp_equiv]
    exact (entR_pair_le ν hν hν1 (R a) (fun ω (u : ↥s) => R u.1 ω)).trans
      (add_le_add le_rfl ih)

/-- All words in `Wd d = List (Fin (d + 1))` of exact length `k`. -/
def wordsLen (d : ℕ) : ℕ → Finset (Wd d)
  | 0 => {[]}
  | k + 1 => (univ : Finset (Fin (d + 1))).biUnion fun c => (wordsLen d k).image (c :: ·)

lemma mem_wordsLen_iff (d : ℕ) : ∀ (k : ℕ) (y : Wd d), y ∈ wordsLen d k ↔ y.length = k
  | 0, [] => by simp [wordsLen]
  | 0, _ :: _ => by simp [wordsLen]
  | k + 1, [] => by simp [wordsLen]
  | k + 1, c :: y => by
    simp only [wordsLen, mem_biUnion, mem_univ, true_and, mem_image, List.cons.injEq,
      List.length_cons]
    constructor
    · rintro ⟨c', y', hy', rfl, rfl⟩
      rw [(mem_wordsLen_iff d k y').mp hy']
    · intro h
      exact ⟨c, y, (mem_wordsLen_iff d k y).mpr (by omega), rfl, rfl⟩

lemma card_wordsLen (d : ℕ) : ∀ k : ℕ, (wordsLen d k).card = (d + 1) ^ k
  | 0 => by simp [wordsLen]
  | k + 1 => by
    unfold wordsLen
    rw [card_biUnion]
    · simp only [card_image_of_injective _ (List.cons_injective), card_wordsLen d k, sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
    · intro c₁ _ c₂ _ hne
      refine disjoint_left.mpr fun y h1 h2 => ?_
      obtain ⟨y₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨y₂, _, h⟩ := mem_image.mp h2
      exact hne (List.cons.inj h).1.symm

/-- All words in `Wd d` of length at most `g`. -/
def wordsLe (d g : ℕ) : Finset (Wd d) :=
  (range (g + 1)).biUnion (wordsLen d)

lemma mem_wordsLe_iff (d g : ℕ) (y : Wd d) : y ∈ wordsLe d g ↔ y.length ≤ g := by
  simp only [wordsLe, mem_biUnion, mem_range, mem_wordsLen_iff]
  exact ⟨fun ⟨k, hk, he⟩ => by omega, fun h => ⟨y.length, by omega, rfl⟩⟩

lemma card_wordsLe_le {d : ℕ} (hd : 1 ≤ d) (g : ℕ) : (wordsLe d g).card ≤ 2 * (d + 1) ^ g := by
  have hle : (wordsLe d g).card ≤ ∑ k ∈ range (g + 1), (d + 1) ^ k :=
    card_biUnion_le.trans (sum_le_sum fun k _ => (card_wordsLen d k).le)
  have hsum : ∀ n : ℕ, ∑ k ∈ range (n + 1), (d + 1) ^ k ≤ 2 * (d + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have h1 : 2 * (d + 1) ^ n ≤ (d + 1) ^ n * (d + 1) := by
        have := Nat.mul_le_mul_left ((d + 1) ^ n) (show 2 ≤ d + 1 by omega)
        linarith
      omega
  exact hle.trans (hsum g)

end EntropyWords

/-! ## 2. Auxiliary shifted test (`retainedAux`, `firstAux`) and `D8.first` bridge -/

section AuxFirst

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d) (s : D6.Status x)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd

/-- Shifted retention test read on `D6.auxiliary x w L s` (agrees with `D8.retained` on every
non-`stat` physical row and works uniformly on all `i ∈ rowsL (D6.auxiliary x w L s)`). -/
def retainedAux (reach : ℕ) (i : D6.Index d x.t) (r : ℕ) (σ : x.V → Bool) : Prop :=
  let τ := ConcreteD4.restrictS4 x.P.S σ
  let thr := Real.exp (-(D0.markLoss hd) * r)
  let F := (rp).F
  match D6.book x w i with
  | none => False
  | some a =>
    let b := D6.site x w a
    if D6.slab x b < (P₀).Cstar * r then
      ∃ y ∈ D8.descendants x (F.T i) reach, ∃ k : Fin 3,
        thr < |rowS x.P.GS (D6.vertex x w) { F with y := fun _ => y } r (i, k) τ|
    else
      let M := D8.shiftedLabels x s P₀ reach r
      ∃ (y : Wd d) (k : Fin 3) (hm : (b, y, k) ∈ D8.potential x P₀ reach r),
        isRetained (M.prox x.P.GS (P₀).K0 r) (M.mR (P₀).c0 r) thr (M.S x.P.GS)
          ⟨(b, y, k), hm⟩ τ

/-- First retained level of `retainedAux` starting from `start`, clamped at `(rp).F.R i`. -/
def firstAux (start reach : ℕ) (i : D6.Index d x.t) (σ : x.V → Bool) : ℕ :=
  D6.firstIn start ((rp).F.R i) (fun r => retainedAux hd x w L s reach i r σ)

lemma restrictS4_idem (σ : x.V → Bool) :
    ConcreteD4.restrictS4 x.P.S (ConcreteD4.restrictS4 x.P.S σ) =
      ConcreteD4.restrictS4 x.P.S σ := by
  funext u; unfold ConcreteD4.restrictS4; by_cases hu : u ∈ x.P.S <;> simp [hu]

lemma retainedAux_on_S (reach : ℕ) (i : D6.Index d x.t) (r : ℕ) (σ : x.V → Bool) :
    retainedAux hd x w L s reach i r σ ↔
      retainedAux hd x w L s reach i r (ConcreteD4.restrictS4 x.P.S σ) := by
  unfold retainedAux
  rw [restrictS4_idem]

lemma firstAux_on_S (start reach : ℕ) (i : D6.Index d x.t) (σ : x.V → Bool) :
    firstAux hd x w L s start reach i σ =
      firstAux hd x w L s start reach i (ConcreteD4.restrictS4 x.P.S σ) := by
  unfold firstAux D6.firstIn
  congr 2
  ext r
  simp only [mem_filter, and_congr_right_iff]
  intro _
  exact retainedAux_on_S hd x w L s reach i r σ

lemma firstIn_le_R (N R : ℕ) (test : ℕ → Prop) : D6.firstIn N R test ≤ R :=
  Finset.min'_le _ _ (mem_insert_self R _)

lemma min_le_firstIn (N R : ℕ) (test : ℕ → Prop) : min N R ≤ D6.firstIn N R test := by
  unfold D6.firstIn
  have hm := Finset.min'_mem (insert R ((Ico N R).filter test)) (insert_nonempty _ _)
  rcases mem_insert.mp hm with h | h
  · rw [h]; exact min_le_right _ _
  · exact (min_le_left _ _).trans (mem_Ico.mp (mem_filter.mp h).1).1

lemma firstIn_le_iff {N R r : ℕ} (test : ℕ → Prop) (hr : r < R) :
    D6.firstIn N R test ≤ r ↔ ∃ l ∈ Ico N (r + 1), test l := by
  unfold D6.firstIn
  constructor
  · intro hle
    have hm := Finset.min'_mem (insert R ((Ico N R).filter test)) (insert_nonempty _ _)
    rcases mem_insert.mp hm with heq | hmem
    · omega
    · obtain ⟨hIco, ht⟩ := mem_filter.mp hmem
      exact ⟨(insert R ((Ico N R).filter test)).min' (insert_nonempty _ _),
        mem_Ico.mpr ⟨(mem_Ico.mp hIco).1, Nat.lt_succ_of_le hle⟩, ht⟩
  · rintro ⟨l, hl, ht⟩
    have hlIco : l ∈ (Ico N R).filter test :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hl).1, by have := (mem_Ico.mp hl).2; omega⟩, ht⟩
    exact (Finset.min'_le _ l (mem_insert_of_mem hlIco)).trans (Nat.le_of_lt_succ (mem_Ico.mp hl).2)

lemma not_test_of_lt_firstIn {N R r : ℕ} {test : ℕ → Prop}
    (hNr : N ≤ r) (hrR : r < R) (hlt : r < D6.firstIn N R test) : ¬ test r := by
  intro ht
  have hle : D6.firstIn N R test ≤ r :=
    Finset.min'_le _ r (mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨hNr, hrR⟩, ht⟩))
  omega

lemma firstAux_le_R (start reach : ℕ) (i : D6.Index d x.t) (σ : x.V → Bool) :
    firstAux hd x w L s start reach i σ ≤ (rp).F.R i :=
  firstIn_le_R _ _ _

lemma min_le_firstAux (start reach : ℕ) (i : D6.Index d x.t) (σ : x.V → Bool) :
    min start ((rp).F.R i) ≤ firstAux hd x w L s start reach i σ :=
  min_le_firstIn _ _ _

/-- `firstAux` agrees identically with `D8.first` on every physical non-`stat` row. -/
theorem firstAux_eq_D8_first {p : Par} (η : Ω L p x) (g reach : ℕ)
    (i : D6.Index d x.t) (a : D6.Label d) (ha : D6.physical x w i = some a)
    (hi : i ∈ rowsL (D6.auxiliary x w L (D6.observed x L p η.1).status)) :
    let draw := D6.observed x L p η.1
    firstAux hd x w L draw.status (SCStops.Ng L.M (D4.firstLevel L) g) reach i
        (ConcreteD.bv draw.redraw) =
      D8.first L p x w η i g ((D6.actual x w L draw.status).F.R i) reach := by
  dsimp only
  set draw := D6.observed x L p η.1
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  have hbook : D6.book x w i = some a := by
    have hbw := D6.book_weight x w i
    rw [hbw, D6.physical_placed x w i a ha, ← ha] at hn
    exact (D6.book_eq x w i a ha hn).symm.trans ha
  have hT_eq : (D6.auxiliary x w L draw.status).F.T i = (D6.actual x w L draw.status).F.T i := by
    change D6.cut x w i (D6.book x w i) = D6.cut x w i (D6.physical x w i)
    rw [hbook, ha]
  have hpm_eq : (D6.auxiliary x w L draw.status).F.pm i = (D6.actual x w L draw.status).F.pm i := by
    change D6.promote x w draw.status (D6.book x w i) = D6.promote x w draw.status (D6.physical x w i)
    rw [hbook, ha]
  have hpos_eq : (D6.auxiliary x w L draw.status).F.pos i =
      (D6.actual x w L draw.status).F.pos i := by
    change ((D6.book x w i).map Prod.fst).getD i.st = ((D6.physical x w i).map Prod.fst).getD i.st
    rw [hbook, ha]
  have hR_eq : (D6.auxiliary x w L draw.status).F.R i = (D6.actual x w L draw.status).F.R i := by
    change SCTransport.rIdx d (D6.weight x w i (D6.book x w i)) =
      SCTransport.rIdx d (D6.weight x w i (D6.physical x w i))
    rw [hbook, ha]
  have hret_eq : ∀ r, retainedAux hd x w L draw.status reach i r (ConcreteD.bv draw.redraw) ↔
      D8.retained L p x w η hd i reach r := by
    intro r
    unfold retainedAux D8.retained
    rw [hbook, ha]
    dsimp only [draw]
    split_ifs with hsm
    · refine exists_congr fun y => ?_
      rw [hT_eq]
      refine and_congr_right fun _ => exists_congr fun k => ?_
      have hrow : rowS x.P.GS (D6.vertex x w)
            { (D6.auxiliary x w L draw.status).F with y := fun _ => y } r (i, k)
            (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv draw.redraw)) =
          rowS x.P.GS (D6.vertex x w)
            { (D6.actual x w L draw.status).F with y := fun _ => y } r (i, k)
            (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv draw.redraw)) := by
        unfold rowS LvRows.apre
        simp only [hT_eq, hpm_eq, hpos_eq]
      rw [hrow]
    · rfl
  unfold firstAux D8.first
  rw [dif_pos hd, hR_eq]
  unfold D6.firstIn
  congr 2
  ext r
  simp only [mem_filter, and_congr_right_iff]
  intro _
  exact hret_eq r

/-- `4 * (1 + (g + pad)) + D0.firstTest hd ≤ SCStops.Ng L₀.M (D4.firstLevel L₀) g` for all
`pad ≤ L₀.block.Dc` (covers both `pad = 0` for `.stop` and `pad = L₀.block.Dc` for `.phys/.aux/.mat`). -/
theorem four_mul_reach_le_Ng {m : ℕ} (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    {g pad : ℕ} (hpad : pad ≤ (plan hd Q ε h).block.Dc) :
    4 * (1 + (g + pad)) + D0.firstTest hd ≤
      SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g := by
  have hM : 4 ≤ (plan hd Q ε h).M := D0.stopSlope_ge hd
  have hMmul : 4 * (1 + g) ≤ (plan hd Q ε h).M * (1 + g) := Nat.mul_le_mul_right _ hM
  have hgap : 4 * (plan hd Q ε h).block.Bbuf + 5 ≤ (plan hd Q ε h).block.g := le_max_right _ _
  have hDc : (plan hd Q ε h).block.Dc ≤ (plan hd Q ε h).block.Bbuf := Nat.le_add_left _ _
  have hsite : 4 * (plan hd Q ε h).block.Dc ≤ (plan hd Q ε h).site := by
    have h1 : 1 ≤ (plan hd Q ε h).block.g + 1 := by omega
    have h2 : 1 ≤ D0.roles d + 1 := by omega
    have h3 : (plan hd Q ε h).block.g ≤
        (plan hd Q ε h).block.c1WL + 2 * (plan hd Q ε h).block.g + 4 := by omega
    have h4 : (plan hd Q ε h).block.g ≤ (plan hd Q ε h).site := by
      change (plan hd Q ε h).block.g ≤
        ((plan hd Q ε h).block.c1WL + 2 * (plan hd Q ε h).block.g + 4) *
          ((plan hd Q ε h).block.g + 1) * (D0.roles d + 1)
      calc (plan hd Q ε h).block.g
          ≤ (plan hd Q ε h).block.c1WL + 2 * (plan hd Q ε h).block.g + 4 := h3
        _ = ((plan hd Q ε h).block.c1WL + 2 * (plan hd Q ε h).block.g + 4) * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    omega
  unfold SCStops.Ng D4.firstLevel
  rw [dif_pos hd]
  omega

end AuxFirst

/-! ## 3. Shifted cut agreement and `short_pair` -/

section ShiftedPairs

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
  (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd
local notation "bb" => bbOf x.P w

private lemma before_pin_sh {V : Type} {T U : SCCutsPre.Cut V d} {j : ℕ}
    (h : truncCut T j = truncCut U j) {γ : Wd d} (hγ : γ.length < j) :
    γ ∈ T.P ↔ γ ∈ U.P := by
  have he : γ ∈ (truncCut T j).P ↔ γ ∈ (truncCut U j).P := by rw [h]
  simpa only [truncCut, mem_union, mem_filter, hγ.le, hγ.ne, and_true, and_false, or_false] using he

private lemma before_S_sh {V : Type} {T U : SCCutsPre.Cut V d} {j : ℕ}
    (h : truncCut T j = truncCut U j) {γ : Wd d} (hγ : γ.length < j) :
    γ ∈ T.S ↔ γ ∈ U.S := by
  have he : γ ∈ (truncCut T j).S ↔ γ ∈ (truncCut U j).S := by rw [h]
  simpa only [truncCut, mem_filter, hγ, and_true] using he

private lemma before_parent_sh {V : Type} {T U : SCCutsPre.Cut V d} {j : ℕ}
    (h : truncCut T j = truncCut U j) (pm : V → V → Bool)
    {γ : Wd d} (hγ : γ.length + 1 < j) :
    γ ∈ promPar T pm ↔ γ ∈ promPar U pm := by
  have he : T.lab = U.lab :=
    show (truncCut T j).lab = (truncCut U j).lab from congrArg SCCutsPre.Cut.lab h
  simp only [promPar, mem_image, mem_filter, he]
  refine exists_congr fun δ => ?_
  by_cases hdrop : δ.dropLast = γ
  · have hl := congrArg List.length hdrop
    rw [List.length_dropLast] at hl
    rw [before_pin_sh h (γ := δ) (by omega)]
  · simp only [hdrop, and_false]

private lemma before_prom_sh {V : Type} {T U : SCCutsPre.Cut V d} {j : ℕ}
    (h : truncCut T j = truncCut U j) (pm : V → V → Bool)
    {γ : Wd d} (hγ : γ.length + 1 < j) :
    γ ∈ (promCut T pm).P → γ ∈ (promCut U pm).P := by
  simp only [promCut, mem_union, mem_filter]
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · left
    refine ⟨(before_pin_sh h (by omega)).mp h₁, fun q hq hp =>
      h₂ q ((before_parent_sh h pm ((Nat.add_le_add_right hp.length_le 1).trans_lt hγ)).mpr hq) hp⟩
  · right
    refine ⟨(before_parent_sh h pm hγ).mp h₁, fun q hq hp =>
      h₂ q ((before_parent_sh h pm ((Nat.add_le_add_right hp.length_le 1).trans_lt hγ)).mpr hq) hp⟩

private lemma trunc_subCut_eq {V : Type} {T U : SCCutsPre.Cut V d} {j r : ℕ} {y : Wd d}
    (h : truncCut T j = truncCut U j) (hy : y.length < j) (hr : j ≤ r) :
    truncCut (treeU T y r) (j - y.length) = truncCut (treeU U y r) (j - y.length) := by
  have hlab : T.lab = U.lab :=
    show (truncCut T j).lab = (truncCut U j).lab from congrArg SCCutsPre.Cut.lab h
  have hS_side (A : SCCutsPre.Cut V d) (γ : Wd d) :
      γ ∈ (truncCut (treeU A y r) (j - y.length)).S ↔ y ++ γ ∈ (truncCut A j).S := by
    simp only [truncCut, treeU, subCut, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨δ, ⟨⟨hδS, _⟩, ⟨δ', rfl⟩⟩, hdrop⟩, hlen⟩
      have hδ' : δ' = γ := by simpa using hdrop
      subst hδ'
      exact ⟨hδS, by rw [List.length_append]; omega⟩
    · rintro ⟨hS, hlen⟩
      rw [List.length_append] at hlen
      refine ⟨⟨y ++ γ, ⟨⟨hS, by rw [List.length_append]; omega⟩, List.prefix_append y γ⟩,
        by simp⟩, by omega⟩
  have hP_side (A : SCCutsPre.Cut V d) (γ : Wd d) :
      γ ∈ (truncCut (treeU A y r) (j - y.length)).P ↔ y ++ γ ∈ (truncCut A j).P := by
    simp only [truncCut, treeU, subCut, mem_union, mem_filter, mem_image]
    constructor
    · rintro (⟨⟨δ, ⟨hδP | hδS, ⟨δ', rfl⟩⟩, hdrop⟩, hlen⟩ | ⟨⟨δ, ⟨⟨hδS, _⟩, ⟨δ', rfl⟩⟩, hdrop⟩, hlen⟩)
      · have hδ' : δ' = γ := by simpa using hdrop
        subst hδ'
        exact Or.inl ⟨hδP.1, by rw [List.length_append]; omega⟩
      · have hδ' : δ' = γ := by simpa using hdrop
        subst hδ'
        exact Or.inr ⟨hδS.1, by rw [List.length_append] at hδS ⊢; omega⟩
      · have hδ' : δ' = γ := by simpa using hdrop
        subst hδ'
        exact Or.inr ⟨hδS, by rw [List.length_append]; omega⟩
    · rintro (⟨hP, hlen⟩ | ⟨hS, hlen⟩)
      · rw [List.length_append] at hlen
        left
        refine ⟨⟨y ++ γ, ⟨Or.inl ⟨hP, by rw [List.length_append]; omega⟩,
          List.prefix_append y γ⟩, by simp⟩, by omega⟩
      · rw [List.length_append] at hlen
        by_cases hlt : j < r
        · right
          refine ⟨⟨y ++ γ, ⟨⟨hS, by rw [List.length_append]; omega⟩,
            List.prefix_append y γ⟩, by simp⟩, by omega⟩
        · left
          refine ⟨⟨y ++ γ, ⟨Or.inr ⟨hS, by rw [List.length_append]; omega⟩,
            List.prefix_append y γ⟩, by simp⟩, by omega⟩
  have hS : (truncCut (treeU T y r) (j - y.length)).S = (truncCut (treeU U y r) (j - y.length)).S := by
    ext γ; rw [hS_side, hS_side, h]
  have hP : (truncCut (treeU T y r) (j - y.length)).P = (truncCut (treeU U y r) (j - y.length)).P := by
    ext γ; rw [hP_side, hP_side, h]
  have hl : (truncCut (treeU T y r) (j - y.length)).lab =
      (truncCut (treeU U y r) (j - y.length)).lab := by
    funext δ; simp [truncCut, treeU, subCut, hlab]
  cases A : truncCut (treeU T y r) (j - y.length)
  cases B : truncCut (treeU U y r) (j - y.length)
  rw [A, B] at hS hP hl
  simp only [SCCutsPre.Cut.mk.injEq]
  exact ⟨hS, hP, hl⟩

include hd in
private lemma depth_le_sh {W : ℝ} {k : ℕ} (hW : ((d : ℝ)⁻¹) ^ k ≤ W) :
    SCTransport.rIdx d W ≤ k := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  apply Nat.ceil_le.mpr
  have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  calc
    _ ≤ Real.logb d (1 / (((d : ℝ)⁻¹) ^ k)) := Real.logb_le_logb_of_le hd' (by positivity)
      (one_div_le_one_div_of_le (by positivity) hW)
    _ = (k : ℝ) := by rw [one_div, inv_pow, inv_inv, Real.logb_pow, Real.logb_self_eq_one hd']; simp

include ht hw in
/-- Marked cut agrees with original forward cut through `l / 2` (same proof as `P15_Pairs.half_eq`). -/
theorem shifted_half_eq (l : ℕ) (hl : 20 ≤ l) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (rp)) (hr : l < (rp).F.R i) :
    truncCut ((rp).F.T i) (l / 2) =
      truncCut ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) (l / 2) := by
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a, v, ha, hv, hjv⟩ := P15.chosen_slot x w i hn
  have hk : P15.Labels.key hd x w i = a := by simp [P15.Labels.key, ha]
  have he : D6.center x (D6.site x w a) = v := by
    simp only [D6.center, D6.site, P15.Contact.slot x w hv, Option.getD_some]
  change l < SCTransport.rIdx d (D6.weight x w i (D6.book x w i)) at hr
  change truncCut (D6.cut x w i (D6.book x w i)) _ = truncCut
    (D6.forward x (D6.vertex x w (P15.Labels.key hd x w i).1)
      (D6.center x (D6.site x w (P15.Labels.key hd x w i)))) _
  rw [hk, he]
  rw [ha] at hr hn ⊢
  have htree : D6.tree x w a = D6.forward x (D6.vertex x w a.1) v := by
    simp only [D6.tree, hv]
  cases i with
  | inr q => simp only [D6.cut, if_neg hn, htree]
  | inl p =>
    let i : D6.Index d x.t := .inl p
    have hT := P15.forward hd x _ _ (P15.chosen_adj x ht w hw a v hv hjv).1
    simp only [D6.cut, if_neg hn]
    rw [← htree] at hT ⊢
    refine P15.early_cut (by omega) hT.cut hT.bal (by omega) (le_trans (by omega) hr.le) ?_
    intro γ hγ hlen hm
    obtain ⟨δ, hδ, he⟩ := mem_image.mp hm
    obtain ⟨hδ, hcmp⟩ := mem_filter.mp hδ
    cases hT.cut.inj hδ hγ he
    apply hr.not_ge
    apply le_trans (depth_le_sh hd (k := 2 * γ.length) _) (by omega)
    simp only [D6.weight, hv]
    refine le_min (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
      (by exact_mod_cast (by omega : 1 ≤ d)))) ?_
    apply le_add_of_nonneg_of_le (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le v).le
    unfold D6.markSum
    exact le_trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hcmp))
      (single_le_sum (f := fun δ => (D6.comparisons x w (.inl p) a δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * δ.length))
        (fun _ _ => by positivity) hγ)

include ht hw in
/-- Regular-slab cut agreement through `j ≤ l + 1` (same proof as `P15_Stable.trunc`). -/
theorem shifted_trunc_eq (l j : ℕ) (hl : D0.firstTest hd ≤ l) (hj : 0 < j) (hj' : j ≤ l + 1)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (rp)) (hlo : (rp).short i = false)
    (hr : l < (rp).F.R i) (hreg : ¬ P15.Labels.small hd x w l i) :
    truncCut ((rp).F.T i) j =
      truncCut ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) j := by
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a, v, ha, hv, hjv⟩ := P15.chosen_slot x w i hn
  have hk : P15.Labels.key hd x w i = a := by simp [P15.Labels.key, ha]
  have he : D6.center x (D6.site x w a) = v := by
    simp only [D6.center, D6.site, P15.Contact.slot x w hv, Option.getD_some]
  change ¬ SCCutsPre.dyScale (D6.originalDepth x (D6.center x (D6.site x w (P15.Labels.key hd x w i)))) <
    (P₀).Cstar * l at hreg
  change D6.short x w L i (D6.book x w i) = false at hlo
  change l < SCTransport.rIdx d (D6.weight x w i (D6.book x w i)) at hr
  change truncCut (D6.cut x w i (D6.book x w i)) j = truncCut
    (D6.forward x (D6.vertex x w (P15.Labels.key hd x w i).1)
      (D6.center x (D6.site x w (P15.Labels.key hd x w i)))) j
  rw [hk, he] at hreg ⊢
  rw [ha] at hr hn hlo ⊢
  have htree : D6.tree x w a = D6.forward x (D6.vertex x w a.1) v := by
    simp only [D6.tree, hv]
  cases i with
  | inr q => simp only [D6.cut, if_neg hn, htree]
  | inl p =>
    let i : D6.Index d x.t := .inl p
    have hf : D6.fill x w p = some a := by
      simp only [D6.book] at ha
      split at ha
      · contradiction
      · exact ha
    have ha' := P15.Contact.fill_spec x w p
    rw [hf] at ha'
    obtain ⟨hpos, hside⟩ := ha'
    rw [← hpos] at hside
    have hpos' : a.1 = i.st + i.off := hpos
    have ho : i.off ≤ i.len :=
      Nat.le_of_lt_succ (mem_filter.mp (mem_filter.mp hi).1).2.2.2
    have hdeep : D6.shortScale L * (1 + i.len) < D6.originalDepth x v := by
      simp only [D6.short, D4.depth, hv, decide_eq_false_iff_not] at hlo
      exact lt_of_not_ge hlo
    have h0 : (SCCutsPre.p4 hd).choose_spec.choose + 20 ≤ l := by
      unfold D0.firstTest at hl; omega
    have h1 : 1 ≤ D6.originalDepth x v := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hdeep)
    have h2 : 40 ≤ (P₀).Cstar := P19S.Cstar_ge hd
    have h3 : 40 * l ≤ D6.originalDepth x v :=
      (Nat.mul_le_mul_right _ h2).trans ((le_of_not_gt hreg).trans
        (SCCutsPre.N.p15_large_aux.dyScale_le_self h1))
    have h4 : 24 * (1 + i.len) < D6.originalDepth x v := by
      apply lt_of_le_of_lt _ hdeep
      apply Nat.mul_le_mul_right
      rw [D6.shortScale, dif_pos hd]; omega
    have hpow : SCCutsPre.V0c x.P.GS d v ≤ ((d : ℝ)⁻¹) ^ (D6.originalDepth x v - 1) := by
      have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hs := SCCutsPre.N.rIdx_upper hd (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le v)
        (min_le_left _ _)
      apply hs.trans
      change (d : ℝ) * ((d : ℝ)⁻¹) ^ D6.originalDepth x v ≤ _
      conv_lhs => rhs; rw [show D6.originalDepth x v = D6.originalDepth x v - 1 + 1 by omega, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    have hball := ((SCCutsPre.p4 hd).choose_spec.choose_spec.2 x.V x.P.GS
      x.P.GS_degree_le).2.2 v (D6.originalDepth x v - 1) (by omega) hpow
    have hll : 2 * l + 2 ≤ (D6.originalDepth x v - 1) / 5 := by omega
    have hwin : i.len + 3 ≤ (D6.originalDepth x v - 1) / 5 := by omega
    have hno := P15.Contact.no_early hd x w hw ht i hside (by omega) (by omega) hv hball hll hwin
    have hT := P15.forward hd x _ _ (P15.chosen_adj x ht w hw a v hv hjv).1
    simp only [D6.cut, if_neg hn]
    rw [← htree] at hT ⊢
    exact P15.early_cut (by omega) hT.cut hT.bal hj (hj'.trans hr)
      (fun γ hγ hlen => hno γ hγ (by omega))

include ht hw in
/-- Shifted `short_pair`: for any prescription `y` with `|y| ≤ reach` and
`4 * (1 + reach) + D0.firstTest hd ≤ l < (rp).F.R i`, the shifted nested pair satisfies
`TreePairOK` at `D0.geometry hd`. -/
theorem shifted_short_pair (reach l : ℕ) (hl : 4 * (1 + reach) + D0.firstTest hd ≤ l)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (rp)) (hr : l < (rp).F.R i)
    (y : Wd d) (hyS : y ∈ ((rp).F.T i).S) (hylen : y.length ≤ reach) (k : Fin 3) :
    let Fy := { (rp).F with y := fun _ => y }
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l (Fy.apre bb i)
      (rowPair Fy l (i, k)).1 (rowPair Fy l (i, k)).2 := by
  dsimp only
  have hft20 : 20 ≤ D0.firstTest hd := by unfold D0.firstTest; omega
  have hl_ft : D0.firstTest hd ≤ l := by omega
  have hl20 : 20 ≤ l := by omega
  have hrow0 := (P15.Certs.initial hd x ht w hw L s i hi).1
  let Fy : LvRows x.V d (D6.Index d x.t) := { (rp).F with y := fun _ => y }
  have hrow : RowOK x.P.GS d bb x.t 4 (P15.Certs.markC hd) 3 reach Fy i :=
    ⟨hrow0.pos_le, hrow0.adj, hrow0.fwd, hrow0.wlo, hrow0.whi, hrow0.adm, hyS,
      by change y.length ≤ reach + 3; omega⟩
  have hset := SCLevels.N.win hd 4 (P15.Certs.markC hd) 4 3 le_rfl (by decide)
  have hmarked := (hset.choose_spec.2 x.V x.P.GS x.P.GS_degree_le bb x.t
    (bbOf_isBackbone x.P w hw) Fy reach l i hrow (by omega) hr k).2.1
  let b := P15.Labels.site hd x w i
  let Gy : LvRows x.V d (D6.Site x) := { D6.graphFrame x s with y := fun _ => y }
  have hhalf := shifted_half_eq hd x w L s ht hw l hl20 i hi hr
  have hyG : y ∈ ((D6.graphFrame x s).T b).S :=
    (before_S_sh hhalf (by omega : y.length < l / 2)).mp hyS
  have hadj : x.P.GS.Adj b.1 (D6.center x b) := by
    obtain ⟨_, _, hb, hu, _⟩ := P15.Labels.facts hd x w L s ht hw i hi
    unfold b; rw [hb, hu]; exact hrow0.adj
  have hv : IsBackbone x.P.GS (fun _ => b.1) 0 :=
    ⟨fun k hk => (Nat.not_lt_zero _ hk).elim, fun j k hj hk _ => by omega⟩
  have hgf : RowOK x.P.GS d (fun _ => b.1) 0 4 (SCCutsPre.p1 hd).choose 3 reach Gy b := by
    have hf := P15.forward hd x _ _ hadj
    have hx : Gy.x b = D6.center x b := hf.cut.root_lab
    refine ⟨le_rfl, ?_, fun h => (Nat.not_succ_le_zero _ h).elim, ?_, min_le_left _ _, ?_,
      hyG, by change y.length ≤ reach + 3; omega⟩
    · rw [hx]; exact hadj
    · rw [hx]; exact le_rfl
    · rw [hx]; exact hf
  obtain ⟨ha, _, _, _, _, _, hdep⟩ := P15.Labels.facts hd x w L s ht hw i hi
  have horig := ((D0.win hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le _ _ hv Gy reach l b hgf
    (by omega) (hr.trans_le hdep) k).2.1
  have hpm : (rp).F.pm i = (D6.graphFrame x s).pm b := by
    change D6.promote x w s (D6.book x w i) = _
    rw [ha]; rfl
  set m := l / 2 - y.length
  have hm_ge : l / 4 + 4 ≤ m := by omega
  have h₀ := trunc_subCut_eq hhalf (y := y) (r := l) (by omega) (by omega)
  have h₁ := trunc_subCut_eq hhalf (y := y) (r := l + 1) (by omega) (by omega)
  have hcor :
      (∀ γ ∈ (rowPair Fy l (i, k)).1.P, γ.length + 1 < m → γ ∈ (rowPair Gy l (b, k)).1.P) ∧
      (∀ γ ∈ (rowPair Fy l (i, k)).2.P, γ.length + 1 < m → γ ∈ (rowPair Gy l (b, k)).2.P) := by
    have hu {A B : SCCutsPre.Cut x.V d} (he : truncCut A m = truncCut B m) :
        ∀ γ ∈ A.P, γ.length + 1 < m → γ ∈ B.P :=
      fun γ hγ hlt => (before_pin_sh he (by omega)).mp hγ
    have hp' {A B : SCCutsPre.Cut x.V d} (he : truncCut A m = truncCut B m) :
        ∀ γ ∈ (promCut A ((D6.graphFrame x s).pm b)).P, γ.length + 1 < m →
          γ ∈ (promCut B ((D6.graphFrame x s).pm b)).P :=
      fun γ hγ hlt => before_prom_sh he _ hlt hγ
    fin_cases k <;> simp only [rowPair, Fy, Gy, treeP, hpm]
    · exact ⟨hp' h₀, hu h₀⟩
    · exact ⟨hu h₀, hu h₁⟩
    · exact ⟨hp' h₁, hu h₁⟩
  have hupg {A B : SCCutsPre.Cut x.V d} {a0 b0 c0 e0 : ℝ}
      (ha0 : a0 ≤ l / 4) (he : ∀ γ ∈ A.P, γ.length + 1 < m → γ ∈ B.P)
      (hx : LeafWin A b0 c0) (hy : LeafWin B a0 e0) : LeafWin A a0 c0 := by
    refine ⟨fun γ hγ => ⟨?_, (hx.1 γ hγ).2⟩, hx.2⟩
    by_cases hlt : γ.length + 1 < m
    · exact (hy.1 γ (he γ hγ hlt)).1
    · apply ha0.trans
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast (by omega : l ≤ γ.length * 4)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmarked
  obtain ⟨_, _, _, _, _, _, _, h8', h9'⟩ := horig
  have hlo : (1 / 2 - 1 / (4 : ℕ) : ℝ) * l - (D0.win hd).choose ≤ l / 4 := by
    push_cast; linarith [(D0.win hd).choose_spec.1]
  obtain ⟨a1, c1, e1, f1, _⟩ := (D0.labBase hd).choose_spec
  simp only [D0.geometry, a1, c1, e1, f1]
  rw [show (1 / 4 : ℝ) = 1 / 2 - 1 / (4 : ℕ) by norm_num]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hupg hlo hcor.1 h8 h8', hupg hlo hcor.2 h9 h9'⟩

include ht hw in
/-- On a regular slab with `4 * (1 + reach) + D0.firstTest hd ≤ l < (rp).F.R i`, the shifted
row change coincides with `D8.shiftedLabels` at `(site i, y, k) ∈ D8.potential`. -/
theorem shifted_rowS_eq_reg (reach l : ℕ) (hl : 4 * (1 + reach) + D0.firstTest hd ≤ l)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (rp)) (hlo : (rp).short i = false)
    (hr : l < (rp).F.R i) (hreg : ¬ P15.Labels.small hd x w l i)
    (y : Wd d) (hyS : y ∈ ((rp).F.T i).S) (hylen : y.length ≤ reach) (k : Fin 3) :
    ∃ hm : (P15.Labels.site hd x w i, y, k) ∈ D8.potential x P₀ reach l,
      ∀ σ : x.V → Bool,
        rowS x.P.GS bb { (rp).F with y := fun _ => y } l (i, k) σ =
          (D8.shiftedLabels x s P₀ reach l).S x.P.GS ⟨(P15.Labels.site hd x w i, y, k), hm⟩ σ := by
  have hl_ft : D0.firstTest hd ≤ l := by omega
  have htr0 := shifted_trunc_eq hd x w L s ht hw l l hl_ft (by unfold D0.firstTest at hl_ft; omega)
    (Nat.le_succ l) i hi hlo hr hreg
  have htr1 := shifted_trunc_eq hd x w L s ht hw l (l + 1) hl_ft (by omega) le_rfl i hi hlo hr hreg
  have hyG : y ∈ ((D6.graphFrame x s).T (P15.Labels.site hd x w i)).S :=
    (before_S_sh htr0 (by omega : y.length < l)).mp hyS
  obtain ⟨ha, _, hb, hu, hinc, hprev, hdep⟩ := P15.Labels.facts hd x w L s ht hw i hi
  have hrow0 := (P15.Certs.initial hd x ht w hw L s i hi).1
  have hpotD6 : (P15.Labels.site hd x w i, k) ∈ D6.potential x P₀ l :=
    mem_filter.mpr ⟨mem_univ _, hinc, by dsimp only; rw [hb, hu]; exact hrow0.adj, hprev,
      hr.trans_le hdep, le_of_not_gt hreg⟩
  have hdesc : y ∈ D8.descendants x (D6.forward x (P15.Labels.site hd x w i).1
      (D6.center x (P15.Labels.site hd x w i))) reach :=
    mem_filter.mpr ⟨mem_insert_of_mem hyG, hylen⟩
  have hm : (P15.Labels.site hd x w i, y, k) ∈ D8.potential x P₀ reach l :=
    (P19S.pot_iff x).mpr ⟨hpotD6, hdesc⟩
  refine ⟨hm, fun σ => ?_⟩
  have hpm : (rp).F.pm i = (D6.graphFrame x s).pm (P15.Labels.site hd x w i) := by
    change D6.promote x w s (D6.book x w i) = _; rw [ha]; rfl
  have hlab : ((rp).F.T i).lab = ((D6.graphFrame x s).T (P15.Labels.site hd x w i)).lab :=
    show (truncCut ((rp).F.T i) l).lab = (truncCut ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) l).lab from
      congrArg SCCutsPre.Cut.lab htr0
  have hapre : ({ (rp).F with y := fun _ => y } : LvRows x.V d _).apre bb i =
      ({ D6.graphFrame x s with y := fun _ => y } : LvRows x.V d _).apre
        (fun _ => (P15.Labels.site hd x w i).1) (P15.Labels.site hd x w i) := by
    unfold LvRows.apre
    dsimp only
    split_ifs
    · exact hb.symm
    · exact congrFun hlab _
  have hU0 : treeU ((rp).F.T i) y l = treeU ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) y l := by
    unfold treeU; rw [htr0]
  have hU1 : treeU ((rp).F.T i) y (l + 1) =
      treeU ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) y (l + 1) := by
    unfold treeU; rw [htr1]
  have hP0 : treeP ((rp).F.T i) y ((rp).F.pm i) l =
      treeP ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) y
        ((D6.graphFrame x s).pm (P15.Labels.site hd x w i)) l := by
    unfold treeP; rw [hU0, hpm]
  have hP1 : treeP ((rp).F.T i) y ((rp).F.pm i) (l + 1) =
      treeP ((D6.graphFrame x s).T (P15.Labels.site hd x w i)) y
        ((D6.graphFrame x s).pm (P15.Labels.site hd x w i)) (l + 1) := by
    unfold treeP; rw [hU1, hpm]
  rw [rowS_eq]
  unfold LabLevel.S D8.shiftedLabels
  dsimp only
  congr 1
  fin_cases k <;> simp only [rowPair, hapre, hU0, hU1, hP0, hP1]

end ShiftedPairs

/-! ## 4. Short-slab shifted label system (`shortSys`) and `LabLevelOK` -/

section ShortSys

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
  (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd
local notation "bb" => bbOf x.P w
local notation "Z₀" => zN5 x.P.GS d (bbList bb x.t)

/-- Reversed route from `(rp.F.T i).lab y` back to the backbone pivot `bb (rp.F.pos i)`. -/
def shortRoute (i : D6.Index d x.t) (y : Wd d) : List x.V :=
  (bb ((rp).F.pos i) :: SCCutsPre.route d ((rp).F.T i) y).reverse

/-- Reverse port code for a short-slab shifted label `(i, y, k)`. -/
def shortListNo (i : D6.Index d x.t) (y : Wd d) (k : Fin 3) : ℕ :=
  let rt := shortRoute x w L s i y
  Nat.pair k.val (Nat.pair rt.length (Nat.ofDigits (d + 2) (rt.zipWith (D5.port x) rt.tail)))

lemma shortRoute_length (i : D6.Index d x.t) (y : Wd d) :
    (shortRoute x w L s i y).length = y.length + 2 := by
  simp [shortRoute, SCCutsPre.route]

lemma shortListNo_mem (i : D6.Index d x.t) {reach : ℕ} {y : Wd d} (hy : y.length ≤ reach)
    (k : Fin 3) : shortListNo x w L s i y k ∈ P19S.listSet d reach := by
  unfold shortListNo P19S.listSet
  refine mem_image.mpr ⟨(k, ((shortRoute x w L s i y).length,
    Nat.ofDigits (d + 2) ((shortRoute x w L s i y).zipWith (D5.port x)
      (shortRoute x w L s i y).tail))), ?_, rfl⟩
  have hlen := shortRoute_length x w L s i y
  have hz : ((shortRoute x w L s i y).zipWith (D5.port x)
      (shortRoute x w L s i y).tail).length ≤ reach + 2 := by
    rw [List.length_zipWith, List.length_tail]; omega
  refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),
    mem_range.mpr ?_⟩⟩
  calc Nat.ofDigits (d + 2) ((shortRoute x w L s i y).zipWith (D5.port x)
          (shortRoute x w L s i y).tail)
      < (d + 2) ^ ((shortRoute x w L s i y).zipWith (D5.port x)
          (shortRoute x w L s i y).tail).length :=
        Nat.ofDigits_lt_base_pow_length (by omega) (P19S.ports_lt x _ _)
    _ ≤ (d + 2) ^ (reach + 2) := Nat.pow_le_pow_right (by omega) hz

include hd ht hw in
lemma shortRoute_chain (i : D6.Index d x.t) (hi : i ∈ rowsL (rp))
    (y : Wd d) (hy : y ∈ ((rp).F.T i).S) :
    (shortRoute x w L s i y).IsChain x.P.GS.Adj := by
  have hr := (P15.Certs.initial hd x ht w hw L s i hi).1
  have hrt := SCCutsPre.route_mem_pfrom hr.adm.cut y (mem_union_left _ hy)
  obtain ⟨hhead, _, hch⟩ := Walks.mem_pfrom.mp hrt
  have hfwd : (bb ((rp).F.pos i) :: SCCutsPre.route d ((rp).F.T i) y).IsChain x.P.GS.Adj :=
    List.isChain_cons.mpr ⟨fun a ha => by
      have : a = (rp).F.x i := Option.some.inj (ha.symm.trans hhead)
      subst a; exact hr.adj, hch⟩
  exact List.isChain_reverse.mpr (hfwd.imp fun _ _ h => h.symm)

lemma shortRoute_head (i : D6.Index d x.t) (y : Wd d) :
    (shortRoute x w L s i y).head? = some (((rp).F.T i).lab y) := by
  unfold shortRoute
  rw [List.head?_reverse, List.getLast?_cons_of_ne_nil]
  · exact SCCutsPre.route_getLast? ((rp).F.T i) y
  · intro h
    have hne : (SCCutsPre.route d ((rp).F.T i) y).length ≠ 0 := by
      simp [SCCutsPre.route]
    exact hne (by rw [h]; rfl)

lemma shortRoute_last (i : D6.Index d x.t) (y : Wd d) :
    (shortRoute x w L s i y).getLast? = some (bb ((rp).F.pos i)) := by
  unfold shortRoute; rw [List.getLast?_reverse]; rfl

/-- Short-slab shifted active labels at fixed `(n, o, reach, y₁, ℓ, l)`. -/
abbrev ShortActive (n o reach : ℕ) (y₁ : Wd d) (ℓ l : ℕ) :=
  { z : P15.Labels.Active x w L s n o l //
      4 * (1 + reach) + D0.firstTest hd ≤ l ∧
      P15.Labels.small hd x w l z.1.1.1 ∧
      y₁ ∈ ((rp).F.T z.1.1.1).S ∧ y₁.length ≤ reach ∧
      shortListNo x w L s z.1.1.1 y₁ z.1.2 = ℓ }

/-- Short-slab shifted `LabLevel` at `(n, o, reach, y₁, ℓ, l)`. -/
def shortSys (n o reach : ℕ) (y₁ : Wd d) (ℓ l : ℕ) :
    LabLevel x.V d (ShortActive hd x w L s n o reach y₁ ℓ l) where
  lst z := z.1.1.2.val
  slab _ := l
  sh _ := true
  ctr z := ((rp).F.T z.1.1.1.1).lab y₁
  aPre z := ({ (rp).F with y := fun _ => y₁ } : LvRows x.V d _).apre bb z.1.1.1.1
  T₁ z := (rowPair { (rp).F with y := fun _ => y₁ } l (z.1.1.1.1, z.1.1.2)).1
  T₂ z := (rowPair { (rp).F with y := fun _ => y₁ } l (z.1.1.1.1, z.1.1.2)).2
  sgn z := rowSign z.1.1.2

include ht hw in
/-- `shortSys` satisfies `LabLevelOK` at `D0.geometry hd` for every `(n, o, reach, y₁, ℓ, l)`. -/
theorem shortSys_ok (n o reach : ℕ) (y₁ : Wd d) (ℓ l : ℕ) :
    LabLevelOK x.P.GS d P₀ (D0.walkLen hd) l Z₀
      (shortSys hd x w L s n o reach y₁ ℓ l) := by
  have hrep := P15.certified_rows hd x ht w hw L s D0.initialCap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α; change rowSign α.1.1.2 = 1 ∨ rowSign α.1.1.2 = -1
    unfold rowSign; split <;> simp
  · intro α
    change α.1.1.2.val < 3 * D0.copies d + 1
    have h1 : 1 ≤ D0.copies d := by unfold D0.copies D0.roles; nlinarith
    have h2 := α.1.1.2.isLt
    omega
  · intro α
    change ((rp).F.T α.1.1.1.1).lab y₁ =
      (rowPair { (rp).F with y := fun _ => y₁ } l (α.1.1.1.1, α.1.1.2)).2.lab []
    generalize α.1.1.2 = k
    fin_cases k <;> simp [rowPair, treeU, subCut, truncCut]
  · intro α
    exact shifted_short_pair hd x w L s ht hw reach l α.2.1 α.1.1.1.1
      (mem_filter.mp α.1.1.1.2).1 α.1.2 y₁ α.2.2.2.1 α.2.2.2.2.1 α.1.1.2
  · intro _ _; rfl
  · intro _ h; exact ((by decide : true ≠ false) h).elim
  · intro _ h; exact ((by decide : true ≠ false) h).elim
  · -- center_bound: fixed `(u, ℓ)` determines `shortRoute`, hence `rp.F.pos i`, hence `≤ D0.copies d`
    intro j R b u
    let T := (univ : Finset (ShortActive hd x w L s n o reach y₁ ℓ l)).filter fun α =>
      (shortSys hd x w L s n o reach y₁ ℓ l).lst α = j ∧
      (shortSys hd x w L s n o reach y₁ ℓ l).slab α = R ∧
      (shortSys hd x w L s n o reach y₁ ℓ l).sh α = b ∧
      (shortSys hd x w L s n o reach y₁ ℓ l).ctr α = u
    change T.card ≤ (P₀).Mctr
    rcases T.eq_empty_or_nonempty with he | ⟨α₀, hα₀⟩
    · rw [he, card_empty]; exact Nat.zero_le _
    have hpos_eq : ∀ α ∈ T, (rp).F.pos α.1.1.1.1 = (rp).F.pos α₀.1.1.1.1 := by
      intro α hα
      have hu : ((rp).F.T α.1.1.1.1).lab y₁ = u := (mem_filter.mp hα).2.2.2.2
      have hu₀ : ((rp).F.T α₀.1.1.1.1).lab y₁ = u := (mem_filter.mp hα₀).2.2.2.2
      have hl : shortListNo x w L s α.1.1.1.1 y₁ α.1.1.2 =
          shortListNo x w L s α₀.1.1.1.1 y₁ α₀.1.1.2 :=
        α.2.2.2.2.2.trans α₀.2.2.2.2.2.symm
      unfold shortListNo at hl
      obtain ⟨-, hl⟩ := Nat.pair_eq_pair.mp hl
      obtain ⟨hlen, hdig⟩ := Nat.pair_eq_pair.mp hl
      have hrt : shortRoute x w L s α.1.1.1.1 y₁ = shortRoute x w L s α₀.1.1.1.1 y₁ := by
        apply P19S.eq_of_ports x _ _
          (shortRoute_chain hd x w L s ht hw α.1.1.1.1 (mem_filter.mp α.1.1.1.2).1 y₁ α.2.2.2.1)
          (shortRoute_chain hd x w L s ht hw α₀.1.1.1.1 (mem_filter.mp α₀.1.1.1.2).1 y₁ α₀.2.2.2.1)
          (by rw [shortRoute_head, shortRoute_head, hu, hu₀])
        apply Nat.ofDigits_inj_of_len_eq (b := d + 2) (by omega) _
          (P19S.ports_lt x _ _) (P19S.ports_lt x _ _) hdig
        simp only [List.length_zipWith, List.length_tail]; omega
      have hlast := congrArg List.getLast? hrt
      rw [shortRoute_last, shortRoute_last] at hlast
      have hbb_eq : bb ((rp).F.pos α.1.1.1.1) = bb ((rp).F.pos α₀.1.1.1.1) := Option.some.inj hlast
      exact (bbOf_isBackbone x.P w hw).2 _ _
        (hrep.1 _ (mem_filter.mp α.1.1.1.2).1).pos_le
        (hrep.1 _ (mem_filter.mp α₀.1.1.1.2).1).pos_le hbb_eq
    have hk_eq : ∀ α ∈ T, α.1.1.2 = α₀.1.1.2 := fun α hα =>
      Fin.ext ((mem_filter.mp hα).2.1.trans (mem_filter.mp hα₀).2.1.symm)
    let p₀ := (rp).F.pos α₀.1.1.1.1
    let S := ((rowsL (rp)).filter (fun i => i.len = n ∧ i.off = o)).filter
      (fun i => (rp).F.pos i = p₀)
    have hcard_le : T.card ≤ S.card := by
      refine card_le_card_of_injOn (fun α => α.1.1.1.1) ?_ ?_
      · intro α hα
        obtain ⟨hiL, hlen, hoff, _⟩ := mem_filter.mp α.1.1.1.2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hiL, hlen, hoff⟩, hpos_eq α hα⟩
      · intro α₁ hα₁ α₂ hα₂ heq
        have hα₁' := mem_coe.mp hα₁
        have hα₂' := mem_coe.mp hα₂
        exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext heq)
          ((hk_eq α₁ hα₁').trans (hk_eq α₂ hα₂').symm)))
    have hS_le : (S.card : ℝ) ≤ (D0.copies d : ℝ) := by
      have hm := P15.multiplicity x w s L n o p₀
      dsimp only at hm
      have hseq : (S.card : ℝ) = ∑ i ∈ (rowsL (rp)).filter (fun i => i.len = n ∧ i.off = o),
          Probe3LEVELS.ind ((rp).F.pos i = p₀) := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        unfold S; rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : (rp).F.pos i = p₀ <;> simp [Probe3LEVELS.ind, h]
      exact hseq ▸ hm
    have hS_nat : S.card ≤ D0.copies d := by exact_mod_cast hS_le
    refine (hcard_le.trans hS_nat).trans ?_
    change D0.copies d ≤ (d + 1) * (3 * D0.copies d + 1) + 1
    nlinarith
  · -- overlap bound: vacuous since `sh = true`
    intro j z
    have hem : ((univ.image (shortSys hd x w L s n o reach y₁ ℓ l).slab).filter
        (fun R => ∃ α, (shortSys hd x w L s n o reach y₁ ℓ l).lst α = j ∧
          (shortSys hd x w L s n o reach y₁ ℓ l).slab α = R ∧
          (shortSys hd x w L s n o reach y₁ ℓ l).sh α = false ∧
          z ∈ Geo3.ballLv x.P.GS ((shortSys hd x w L s n o reach y₁ ℓ l).ctr α)
            ⌈((P₀).C1 + (D0.walkLen hd : ℝ)) * (l : ℝ)⌉₊)) = ∅ := by
      ext R; simp [shortSys]
    rw [hem, card_empty]; exact Nat.zero_le _
  · -- slab_bound: directly from `P15.Geo.slab_count`
    intro j R b
    let T := (univ : Finset (ShortActive hd x w L s n o reach y₁ ℓ l)).filter fun α =>
      (shortSys hd x w L s n o reach y₁ ℓ l).lst α = j ∧
      (shortSys hd x w L s n o reach y₁ ℓ l).slab α = R ∧
      (shortSys hd x w L s n o reach y₁ ℓ l).sh α = b
    change (T.card : ℝ) ≤ (P₀).Ccnt * Real.exp ((P₀).bcnt * R) * Z₀
    rcases T.eq_empty_or_nonempty with he | ⟨α₀, hα₀⟩
    · rw [he, card_empty, Nat.cast_zero]
      have hZ := zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le (bbList bb x.t))
      have hC := (D0.geometry_ok hd).2.2.2.2.2.2.2.2.2.2.1
      positivity
    have hR_eq : l = R := (mem_filter.mp hα₀).2.2.1
    subst hR_eq
    let U : Finset (P15.Labels.Active x w L s n o l) := T.image Subtype.val
    have hcard : T.card ≤ U.card := by
      rw [card_image_of_injective _ Subtype.val_injective]
    have hc := (D0.comparison hd).choose_spec.1
    have hbase : ⌈3 * (P15.Certs.certRows hd D0.initialCap).mult⌉₊ ≤ D0.labMult d := by
      change ⌈3 * (D0.copies d : ℝ)⌉₊ ≤ 3 * D0.copies d + 1
      rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, Nat.ceil_natCast]
      exact Nat.le_succ _
    have hm : (D0.comparison hd).choose * (⌈3 * (P15.Certs.certRows hd D0.initialCap).mult⌉₊ : ℝ) ≤
        (P₀).Ccnt :=
      mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
        (Nat.cast_le.mpr hbase) (by positivity) (by positivity)
    refine (Nat.cast_le.mpr hcard).trans ?_
    refine (P15.Geo.slab_count x.P w (P15.Certs.certRows hd D0.initialCap) (rp) hd hw hrep P₀
      (D0.geometry_ok hd).2.2.2.2.2.2.2.2.2.1 hc (P15.Geo.radii hd x.P) U l ?_).trans ?_
    · intro z hz
      obtain ⟨α, _, rfl⟩ := mem_image.mp hz
      have hu := (P15.Labels.facts hd x w L s ht hw _ (mem_filter.mp α.1.1.1.2).1).2.2.2.1
      have hsm := α.2.2.1
      unfold P15.Labels.small D6.slab at hsm
      rw [hu] at hsm
      have hsm' : SCCutsPre.dyScale (P15.Geo.radius x.P ((rp).F.x α.1.1.1.1)) < (P₀).Cstar * l := hsm
      unfold P15.Geo.slabAt
      exact if_pos hsm'
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
        (zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le _))

include ht hw in
lemma shortSys_on_S (n o reach : ℕ) (y₁ : Wd d) (ℓ l : ℕ)
    (α : ShortActive hd x w L s n o reach y₁ ℓ l) (σ : x.V → Bool) :
    (shortSys hd x w L s n o reach y₁ ℓ l).S x.P.GS α σ =
      (shortSys hd x w L s n o reach y₁ ℓ l).S x.P.GS α (ConcreteD4.restrictS4 x.P.S σ) := by
  have htp := (shortSys_ok hd x w L s ht hw n o reach y₁ ℓ l).2.2.2.1 α
  unfold LabLevel.S nestS
  rw [P19S.cut_on_S x htp.1 htp.2.1 σ, P19S.cut_on_S x htp.1 (Or.inl htp.2.2.1) σ]

include ht hw in
lemma shortSys_retained_iff (n o reach : ℕ) (y₁ : Wd d) (ℓ l : ℕ) (a : ℝ)
    (α : ShortActive hd x w L s n o reach y₁ ℓ l) (σ : x.V → Bool) :
    isRetained ((shortSys hd x w L s n o reach y₁ ℓ l).prox x.P.GS (P₀).K0 l)
        ((shortSys hd x w L s n o reach y₁ ℓ l).mR (P₀).c0 l) a
        ((shortSys hd x w L s n o reach y₁ ℓ l).S x.P.GS) α σ ↔
      a < |rowS x.P.GS bb { (rp).F with y := fun _ => y₁ } l (α.1.1.1.1, α.1.1.2)
        (ConcreteD4.restrictS4 x.P.S σ)| := by
  have hS : (shortSys hd x w L s n o reach y₁ ℓ l).S x.P.GS α σ =
      rowS x.P.GS bb { (rp).F with y := fun _ => y₁ } l (α.1.1.1.1, α.1.1.2)
        (ConcreteD4.restrictS4 x.P.S σ) := by
    rw [shortSys_on_S hd x w L s ht hw, rowS_eq]; rfl
  have hmR1 : (shortSys hd x w L s n o reach y₁ ℓ l).mR (P₀).c0 l α = 1 := by
    unfold LabLevel.mR threshM shortSys; rfl
  unfold isRetained isMark
  rw [hmR1, hS]
  constructor
  · exact fun h => h.1
  · intro hmk
    refine ⟨hmk, ?_⟩
    have hmem : α ∈ markedSet a ((shortSys hd x w L s n o reach y₁ ℓ l).S x.P.GS) σ :=
      mem_filter.mpr ⟨mem_univ _, by rw [isMark, hS]; exact hmk⟩
    exact card_pos.mpr ⟨α, mem_compOf_self hmem⟩

end ShortSys

end CritFPTAS.CA1V2J.P16.altAgy.ShiftedN15
end
