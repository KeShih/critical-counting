import CriticalCounting.Walks.Prop31.Final.Defs
import CriticalCounting.Walks.Prop31.Concrete8.CutProb
import CriticalCounting.Walks.Prop31.WordA.Cost

/-!
# Walks Prop 3.1, lane L18 (helper M): the mass of the path cutoff of a continuation (`hcut`)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 787–791, and §5,
Lemma 5.1 (path bound)):

> [...] Also stop at the path cutoff of Section 7 for the fresh prefix together with its
> continuation.
>
> [Lemma 5.1] a nominal path stopped before a repeat or death has `b(A) ≤ P₀` except on mass
> `e^{-L⁴}`.

Blueprint B4.2.8 (stop (d)), B4.2.13 (`ExtHyps.cut`), I9(d)/I11: the continuation `γ` of the
word node `t` stops at `σ`; the list of the fresh prefix through `t` plus `y_1, …, y_σ` costs more
than `S_cut = 2S` only on raw mass `≤ H e^{-L⁴}`.

## Proof
For a bad `γ`: `σ ≥ 1` (at `σ = 0` the list is the fresh prefix list, `≤ S` by (W1)). Before `σ`
no stop occurs, so the sites `y_1, …, y_{σ−1}` are present and alive in `R_t ∖ C_{<s}`: the prefix
`γ'` of `γ` of length `k = σ − 1` is a live word from the dart `β_t = (a_t, ι)` in the residual
`R_t ∋ a_t`, whose predecessor (`q_j ∈ D` or an earlier erasure of the word, L16's `drt_pred`) is
not in `R_t`; hence `γ'` is simple-alive (L9's `tree_simpleAlive`). Its L3 list dominates
`y_1, …, y_{σ−1}`, the stop site `y_σ` adds one closed neighbourhood (`≤ c_max`), the fresh
prefix adds `≤ S` (W1). So `b(list) > 2S` forces `b(nbW(nomPath γ')) > pathConst·3L⁵ + c_max`,
which has uniform mass `≤ e^{-L⁴}` for each `k` (L3's `pathBound_words`, `c₀ = 1`); a union over
`k < H` gives `H e^{-L⁴}`.

## Main statements
* `preW`, `prob_preW` (`P(B(γ|_k)) = d^{-k} #B`), `prob_exists_le` (union bound).
* `accLe_nbO`: a single closed neighbourhood costs `≤ c_max d`.
* **`cut_prob`** (any context `c`): the bound for one word node.
* **`hcut_of`**: L17's hypothesis `hcut` of `oneWord_wired` (for all prefixes `p`, no retention
  needed), `ε_cut = H e^{-L⁴}`, under `pathConst·3·L⁵ + 2 c_max ≤ S`, `S_cut = 2S`.

## Deviations
None. (The horizon factor is `H`, the number of possible stopping lengths `σ ∈ [1, H]`.)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.HardCore.Geometry

/-! ### Uniform raw words: prefixes and unions -/

section Prob

variable {d : ℕ}

/-- The prefix of length `k ≤ H` of a raw word. -/
def preW {H : ℕ} (k : ℕ) (hk : k ≤ H) (γ : Word d H) : Word d k := fun i => γ (Fin.castLE hk i)

lemma card_preW_fiber (hd : 0 < d) {H k : ℕ} (hk : k ≤ H) (w : Word d k) :
    (univ.filter fun γ : Word d H => preW k hk γ = w).card = d ^ (H - k) := by
  classical
  set g : Fin H → Fin d := fun i => if h : (i : ℕ) < k then w ⟨i, h⟩ else ⟨0, hd⟩ with hg
  rw [← card_prefix hk g]
  congr 1
  ext γ
  simp only [mem_filter, mem_univ, true_and, prefSet]
  constructor
  · intro h i hi
    have e : Fin.castLE hk ⟨(i : ℕ), hi⟩ = i := Fin.ext rfl
    simp only [hg, dif_pos hi]
    rw [← h]
    simp only [preW, e]
  · intro h
    funext i
    have := h (Fin.castLE hk i) (by simp)
    simp only [hg, Fin.val_castLE, dif_pos i.isLt] at this
    simpa [preW] using this

open Classical in
/-- The probability of an event of the uniform raw word is `d^{-H}` times its count. -/
lemma prob_eq_sum (hd : 0 < d) {H : ℕ} (A : Word d H → Prop) :
    (wordFilt d H hd).prob A = ∑ _γ ∈ univ.filter A, ((d : ℝ)⁻¹) ^ H := by
  unfold FinFilt.prob
  rw [sum_filter]
  rfl

open Classical in
/-- `P(B(γ|_k)) = d^{-k} #B` for the uniform raw word `γ` of length `H ≥ k`. -/
lemma prob_preW (hd : 0 < d) {H k : ℕ} (hk : k ≤ H) (B : Word d k → Prop) :
    (wordFilt d H hd).prob (fun γ => B (preW k hk γ)) =
      ((d : ℝ) ^ k)⁻¹ * ((univ.filter B).card : ℝ) := by
  have hc : (univ.filter fun γ : Word d H => B (preW k hk γ)).card =
      (univ.filter B).card * d ^ (H - k) := by
    rw [card_eq_sum_card_fiberwise (f := preW k hk) (t := univ.filter B)
      (fun _ hγ => by simpa using hγ)]
    refine sum_const_nat fun w hw => ?_
    rw [filter_filter, ← card_preW_fiber hd hk w]
    congr 1
    refine filter_congr fun γ _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; simpa using hw, h⟩
  rw [prob_eq_sum, sum_const, nsmul_eq_mul, hc]
  push_cast
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (d : ℝ) ^ H = (d : ℝ) ^ k * (d : ℝ) ^ (H - k) := by
    rw [← pow_add]; congr 1; omega
  rw [inv_pow, hpow]
  field_simp

/-- Union bound for the uniform raw word. -/
lemma prob_exists_le (hd : 0 < d) {H : ℕ} {κ : Type*} [Fintype κ] (A : κ → Word d H → Prop) :
    (wordFilt d H hd).prob (fun γ => ∃ k, A k γ) ≤ ∑ k, (wordFilt d H hd).prob (A k) := by
  classical
  unfold FinFilt.prob
  rw [sum_comm]
  refine sum_le_sum fun γ _ => ?_
  have hp := (wordFilt d H hd).p_pos γ
  have hnn : ∀ k ∈ (univ : Finset κ),
      0 ≤ (if A k γ then (wordFilt d H hd).p γ else 0) := fun k _ => by
    split_ifs <;> linarith
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    refine le_trans ?_ (single_le_sum hnn (mem_univ k))
    simp [hk]
  · exact sum_nonneg hnn

end Prob

/-! ### The cutoff of one word node -/

section Cut

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

include P in
/-- A single closed neighbourhood costs at most `c_max d`. -/
lemma accLe_nbO (hd : 2 ≤ d) (Sst : Finset V) (y : Option V) :
    AccLe G d Sst (nbO G y) (Geom.cmax d) := by
  intro x _
  rcases y with _ | v
  · simp [nbO, Geom.cmax_nonneg]
  · have hdeg := HardCore.Walk.degree_le_of_portNumbering P
    have e : ∑ z, gr G d Sst x z * nbO G (some v) z = ∑ z ∈ nbhd G v, gr G d Sst x z := by
      simp only [nbO, indS, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      congr 1
      ext z; simp
    rw [e]
    calc ∑ z ∈ nbhd G v, gr G d Sst x z ≤ ∑ _z ∈ nbhd G v, ((d : ℝ) + 1) / d :=
          sum_le_sum fun z _ => green_le (by omega) (Geom.onSet_degree hdeg Sst) x z
      _ = ((nbhd G v).card : ℝ) * (((d : ℝ) + 1) / d) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Geom.cmax d := by
          unfold Geom.cmax
          exact mul_le_mul_of_nonneg_right (Geom.card_nbhd_le hdeg v) (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}

/-- **The cutoff mass of one word node** (I9(d)/I11, L3's path bound). -/
theorem cut_prob (hd : 2 ≤ d) (hinj : PortInj P) (c : Ctx V d Ω) (hstS : c.st.S ⊆ c.Sst)
    {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D) {ℓ₀ : ℕ}
    {χ : Word d ℓ₀} {S₁ : Finset V} (hlive : (P.runF ⟨S₁, c.σ₀.1, c.σ₀.2⟩ ℓ₀ χ).isSome)
    {S Lp : ℝ} (hW1 : AccLe G d c.Sst (Geom.nbW G (Geom.nomPath P c.σ₀.1 c.σ₀.2 q₀ ℓ₀ χ)) S)
    (hthr : Geom.pathConst d * 3 * Lp ^ 5 + 2 * Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ Lp) (hScut : 2 * S ≤ c.Scut)
    {t : ℕ} (ho : c.oC P χ t) (H : ℕ) (hd0 : 0 < d) :
    (wordFilt d H hd0).prob (fun γ =>
        ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut) ≤
      H * Real.exp (-(Lp ^ 4)) := by
  classical
  have hlog : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _); linarith)
  have hLp : 0 ≤ Lp := by linarith
  have hS0 : 0 ≤ S := by
    have := Geom.pathConst_pos d; have := Geom.cmax_nonneg d
    have : 0 ≤ Geom.pathConst d * 3 * Lp ^ 5 := by positivity
    linarith
  have hL' := (runF_isSome_iff P S₁ c.σ₀.1 c.σ₀.2 χ).1 hlive
  -- the word dart `β_t = (a_t, ι)` and its predecessor
  obtain ⟨⟨x, ι⟩, hb⟩ : ∃ b, wDart P c.σ₀ χ t = some b := by
    refine Option.isSome_iff_exists.1 ?_
    have := Live.drt_isSome P hL' t
    simpa using this
  obtain ⟨q, hq, hqc⟩ := WordA.drt_pred P c.σ₀ hq₀ χ t (x, ι) hb
  have hqR : q ∉ c.Rt P χ t := by
    intro h
    simp only [Ctx.Rt, wRes, mem_sdiff, mem_union, notMem_empty, or_false] at h
    rcases hqc with rfl | hqe
    · exact h.1.2 hq₀D
    · exact h.2 hqe
  have hxR : x ∈ c.Rt P χ t := by
    have h1 : ¬ stopA (c.Rt P χ t) (wPiv P c.σ₀ χ t) := fun h => ho.2.1 (Or.inl h)
    unfold stopA at h1
    push Not at h1
    obtain ⟨z, hz, hzR⟩ := h1
    simp only [wPiv, hb, Option.map_some, Option.some.injEq] at hz
    exact hz ▸ hzR
  have hRS : c.Rt P χ t ⊆ c.Sst := fun z hz => by
    simp only [Ctx.Rt, wRes, mem_sdiff] at hz
    exact hstS (pSet_subset P c.st c.p hz.1.1)
  -- the fresh prefix costs at most `S`
  have hpre : ∀ z, c.preL P χ t z ≤ Geom.nbW G (Geom.nomPath P c.σ₀.1 c.σ₀.2 q₀ ℓ₀ χ) z := by
    intro z
    rw [nbW_nomPath_eq P hq₀ (Live.drt_isSome P hL' ℓ₀) z]
    unfold nbhdList Ctx.preL
    simp only [Prod.mk.eta]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by have := ho.1; omega)) fun _ _ _ => nbO_nonneg (G := G) _ _)
  have hpreA : AccLe G d c.Sst (c.preL P χ t) S := hW1.mono hpre le_rfl
  -- the bad events of the path bound
  set thr : ℝ := Geom.pathConst d * (1 + 2) * Lp ^ 5 + Geom.cmax d with hthr_def
  let B : (k : ℕ) → Word d k → Prop := fun k w => Geom.SimpleAlive P x ι q c.Sst k w ∧
    ∃ y ∈ c.Sst, thr < ∑ z, HardCore.Walk.green (Geom.onSet G c.Sst) d y z * Geom.nbW G (Geom.nomPath P x ι q k w) z
  -- a bad continuation has a bad prefix
  have key : ∀ γ : Word d H, ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut →
      ∃ k : Fin H, B k (preW k k.isLt.le γ) := by
    intro γ hbad
    have hσH : c.cSig P χ t γ ≤ H := by unfold Ctx.cSig; exact hitTime_le _ _
    have hns : ∀ s, s < c.cSig P χ t γ → ¬ c.cStop P χ t γ s := by
      intro s hs
      unfold Ctx.cSig at hs
      exact not_of_lt_hitTime hs
    rcases hσ : c.cSig P χ t γ with _ | k
    · exfalso
      rw [hσ] at hbad
      apply hbad
      refine hpreA.mono (fun z => ?_) (by linarith)
      simp [Ctx.cList]
    have hkH : k < H := by omega
    rw [hσ] at hbad hns
    set γ' : Word d k := preW k hkH.le γ with hγ'
    have hag : ∀ j, j ≤ k → ∀ β : Option (Dart V d), drt P β γ j = drt P β γ' j :=
      fun j hj β => drt_congr P β j (by omega) hj fun i _ _ _ => rfl
    have hagE : ∀ j, j ≤ k → ∀ β : Option (Dart V d), erUp P β γ j = erUp P β γ' j :=
      fun j hj β => erUp_congr P β (by omega) hj fun i _ _ _ => rfl
    -- the prefix `γ'` is live in `R_t`
    have hLive : Live P (c.Rt P χ t) (some (x, ι)) γ' := by
      intro i hi
      have hst := hns (i + 1) (by omega)
      have hA : ¬ stopA (c.cR P χ t γ (i + 1)) (c.cSite P χ t γ (i + 1)) :=
        fun h => hst (Or.inl (Or.inl h))
      unfold stopA at hA
      push Not at hA
      obtain ⟨z, hz, hzR⟩ := hA
      simp only [Ctx.cSite, Ctx.cDart, hb, Option.map_eq_some_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only [Ctx.cR, cRes, hb, mem_sdiff] at hzR
      refine ⟨y, ?_, hzR.1, ?_⟩
      · rw [← hag (i + 1) (by omega)]; exact hy
      · rw [← hagE (i + 1) (by omega)]; exact hzR.2
    have hJL : Join.Live P ⟨c.Rt P χ t, x, ι⟩ k γ' := (runF_isSome_iff P _ x ι γ').2 hLive
    have hSA := Concrete8.simpleAlive_mono P hRS (Join.tree_simpleAlive hq hqR hJL).1
    refine ⟨⟨k, hkH⟩, hSA, ?_⟩
    by_contra hno
    push Not at hno
    have hγA : AccLe G d c.Sst (Geom.nbW G (Geom.nomPath P x ι q k γ')) thr :=
      fun y hy => hno y hy
    -- the continuation sites before the stop are counted by the list of `γ'`
    have hcont : ∀ z, ∑ i ∈ range k, nbO G (c.cSite P χ t γ (i + 1)) z ≤
        Geom.nbW G (Geom.nomPath P x ι q k γ') z := by
      intro z
      rw [nbW_nomPath_eq P hq (Live.drt_isSome P hLive k) z]
      unfold nbhdList
      rw [sum_range_succ']
      have e : ∑ i ∈ range k, nbO G (c.cSite P χ t γ (i + 1)) z =
          ∑ i ∈ range k, nbO G ((drt P (some (x, ι)) γ' (i + 1)).map Prod.fst) z := by
        refine sum_congr rfl fun i hi => ?_
        simp only [Ctx.cSite, Ctx.cDart, hb]
        rw [hag (i + 1) (by have := mem_range.1 hi; omega)]
      rw [e]
      have h1 := nbO_nonneg (G := G) (P.nbr x ι) z
      have h2 := nbO_nonneg (G := G) ((drt P (some (x, ι)) γ' 0).map Prod.fst) z
      linarith
    apply hbad
    refine (((hpreA.add hγA).add (accLe_nbO P hd c.Sst (c.cSite P χ t γ (k + 1)))).mono
      (fun z => ?_) ?_)
    · simp only [Ctx.cList]
      rw [sum_range_succ]
      linarith [hcont z]
    · rw [hthr_def]; linarith
  -- the union bound
  calc (wordFilt d H hd0).prob (fun γ =>
        ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut)
      ≤ (wordFilt d H hd0).prob (fun γ => ∃ k : Fin H, B k (preW k k.isLt.le γ)) :=
        FinFilt.prob_mono key
    _ ≤ ∑ k : Fin H, (wordFilt d H hd0).prob (fun γ => B k (preW k k.isLt.le γ)) :=
        prob_exists_le hd0 _
    _ ≤ ∑ _k : Fin H, Real.exp (-(Lp ^ 4)) := by
        refine sum_le_sum fun k _ => ?_
        rw [prob_preW hd0 k.isLt.le (B k)]
        have hpb := Geom.pathBound_words hd (HardCore.Walk.degree_le_of_portNumbering P) hinj hq
          (hRS hxR) hL zero_le_one (k : ℕ)
        rw [one_mul] at hpb
        refine le_trans (le_of_eq ?_) hpb
        congr 2
        exact congrArg Finset.card (filter_congr_decidable _ _ _)
    _ = H * Real.exp (-(Lp ^ 4)) := by simp

end Cut

/-! ### `hcut` for the contexts of `oneWord_wired` -/

section Wired

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **`hcut`** of L17's `oneWord_wired` (and of `oneWord_wiredC`), for every outer prefix, with
`ε_cut = H e^{-L⁴}`, `S_cut = 2S` and `pathConst·3·L⁵ + 2c_max ≤ S`. -/
theorem hcut_of (hd : 2 ≤ d) (hinj : PortInj P) (c0 : Ctx V d (Supp ρ)) (hSst : c0.Sst = Sst)
    (hstS : c0.st.S ⊆ Sst) (hqD : ∀ j, q j ∈ c0.D)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hW3 : Wire9.W3live P Sst σ q ρ) {S Lp : ℝ}
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (hthr : Geom.pathConst d * 3 * Lp ^ 5 + 2 * Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ Lp) (hScut : c0.Scut = 2 * S)
    (H : ℕ) (hd0 : 0 < d) :
    ∀ (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      (ctxOf σ ρ c0 p j).oC P χ t → (wordFilt d H hd0).prob (fun γ =>
        ¬ AccLe G d c0.Sst ((ctxOf σ ρ c0 p j).cList P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ))
          c0.Scut) ≤ H * Real.exp (-(Lp ^ 4)) := by
  intro p j χ hχ t _ ho
  have h1 : (ctxOf σ ρ c0 p j).st.S ⊆ (ctxOf σ ρ c0 p j).Sst := by
    show c0.st.S ⊆ c0.Sst; rw [hSst]; exact hstS
  have h2 : AccLe G d (ctxOf σ ρ c0 p j).Sst (Geom.nbW G (Geom.nomPath P
      (ctxOf σ ρ c0 p j).σ₀.1 (ctxOf σ ρ c0 p j).σ₀.2 (q j) (ℓ j) χ)) S := by
    show AccLe G d c0.Sst _ S; rw [hSst]; exact hW1 j χ hχ
  exact cut_prob P hd hinj (ctxOf σ ρ c0 p j) h1 (hq j) (hqD j) (hW3 j χ hχ).2.2 h2 hthr hL
    (by show 2 * S ≤ c0.Scut; rw [hScut]) ho H hd0

end Wired

end CriticalCounting.Walks.Prop31.Final
