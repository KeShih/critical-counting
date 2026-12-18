import CriticalCounting.Walks.Prop31.Scale.OneScale
import CriticalCounting.Walks.Prop31.Top.ScaleTail

/-!
# Walks/Prop31/Scale/ScaleId: L1's one-scale tail mass is at most the conditional tail (I-L1)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
"The projections" and "One scale" (`paper/critical-counting-walks.tex`):

> For a dyadic interval `I` of at least two steps, let `E_I` integrate out the strict interior
> given all other states under the nominal law. [...] Conditional on these endpoints, the
> intervals are independent.

Blueprint `B1-sec4.md` I-L1, restated as in review `R-B1-review.md` MINOR 4: for L1's interval
projections (`Driven.E`: resample the letters of the block given the letters outside it and the
dart at its right end; intervals without interior omitted), for **every** `g`,
`tailMass P st t m Pa g ≤ Tail_{>Pa}(g; p^{(m)})` with the truncated scale-`m` partition.

## Proof

* `scalePart t s`: the partition `p_a = min(a 2^s, t)`, `a ≤ ⌈t/2^s⌉`; the scale-`s` intervals of
  L1 (`scale t s`) are its blocks of length `≥ 2` (`mem_scale_blk`).
* `E_blk`: L1's projection of block `a` at `w` is the bridge average
  `Σ_v ν_{b(w),a}(v) h(w[a ↦ v])` (the class of `w` is `{w[a ↦ v] : dEnd(b_a, v) = b_{a+1}}`).
* `Phi A w = (g_{b(w)})_A(u(w))`: the Hoeffding component of `g ∘ concat` under the bridge
  product of the boundary darts of `w`.  `E_blk_Phi`: `E_a Φ_A = 0` if `a ∈ A`, `= Φ_A` if `a ∉ A`
  (eigenfunctions).  Hence (`act_comp_Phi`) L1's component with active set `B` acts on `Φ_A` as
  `1[B = {intervals of A}] Φ_A`, and `g = Σ_A Φ_A`.
* With the disintegration S4 and orthogonality (L2's `nsq_sum_anova`):
  `tailMass = Σ_b π(b) Σ_{A : |A ∩ long| > Pa} ‖(g_b)_A‖² ≤ condTail` (`tailMass_le_condTail`).

This file proves the partition facts and the two block lemmas `E_blk`, `E_blk_Phi`; the
comparison `tailMass_le_condTail` and the interfaces `scaleTailB1_of_I41`, `scaleTail_of_I41`,
`prop31_of_I41` are in `Ident.lean` (no `PortInj`, no dart-measurability needed for the comparison).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.Walks.Prop31.Anova
open scoped IsMulCommutative

/-! ### The truncated scale partition -/

/-- The number of truncated scale-`s` blocks `⌈t / 2^s⌉`. -/
def scaleM (t s : ℕ) : ℕ := (t + 2 ^ s - 1) / 2 ^ s

lemma lt_scaleM_iff {t s a : ℕ} : a < scaleM t s ↔ a * 2 ^ s < t := by
  have hc : 0 < 2 ^ s := by positivity
  unfold scaleM
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc, add_mul, one_mul]
  generalize a * 2 ^ s = x
  generalize 2 ^ s = c at hc ⊢
  omega

lemma scaleM_mul_ge (t s : ℕ) : t ≤ scaleM t s * 2 ^ s := by
  by_contra h
  push Not at h
  exact lt_irrefl _ (lt_scaleM_iff.2 h)

/-- The truncated scale-`s` partition `p_a = min(a 2^s, t)`. -/
def scalePart (t s : ℕ) : Part t where
  m := scaleM t s
  p a := min (a * 2 ^ s) t
  zero := by simp
  last := min_eq_right (scaleM_mul_ge t s)
  lt a ha := by
    have h := lt_scaleM_iff.1 ha
    rw [min_eq_left h.le]
    refine lt_min ?_ h
    have : 0 < 2 ^ s := by positivity
    nlinarith

lemma scalePart_p (t s a : ℕ) : (scalePart t s).p a = min (a * 2 ^ s) t := rfl

/-- The scale-`s` intervals of L1 are the blocks of length `≥ 2`. -/
lemma mem_scale_blk {t s : ℕ} {i : ℕ × ℕ} (hmem : i ∈ scale t s) :
    i.1 = s ∧ i.2 < scaleM t s ∧ lo t i = (scalePart t s).p i.2 ∧
      hi t i = (scalePart t s).p (i.2 + 1) := by
  simp only [scale, ivs, mem_filter, mem_product, mem_Icc, mem_range] at hmem
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hlohi⟩, h1⟩ := hmem
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [lt_scaleM_iff]
    unfold lo hi at hlohi
    rw [h1] at hlohi
    have := min_le_right ((i.2 + 1) * 2 ^ s) t
    have h2 : min (i.2 * 2 ^ s) t < t := by omega
    by_contra hc
    push Not at hc
    rw [min_eq_right hc] at h2
    exact lt_irrefl _ h2
  · simp [lo, scalePart_p, h1]
  · simp [hi, scalePart_p, h1]

/-! ### L1's block projection is the bridge average -/

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d) {t : ℕ} (q : Part t) (hd : 0 < d)

/-- The boundary darts of a word. -/
abbrev bw (w : Word d t) : Fin (q.m + 1) → Option (Dart V d) :=
  q.bdry P (some (st.x, st.inc)) (q.split w)

lemma bdry_update_eq (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m) (v : Word d (q.len a))
    (σ₀ : Option (Dart V d))
    (hv : dEnd P (q.bdry P σ₀ u a.castSucc) v = q.bdry P σ₀ u a.succ) :
    q.bdry P σ₀ (Function.update u a v) = q.bdry P σ₀ u := by
  symm
  rw [q.eq_bdry_iff P σ₀ (Function.update u a v)]
  refine ⟨q.bdry_zero P σ₀ u, fun a' => ?_⟩
  by_cases ha : a' = a
  · subst ha; rw [Function.update_self]; exact hv
  · rw [Function.update_of_ne ha, q.bdry_succ]

lemma split_update_concat (u : ∀ a : Fin q.m, Word d (q.len a)) (a : Fin q.m)
    (v : Word d (q.len a)) : q.split (q.concat (Function.update u a v)) = Function.update u a v :=
  q.split_concat _

/-- **L1's projection of a block is the bridge average.** -/
theorem E_blk (a : Fin q.m) (h : Word d t → ℂ) (w : Word d t) :
    (nomChain P st t).E (q.p a) (q.p ((a : ℕ) + 1)) h w =
      ∑ v : Word d (q.len a), ((q.bridge P hd (bw P st q w)).p a v : ℂ) *
        h (q.concat (Function.update (q.split w) a v)) := by
  classical
  set u := q.split w with hu
  set b := bw P st q w with hb
  have hw : q.concat u = w := q.concat_split w
  set S := univ.filter fun v : Word d (q.len a) => dEnd P (b a.castSucc) v = b a.succ with hS
  set φ : Word d (q.len a) → Word d t := fun v => q.concat (Function.update u a v) with hφ
  have hφinj : Function.Injective φ := by
    intro v v' h
    have := congr_arg (fun w => q.split w a) h
    simpa [φ, q.split_concat] using this
  have hX : ∀ (w' : Word d t) (j : ℕ), (nomChain P st t).X w' j = drt P (some (st.x, st.inc)) w' j :=
    fun w' j => ndart_eq_drt P st w' j
  -- the class of `w`
  have hcls : cls ((nomChain P st t).rel (q.p a) (q.p ((a : ℕ) + 1))) w = S.image φ := by
    ext w'
    rw [mem_cls, mem_image]
    simp only [Driven.rel, hX]
    constructor
    · rintro ⟨hout, hend⟩
      refine ⟨q.split w' a, ?_, ?_⟩
      · have hsplit : Function.update u a (q.split w' a) = q.split w' := by
          funext a'
          by_cases ha : a' = a
          · subst ha; rw [Function.update_self]
          · rw [Function.update_of_ne ha]
            funext i
            simp only [hu, Part.split]
            symm
            refine hout _ fun hk => ?_
            simp only at hk
            have h1 := q.p_add_len a'
            have h2 := q.p_add_len a
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hlt
            · have := q.p_le_p (a := (a' : ℕ) + 1) (b := a) (by omega) a.isLt.le
              have := i.isLt; omega
            · have := q.p_le_p (a := (a : ℕ) + 1) (b := a') (by omega) a'.isLt.le
              omega
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have e1 : b a.succ = drt P (some (st.x, st.inc)) w (q.p ((a : ℕ) + 1)) := by
          simp only [hb, bw, Part.bdry, Fin.val_succ, q.concat_split]
        rw [e1, ← hend]
        have e2 : drt P (some (st.x, st.inc)) w' (q.p ((a : ℕ) + 1)) =
            q.bdry P (some (st.x, st.inc)) (q.split w') a.succ := by
          simp only [Part.bdry, Fin.val_succ, q.concat_split]
        rw [e2, q.bdry_succ, ← hsplit, q.bdry_update_castSucc, Function.update_self]
      · simp only [φ]
        have hsplit : Function.update u a (q.split w' a) = q.split w' := by
          funext a'
          by_cases ha : a' = a
          · subst ha; rw [Function.update_self]
          · rw [Function.update_of_ne ha]
            funext i
            simp only [hu, Part.split]
            symm
            refine hout _ fun hk => ?_
            simp only at hk
            have h1 := q.p_add_len a'
            have h2 := q.p_add_len a
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hlt
            · have := q.p_le_p (a := (a' : ℕ) + 1) (b := a) (by omega) a.isLt.le
              have := i.isLt; omega
            · have := q.p_le_p (a := (a : ℕ) + 1) (b := a') (by omega) a'.isLt.le
              omega
        rw [hsplit, q.concat_split]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_filter] at hv
      refine ⟨fun k hk => ?_, ?_⟩
      · simp only [φ]
        rw [q.concat_update_apply u a v k (by simpa using hk), hw]
      · have e2 : drt P (some (st.x, st.inc)) (φ v) (q.p ((a : ℕ) + 1)) =
            q.bdry P (some (st.x, st.inc)) (Function.update u a v) a.succ := by
          simp only [Part.bdry, Fin.val_succ, φ]
        have e1 : drt P (some (st.x, st.inc)) w (q.p ((a : ℕ) + 1)) = b a.succ := by
          simp only [hb, bw, Part.bdry, Fin.val_succ, q.concat_split]
        rw [e2, e1, q.bdry_succ, q.bdry_update_castSucc, Function.update_self]
        exact hv.2
  -- the bridge weights
  have huS : u a ∈ S := by
    rw [mem_filter]; exact ⟨mem_univ _, (q.bdry_succ P _ u a).symm⟩
  have hSpos : 0 < S.card := card_pos.2 ⟨_, huS⟩
  have hT : Part.trans P (q.len a) (b a.castSucc) (b a.succ) = ((d : ℝ)⁻¹) ^ q.len a * S.card := rfl
  have hTpos : 0 < Part.trans P (q.len a) (b a.castSucc) (b a.succ) := by
    rw [hT]; positivity
  have hp : ∀ v, ((q.bridge P hd b).p a v : ℂ) = if v ∈ S then ((S.card : ℂ))⁻¹ else 0 := by
    intro v
    simp only [Part.bridge, Part.brW, if_pos hTpos]
    by_cases hv : v ∈ S
    · rw [if_pos (mem_filter.1 hv).2, if_pos hv, hT]
      have : ((d : ℝ)⁻¹) ^ q.len a ≠ 0 := by positivity
      rw [div_mul_cancel_left₀ this]
      push_cast; rfl
    · rw [if_neg (fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)), if_neg hv]; simp
  rw [Driven.E_apply, avg, hcls, sum_image fun x _ y _ h => hφinj h, card_image_of_injective _ hφinj]
  simp_rw [hp]
  rw [sum_div]
  rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ S)]
  rw [sum_eq_zero (s := univ.filter fun v => v ∉ S) (fun v hv => by
    rw [if_neg (mem_filter.1 hv).2, zero_mul]), add_zero]
  rw [show univ.filter (fun v => v ∈ S) = S by ext v; simp]
  refine sum_congr rfl fun v hv => ?_
  rw [if_pos hv]
  simp only [φ]
  ring

/-- The Hoeffding component of `g ∘ concat` under the bridge law of the boundary darts of `w`. -/
def Phi (g : Word d t → ℂ) (A : Finset (Fin q.m)) (w : Word d t) : ℂ :=
  (q.bridge P hd (bw P st q w)).anova A (fun u => g (q.concat u)) (q.split w)

lemma sum_Phi (g : Word d t → ℂ) (w : Word d t) : ∑ A, Phi P st q hd g A w = g w := by
  unfold Phi
  rw [PW.sum_anova, q.concat_split]

/-- The components are eigenfunctions of the block projections. -/
theorem E_blk_Phi (g : Word d t → ℂ) (A : Finset (Fin q.m)) (a : Fin q.m) :
    (nomChain P st t).E (q.p a) (q.p ((a : ℕ) + 1)) (Phi P st q hd g A) =
      if a ∈ A then 0 else Phi P st q hd g A := by
  funext w
  rw [E_blk P st q hd a]
  have hT : 0 < Part.trans P (q.len a) ((bw P st q w) a.castSucc) ((bw P st q w) a.succ) :=
    Part.trans_pos P hd (q.split w a) (q.bdry_succ P _ (q.split w) a).symm
  have hstep : ∀ v : Word d (q.len a), (((q.bridge P hd (bw P st q w)).p a v : ℝ) : ℂ) *
      Phi P st q hd g A (q.concat (Function.update (q.split w) a v)) =
      (((q.bridge P hd (bw P st q w)).p a v : ℝ) : ℂ) *
        (q.bridge P hd (bw P st q w)).anova A (fun u => g (q.concat u))
          (Function.update (q.split w) a v) := by
    intro v
    by_cases hv : (q.bridge P hd (bw P st q w)).p a v = 0
    · simp only [hv, Complex.ofReal_zero, zero_mul]
    · have hend : dEnd P ((bw P st q w) a.castSucc) v = (bw P st q w) a.succ := by
        by_contra hc
        apply hv
        show q.brW P (bw P st q w) a v = 0
        unfold Part.brW
        rw [if_pos hT, if_neg hc]
      have hb : bw P st q (q.concat (Function.update (q.split w) a v)) = bw P st q w := by
        simp only [bw]
        rw [split_update_concat]
        exact bdry_update_eq P q (q.split w) a v _ hend
      have hPhi : Phi P st q hd g A (q.concat (Function.update (q.split w) a v)) =
          (q.bridge P hd (bw P st q w)).anova A (fun u => g (q.concat u))
            (Function.update (q.split w) a v) := by
        unfold Phi
        rw [hb, split_update_concat]
      rw [hPhi]
  rw [sum_congr rfl fun v _ => hstep v]
  have hint : ∑ v : Word d (q.len a), (((q.bridge P hd (bw P st q w)).p a v : ℝ) : ℂ) *
      (q.bridge P hd (bw P st q w)).anova A (fun u => g (q.concat u))
        (Function.update (q.split w) a v) =
      (q.bridge P hd (bw P st q w)).intOut a
        ((q.bridge P hd (bw P st q w)).anova A (fun u => g (q.concat u))) (q.split w) := by
    simp only [PW.intOut, Complex.real_smul]
  rw [hint]
  split_ifs with ha
  · rw [(q.bridge P hd (bw P st q w)).intOut_anova ha]; rfl
  · rw [(q.bridge P hd (bw P st q w)).intOut_of_indep
      (((q.bridge P hd (bw P st q w)).depOn_anova A _).indepOf ha)]
    rfl

end Bridge

end CriticalCounting.Walks.Prop31.Scale
