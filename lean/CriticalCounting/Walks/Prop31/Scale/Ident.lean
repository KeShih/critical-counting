import CriticalCounting.Walks.Prop31.Scale.ScaleId
import CriticalCounting.Walks.Prop31.Top.Main

/-!
# Walks/Prop31/Scale/Ident: from the single-scale theorem to L1's `ScaleTail` (I-L1, assembly)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
(`paper/critical-counting-walks.tex`), "The projections" and "One scale".

Blueprint `B1-sec4.md` I-L1 in the form of review `R-B1-review.md` MINOR 4.

## Results

* `act_comp_Phi`: L1's one-scale component with active set `B` acts on the bridge component `Φ_A`
  as `1[B = Bof A] Φ_A`, where `Bof A` is the set of scale intervals whose block lies in `A`.
* **`tailMass_le_condTail`**: for every `g : Word d t → ℂ` and scale `s`,
  `tailMass P st t s Pa g ≤ (scalePart t s).condTail P hd (some (st.x, st.inc)) g Pa`.
* **`scaleTailB1_of_I41`**: `2 ≤ d → (∀ y ∈ realBox d, ofRealVec y ∈ U) → I41 d U → ScaleTailB1 d U`;
  `scaleTail_of_I41` (via L1's `scaleTail_of_B1`); **`prop31_of_I41`**: if Lemma 4.1 holds in the
  form `I41 d U` for every open neighbourhood `U` of the box, then `Prop31 d` (via L1's
  `prop31_of_scaleTail`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.Walks.Prop31.Anova
open scoped IsMulCommutative

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d) (t s : ℕ) (hd : 0 < d)

/-- The scale intervals whose block lies in `A`. -/
def Bof (A : Finset (Fin (scalePart t s).m)) : Finset (ℕ × ℕ) :=
  (scale t s).filter fun i => i.2 ∈ A.map Fin.valEmbedding

/-- A single interval projection on a bridge component. -/
lemma e_Phi (g : Word d t → ℂ) (A : Finset (Fin (scalePart t s).m)) {i : ℕ × ℕ}
    (hi : i ∈ scale t s) :
    (famT P st t).e i (Phi P st (scalePart t s) hd g A) =
      if i.2 ∈ A.map Fin.valEmbedding then 0 else Phi P st (scalePart t s) hd g A := by
  obtain ⟨-, hlt, hlo, hhi⟩ := mem_scale_blk hi
  rw [famT_e, hlo, hhi]
  have := E_blk_Phi P st (scalePart t s) hd g A ⟨i.2, hlt⟩
  simp only at this
  rw [this]
  have hiff : (⟨i.2, hlt⟩ : Fin (scalePart t s).m) ∈ A ↔ i.2 ∈ A.map Fin.valEmbedding := by
    rw [mem_map]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨a, ha, h⟩
      have : a = ⟨i.2, hlt⟩ := Fin.ext h
      rw [← this]; exact ha
  by_cases h : i.2 ∈ A.map Fin.valEmbedding
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

lemma act_prod_el (g : Word d t → ℂ) (A : Finset (Fin (scalePart t s).m)) :
    ∀ S ⊆ scale t s, (famT P st t).act (∏ i ∈ S, (famT P st t).el i)
      (Phi P st (scalePart t s) hd g A) =
      if ∀ i ∈ S, i.2 ∉ A.map Fin.valEmbedding then Phi P st (scalePart t s) hd g A else 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro; simp
  | insert j S hj ih =>
    intro hS
    rw [prod_insert hj, CommFam.act_mul, ih (fun i hi => hS (mem_insert_of_mem hi))]
    have hjS : j ∈ scale t s := hS (mem_insert_self _ _)
    by_cases hc : ∀ i ∈ S, i.2 ∉ A.map Fin.valEmbedding
    · rw [if_pos hc, CommFam.act_el, e_Phi P st t s hd g A hjS]
      by_cases hjA : j.2 ∈ A.map Fin.valEmbedding
      · rw [if_pos hjA, if_neg (fun h => h j (mem_insert_self _ _) hjA)]
      · rw [if_neg hjA, if_pos]
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact hjA
        · exact hc i hi
    · rw [if_neg hc, CommFam.act_zero_right, if_neg]
      exact fun h => hc fun i hi => h i (mem_insert_of_mem hi)

lemma act_prod_one_sub (g : Word d t → ℂ) (A : Finset (Fin (scalePart t s).m)) :
    ∀ S ⊆ scale t s, (famT P st t).act (∏ i ∈ S, (1 - (famT P st t).el i))
      (Phi P st (scalePart t s) hd g A) =
      if ∀ i ∈ S, i.2 ∈ A.map Fin.valEmbedding then Phi P st (scalePart t s) hd g A else 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro; simp
  | insert j S hj ih =>
    intro hS
    rw [prod_insert hj, CommFam.act_mul, ih (fun i hi => hS (mem_insert_of_mem hi))]
    have hjS : j ∈ scale t s := hS (mem_insert_self _ _)
    by_cases hc : ∀ i ∈ S, i.2 ∈ A.map Fin.valEmbedding
    · rw [if_pos hc, CommFam.act_sub, CommFam.act_one, CommFam.act_el, e_Phi P st t s hd g A hjS]
      by_cases hjA : j.2 ∈ A.map Fin.valEmbedding
      · rw [if_pos hjA, sub_zero, if_pos]
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact hjA
        · exact hc i hi
      · rw [if_neg hjA, sub_self, if_neg (fun h => hjA (h j (mem_insert_self _ _)))]
    · rw [if_neg hc, CommFam.act_zero_right, if_neg]
      exact fun h => hc fun i hi => h i (mem_insert_of_mem hi)

/-- The one-scale component with active set `B` on the bridge component `Φ_A`. -/
theorem act_comp_Phi (g : Word d t → ℂ) (A : Finset (Fin (scalePart t s).m)) {B : Finset (ℕ × ℕ)}
    (hB : B ⊆ scale t s) :
    (famT P st t).act ((famT P st t).comp (scale t s) B) (Phi P st (scalePart t s) hd g A) =
      if B = Bof t s A then Phi P st (scalePart t s) hd g A else 0 := by
  unfold CommFam.comp
  rw [CommFam.act_mul, act_prod_el P st t s hd g A _ sdiff_subset]
  have hiff : ((∀ i ∈ scale t s \ B, i.2 ∉ A.map Fin.valEmbedding) ∧
      (∀ i ∈ B, i.2 ∈ A.map Fin.valEmbedding)) ↔ B = Bof t s A := by
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      simp only [Bof, mem_filter]
      constructor
      · intro hi; exact ⟨hB hi, h2 i hi⟩
      · rintro ⟨hi, hiA⟩
        by_contra hc
        exact h1 i (mem_sdiff.2 ⟨hi, hc⟩) hiA
    · rintro rfl
      refine ⟨fun i hi => ?_, fun i hi => (mem_filter.1 hi).2⟩
      obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
      exact fun h => hi2 (mem_filter.2 ⟨hi1, h⟩)
  by_cases h1 : ∀ i ∈ scale t s \ B, i.2 ∉ A.map Fin.valEmbedding
  · rw [if_pos h1, act_prod_one_sub P st t s hd g A B hB]
    by_cases h2 : ∀ i ∈ B, i.2 ∈ A.map Fin.valEmbedding
    · rw [if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h => h2 (hiff.2 h).2)]
  · rw [if_neg h1, CommFam.act_zero_right, if_neg (fun h => h1 (hiff.2 h).1)]

lemma card_Bof_le (A : Finset (Fin (scalePart t s).m)) : (Bof t s A).card ≤ A.card := by
  calc (Bof t s A).card ≤ (A.map Fin.valEmbedding).card := by
        refine card_le_card_of_injOn (fun i => i.2) ?_ ?_
        · intro i hi
          exact (mem_filter.1 hi).2
        · intro i hi j hj hij
          have h1 := (mem_scale_blk (mem_filter.1 hi).1).1
          have h2 := (mem_scale_blk (mem_filter.1 hj).1).1
          exact Prod.ext (h1.trans h2.symm) hij
    _ = A.card := card_map _

set_option maxHeartbeats 800000 in
/-- **I-L1 (as an inequality)**: L1's one-scale tail mass is at most the conditional tail of the
truncated scale partition, for every `g`. -/
theorem tailMass_le_condTail (g : Word d t → ℂ) (Pa : ℕ) :
    tailMass P st t s Pa g ≤ (scalePart t s).condTail P hd (some (st.x, st.inc)) g Pa := by
  classical
  set q := scalePart t s
  set F := famT P st t
  set f : (∀ a : Fin q.m, Word d (q.len a)) → ℂ := fun u => g (q.concat u)
  -- `g` as the sum of the bridge components
  have hg : g = ∑ A, Phi P st q hd g A := by
    funext w; rw [Finset.sum_apply, sum_Phi]
  have hcomp : ∀ B ∈ (scale t s).powerset, F.act (F.comp (scale t s) B) g =
      ∑ A ∈ univ.filter (fun A => Bof t s A = B), Phi P st q hd g A := by
    intro B hB
    have e : F.act (F.comp (scale t s) B) g = F.act (F.comp (scale t s) B) (∑ A, Phi P st q hd g A) :=
      congrArg _ hg
    rw [e, show F.act (F.comp (scale t s) B) (∑ A, Phi P st q hd g A) =
      ∑ A, F.act (F.comp (scale t s) B) (Phi P st q hd g A) from
        map_sum ((F.comp (scale t s) B : F.Alg) : Module.End ℂ (Word d t → ℂ)) _ _]
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    rw [act_comp_Phi P st t s hd g A (mem_powerset.1 hB)]
    by_cases h : B = Bof t s A
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hPc : ∀ A (u : ∀ a : Fin q.m, Word d (q.len a)), Phi P st q hd g A (q.concat u) =
      (q.bridge P hd (q.bdry P (some (st.x, st.inc)) u)).anova A f u := by
    intro A u
    unfold Phi bw
    rw [q.split_concat]
  -- the squared mass of each component through the disintegration
  have hmass : ∀ B ∈ (scale t s).powerset,
      nsq (F.act (F.comp (scale t s) B) g) / (d : ℝ) ^ t =
        ∑ b, q.bLaw P (some (st.x, st.inc)) b *
          ∑ A ∈ univ.filter (fun A => Bof t s A = B), (q.bridge P hd b).nsq ((q.bridge P hd b).anova A f) := by
    intro B hB
    rw [hcomp B hB]
    have h1 : nsq (∑ A ∈ univ.filter (fun A => Bof t s A = B), Phi P st q hd g A) / (d : ℝ) ^ t =
        (q.unif hd).E (fun u => ‖(∑ A ∈ univ.filter (fun A => Bof t s A = B),
          Phi P st q hd g A) (q.concat u)‖ ^ 2) := by
      rw [q.unif_E hd (fun w => ‖(∑ A ∈ univ.filter (fun A => Bof t s A = B),
        Phi P st q hd g A) w‖ ^ 2)]
      unfold nsq
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [smul_eq_mul, inv_pow, mul_comm]
    rw [h1]
    have h2 : (fun u => ‖(∑ A ∈ univ.filter (fun A => Bof t s A = B),
        Phi P st q hd g A) (q.concat u)‖ ^ 2) = fun u => Complex.normSq
          (∑ A ∈ univ.filter (fun A => Bof t s A = B),
            (q.bridge P hd (q.bdry P (some (st.x, st.inc)) u)).anova A f u) := by
      funext u
      rw [Complex.normSq_eq_norm_sq, Finset.sum_apply, sum_congr rfl fun A _ => hPc A u]
    rw [h2]
    have h3 := q.disint P hd (some (st.x, st.inc)) (M := ℝ) (fun b u => Complex.normSq
      (∑ A ∈ univ.filter (fun A => Bof t s A = B), (q.bridge P hd b).anova A f u))
    simp only [smul_eq_mul] at h3
    rw [← h3]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    exact (q.bridge P hd b).nsq_sum_anova _ f
  unfold tailMass
  rw [sum_div]
  rw [sum_congr rfl fun B hB => hmass B (mem_filter.1 hB).1]
  rw [sum_comm]
  unfold Part.condTail
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (q.bLaw_nonneg P _ b)
  -- regroup by `A` and compare `|Bof A| ≤ |A|`
  rw [sum_comm' (t' := univ.filter (fun A : Finset (Fin q.m) => Pa < (Bof t s A).card))
    (s' := fun A => {Bof t s A})]
  · simp only [sum_singleton]
    unfold PW.tail
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => PW.nsq_nonneg _ _
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact lt_of_lt_of_le hA (card_Bof_le t s A)
  · intro B A
    simp only [mem_filter, mem_powerset, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨_, hB⟩, rfl⟩
      exact ⟨rfl, hB⟩
    · rintro ⟨rfl, hA⟩
      exact ⟨⟨filter_subset _ _, hA⟩, rfl⟩

/-! ### The interfaces of L1 -/

/-- **From Lemma 4.1 to L1's one-scale hypothesis** (blueprint form). -/
theorem scaleTailB1_of_I41 {d : ℕ} (hd2 : 2 ≤ d) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (h41 : I41 d U) : ScaleTailB1 d U := by
  obtain ⟨C, K, hCK⟩ := oneScale hd2 hU h41
  refine ⟨C, K, ?_⟩
  intro V _ _ G _ P st hP hs hpred t f hfd hf1 L hL m _
  obtain ⟨u₀, hu⟩ := hpred
  rw [← tailMass_eq]
  exact (tailMass_le_condTail P st t m (lt_of_lt_of_le (by norm_num) hd2) _ _).trans
    (hCK V G P st hP hs u₀ hu t f hfd hf1 L hL (scalePart t m))

/-- **From Lemma 4.1 to L1's interface `ScaleTail`.** -/
theorem scaleTail_of_I41 {d : ℕ} (hd2 : 2 ≤ d) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) (h41 : I41 d U) : ScaleTail d U :=
  scaleTail_of_B1 (scaleTailB1_of_I41 hd2 hU h41)

/-- **Proposition 3.1 from Lemma 4.1** (in the form `I41`, for every neighbourhood of the box). -/
theorem prop31_of_I41 {d : ℕ} (hd2 : 2 ≤ d)
    (h41 : ∀ U : Set (Fin d → ℂ), IsOpen U → (∀ y ∈ realBox d, ofRealVec y ∈ U) → I41 d U) :
    Prop31 d :=
  prop31_of_scaleTail hd2 fun U hUo hU => scaleTail_of_I41 hd2 hU (h41 U hUo hU)

end CriticalCounting.Walks.Prop31.Scale
