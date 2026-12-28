import CritFPTAS.Walks
import CritFPTAS.WalksPaths

/-!
# walks.md §2, (14): infrastructure for the cycle bound

Source: `proof/walks.md` §2 (lines 108–204) and `paper/parts/green.tex` §§`sec:splice`,
`sec:cycleproof`.

This file collects the list-level tools used for the D-part of walks.md (14):

* `dp`, `sum_dp`: dependent products of finsets and iterated sums over them;
  `sum_le_of_surj`, `sum_le_of_inj`: comparison of sums along a surjection / injection
  (every decomposition argument of walks.md §2 is one of these);
* `pl G x y`: simple paths from `x` to `y` as vertex lists `[x, …, y]` (supports of
  `G.Path x y`), `pfrom G x`: simple paths starting at `x`; the Green function and the Green tail
  as sums over these lists (`greenFn_eq_pl`, `greenTail_eq_gw`) and their symmetry (`gw_symm`);
* the dyadic windows `J_j = [2^{j-2}, 2^{j+1}]` (walks.md §2.3 with `r = 2^j`): `gJ`, `A2`
  (`A_r(v)²`), `diagJ` (the diagonal), `offJ` (`E_r(v)`, the contribution of distinct path pairs)
  and `Hc` (`H(v) = Σ_r E_r(v)/r`);
* oriented cycles `OC G x` (lists `[c₁, …, c_k]`, `k ≥ 2`, closing `x → c₁ → ⋯ → c_k → x`) with
  weight `cw d s = d^{-(k+1)}`; the cycle sum `D(x)` of walks.md is `cycD G d x`, written exactly
  as `cycleSum` in `ScaleLocal.lean`;
* facts on the stopped walk: the Kraft identity for the law of the display
  (`sum_disp_ext_le`), the comparison of visitation probabilities with `G`
  (`visit_le_green`, `green_le_visit`), and sums over suffixes of a display.
-/

namespace CritFPTAS
namespace Walks

open Finset

/-! ### Finset tools -/

section tools

variable {α β γ : Type*}

/-- Dependent product of finsets. -/
def dp [DecidableEq γ] [DecidableEq α] (s : Finset γ) (t : γ → Finset α) : Finset (γ × α) :=
  (s ×ˢ s.biUnion t).filter (fun p => p.2 ∈ t p.1)

lemma mem_dp [DecidableEq γ] [DecidableEq α] {s : Finset γ} {t : γ → Finset α} {p : γ × α} :
    p ∈ dp s t ↔ p.1 ∈ s ∧ p.2 ∈ t p.1 := by
  unfold dp
  simp only [mem_filter, mem_product, mem_biUnion]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, p.1, h1, h2⟩, h2⟩

lemma sum_dp [DecidableEq γ] [DecidableEq α] (s : Finset γ) (t : γ → Finset α)
    (f : γ × α → ℝ) : ∑ p ∈ dp s t, f p = ∑ c ∈ s, ∑ a ∈ t c, f (c, a) :=
  Finset.sum_finset_product _ _ _ (fun _ => mem_dp)

/-- Comparison along a surjection onto `S`. -/
lemma sum_le_of_surj [DecidableEq α] {S : Finset α} {T : Finset β} (R : β → α) {f : α → ℝ}
    {g : β → ℝ} (hf : ∀ x, 0 ≤ f x) (hS : ∀ x ∈ S, ∃ y ∈ T, R y = x)
    (hfg : ∀ y ∈ T, f (R y) ≤ g y) : ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  have hsub : S ⊆ T.image R := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hS x hx
    exact mem_image_of_mem R hy
  calc ∑ x ∈ S, f x ≤ ∑ x ∈ T.image R, f x :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
    _ ≤ ∑ y ∈ T, f (R y) := sum_image_le_of_nonneg (fun x _ => hf x)
    _ ≤ ∑ y ∈ T, g y := sum_le_sum hfg

/-- Comparison along an injection into `T`. -/
lemma sum_le_of_inj [DecidableEq β] {S : Finset α} {T : Finset β} (φ : α → β) {f : α → ℝ}
    {g : β → ℝ} (hg : ∀ y ∈ T, 0 ≤ g y) (hmap : ∀ x ∈ S, φ x ∈ T)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (hfg : ∀ x ∈ S, f x ≤ g (φ x)) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  calc ∑ x ∈ S, f x ≤ ∑ x ∈ S, g (φ x) := sum_le_sum hfg
    _ = ∑ y ∈ S.image φ, g y := (sum_image fun x hx y hy h => hinj x hx y hy h).symm
    _ ≤ ∑ y ∈ T, g y := sum_le_sum_of_subset_of_nonneg
        (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hmap x hx)
        (fun y hy _ => hg y hy)

lemma sum_biUnion_le' [DecidableEq α] (s : Finset γ) (t : γ → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx => hf i (mem_insert_self _ _) x (mem_inter.1 hx).1
    have h2 := ih fun j hj x hx => hf j (mem_insert_of_mem hj) x hx
    linarith

end tools

/-! ### List lemmas -/

section lists

variable {V : Type*}

/-- The first element of `t` lying in `t'`. -/
lemma first_hit [DecidableEq V] : ∀ {t : List V} (t' : List V), (∃ z ∈ t, z ∈ t') →
    ∃ A z ρ, t = A ++ z :: ρ ∧ z ∈ t' ∧ ∀ b ∈ A, b ∉ t'
  | [], _, ⟨_, hz, _⟩ => absurd hz (by simp)
  | b :: t, t', h => by
    by_cases hb : b ∈ t'
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨z, hz, hz'⟩ := h
      have hz1 : z ∈ t := by
        rcases List.mem_cons.1 hz with rfl | h1
        · exact absurd hz' hb
        · exact h1
      obtain ⟨A, z', ρ, h1, h2, h3⟩ := first_hit t' ⟨z, hz1, hz'⟩
      refine ⟨b :: A, z', ρ, by simp [h1], h2, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact h3 c hc

/-- Cancellation at a marked element absent from both prefixes. -/
lemma append_cons_cancel {x : V} : ∀ {A A' r r' : List V}, x ∉ A → x ∉ A' →
    A ++ x :: r = A' ++ x :: r' → A = A' ∧ r = r'
  | [], [], _, _, _, _, h => by simpa using h
  | [], b :: A', _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | b :: A, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h1
  | b :: A, b' :: A', r, r', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h3, h4⟩ := append_cons_cancel (fun hx => h1 (List.mem_cons_of_mem _ hx))
      (fun hx => h2 (List.mem_cons_of_mem _ hx)) h
    exact ⟨by rw [h3], h4⟩

/-- Common prefix of two distinct lists with the same head. -/
lemma common_prefix : ∀ (c c' : List V), c ≠ c' → c.head? = c'.head? → c ≠ [] →
    ∃ π t t', π ≠ [] ∧ c = π ++ t ∧ c' = π ++ t' ∧ t.head? ≠ t'.head?
  | [], _, _, _, h => absurd rfl h
  | a :: c1, [], _, h, _ => by simp at h
  | a :: c1, a' :: c1', hne, hh, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    by_cases h1 : c1.head? = c1'.head? ∧ c1 ≠ []
    · have hne1 : c1 ≠ c1' := fun h => hne (by rw [h])
      obtain ⟨π, t, t', hπ, h2, h3, h4⟩ := common_prefix c1 c1' hne1 h1.1 h1.2
      exact ⟨a :: π, t, t', by simp, by simp [h2], by simp [h3], h4⟩
    · refine ⟨[a], c1, c1', by simp, rfl, rfl, ?_⟩
      intro h
      apply h1
      refine ⟨h, ?_⟩
      rintro rfl
      have : c1' = [] := by
        rcases c1' with _ | ⟨b, c1'⟩
        · rfl
        · simp at h
      exact hne (by rw [this])

lemma headD_eq_iff {l : List V} (hl : l ≠ []) {a v : V} : l.headD a = v ↔ l.head? = some v := by
  rcases l with _ | ⟨b, l⟩
  · exact absurd rfl hl
  · simp

lemma getLastD_eq_iff {l : List V} (hl : l ≠ []) {a v : V} :
    l.getLastD a = v ↔ l.getLast? = some v := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]
  simp

end lists

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Simple paths as lists -/

/-- Weight `d^{-(length)}` of a path list. -/
noncomputable def wd (d : ℕ) (l : List V) : ℝ := ((d : ℝ)⁻¹) ^ (l.length - 1)

omit [Fintype V] [DecidableEq V] in
lemma wd_nonneg (d : ℕ) (l : List V) : 0 ≤ wd d l := by unfold wd; positivity

/-- Simple paths from `x` to `y` as vertex lists `[x, …, y]` (the supports of `G.Path x y`). -/
noncomputable def pl (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset (List V) :=
  (liveSet G y).filter (fun l => l.head? = some x)

lemma mem_pl {x y : V} {l : List V} :
    l ∈ pl G x y ↔ l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ l.IsChain G.Adj := by
  simp only [pl, mem_filter, mem_liveSet, IsLive]; tauto

/-- Simple paths starting at `x`, with any end. -/
noncomputable def pfrom (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset (List V) :=
  (shortLists V).filter (fun l => l.head? = some x ∧ l.Nodup ∧ l.IsChain G.Adj)

lemma mem_pfrom {x : V} {l : List V} :
    l ∈ pfrom G x ↔ l.head? = some x ∧ l.Nodup ∧ l.IsChain G.Adj := by
  unfold pfrom; rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_shortLists h.2.1.length_le_card, h⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma ne_nil_of_head {l : List V} {x : V} (h : l.head? = some x) : l ≠ [] := by
  rintro rfl; simp at h

lemma pl_eq_filter (x y : V) : pl G x y = (pfrom G x).filter (fun l => l.getLastD x = y) := by
  ext l
  rw [mem_pl, mem_filter, mem_pfrom]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3, h4⟩, (getLastD_eq_iff (ne_nil_of_head h1)).2 h2⟩
  · rintro ⟨⟨h1, h3, h4⟩, h2⟩
    exact ⟨h1, (getLastD_eq_iff (ne_nil_of_head h1)).1 h2, h3, h4⟩

lemma sum_pfrom (x : V) (f : List V → ℝ) :
    ∑ l ∈ pfrom G x, f l = ∑ y, ∑ l ∈ pl G x y, f l := by
  rw [← Finset.sum_fiberwise (pfrom G x) (fun l => l.getLastD x) f]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pl_eq_filter]

lemma pl_reverse {x y : V} {l : List V} (h : l ∈ pl G x y) : l.reverse ∈ pl G y x := by
  rw [mem_pl] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1,
    List.nodup_reverse.2 h3, List.isChain_reverse.2 (h4.imp fun _ _ h => h.symm)⟩

/-- Windowed Green sums: paths from `x` to `y` whose length satisfies `P`. -/
noncomputable def gw (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (x y : V) : ℝ :=
  ∑ l ∈ (pl G x y).filter (fun l => P (l.length - 1)), wd d l

lemma gw_nonneg (d : ℕ) (P : ℕ → Prop) [DecidablePred P] (x y : V) : 0 ≤ gw G d P x y :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma gw_symm (d : ℕ) (P : ℕ → Prop) [DecidablePred P] (x y : V) :
    gw G d P x y = gw G d P y x := by
  unfold gw
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_filter] at hl ⊢
    exact ⟨pl_reverse hl.1, by simpa using hl.2⟩
  · intro l hl
    rw [mem_filter] at hl ⊢
    exact ⟨pl_reverse hl.1, by simpa using hl.2⟩
  · intro l _; simp
  · intro l _; simp
  · intro l _; simp [wd]

lemma greenFn_eq_pl (d : ℕ) (x y : V) : greenFn G d x y = ∑ l ∈ pl G x y, wd d l := by
  unfold greenFn
  exact sum_path_eq_sum_live G (fun n => ((d : ℝ)⁻¹) ^ n) x y

lemma greenTail_eq_gw (d k : ℕ) (x y : V) : greenTail G d k x y = gw G d (k ≤ ·) x y := by
  unfold greenTail gw
  rw [Finset.sum_filter, Finset.sum_filter]
  exact sum_path_eq_sum_live G (fun n => if k ≤ n then ((d : ℝ)⁻¹) ^ n else 0) x y

lemma gw_le_green (d : ℕ) (P : ℕ → Prop) [DecidablePred P] (x y : V) :
    gw G d P x y ≤ greenFn G d x y := by
  rw [greenFn_eq_pl]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wd_nonneg d _

lemma greenTail_symm (d k : ℕ) (x y : V) : greenTail G d k x y = greenTail G d k y x := by
  rw [greenTail_eq_gw, greenTail_eq_gw, gw_symm]

/-- `G(x,y) ≤ √B` from the squared-row bound. -/
lemma green_le_sqrt {d : ℕ} {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (x y : V) :
    greenFn G d x y ≤ Real.sqrt B := by
  have h1 : greenFn G d x y ^ 2 ≤ B :=
    (single_le_sum (f := fun y => greenFn G d x y ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ y)).trans (hB x)
  exact Real.le_sqrt_of_sq_le h1

/-! ### Dyadic windows and the distinct-pair contributions (walks.md §2.3, `r = 2^j`) -/

/-- The window predicate `L ∈ J_j = [2^{j-2}, 2^{j+1}]`. -/
def inJ (j L : ℕ) : Prop := 2 ^ (j - 2) ≤ L ∧ L ≤ 2 ^ (j + 1)

instance (j : ℕ) : DecidablePred (inJ j) := fun _ => by unfold inJ; infer_instance

/-- Paths from `v` to `x` with length in `J_j`. -/
noncomputable def pJ (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) (v x : V) :
    Finset (List V) :=
  (pl G v x).filter (fun l => inJ j (l.length - 1))

/-- `G_{J_j}(v,x)`. -/
noncomputable def gJ (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (v x : V) : ℝ :=
  gw G d (inJ j) v x

/-- `A_r(v)² = Σ_x G_{J_r}(v,x)²`. -/
noncomputable def A2 (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (v : V) : ℝ :=
  ∑ x, gJ G d j v x ^ 2

/-- The diagonal part of `A_r(v)²` (identical paths). -/
noncomputable def diagJ (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (v : V) : ℝ :=
  ∑ x, ∑ c ∈ pJ G j v x, wd d c ^ 2

/-- `E_r(v)`: the contribution of ordered pairs of distinct paths in `A_r(v)²`. -/
noncomputable def offJ (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (v : V) : ℝ :=
  A2 G d j v - diagJ G d j v

/-- `H(v) = Σ_{r ≥ 4 dyadic} E_r(v)/r` with `r = 2^j`, `2 ≤ j < |V|`. -/
noncomputable def Hc (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : ℝ :=
  ∑ j ∈ Ico 2 (Fintype.card V), (1 / 2 : ℝ) ^ j * offJ G d j v

lemma offJ_eq (d j : ℕ) (v : V) :
    offJ G d j v = ∑ x, ∑ c ∈ pJ G j v x, ∑ c' ∈ (pJ G j v x).erase c, wd d c * wd d c' := by
  unfold offJ A2 diagJ gJ gw
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ l ∈ pJ G j v x, wd d l) ^ 2 - _ = _
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.add_sum_erase _ _ hc]
  ring

lemma offJ_nonneg (d j : ℕ) (v : V) : 0 ≤ offJ G d j v := by
  rw [offJ_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (wd_nonneg d _) (wd_nonneg d _)

lemma Hc_nonneg (d : ℕ) (v : V) : 0 ≤ Hc G d v :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (offJ_nonneg d _ v)

/-! ### Oriented cycles -/

/-- An oriented simple cycle through `x`: `s = [c₁, …, c_k]` with `k ≥ 2`, closing
`x → c₁ → ⋯ → c_k → x`. -/
def IsOC (G : SimpleGraph V) (x : V) (s : List V) : Prop :=
  2 ≤ s.length ∧ (x :: s).Nodup ∧ s.IsChain G.Adj ∧ (∀ u ∈ s.head?, G.Adj x u) ∧
    (∀ u ∈ s.getLast?, G.Adj u x)

instance (x : V) : DecidablePred (IsOC G x) := fun _ => by unfold IsOC; infer_instance

/-- The finset of oriented cycles through `x`. -/
noncomputable def OC (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset (List V) :=
  (shortLists V).filter (IsOC G x)

lemma mem_OC {x : V} {s : List V} : s ∈ OC G x ↔ IsOC G x s := by
  unfold OC; rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_shortLists ?_, h⟩⟩
  have := h.2.1.length_le_card
  simp only [List.length_cons] at this
  omega

/-- Weight `d^{-|C|}` of the cycle `x → s → x`, `|C| = |s| + 1`. -/
noncomputable def cw (d : ℕ) (s : List V) : ℝ := ((d : ℝ)⁻¹) ^ (s.length + 1)

omit [Fintype V] [DecidableEq V] in
lemma cw_nonneg (d : ℕ) (s : List V) : 0 ≤ cw d s := by unfold cw; positivity

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma IsOC.reverse {x : V} {s : List V} (h : IsOC G x s) : IsOC G x s.reverse := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, ?_, List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm), ?_, ?_⟩
  · rw [List.nodup_cons] at h2 ⊢
    exact ⟨by simpa using h2.1, List.nodup_reverse.2 h2.2⟩
  · intro u hu
    rw [List.head?_reverse] at hu
    exact (h5 u hu).symm
  · intro u hu
    rw [List.getLast?_reverse] at hu
    exact (h4 u hu).symm

/-- The cycle sum `D(x) = Σ_{C ∋ x} d^{-|C|}` written as in `cycleSum` (`ScaleLocal.lean`):
a neighbour `u` of `x` and a simple path `u → x` of length `≥ 2`, with factor `1/2`. -/
noncomputable def cycD (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V) : ℝ :=
  (1 / 2) * ∑ u ∈ univ.filter (G.Adj x), (d : ℝ)⁻¹ * greenTail G d 2 u x

lemma cycD_nonneg (d : ℕ) (x : V) : 0 ≤ cycD G d x := by
  unfold cycD
  exact mul_nonneg (by norm_num) (sum_nonneg fun u _ =>
    mul_nonneg (by positivity) (greenTail_nonneg G d 2 u x))

/-- Cycles with first step `u` are the paths `u → x` of length `≥ 2`. -/
lemma OC_head_sum (d : ℕ) {x u : V} (hxu : G.Adj x u) :
    ∑ s ∈ (OC G x).filter (fun s => s.head? = some u), cw d s =
      (d : ℝ)⁻¹ * greenTail G d 2 u x := by
  rw [greenTail_eq_gw, gw, Finset.mul_sum]
  refine Finset.sum_nbij' (fun s => s ++ [x]) List.dropLast ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_filter, mem_OC] at hs
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hs
    have hne : s ≠ [] := by rintro rfl; simp at h1
    rw [mem_filter, mem_pl]
    refine ⟨⟨?_, by simp, ?_, ?_⟩, by simp; omega⟩
    · rw [List.head?_append, h6]; rfl
    · rw [List.nodup_append_comm]; simpa using h2
    · rw [List.isChain_append]
      exact ⟨h3, List.isChain_singleton x, fun a ha b hb => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact h5 a ha⟩
  · intro l hl
    rw [mem_filter, mem_pl] at hl
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hl
    obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.1 h2
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at h5
    have hm : m ≠ [] := by rintro rfl; simp at h5
    rw [List.dropLast_concat, mem_filter, mem_OC]
    rw [List.head?_append, Option.or_eq_some_iff] at h1
    have h1' : m.head? = some u := by
      rcases h1 with h | ⟨h, -⟩
      · exact h
      · exact absurd (List.head?_eq_none_iff.1 h) hm
    rw [List.isChain_append] at h4
    refine ⟨⟨h5, ?_, h4.1, fun a ha => ?_, fun a ha => h4.2.2 a ha x (by simp)⟩, h1'⟩
    · rw [List.nodup_append_comm] at h3; simpa using h3
    · rw [h1'] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha; exact hxu
  · intro s _; simp
  · intro l hl
    rw [mem_filter, mem_pl] at hl
    obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.1 hl.1.2.1
    simp
  · intro s _
    simp only [cw, wd, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    ring

/-- `D(x) = ½ Σ_{oriented cycles} d^{-|C|}`. -/
lemma cycD_eq (d : ℕ) (x : V) : cycD G d x = (1 / 2) * ∑ s ∈ OC G x, cw d s := by
  unfold cycD
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := OC G x) (t := univ.filter (G.Adj x))
    (g := fun s => s.headD x)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [← OC_head_sum d (mem_filter.1 hu).2]
    congr 1
    ext s
    simp only [mem_filter]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨hs, (headD_eq_iff (ne_nil_of_head h)).2 h⟩
    · rintro ⟨hs, h⟩
      have hne : s ≠ [] := by
        rintro rfl; have := (mem_OC.1 hs).1; simp at this
      exact ⟨hs, (headD_eq_iff hne).1 h⟩
  · intro s hs
    obtain ⟨h1, -, -, h4, -⟩ := mem_OC.1 hs
    have hne : s ≠ [] := by rintro rfl; simp at h1
    rcases s with _ | ⟨b, s⟩
    · exact absurd rfl hne
    · simp only [mem_filter, mem_univ, true_and, List.headD_cons]
      exact h4 b (by simp)

/-! ### The stopped walk -/

variable {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Extending a display by `e` costs at most `d^{-|e|}` up to the first-step factor. -/
lemma liveWt_append_le (hd : 1 ≤ d) {l : List V} (hl : l ≠ []) (e : List V) :
    liveWt d l * ((d : ℝ)⁻¹) ^ e.length ≤ ((d : ℝ) + 1) / d * liveWt d (e ++ l) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfac : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  rcases e with _ | ⟨b, e⟩
  · simp only [List.length_nil, pow_zero, mul_one, List.nil_append]
    have := liveWt_nonneg d l
    nlinarith
  · have hA : liveWt d (b :: e ++ l) = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (e.length + l.length - 1) := by
      unfold liveWt; simp only [List.cons_append, List.length_cons, List.length_append]
      rw [if_neg (by omega)]; congr 2
    rw [hA]
    simp only [List.length_cons]
    by_cases h1 : l.length ≤ 1
    · have hl1 : l.length = 1 := by omega
      have hB : liveWt d l = 1 := by unfold liveWt; rw [if_pos h1]
      rw [hB, hl1, show e.length + 1 - 1 = e.length by omega]
      apply le_of_eq
      rw [pow_succ]
      field_simp
    · have hB : liveWt d l = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (l.length - 2) := by
        unfold liveWt; rw [if_neg h1]
      have e1 : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (l.length - 2) * ((d : ℝ)⁻¹) ^ (e.length + 1) =
          ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (e.length + l.length - 1) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hB, e1]
      have : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (e.length + l.length - 1) := by positivity
      nlinarith

omit [Fintype V] [DecidableEq V] in
lemma liveWt_cons_le (hd : 1 ≤ d) {τ : List V} (hτ : τ ≠ []) (x : V) :
    liveWt d (x :: τ) ≤ liveWt d τ / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlen : 1 ≤ τ.length := List.length_pos_iff.2 hτ
  have hA : liveWt d (x :: τ) = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 1) := by
    unfold liveWt; simp only [List.length_cons]
    rw [if_neg (by omega)]; congr 2
  rw [hA]
  by_cases h1 : τ.length ≤ 1
  · have hB : liveWt d τ = 1 := by unfold liveWt; rw [if_pos h1]
    rw [hB, show τ.length - 1 = 0 by omega, pow_zero, mul_one]
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    simp
  · have hB : liveWt d τ = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 2) := by
      unfold liveWt; rw [if_neg h1]
    rw [hB, show τ.length - 1 = (τ.length - 2) + 1 by omega, pow_succ, div_eq_mul_inv]
    exact le_of_eq (by ring)

/-- **Kraft identity for the display law**: the displays extending a live prefix `τ` have total
probability at most `π(τ)`. -/
theorem sum_disp_ext_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∀ τ : List V, IsLive G a τ →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l), disp G d l ≤ liveWt d τ := by
  suffices H : ∀ k, ∀ τ : List V, IsLive G a τ → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l), disp G d l ≤ liveWt d τ from
    fun τ hτ => H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    have hτm : τ ∈ liveSet G a := (mem_liveSet G).2 hτ
    set S := (freshNbrs G τ).biUnion (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l))
    have hsub : (liveSet G a).filter (fun l => τ <:+ l) ⊆ insert τ S := by
      intro l hl
      simp only [Finset.mem_filter, mem_liveSet] at hl
      obtain ⟨hll, hs⟩ := hl
      by_cases hne : l = τ
      · rw [hne]; exact mem_insert_self _ _
      · obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hτ hll hs hne
        exact mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨(mem_liveSet G).2 hll, hsu⟩⟩)
    have hnot : τ ∉ S := by
      intro h
      obtain ⟨u, -, h⟩ := mem_biUnion.1 h
      have := (mem_filter.1 h).2.length_le
      simp at this
    have hnn : ∀ l ∈ insert τ S, 0 ≤ disp G d l := by
      intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact disp_nonneg a hd hdeg hτm
      · obtain ⟨u, -, h⟩ := mem_biUnion.1 hl
        exact disp_nonneg a hd hdeg (mem_filter.1 h).1
    refine (sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => hnn l hl).trans ?_
    rw [sum_insert hnot]
    have h2 : ∑ l ∈ S, disp G d l ≤ ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) := by
      refine (sum_biUnion_le' _ _ _ fun u _ l hl => hnn l
        (mem_insert_of_mem (mem_biUnion.2 ⟨u, by assumption, hl⟩))).trans ?_
      refine sum_le_sum fun u hu => ?_
      have hu' := live_cons_fresh hτ hu
      have hlen : (u :: τ).length ≤ Fintype.card V := hu'.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (u :: τ) hu' rfl
    unfold disp at h2 ⊢
    linarith

/-! ### Visitation probabilities and suffix sums -/

lemma visit_le_green (hd : 1 ≤ d) (a v : V) : visit G d a v ≤ greenFn G d a v := by
  by_cases h : v = a
  · subst h; rw [visit_self, greenFn_self]
  · rw [visit_eq_green G d hd h]
    have h0 := greenFn_nonneg G d a v
    have h1 : (d : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith

lemma green_le_visit (hd : 1 ≤ d) (a v : V) :
    greenFn G d a v ≤ ((d : ℝ) + 1) / d * visit G d a v := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases h : v = a
  · subst h; rw [visit_self, greenFn_self, mul_one, le_div_iff₀ hd0]; linarith
  · rw [visit_eq_green G d hd h, ← mul_assoc,
      show ((d : ℝ) + 1) / d * (d / (d + 1)) = 1 by field_simp, one_mul]

lemma sum_live_eq_visit (a : V) (f : V → ℝ) :
    ∑ l ∈ liveSet G a, liveWt d l * f (l.headD a) = ∑ v, visit G d a v * f v := by
  unfold visit
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise (liveSet G a) (fun l => l.headD a)
    (fun l => liveWt d l * f (l.headD a))]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr ?_ fun l hl => ?_
  · ext l
    simp only [mem_filter]
    constructor
    · rintro ⟨hl, h⟩; exact ⟨hl, (headD_eq_iff (live_ne_nil ((mem_liveSet G).1 hl))).1 h⟩
    · rintro ⟨hl, h⟩; exact ⟨hl, (headD_eq_iff (live_ne_nil ((mem_liveSet G).1 hl))).2 h⟩
  · rw [(headD_eq_iff (ne_nil_of_head (mem_filter.1 hl).2)).2 (mem_filter.1 hl).2]

lemma mem_backs_iff {Q : List V} {w : V} :
    w ∈ backs G Q ↔ ∃ h h' r, Q = h :: h' :: r ∧ G.Adj h w ∧ w ∈ r := by
  match Q with
  | [] => simp [backs]
  | [h] => simp [backs]
  | h :: h' :: r => simp [backs, SimpleGraph.mem_neighborFinset]

/-- Sums over the nonempty suffixes of a display, indexed by the position of their head. -/
lemma sum_suffix_eq (a : V) {Q : List V} (hQ : IsLive G a Q) (F : ℕ → V → ℝ) :
    ∑ l ∈ (liveSet G a).filter (fun l => l <:+ Q), F (Q.length - l.length) (l.headD a) =
      ∑ k ∈ range Q.length, F k (Q.getD k a) := by
  refine Finset.sum_nbij' (fun l => Q.length - l.length) (fun k => Q.drop k) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_filter, mem_liveSet] at hl
    have h1 := live_ne_nil hl.1
    have h2 := hl.2.length_le
    have : 1 ≤ l.length := List.length_pos_iff.2 h1
    rw [mem_range]; omega
  · intro k hk
    rw [mem_range] at hk
    rw [mem_filter, mem_liveSet]
    refine ⟨⟨?_, hQ.2.1.sublist (List.drop_sublist _ _), hQ.2.2.drop k⟩, List.drop_suffix _ _⟩
    rw [List.getLast?_drop, if_neg (by omega)]; exact hQ.1
  · intro l hl
    rw [mem_filter] at hl
    exact (List.suffix_iff_eq_drop.1 hl.2).symm
  · intro k hk
    rw [mem_range] at hk
    simp only [List.length_drop]; omega
  · intro l hl
    rw [mem_filter] at hl
    congr 1
    conv_lhs => rw [List.suffix_iff_eq_drop.1 hl.2]
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

end Walks
end CritFPTAS
