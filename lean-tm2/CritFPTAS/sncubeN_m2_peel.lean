import CritFPTAS.SCCubeDefsTies

/-!
# sncube node M2-PEEL (`TieData.m2_peel`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 14, hint §10.3.14.
Frozen statement: `SCCubeTies.lean:89` (`CritFPTAS.SCCube.TieData.m2_peel`).
`may_assume`: `m2_mono`, `m2_step`, `m2_path` (entering as explicit hypotheses, instances of their
frozen statements; `m2_mono` is part of the template signature but the proof below does not need it).

Source (`proof/ties.md` §1): "Orient each path between two names in `S` from the earlier in an
arbitrary total order. Allowing the other end a vacant choice, the product bound is
`∏_{i∈S}(1+u_i+Σ_{j∈S}D_ij)`" and "All unordered collections of these groups cost at most
`exp(Ca²ℰ)` by ordering the distinct occurrences before discarding restrictions."

Proof (`Z(T) = total23 T`, `f x = g_x u_x + Σ_y K_{xy}(u_x u_y + Dm_{xy}) ≥ 0`,
`E = exp(½ Σ_x f x)`, `c_s = 1 + u_s + Σ_{t∈S} Dm_{st} ≥ 1`, open set `O(T) = {t ∈ T | J t ∉ T}`).

* (b) **Free part** (`N_m2_peel.free_bound`): for `J`-closed `T`, `Z(T) ≤ exp(½ Σ_{x∉T} f x)`, by
  strong induction on `|univ ∖ T|`.  Base `T = univ`: only the empty selection is admissible (every
  non-`abs` component has a nonempty name set, by `one_card`/`two_card`), so `Z(univ) ≤ 1`.  Step:
  pick `x ∉ T` with `f x ≤ f (J x)` (swap `x ↔ J x` if needed; `J x ∉ T` since `T` is `J`-closed).
  Every `J`-closed `W ⊇ T ∪ {x, J x}` has `Z(W) ≤ E' := exp(½ Σ_{z∉T, z≠x, Jx} f z)` (induction
  hypothesis and `f ≥ 0`).  `h_step` at `x` gives three terms: `Z(T ∪ {x,Jx}) ≤ E'`;
  `g_x Z(T ∪ {x}) ≤ g_x u_x E'` (`h_path` at the only open name `x`); and for `y ∉ T`:
  `y = x` has `K_{xx} = 0` (definition), `y = J x` has `K_{x,Jx} = 0` (`hKJ`), otherwise `h_path`
  at `x` on `T ∪ {x,y}` (open names `x, y`) and then at `y` on `T ∪ {x,y,Jx}` gives
  `Z(T ∪ {x,y}) ≤ (u_x u_y + Dm_{xy}) E'`.  Summing, `Z(T) ≤ (1 + f x) E' ≤ e^{f x} E'
  ≤ exp(½ Σ_{z∉T} f z)` because `f x ≤ ½ (f x + f (J x))`.
* (a) **Open names** (`N_m2_peel.open_bound`): if `O(T) ⊆ S` then `Z(T) ≤ ∏_{s∈O(T)} c_s · E`, by
  strong induction on `|univ ∖ T|`: if `O(T) = ∅`, `T` is `J`-closed and (b) applies; otherwise
  `h_path` at `s ∈ O(T)`; every set `T'` appearing there (`T ∪ {Js}`, `T ∪ {Js, Jt}`) has
  `O(T') ⊆ O(T) ∖ {s}`, so by induction `Z(T') ≤ ∏_{O(T)∖{s}} c · E`, and
  `u_s + Σ_{t∈O(T)∖{s}} Dm_{st} ≤ c_s`.
* (c) At `T = S`: `O(S) ⊆ S` and `c ≥ 1` on `S ∖ O(S)`.

Reused (Mathlib): `Finset.prod_le_prod_of_subset_of_one_le₀`, `Finset.mul_prod_erase`,
`Finset.add_sum_erase`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_eq_zero`,
`Finset.card_lt_card`, `Finset.sdiff_subset_sdiff`, `Finset.sdiff_eq_empty_iff_subset`,
`Finset.univ_subset_iff`, `Finset.card_eq_one`, `Finset.card_eq_two`, `Real.add_one_le_exp`,
`Real.exp_add`, `Real.exp_le_exp`, `Nat.strong_induction_on`.  Reused (bundle, `SCCubeDefsTies`):
`TieData.total23`, `TieData.Admissible`, `TieData.gVec`, `TieData.Kmat`, `TieData.J_invol`,
`TieData.J_ne`, `TieData.w_nonneg`, `TieData.one_card`, `TieData.two_card`.

Helpers live in `CritFPTAS.SCCube.N_m2_peel`.  The node theorem `m2_peel_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`); `m2_peel_proof` is the
implication from the frozen statements of `m2_mono`, `m2_step`, `m2_path` (verbatim, as explicit
hypotheses) to the frozen statement of `m2_peel` (verbatim).
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_m2_peel

-- the helpers keep the skeleton's `variable` line; some instances are unused in some of them
set_option linter.unusedSectionVars false

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]

/-- `Z(T) ≥ 0`. -/
theorem total23_nonneg (D : TieData Name Comp) (T : Finset Name) : 0 ≤ D.total23 T := by
  unfold TieData.total23
  exact Finset.sum_nonneg fun Sel _ => Finset.prod_nonneg fun c _ => D.w_nonneg c

/-- `g ≥ 0`. -/
theorem gVec_nonneg (D : TieData Name Comp) (i : Name) : 0 ≤ D.gVec i := by
  unfold TieData.gVec
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

/-- `K ≥ 0`. -/
theorem Kmat_nonneg (D : TieData Name Comp) (i j : Name) : 0 ≤ D.Kmat i j := by
  unfold TieData.Kmat
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

/-- `K_{ii} = 0` (the defining filter requires `i ≠ j`). -/
theorem Kmat_self (D : TieData Name Comp) (i : Name) : D.Kmat i i = 0 := by
  unfold TieData.Kmat
  simp

/-- Base of the free induction: with every name fixed only the empty selection is admissible
(every non-`abs` component carries a nonempty name set), so `Z(univ) ≤ 1`. -/
theorem total23_univ_le (D : TieData Name Comp) : D.total23 Finset.univ ≤ 1 := by
  classical
  unfold TieData.total23
  calc _ ≤ ∑ Sel ∈ ({∅} : Finset (Finset Comp)), ∏ c ∈ Sel, D.w c := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun Sel _ _ =>
          Finset.prod_nonneg fun c _ => D.w_nonneg c
        intro Sel hSel
        obtain ⟨hsub', _, hF, _⟩ := Finset.mem_filter.1 hSel
        have hsub := Finset.mem_powerset.1 hsub'
        rw [Finset.mem_singleton]
        refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
        have hcls : D.cls c ≠ .abs := (Finset.mem_filter.1 (hsub hc)).2
        have hne : (D.names c).Nonempty := by
          cases h : D.cls c with
          | abs => exact absurd h hcls
          | one =>
            obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (D.one_card c h)
            exact ⟨a, by rw [ha]; exact Finset.mem_singleton_self a⟩
          | two =>
            obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.1 (D.two_card c h)
            exact ⟨a, by rw [hab]; exact Finset.mem_insert_self a _⟩
        obtain ⟨i, hi⟩ := hne
        exact Finset.disjoint_left.1 (hF c hc) hi (Finset.mem_univ i)
    _ = 1 := by simp

/-- **Free part (b).** For a `J`-closed fixed set `T`, `Z(T) ≤ exp(½ Σ_{x∉T} f x)`. -/
theorem free_bound (D : TieData Name Comp) (u : Name → ℝ) (Dm : Name → Name → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hD0 : ∀ x y, 0 ≤ Dm x y) (hKJ : ∀ i, D.Kmat i (D.J i) = 0)
    (h_step : ∀ (T : Finset Name) (x : Name), x ∉ T →
      D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
        D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}))
    (h_path : ∀ (T : Finset Name) (s : Name), s ∈ T → D.J s ∉ T →
      D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}))
    (f : Name → ℝ) (hf : ∀ x, f x = D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y)) :
    ∀ (n : ℕ) (T : Finset Name), (Finset.univ \ T).card = n → (∀ i ∈ T, D.J i ∈ T) →
      D.total23 T ≤ Real.exp ((1 / 2) * ∑ x ∈ Finset.univ \ T, f x) := by
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    rw [hf]
    exact add_nonneg (mul_nonneg (gVec_nonneg D x) (hu0 x)) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (Kmat_nonneg D x y) (add_nonneg (mul_nonneg (hu0 x) (hu0 y)) (hD0 x y)))
  have hJmem : ∀ (T : Finset Name), (∀ i ∈ T, D.J i ∈ T) → ∀ z, z ∉ T → D.J z ∉ T := by
    intro T hT z hz h
    exact hz (by simpa [D.J_invol] using hT _ h)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT
  by_cases hTu : Finset.univ \ T = ∅
  · have hTU : T = Finset.univ := Finset.univ_subset_iff.1 (Finset.sdiff_eq_empty_iff_subset.1 hTu)
    rw [hTu, Finset.sum_empty, mul_zero, Real.exp_zero, hTU]
    exact total23_univ_le D
  obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.2 hTu
  have hx0T : x0 ∉ T := (Finset.mem_sdiff.1 hx0).2
  -- the member of the pair `{x0, J x0}` with the smaller summand
  obtain ⟨x, hxT, hfx⟩ : ∃ x, x ∉ T ∧ f x ≤ f (D.J x) := by
    by_cases h : f x0 ≤ f (D.J x0)
    · exact ⟨x0, hx0T, h⟩
    · refine ⟨D.J x0, hJmem T hT x0 hx0T, ?_⟩
      rw [D.J_invol]
      linarith
  have hJxT : D.J x ∉ T := hJmem T hT x hxT
  have hJx : D.J x ≠ x := D.J_ne x
  set E' : ℝ := Real.exp ((1 / 2) * ∑ z ∈ ((Finset.univ \ T).erase x).erase (D.J x), f z)
    with hE'
  have hE'0 : 0 ≤ E' := (Real.exp_pos _).le
  -- every `J`-closed `W ⊇ T ∪ {x, J x}` has `Z(W) ≤ E'`
  have hW : ∀ W : Finset Name, (∀ i ∈ W, D.J i ∈ W) → T ⊆ W → x ∈ W → D.J x ∈ W →
      D.total23 W ≤ E' := by
    intro W hWJ hTW hxW hJxW
    have hlt : (Finset.univ \ W).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff (subset_refl _) hTW, fun h => ?_⟩
      have := h (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxT⟩)
      exact (Finset.mem_sdiff.1 this).2 hxW
    refine (ih _ hlt W rfl hWJ).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hf0 z
    intro z hz
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨fun h => hz (h ▸ hJxW), fun h => hz (h ▸ hxW), fun h => hz (hTW h)⟩
  -- the sum over the complement splits off `x` and `J x`
  have hxmem : x ∈ Finset.univ \ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxT⟩
  have hJxmem : D.J x ∈ (Finset.univ \ T).erase x :=
    Finset.mem_erase.2 ⟨hJx, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hJxT⟩⟩
  have hsum : ∑ z ∈ Finset.univ \ T, f z =
      f x + (f (D.J x) + ∑ z ∈ ((Finset.univ \ T).erase x).erase (D.J x), f z) := by
    rw [Finset.add_sum_erase _ _ hJxmem, Finset.add_sum_erase _ _ hxmem]
  -- term 1: the pair `{x, J x}` is unused
  have ht1 : D.total23 (T ∪ {x, D.J x}) ≤ E' := by
    refine hW _ ?_ Finset.subset_union_left (by simp) (by simp)
    intro i hi
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with hi | rfl | rfl
    · exact Or.inl (hT i hi)
    · exact Or.inr (Or.inr rfl)
    · rw [D.J_invol]; exact Or.inr (Or.inl rfl)
  -- term 2: a one-name component at `x`
  have ht2 : D.total23 (insert x T) ≤ u x * E' := by
    have hJx2 : D.J x ∉ insert x T := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hJx, hJxT⟩
    refine (h_path (insert x T) x (Finset.mem_insert_self _ _) hJx2).trans ?_
    rw [Finset.sum_eq_zero, add_zero]
    · refine mul_le_mul_of_nonneg_left (hW _ ?_ ?_ ?_ (Finset.mem_insert_self _ _)) (hu0 x)
      · intro i hi
        simp only [Finset.mem_insert] at hi ⊢
        rcases hi with rfl | rfl | hi
        · rw [D.J_invol]; exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hT i hi))
      · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro t ht
      exfalso
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, not_or] at ht
      obtain ⟨htx, ht1, _, ht3⟩ := ht
      rcases ht1 with ht1 | ht1
      · exact htx ht1
      · exact ht3 (hT t ht1)
  -- term 3: a two-name component `{x, y}`
  have ht3 : ∀ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) ≤
      D.Kmat x y * (u x * u y + Dm x y) * E' := by
    intro y hy
    have hyT : y ∉ T := (Finset.mem_sdiff.1 hy).2
    by_cases hyx : y = x
    · subst hyx; rw [Kmat_self]; simp
    by_cases hyJ : y = D.J x
    · subst hyJ; rw [hKJ]; simp
    have hJyT : D.J y ∉ T := hJmem T hT y hyT
    have hJyx : D.J y ≠ x := fun h => hyJ (by rw [← h, D.J_invol])
    have hJyJx : D.J y ≠ D.J x := fun h => hyx (by simpa [D.J_invol] using congrArg D.J h)
    have hJy : D.J y ≠ y := D.J_ne y
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Kmat_nonneg D x y)
    have hx2 : x ∈ T ∪ {x, y} := by simp
    have hJx2 : D.J x ∉ T ∪ {x, y} := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hJxT, hJx, Ne.symm hyJ⟩
    refine (h_path (T ∪ {x, y}) x hx2 hJx2).trans ?_
    -- the second step, at `y`
    have hA : D.total23 (insert (D.J x) (T ∪ {x, y})) ≤ u y * E' := by
      have hy3 : y ∈ insert (D.J x) (T ∪ {x, y}) := by simp
      have hJy3 : D.J y ∉ insert (D.J x) (T ∪ {x, y}) := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or]
        exact ⟨hJyJx, hJyT, hJyx, hJy⟩
      refine (h_path _ y hy3 hJy3).trans ?_
      rw [Finset.sum_eq_zero, add_zero]
      · refine mul_le_mul_of_nonneg_left (hW _ ?_ ?_ ?_ ?_) (hu0 y)
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | hi | rfl | rfl
          · rw [D.J_invol]; simp
          · rw [D.J_invol]; simp
          · simp [hT i hi]
          · simp
          · simp
        · intro i hi; simp [hi]
        · simp
        · simp
      · intro t ht
        exfalso
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or] at ht
        obtain ⟨hty, ht1, ht2⟩ := ht
        rcases ht1 with rfl | ht1 | rfl | rfl
        · exact ht2.2.2.1 (D.J_invol x)
        · exact ht2.2.1 (hT t ht1)
        · exact ht2.1 rfl
        · exact hty rfl
    have hB : ∑ t ∈ ((T ∪ {x, y}).filter (fun t => D.J t ∉ T ∪ {x, y})).erase x,
        Dm x t * D.total23 ((T ∪ {x, y}) ∪ {D.J x, D.J t}) ≤ Dm x y * E' := by
      calc _ ≤ ∑ t ∈ ({y} : Finset Name), Dm x t * D.total23 ((T ∪ {x, y}) ∪ {D.J x, D.J t}) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
              mul_nonneg (hD0 _ _) (total23_nonneg D _)
            intro t ht
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, not_or] at ht ⊢
            obtain ⟨htx, ht1, ht2⟩ := ht
            rcases ht1 with ht1 | ht1 | ht1
            · exact absurd (hT t ht1) ht2.1
            · exact absurd ht1 htx
            · exact ht1
        _ = Dm x y * D.total23 ((T ∪ {x, y}) ∪ {D.J x, D.J y}) := Finset.sum_singleton _ _
        _ ≤ Dm x y * E' := by
            refine mul_le_mul_of_nonneg_left (hW _ ?_ ?_ ?_ ?_) (hD0 x y)
            · intro i hi
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hi ⊢
              rcases hi with (hi | rfl | rfl) | rfl | rfl
              · simp [hT i hi]
              · simp
              · simp
              · rw [D.J_invol]; simp
              · rw [D.J_invol]; simp
            · intro i hi; simp [hi]
            · simp
            · simp
    calc u x * D.total23 (insert (D.J x) (T ∪ {x, y})) +
          ∑ t ∈ ((T ∪ {x, y}).filter (fun t => D.J t ∉ T ∪ {x, y})).erase x,
            Dm x t * D.total23 ((T ∪ {x, y}) ∪ {D.J x, D.J t})
        ≤ u x * (u y * E') + Dm x y * E' :=
          add_le_add (mul_le_mul_of_nonneg_left hA (hu0 x)) hB
      _ = (u x * u y + Dm x y) * E' := by ring
  -- assemble the step
  have hstep := h_step T x hxT
  rw [if_neg hJxT] at hstep
  have hK : ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) ≤
      (∑ y, D.Kmat x y * (u x * u y + Dm x y)) * E' := by
    calc _ ≤ ∑ y ∈ Finset.univ \ T, D.Kmat x y * (u x * u y + Dm x y) * E' :=
          Finset.sum_le_sum ht3
      _ ≤ ∑ y, D.Kmat x y * (u x * u y + Dm x y) * E' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
            mul_nonneg (mul_nonneg (Kmat_nonneg D x y)
              (add_nonneg (mul_nonneg (hu0 x) (hu0 y)) (hD0 x y))) hE'0
      _ = (∑ y, D.Kmat x y * (u x * u y + Dm x y)) * E' := (Finset.sum_mul _ _ _).symm
  have hlin : D.total23 T ≤ (1 + f x) * E' := by
    have hg := mul_le_mul_of_nonneg_left ht2 (gVec_nonneg D x)
    rw [hf]
    nlinarith
  have hexp : (1 + f x) * E' ≤ Real.exp ((1 / 2) * ∑ z ∈ Finset.univ \ T, f z) := by
    calc (1 + f x) * E' ≤ Real.exp (f x) * E' :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (f x)]) hE'0
      _ = Real.exp (f x + (1 / 2) * ∑ z ∈ ((Finset.univ \ T).erase x).erase (D.J x), f z) := by
          rw [hE', Real.exp_add]
      _ ≤ Real.exp ((1 / 2) * ∑ z ∈ Finset.univ \ T, f z) := by
          rw [hsum]
          exact Real.exp_le_exp.2 (by linarith)
  exact hlin.trans hexp

/-- **Open names (a).** If the open set `O(T) = {t ∈ T | J t ∉ T}` lies in `S` and every `J`-closed
fixed set has `Z ≤ E`, then `Z(T) ≤ ∏_{s∈O(T)} (1 + u_s + Σ_{t∈S} Dm_{st}) · E`. -/
theorem open_bound (D : TieData Name Comp) (u : Name → ℝ) (Dm : Name → Name → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hD0 : ∀ x y, 0 ≤ Dm x y)
    (h_path : ∀ (T : Finset Name) (s : Name), s ∈ T → D.J s ∉ T →
      D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}))
    (S : Finset Name) (E : ℝ) (hE0 : 0 ≤ E)
    (hfree : ∀ T : Finset Name, (∀ i ∈ T, D.J i ∈ T) → D.total23 T ≤ E) :
    ∀ (n : ℕ) (T : Finset Name), (Finset.univ \ T).card = n →
      T.filter (fun t => D.J t ∉ T) ⊆ S →
      D.total23 T ≤ (∏ s ∈ T.filter (fun t => D.J t ∉ T), (1 + u s + ∑ t ∈ S, Dm s t)) * E := by
  have hc1 : ∀ s', 1 ≤ 1 + u s' + ∑ t ∈ S, Dm s' t := fun s' => by
    have := Finset.sum_nonneg (fun t (_ : t ∈ S) => hD0 s' t)
    linarith [hu0 s']
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hOS
  rcases (T.filter (fun t => D.J t ∉ T)).eq_empty_or_nonempty with hO | ⟨s, hs⟩
  · rw [hO, Finset.prod_empty, one_mul]
    refine hfree T fun i hi => ?_
    by_contra h
    have : i ∈ T.filter (fun t => D.J t ∉ T) := Finset.mem_filter.2 ⟨hi, h⟩
    rw [hO] at this
    exact Finset.notMem_empty _ this
  obtain ⟨hsT, hJs⟩ := Finset.mem_filter.1 hs
  set P : ℝ := ∏ s' ∈ (T.filter (fun t => D.J t ∉ T)).erase s, (1 + u s' + ∑ t ∈ S, Dm s' t)
    with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => zero_le_one.trans (hc1 i)
  -- every configuration reached from `T` by fixing `J s` (and partners of open names)
  have hsub : ∀ T' : Finset Name, T ⊆ T' → (∀ i ∈ T', i ∉ T → D.J i ∈ T) → D.J s ∈ T' →
      D.total23 T' ≤ P * E := by
    intro T' hTT' hT'T hJsT'
    have hO' : T'.filter (fun t => D.J t ∉ T') ⊆ (T.filter (fun t => D.J t ∉ T)).erase s := by
      intro t ht
      obtain ⟨htT', hJt⟩ := Finset.mem_filter.1 ht
      have htT : t ∈ T := by
        by_contra h
        exact hJt (hTT' (hT'T t htT' h))
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨htT, fun h => hJt (hTT' h)⟩⟩
      rintro rfl
      exact hJt hJsT'
    have hlt : (Finset.univ \ T').card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff (subset_refl _) hTT', fun h => ?_⟩
      have := h (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hJs⟩)
      exact (Finset.mem_sdiff.1 this).2 hJsT'
    refine (ih _ hlt T' rfl (hO'.trans ((Finset.erase_subset _ _).trans hOS))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hE0
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hO'
      (fun i _ => zero_le_one.trans (hc1 i)) (fun i _ _ => hc1 i)
  have h1 : D.total23 (insert (D.J s) T) ≤ P * E := by
    refine hsub _ (Finset.subset_insert _ _) ?_ (Finset.mem_insert_self _ _)
    intro i hi hiT
    rcases Finset.mem_insert.1 hi with rfl | h
    · rw [D.J_invol]; exact hsT
    · exact absurd h hiT
  have h2 : ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
      Dm s t * D.total23 (T ∪ {D.J s, D.J t}) ≤ (∑ t ∈ S, Dm s t) * (P * E) := by
    calc _ ≤ ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t * (P * E) := by
          refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hD0 s t)
          have htT : t ∈ T := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ht)).1
          refine hsub _ Finset.subset_union_left ?_ (by simp)
          intro i hi hiT
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with hi | rfl | rfl
          · exact absurd hi hiT
          · rw [D.J_invol]; exact hsT
          · rw [D.J_invol]; exact htT
      _ = (∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t) * (P * E) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ t ∈ S, Dm s t) * (P * E) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.erase_subset _ _).trans hOS) fun _ _ _ => hD0 _ _) (mul_nonneg hP0 hE0)
  have hPE : 0 ≤ P * E := mul_nonneg hP0 hE0
  calc D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}) := h_path T s hsT hJs
    _ ≤ u s * (P * E) + (∑ t ∈ S, Dm s t) * (P * E) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (hu0 s)) h2
    _ ≤ (1 + u s + ∑ t ∈ S, Dm s t) * (P * E) := by nlinarith
    _ = (∏ s' ∈ T.filter (fun t => D.J t ∉ T), (1 + u s' + ∑ t ∈ S, Dm s' t)) * E := by
        rw [← Finset.mul_prod_erase _ _ hs, hP]
        ring

end N_m2_peel

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

-- `h_mono`, `hu`, `hD` are part of the template signature (the supersolution inequalities are
-- consumed inside `h_path`; monotonicity is replaced by the induction hypothesis of the free part),
-- so they are kept, unused, under their template names.
set_option linter.unusedVariables false in
/-- **Node M2-PEEL** (template signature; `may_assume`: `m2_mono`, `m2_step`, `m2_path`):
`Z(S) ≤ ∏_{s∈S}(1 + u_s + Σ_{t∈S} Dm_{st}) · exp(½ Σ_x (g_x u_x + Σ_y K_{xy}(u_x u_y + Dm_{xy})))`. -/
theorem m2_peel_node
    -- may_assume: m2_mono, m2_step (same tie data)
    (h_mono : ∀ T R : Finset Name, (∀ i ∈ R, D.J i ∈ R) → Disjoint T R →
      D.total23 (T ∪ R) ≤ D.total23 T)
    (h_step : ∀ (T : Finset Name) (x : Name), x ∉ T →
      D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
        D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}))
    (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y) (hKJ : ∀ i, D.Kmat i (D.J i) = 0)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    -- may_assume: m2_path (same `u`, `Dm`)
    (h_path : ∀ (T : Finset Name) (s : Name), s ∈ T → D.J s ∉ T →
      D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}))
    (S : Finset Name) :
    D.total23 S ≤ (∏ s ∈ S, (1 + u s + ∑ t ∈ S, Dm s t)) *
      Real.exp ((1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y))) := by
  set f : Name → ℝ := fun x => D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    add_nonneg (mul_nonneg (N_m2_peel.gVec_nonneg D x) (hu0 x)) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (N_m2_peel.Kmat_nonneg D x y) (add_nonneg (mul_nonneg (hu0 x) (hu0 y)) (hD0 x y)))
  set E : ℝ := Real.exp ((1 / 2) * ∑ x, f x) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc1 : ∀ s', 1 ≤ 1 + u s' + ∑ t ∈ S, Dm s' t := fun s' => by
    have := Finset.sum_nonneg (fun t (_ : t ∈ S) => hD0 s' t)
    linarith [hu0 s']
  -- (b) the free part, for every `J`-closed fixed set
  have hfree : ∀ T : Finset Name, (∀ i ∈ T, D.J i ∈ T) → D.total23 T ≤ E := by
    intro T hT
    refine (N_m2_peel.free_bound D u Dm hu0 hD0 hKJ h_step h_path f (fun x => rfl) _ T rfl
      hT).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun x _ _ => hf0 x) (by norm_num)
  -- (a) the open names of `S`
  have hS := N_m2_peel.open_bound D u Dm hu0 hD0 h_path S E hE0 hfree _ S rfl
    (Finset.filter_subset _ _)
  -- (c) the factors at the closed names of `S` are `≥ 1`
  refine hS.trans (mul_le_mul_of_nonneg_right ?_ hE0)
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    (fun i _ => zero_le_one.trans (hc1 i)) (fun i _ _ => hc1 i)

/-- **M2-PEEL from its `may_assume` nodes.**  The frozen statement of `m2_peel`
(`SCCubeTies.lean:89`), verbatim, under the frozen statements of `m2_mono`, `m2_step` and
`m2_path` (verbatim, universally quantified, as explicit hypotheses). -/
theorem m2_peel_proof
    (m2_mono : ∀ (T R : Finset Name) (_hR : ∀ i ∈ R, D.J i ∈ R) (_hTR : Disjoint T R),
      D.total23 (T ∪ R) ≤ D.total23 T)
    (m2_step : ∀ (T : Finset Name) (x : Name) (_hx : x ∉ T),
      D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
        D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}))
    (m2_path : ∀ (u : Name → ℝ) (Dm : Name → Name → ℝ) (_hu0 : ∀ x, 0 ≤ u x)
      (_hD0 : ∀ x y, 0 ≤ Dm x y)
      (_hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
      (_hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
      (T : Finset Name) (s : Name) (_hs : s ∈ T) (_hJs : D.J s ∉ T),
      D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}))
    (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y) (hKJ : ∀ i, D.Kmat i (D.J i) = 0)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    (S : Finset Name) :
    D.total23 S ≤ (∏ s ∈ S, (1 + u s + ∑ t ∈ S, Dm s t)) *
      Real.exp ((1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y))) :=
  D.m2_peel_node m2_mono m2_step u Dm hu0 hD0 hKJ hu hD
    (m2_path u Dm hu0 hD0 hu hD) S

end TieData

end CritFPTAS.SCCube
