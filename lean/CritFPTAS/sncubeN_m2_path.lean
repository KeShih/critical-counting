import CritFPTAS.SCCubeDefsTies

/-!
# sncube node M2-PATH (`TieData.m2_path`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 13, hint §10.3.13.
Frozen statement: `SCCubeTies.lean:72` (`CritFPTAS.SCCube.TieData.m2_path`).
`may_assume`: `m2_mono`, `m2_step` (enter only as the explicit hypotheses `h_mono`, `h_step` of the
template signature, instances of their frozen statements for the same tie data).

Source (`proof/ties.md` §1): "Any remaining path leaves a name in `S` and terminates at class 2 or
at another name in `S`. Put `u = Σ_{l≥0} J(KJ)^l g`, `D = Σ_{l≥0} J(KJ)^l`."

Proof (`Z = total23`, `O(T) = {t ∈ T | J t ∉ T}`, `A = T ∪ {J s}`, `B_t = T ∪ {J s, J t}`).
Strong induction on `|univ ∖ T|`, generalizing `T` and `s`.  `h_step` at `x = J s` (its first term
is `0` since `J (J s) = s ∈ T`):
`Z(T) ≤ g_{Js} Z(A) + Σ_{y ∉ T} K_{Js,y} Z(T ∪ {Js, y})`.  For each `y ∉ T`:
* `y = J s`: `K_{Js,Js} = 0` (the `Kmat` filter requires `i ≠ j`);
* `J y ∈ T`: `t₀ := J y` lies in `O(T) ∖ {s}` and `T ∪ {Js, y} = B_{t₀}`;
* `J y ∉ T`: the induction hypothesis at `T' = T ∪ {Js, y}`, `s' = y`
  (`O(T') ∖ {y} = O(T) ∖ {s}`, `N_m2_path.open_erase_eq`), then `h_mono` with `R = {y, J y}`
  carries `Z(T' ∪ {Jy}) ≤ Z(A)` and `Z(T' ∪ {Jy, Jt}) ≤ Z(B_t)`.
Hence `K_{Js,y} Z(T ∪ {Js,y}) ≤ K_{Js,y} u_y Z(A) + Σ_{t∈O(T)∖{s}} (K_{Js,y} Dm_{yt} + [y = Jt] K_{Js,y}) Z(B_t)`
(`N_m2_path.term_le`); summing over `y ∉ T` and using `hu`, `hD` (all of `K`, `g`, `u`, `Dm`, `Z`
are nonnegative) gives the claim.

Reused (Mathlib): `Nat.strong_induction_on`, `Finset.card_lt_card`, `Finset.sdiff_subset_sdiff`,
`Finset.sum_le_sum`, `Finset.single_le_sum`, `Finset.sum_le_univ_sum_of_nonneg`,
`Finset.sum_ite_eq'`, `Finset.sum_add_distrib`, `Finset.sum_mul`, `Finset.mul_sum`,
`Finset.sum_comm`, `Finset.disjoint_insert_right`, `Finset.disjoint_singleton_right`.
Reused (bundle, `SCCubeDefsTies`): `TieData.total23`, `TieData.gVec`, `TieData.Kmat`,
`TieData.J_invol`, `TieData.J_ne`, `TieData.w_nonneg`.

Helpers live in `CritFPTAS.SCCube.N_m2_path`.  The node theorem `m2_path_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`), and `m2_path_proof` is the
implication from the frozen statements of `m2_mono`, `m2_step` (explicit hypotheses, verbatim) to
the frozen statement of `m2_path` (verbatim).
-/

namespace CritFPTAS.SCCube

open Finset

-- The skeleton's `variable` lines carry instances that some helpers do not use.
set_option linter.unusedSectionVars false

namespace N_m2_path

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

theorem J_inj {a b : Name} (h : D.J a = D.J b) : a = b := by
  have := congrArg D.J h
  rwa [D.J_invol, D.J_invol] at this

theorem Kmat_nonneg (i j : Name) : 0 ≤ D.Kmat i j := by
  unfold TieData.Kmat
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

theorem gVec_nonneg (i : Name) : 0 ≤ D.gVec i := by
  unfold TieData.gVec
  exact Finset.sum_nonneg fun c _ => D.w_nonneg c

theorem total23_nonneg (S : Finset Name) : 0 ≤ D.total23 S := by
  unfold TieData.total23
  exact Finset.sum_nonneg fun Sel _ => Finset.prod_nonneg fun c _ => D.w_nonneg c

/-- `K_{ii} = 0`: the `Kmat` filter requires `i ≠ j`. -/
theorem Kmat_self (i : Name) : D.Kmat i i = 0 := by
  unfold TieData.Kmat
  simp

/-- The pair `{y, J y}` is closed under `J`. -/
theorem pair_closed (y : Name) :
    ∀ i ∈ ({y, D.J y} : Finset Name), D.J i ∈ ({y, D.J y} : Finset Name) := by
  intro i hi
  rw [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h | h
  · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [h, D.J_invol]; exact Finset.mem_insert_self _ _

/-- The open names of `T' = T ∪ {J s, y}` other than `y` are those of `T` other than `s`. -/
theorem open_erase_eq (T : Finset Name) (s y : Name) (hs : s ∈ T) (hy : y ∉ T)
    (hJy : D.J y ∉ T) :
    ((T ∪ {D.J s, y}).filter (fun t => D.J t ∉ T ∪ {D.J s, y})).erase y =
      (T.filter (fun t => D.J t ∉ T)).erase s := by
  ext t
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨hty, htT, hJtT, hJts, _⟩
    refine ⟨fun h => hJts (congrArg D.J h), ?_, hJtT⟩
    rcases htT with h | h | h
    · exact h
    · exact (hJtT (by rw [h, D.J_invol]; exact hs)).elim
    · exact (hty h).elim
  · rintro ⟨hts, htT, hJtT⟩
    refine ⟨fun h => hy (by rw [← h]; exact htT), Or.inl htT, hJtT,
      fun h => hts (J_inj D h), fun h => hJy ?_⟩
    rw [← h, D.J_invol]
    exact htT

/-- The induction hypothesis at `T' = T ∪ {J s, y}`, `s' = y`, transported back to `T` by
`h_mono` with `R = {y, J y}`. -/
theorem enlarged_bound
    (h_mono : ∀ T R : Finset Name, (∀ i ∈ R, D.J i ∈ R) → Disjoint T R →
      D.total23 (T ∪ R) ≤ D.total23 T)
    (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hD0 : ∀ x y, 0 ≤ Dm x y)
    (T : Finset Name) (s y : Name) (hs : s ∈ T) (hy : y ∉ T) (hJy : D.J y ∉ T)
    (hyJs : y ≠ D.J s)
    (H : D.total23 (T ∪ {D.J s, y}) ≤ u y * D.total23 (insert (D.J y) (T ∪ {D.J s, y})) +
      ∑ t ∈ ((T ∪ {D.J s, y}).filter (fun t => D.J t ∉ T ∪ {D.J s, y})).erase y,
        Dm y t * D.total23 ((T ∪ {D.J s, y}) ∪ {D.J y, D.J t})) :
    D.total23 (T ∪ {D.J s, y}) ≤ u y * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
        Dm y t * D.total23 (T ∪ {D.J s, D.J t}) := by
  rw [open_erase_eq D T s y hs hy hJy] at H
  have hJyJs : D.J y ≠ D.J s := fun h => hy (by rw [J_inj D h]; exact hs)
  have hA : D.total23 (insert (D.J y) (T ∪ {D.J s, y})) ≤ D.total23 (insert (D.J s) T) := by
    have e : insert (D.J y) (T ∪ {D.J s, y}) = insert (D.J s) T ∪ {y, D.J y} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    rw [e]
    refine h_mono _ _ (pair_closed D y) ?_
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, not_or]
    exact ⟨⟨hyJs, hy⟩, ⟨hJyJs, hJy⟩⟩
  have hB : ∀ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
      D.total23 ((T ∪ {D.J s, y}) ∪ {D.J y, D.J t}) ≤ D.total23 (T ∪ {D.J s, D.J t}) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ht)).1
    have e : (T ∪ {D.J s, y}) ∪ {D.J y, D.J t} = (T ∪ {D.J s, D.J t}) ∪ {y, D.J y} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    rw [e]
    refine h_mono _ _ (pair_closed D y) ?_
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨hy, hyJs, fun h => hJy ?_⟩, ⟨hJy, hJyJs, fun h => hy ?_⟩⟩
    · rw [h, D.J_invol]; exact htT
    · rw [J_inj D h]; exact htT
  calc D.total23 (T ∪ {D.J s, y})
      ≤ u y * D.total23 (insert (D.J y) (T ∪ {D.J s, y})) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm y t * D.total23 ((T ∪ {D.J s, y}) ∪ {D.J y, D.J t}) := H
    _ ≤ u y * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm y t * D.total23 (T ∪ {D.J s, D.J t}) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (hu0 y))
          (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hB t ht) (hD0 y t))

/-- The per-`y` bound: the component `{J s, y}` removed by `h_step` either has weight `0`
(`y = J s`), closes the path at the open name `J y` (`J y ∈ T`), or continues it (`J y ∉ T`,
`hcont`). -/
theorem term_le (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y) (T : Finset Name) (s : Name)
    (hcont : ∀ y, y ∉ T → D.J y ∉ T → y ≠ D.J s →
      D.total23 (T ∪ {D.J s, y}) ≤ u y * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm y t * D.total23 (T ∪ {D.J s, D.J t}))
    (y : Name) (hy : y ∉ T) :
    D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y}) ≤
      D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
        (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
          D.total23 (T ∪ {D.J s, D.J t}) := by
  have hK := Kmat_nonneg D (D.J s) y
  have hterm : ∀ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
      0 ≤ (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
        D.total23 (T ∪ {D.J s, D.J t}) := by
    intro t _
    refine mul_nonneg (add_nonneg (mul_nonneg hK (hD0 y t)) ?_) (total23_nonneg D _)
    split_ifs
    · exact hK
    · exact le_rfl
  have hfirst : 0 ≤ D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) :=
    mul_nonneg (mul_nonneg hK (hu0 y)) (total23_nonneg D _)
  by_cases hyJs : y = D.J s
  · -- the component `{J s, J s}` does not exist: `K_{Js,Js} = 0`
    have hK0 : D.Kmat (D.J s) y = 0 := by rw [hyJs]; exact Kmat_self D _
    have h0 : D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y}) = 0 := by rw [hK0, zero_mul]
    rw [h0]
    exact add_nonneg hfirst (Finset.sum_nonneg hterm)
  by_cases hJy : D.J y ∈ T
  · -- the path closes at the open name `t₀ = J y`
    have ht0 : D.J y ∈ (T.filter (fun t => D.J t ∉ T)).erase s := by
      rw [Finset.mem_erase, Finset.mem_filter, D.J_invol]
      exact ⟨fun h => hyJs (by rw [← h, D.J_invol]), hJy, hy⟩
    have hsingle : (D.Kmat (D.J s) y * Dm y (D.J y) +
        if y = D.J (D.J y) then D.Kmat (D.J s) y else 0) *
          D.total23 (T ∪ {D.J s, D.J (D.J y)}) ≤
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
            D.total23 (T ∪ {D.J s, D.J t}) :=
      Finset.single_le_sum hterm ht0
    have heq : (D.Kmat (D.J s) y * Dm y (D.J y) +
        if y = D.J (D.J y) then D.Kmat (D.J s) y else 0) *
          D.total23 (T ∪ {D.J s, D.J (D.J y)}) =
        D.Kmat (D.J s) y * Dm y (D.J y) * D.total23 (T ∪ {D.J s, y}) +
          D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y}) := by
      rw [D.J_invol, if_pos rfl]
      ring
    have hDZ : 0 ≤ D.Kmat (D.J s) y * Dm y (D.J y) * D.total23 (T ∪ {D.J s, y}) :=
      mul_nonneg (mul_nonneg hK (hD0 y _)) (total23_nonneg D _)
    linarith
  · -- the path continues from `y`
    have hc := hcont y hy hJy hyJs
    calc D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y})
        ≤ D.Kmat (D.J s) y * (u y * D.total23 (insert (D.J s) T) +
          ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
            Dm y t * D.total23 (T ∪ {D.J s, D.J t})) := mul_le_mul_of_nonneg_left hc hK
      _ = D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
          ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
            D.Kmat (D.J s) y * Dm y t * D.total23 (T ∪ {D.J s, D.J t}) := by
          rw [mul_add, Finset.mul_sum, ← mul_assoc]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
          ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
            (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
              D.total23 (T ∪ {D.J s, D.J t}) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun t _ => ?_)
          refine mul_le_mul_of_nonneg_right ?_ (total23_nonneg D _)
          have : 0 ≤ (if y = D.J t then D.Kmat (D.J s) y else 0) := by
            split_ifs
            · exact hK
            · exact le_rfl
          linarith

end N_m2_path

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

/-- **Node M2-PATH** (template signature): for nonnegative supersolutions `u ≥ Jg + JKu`,
`Dm ≥ JKJ + JK·Dm` and an open fixed name `s` (`s ∈ T`, `J s ∉ T`),
`Z(T) ≤ u_s Z(T ∪ {Js}) + Σ_{t ∈ T open, t ≠ s} Dm_{st} Z(T ∪ {Js, Jt})`, from M2-MONO and M2-STEP. -/
theorem m2_path_node
    -- may_assume: m2_mono, m2_step (same tie data)
    (h_mono : ∀ T R : Finset Name, (∀ i ∈ R, D.J i ∈ R) → Disjoint T R →
      D.total23 (T ∪ R) ≤ D.total23 T)
    (h_step : ∀ (T : Finset Name) (x : Name), x ∉ T →
      D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
        D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}))
    (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    (T : Finset Name) (s : Name) (hs : s ∈ T) (hJs : D.J s ∉ T) :
    D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t * D.total23 (T ∪ {D.J s, D.J t}) := by
  suffices H : ∀ n : ℕ, ∀ T : Finset Name, (Finset.univ \ T).card = n → ∀ s, s ∈ T → D.J s ∉ T →
      D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm s t * D.total23 (T ∪ {D.J s, D.J t}) from
    H _ T rfl s hs hJs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn s hs hJs
  -- the induction hypothesis at `T ∪ {J s, y}`, `s' = y`, transported back to `T`
  have hcont : ∀ y, y ∉ T → D.J y ∉ T → y ≠ D.J s →
      D.total23 (T ∪ {D.J s, y}) ≤ u y * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          Dm y t * D.total23 (T ∪ {D.J s, D.J t}) := by
    intro y hy hJy hyJs
    have hlt : (Finset.univ \ (T ∪ {D.J s, y})).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff (subset_refl _)
        Finset.subset_union_left, fun h => ?_⟩
      have hmem := h (Finset.mem_sdiff.2 ⟨Finset.mem_univ (D.J s), hJs⟩)
      simp at hmem
    have hyT' : y ∈ T ∪ {D.J s, y} := by simp
    have hJyT' : D.J y ∉ T ∪ {D.J s, y} := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hJy, fun h => hy (by rw [N_m2_path.J_inj D h]; exact hs), D.J_ne y⟩
    exact N_m2_path.enlarged_bound D h_mono u Dm hu0 hD0 T s y hs hy hJy hyJs
      (ih _ hlt (T ∪ {D.J s, y}) rfl y hyT' hJyT')
  -- remove the component through `J s` (`h_step`; the first term vanishes since `J (J s) ∈ T`)
  have hst := h_step T (D.J s) hJs
  rw [if_pos (by rw [D.J_invol]; exact hs), zero_add] at hst
  -- the per-`y` bounds
  have hy_le : ∀ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y}) ≤
      D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
        (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
          D.total23 (T ∪ {D.J s, D.J t}) := fun y hy =>
    N_m2_path.term_le D u Dm hu0 hD0 T s hcont y (Finset.mem_sdiff.1 hy).2
  -- regroup the sum over `y`
  have hregroup : ∑ y ∈ Finset.univ \ T,
      (D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
            D.total23 (T ∪ {D.J s, D.J t})) =
      (∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * u y) * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          (∑ y ∈ Finset.univ \ T,
            (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0)) *
            D.total23 (T ∪ {D.J s, D.J t}) := by
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
  -- the coefficient bounds from the supersolution inequalities
  have hcoefA : D.gVec (D.J s) + ∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * u y ≤ u s := by
    have h1 : ∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * u y ≤ ∑ y, D.Kmat (D.J s) y * u y :=
      Finset.sum_le_univ_sum_of_nonneg fun y =>
        mul_nonneg (N_m2_path.Kmat_nonneg D _ _) (hu0 y)
    linarith [hu s]
  have hcoefB : ∀ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
      ∑ y ∈ Finset.univ \ T,
        (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) ≤ Dm s t := by
    intro t ht
    have hJt : D.J t ∈ Finset.univ \ T :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase ht)).2⟩
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hJt]
    have h1 : ∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * Dm y t ≤
        ∑ y, D.Kmat (D.J s) y * Dm y t :=
      Finset.sum_le_univ_sum_of_nonneg fun y =>
        mul_nonneg (N_m2_path.Kmat_nonneg D _ _) (hD0 y t)
    linarith [hD s t]
  calc D.total23 T
      ≤ D.gVec (D.J s) * D.total23 (insert (D.J s) T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * D.total23 (T ∪ {D.J s, y}) := hst
    _ ≤ D.gVec (D.J s) * D.total23 (insert (D.J s) T) +
        ∑ y ∈ Finset.univ \ T,
          (D.Kmat (D.J s) y * u y * D.total23 (insert (D.J s) T) +
            ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
              (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0) *
                D.total23 (T ∪ {D.J s, D.J t})) :=
        add_le_add le_rfl (Finset.sum_le_sum hy_le)
    _ = (D.gVec (D.J s) + ∑ y ∈ Finset.univ \ T, D.Kmat (D.J s) y * u y) *
          D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s,
          (∑ y ∈ Finset.univ \ T,
            (D.Kmat (D.J s) y * Dm y t + if y = D.J t then D.Kmat (D.J s) y else 0)) *
            D.total23 (T ∪ {D.J s, D.J t}) := by
        rw [hregroup, add_mul, add_assoc]
    _ ≤ u s * D.total23 (insert (D.J s) T) +
        ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t * D.total23 (T ∪ {D.J s, D.J t}) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoefA (N_m2_path.total23_nonneg D _))
          (Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_right (hcoefB t ht) (N_m2_path.total23_nonneg D _))

-- The binder names `hR`, `hTR`, `hx` are kept so that the hypotheses are verbatim copies of the
-- frozen statements of `m2_mono`, `m2_step`.
set_option linter.unusedVariables false in
/-- The frozen statement of `TieData.m2_path` (`SCCubeTies.lean:72`), verbatim, as an implication
from the frozen statements of its `may_assume` nodes `m2_mono` (`SCCubeTies.lean:51`) and
`m2_step` (`SCCubeTies.lean:61`), each stated verbatim as an explicit hypothesis. -/
theorem m2_path_proof
    (m2_mono : ∀ (T R : Finset Name) (hR : ∀ i ∈ R, D.J i ∈ R) (hTR : Disjoint T R),
      D.total23 (T ∪ R) ≤ D.total23 T)
    (m2_step : ∀ (T : Finset Name) (x : Name) (hx : x ∉ T),
      D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
        D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}))
    (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    (T : Finset Name) (s : Name) (hs : s ∈ T) (hJs : D.J s ∉ T) :
    D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t * D.total23 (T ∪ {D.J s, D.J t}) :=
  D.m2_path_node m2_mono m2_step u Dm hu0 hD0 hu hD T s hs hJs

end TieData

end CritFPTAS.SCCube
