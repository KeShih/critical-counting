import CritFPTAS.ScaleL2Ball

/-!
# Lemma 2 (round 6): the clean endpoints (L2-ENDPT, occupancy)

* `l2_endpoint_occ`: at a row at the root `z` of the tree of `b`, entered from the depth-one vertex
  `[b, i₀]`, with the other `d-1` subtrees of `z` present to depth `K`, the occupancy is at most
  `λX/(1+λX)` with `X = (q+δ)^{d-1}`, `δ = C/√(K+1)` (`near_fixed_point` on the side children,
  which are `FullR K` by `l2_down_full`);
* `l2_atW_zero`: from a vertex `Far (m+1)` the walk cannot be at `z` after `m` moves;
* `l2_atW_route`: along the inward route of an entry path `b :: p₀`, the value of being at `z`
  after the remaining moves is controlled by the terminal value at the endpoint;
* `l2_endpt_proof`: **L2-ENDPT** (`l2_endpt` in `ScaleL2Geo`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The side subtrees of the root `z` of `b`, other than the one of `[b, i₀]`, are present to
depth `K` (relative to the depth-one vertices). -/
def SidePres (st : WalkState V) (b i₀ : Fin d) (K : ℕ) (R : Finset V) : Prop :=
  ∀ i, i ≠ i₀ → ∀ p' : List (Fin d), p'.length ≤ K → ∀ x, P.Xat st (b :: i :: p') x → x ∈ R

theorem l2_endpoint_occ (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b i₀ : Fin d}
    {K : ℕ} (hKn : K + 2 ≤ n) {C : ℝ}
    (hC : ∀ (N : ℕ) (T : DeletionTree d N) (t : ℕ) (w : Word d t), T.live w →
      ∀ R : ℕ, T.FullR R w → |T.z w - qd d| ≤ C / Real.sqrt (R + 1))
    {t' : ℕ} (w' : Word d t') (st' : WalkState V) (hr : P.run w' = some st')
    (hz : P.Xat st [b] st'.cur) {y : V} (hy : st'.pred = some y) (hyX : P.Xat st [b, i₀] y)
    (hpres : P.SidePres st b i₀ K st'.R) :
    (P.toTree hd).occ w' ≤
      lamc d * (qd d + max C 0 / Real.sqrt (K + 1)) ^ (d - 1) /
        (1 + lamc d * (qd d + max C 0 / Real.sqrt (K + 1)) ^ (d - 1)) := by
  classical
  set T := P.toTree hd with hT
  set δ : ℝ := max C 0 / Real.sqrt (K + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have I := P.run_inv w' st' hr
  have hw' : P.live w' := (P.en_live_iff w').2 ⟨st', hr⟩
  have hv : P.Xat st ([b] : List (Fin d)).dropLast st.cur := by simp [P.en_Xat_nil]
  -- the side children are covered by slots of `(z, y)`
  have : Nonempty V := ⟨st.cur⟩
  have hex : ∀ i : Fin d, i ≠ i₀ → ∃ j x, P.slots st'.cur st'.pred j = some x ∧
      P.Xat st [b, i] x := by
    intro i hii
    obtain ⟨x', hsl, hX', hx'R⟩ := P.l2_child_slot hb (List.cons_ne_nil b []) (by simp; omega) hz hv i
    have hadj : P.G.Adj st'.cur x' := (P.slot_adj _ _ _ _ hsl).1
    have hxy : st'.pred ≠ some x' := by
      rw [hy]; intro h; cases h
      have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hyX hX'
      simp at this; exact hii this.symm
    obtain ⟨j, hj⟩ := P.slot_cover st'.cur st'.pred x' (hb.sub hx'R) hadj hxy (fun h => I.root h) I.adj
    exact ⟨j, x', hj, hX'⟩
  choose! f c hfc using hex
  set Iset := (univ : Finset (Fin d)).erase i₀ with hIset
  have hmem : ∀ i, i ∈ Iset → i ≠ i₀ := fun i hi => (Finset.mem_erase.1 hi).1
  have hinj : Set.InjOn f Iset := by
    intro i hi i' hi' hii
    have h1 := (hfc i (hmem i hi)).1
    have h2 := (hfc i' (hmem i' hi')).1
    rw [hii, h2] at h1
    have hcc := Option.some.inj h1
    have h3 := (hfc i (hmem i hi)).2
    rw [← hcc] at h3
    have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) h3 (hfc i' (hmem i' hi')).2
    simpa using this
  set J := Iset.image f with hJ
  have hJcard : J.card = d - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  -- the children selected through `J` are live and close to `q`
  have hchild : ∀ j ∈ J, T.zc w' 1 j ≤ qd d + δ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have hii : i ≠ i₀ := hmem i hi
    obtain ⟨hsl, hX⟩ := hfc i hii
    have hcR : c i ∈ st'.R := hpres i hii [] (by simp) _ hX
    set st'' : WalkState V := ⟨(st'.R.erase st'.cur) \ P.earlier st' 1 (f i), c i, some st'.cur⟩
    have hstep : P.step st' (1, f i) = some st'' := by
      unfold step; simp only [Equiv.Perm.one_apply]; rw [hsl]; simp [hcR, st'']
    have hrun : P.run (ext w' (1, f i)) = some st'' := by rw [P.run_ext, hr]; exact hstep
    have hlive : T.live (ext w' (1, f i)) := (P.en_live_iff _).2 ⟨_, hrun⟩
    have hfull : T.FullR K (ext w' (1, f i)) := by
      refine P.l2_down_full hd hb K [b, i] (by simp) (by simp; omega) (ext w' (1, f i)) st'' hrun hX
        ⟨st'.cur, rfl, by simpa using hz⟩ ?_
      intro p' hp' x hx
      have hx₀ : x ∈ st'.R := hpres i hii p' hp' x (by simpa using hx)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hx₀⟩, fun hE => ?_⟩
      · exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp) hx hz
      · obtain ⟨m, hm, hmx⟩ := P.mem_earlier.1 hE
        simp only [Equiv.Perm.one_apply] at hmx
        have hxS : x ∈ P.S := I.sub hx₀
        have hadj : P.G.Adj st'.cur x := (P.slot_adj _ _ _ _ hmx).1
        have hxv : x ≠ st.cur := by
          intro h; subst h
          exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp) (by simp) hx
            ((P.en_Xat_nil st _).2 rfl) rfl
        rcases P.en_nbr hb (List.cons_ne_nil b []) (by simp; omega) hz hxS hadj with h | ⟨i', h⟩
        · simp only [List.dropLast_singleton] at h
          exact hxv ((P.en_Xat_nil st x).1 h)
        · have h3 := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx h
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
          obtain ⟨-, rfl, hp'0⟩ := h3
          subst hp'0
          have hxc : x = c i := P.en_Xat_unique st (by simpa using hx) hX
          subst hxc
          have := P.slot_inj _ _ _ _ _ hmx hsl
          exact absurd this (ne_of_lt hm)
    have hzc : T.zc w' 1 (f i) = T.z (ext w' (1, f i)) := by
      unfold DeletionTree.zc; exact if_pos hlive
    rw [hzc]
    have h1 := hC _ T _ _ hlive K hfull
    have h2 : C / Real.sqrt (K + 1) ≤ δ :=
      div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    linarith [(abs_le.1 (le_trans h1 h2)).2]
  -- the recurrence at the endpoint
  have hrec := T.recurrence w' hw' 1
  have hzpos := T.z_pos w' hw'
  set Pz := ∏ j : Fin d, T.zc w' 1 j with hPz
  have hprod : ∏ j : Fin d, ((if T.live (ext w' (1, j)) then T.z (ext w' (1, j)) else 1) / qd d) =
      Pz / qd d ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [hprod] at hrec
  have hlam : 1 / ((d : ℝ) * qd d) * (Pz / qd d ^ d) = lamc d * Pz := by
    rw [lamc_eq hd]; field_simp; ring
  rw [hlam] at hrec
  have hP0 : 0 ≤ Pz := Finset.prod_nonneg fun j _ => (T.zc_pos w' 1 j).le
  have hPle : Pz ≤ (qd d + δ) ^ (d - 1) := by
    have h1 : Pz = (∏ j ∈ J, T.zc w' 1 j) * ∏ j ∈ univ \ J, T.zc w' 1 j := by
      rw [hPz, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (Finset.subset_univ _)]
    have h2 : ∏ j ∈ univ \ J, T.zc w' 1 j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (T.zc_pos w' 1 j).le) (fun j _ => T.zc_le_one w' 1 j)
    have h3 : ∏ j ∈ J, T.zc w' 1 j ≤ (qd d + δ) ^ J.card :=
      le_trans (Finset.prod_le_prod₀ (fun j _ => (T.zc_pos w' 1 j).le) (fun j hj => hchild j hj))
        (le_of_eq (Finset.prod_const _))
    have h4 : 0 ≤ ∏ j ∈ J, T.zc w' 1 j := Finset.prod_nonneg fun j _ => (T.zc_pos w' 1 j).le
    rw [h1, ← hJcard]
    calc (∏ j ∈ J, T.zc w' 1 j) * ∏ j ∈ univ \ J, T.zc w' 1 j ≤ (∏ j ∈ J, T.zc w' 1 j) * 1 :=
          mul_le_mul_of_nonneg_left h2 h4
      _ ≤ _ := by rw [mul_one]; exact h3
  have hzeq : T.z w' = 1 / (1 + lamc d * Pz) := by
    have h1 : 0 < 1 + lamc d * Pz := by positivity
    field_simp
    have : T.z w' * (1 / T.z w') = 1 := by field_simp
    rw [hrec] at this
    linarith
  show 1 - T.z w' ≤ _
  rw [hzeq]
  set X := (qd d + δ) ^ (d - 1)
  have hX0 : 0 ≤ X := by positivity
  have h1 : 0 < 1 + lamc d * Pz := by positivity
  have h2 : 0 < 1 + lamc d * X := by positivity
  have : 1 - 1 / (1 + lamc d * Pz) = lamc d * Pz / (1 + lamc d * Pz) := by field_simp; ring
  rw [this, div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_left hPle hl.le]

/-! ## Exact-time values along the inward route -/

theorem l2_atW_zero {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V} {n : ℕ}
    (hb : P.Ball st n) {b : Fin d} {z : V} (hz : P.InTree st b 0 z) (F : Fn d) :
    ∀ (m : ℕ), m + 1 ≤ n → ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V),
      P.run w' = some st' → st.cur ∉ st'.R → P.Far st b (m + 1) st'.cur →
        P.atW g {z} F m t' w' = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ t' w' st' hr _ hfar
    have hzc : st'.cur ≠ z := fun h => hfar 0 (by omega) (h ▸ hz)
    simp [atW, hr, hzc]
  | succ m ih =>
    intro hm t' w' st' hr hv hfar
    have I := P.run_inv w' st' hr
    simp only [atW, hr]
    have e : ∀ ℓ, g t' w' ℓ * P.atW g {z} F m (t' + 1) (ext w' ℓ) = 0 := by
      intro ℓ
      by_cases hl : P.live (ext w' ℓ)
      · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hr] at hst''; exact hst''
        obtain ⟨u, hu, -, rfl⟩ := P.step_eq_some hstep
        have hcv : st'.cur ≠ st.cur := fun h => hv (h ▸ I.cur_mem)
        have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
          hv (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
        rw [ih (by omega) (t' + 1) (ext w' ℓ) _ hst'' hv'
          (P.l2_far_step hb (by omega) hfar (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1), mul_zero]
      · rw [P.atW_dead _ _ _ m _ hl, mul_zero]
    simp only [e]
    unfold avgL; simp

theorem l2_side_ne {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b i i₀ : Fin d} (hi : i ≠ i₀)
    {p' r : List (Fin d)} (h1 : p'.length + 2 ≤ n) (h2 : r.length + 2 ≤ n) {x y : V}
    (hx : P.Xat st (b :: i :: p') x) (hy : P.Xat st (b :: i₀ :: r) y) : x ≠ y := by
  rintro rfl
  have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx hy
  simp only [List.cons.injEq] at this
  exact hi this.2.1

/-- Moves from inside the subtree of `[b, i₀]` keep the other side subtrees. -/
theorem l2_sidePres_step {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b i₀ : Fin d} {K : ℕ}
    (hKn : K + 2 ≤ n) {r : List (Fin d)} (hr : r.length + 3 ≤ n) {t' : ℕ} {w' : Word d t'}
    {st' st'' : WalkState V} (hrun : P.run w' = some st') (hcur : P.Xat st (b :: i₀ :: r) st'.cur)
    {ℓ : Letter d} (hstep : P.step st' ℓ = some st'') (hpres : P.SidePres st b i₀ K st'.R) :
    P.SidePres st b i₀ K st''.R := by
  have I := P.run_inv w' st' hrun
  obtain ⟨u, hu, -, rfl⟩ := P.step_eq_some hstep
  intro i hi p' hp' x hx
  have hx₀ := hpres i hi p' hp' x hx
  refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨P.l2_side_ne hb hi (by omega) (by omega) hx hcur,
    hx₀⟩, fun hE => ?_⟩
  obtain ⟨m, -, hmx⟩ := P.mem_earlier.1 hE
  have hadj : P.G.Adj st'.cur x := (P.slot_adj _ _ _ _ hmx).1
  rcases P.en_nbr hb (List.cons_ne_nil _ _) (by simp; omega) hcur (I.sub hx₀) hadj with h | ⟨i', h⟩
  · by_cases hr0 : r = []
    · subst hr0
      simp only [List.dropLast_cons_cons, List.dropLast_singleton] at h
      exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp) hx h rfl
    · rw [List.dropLast_cons_cons, List.dropLast_cons_of_ne_nil hr0] at h
      exact P.l2_side_ne hb hi (by omega) (by simp; omega) hx h rfl
  · exact P.l2_side_ne hb hi (r := r ++ [i']) (by omega) (by simp; omega) hx (by simpa using h) rfl

theorem l2_dropLast_take {α : Type*} (l : List α) (m : ℕ) (h : m + 1 ≤ l.length) :
    (l.take (m + 1)).dropLast = l.take m := by
  rw [List.dropLast_eq_take, List.length_take, List.take_take, Nat.min_eq_left h]
  congr 1; omega

/-- **The inward route.** Along the route of the entry path `b :: i₀ :: p₁`, the value of being at
the root `z` after the remaining moves is controlled by the terminal value at the endpoint. -/
theorem l2_atW_route (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) {b i₀ : Fin d} (p₁ : List (Fin d)) {B : ℕ}
    (hp₁ : p₁.length + 1 = B) (hBn : B + 2 ≤ n) {z : V} (hz : P.Xat st [b] z) (F : Fn d) (Kc : ℝ)
    (hF : ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V) (y : V), P.run w' = some st' →
      st'.cur = z → st'.pred = some y → P.Xat st [b, i₀] y → P.SidePres st b i₀ (B - 2) st'.R →
        F t' w' ≤ Kc) :
    ∀ (m : ℕ), m ≤ B → ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V), P.run w' = some st' →
      P.Xat st (b :: (i₀ :: p₁).take m) st'.cur →
      (m < B → ∃ y, st'.pred = some y ∧ P.Xat st (b :: (i₀ :: p₁).take (m + 1)) y) →
      P.SidePres st b i₀ (B - 2) st'.R → st.cur ∉ st'.R →
        P.atW g {z} F m t' w' ≤ Kc * P.atW g {z} (fun _ _ => 1) m t' w' := by
  classical
  have hzT : P.InTree st b 0 z := ⟨[], rfl, hz⟩
  intro m
  induction m with
  | zero =>
    intro _ t' w' st' hr hcur hpred hpres _
    simp only [List.take_zero] at hcur
    have hzc : st'.cur = z := P.en_Xat_unique st hcur hz
    obtain ⟨y, hy, hyX⟩ := hpred (by omega)
    simp only [atW, hr, Set.mem_singleton_iff, if_pos hzc, mul_one]
    exact hF t' w' st' y hr hzc hy (by simpa using hyX) hpres
  | succ m ih =>
    intro hm t' w' st' hr hcur hpred hpres hv
    have I := P.run_inv w' st' hr
    simp only [atW, hr]
    rw [← am_avgL_smul]
    refine am_avgL_mono fun ℓ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
    by_cases hl : P.live (ext w' ℓ)
    · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hr] at hst''; exact hst''
      have hpres'' := P.l2_sidePres_step hb (K := B - 2) (by omega) (r := p₁.take m)
        (by simp; omega) hr (by simpa using hcur) hstep hpres
      obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
      have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
        hv (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
      have hcv : st'.cur ≠ st.cur := fun h => hv (h ▸ I.cur_mem)
      have huS : u ∈ P.S := I.sub huR
      have hadj : P.G.Adj st'.cur u := (P.slot_adj _ _ _ _ hu).1
      have hlen : ((i₀ :: p₁).take (m + 1)).length = m + 1 := by simp; omega
      rcases P.en_nbr hb (List.cons_ne_nil _ _) (by simp; omega) hcur huS hadj with h | ⟨i', h⟩
      · -- the inward move
        have hdl : (b :: (i₀ :: p₁).take (m + 1)).dropLast = b :: (i₀ :: p₁).take m := by
          rw [List.dropLast_cons_of_ne_nil (by simp), l2_dropLast_take _ _ (by simp; omega)]
        rw [hdl] at h
        exact ih (by omega) (t' + 1) (ext w' ℓ) _ hst'' h
          (fun _ => ⟨st'.cur, rfl, hcur⟩) hpres'' hv'
      · -- an outward move: the root cannot be reached in time
        have hfar : P.Far st b (m + 1) u := by
          intro k hk ⟨p, hp, hX⟩
          have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hX h
          have := congrArg List.length this
          simp at this; omega
        rw [P.l2_atW_zero hg hb ⟨[], rfl, hz⟩ F m (by omega) _ _ _ hst'' hv' hfar,
          P.l2_atW_zero hg hb ⟨[], rfl, hz⟩ _ m (by omega) _ _ _ hst'' hv' hfar, mul_zero]
    · rw [P.atW_dead _ _ _ m _ hl, P.atW_dead _ _ _ m _ hl, mul_zero]

/-! ## Before the first entry, and the proof of L2-ENDPT -/

/-- Every non-root vertex of the marked trees to depth `B - 1` is present. -/
def PresAll (st : WalkState V) (a : Fin d) (B : ℕ) (R : Finset V) : Prop :=
  ∀ j, j ≠ a → ∀ p : List (Fin d), 1 ≤ p.length → p.length ≤ B - 1 → ∀ x,
    P.Xat st (j :: p) x → x ∈ R

theorem l2_root_slot {st : WalkState V} {j : Fin d} {x : V} (h : P.Xat st [j] x) :
    P.slots st.cur st.pred j = some x := by
  unfold Xat seen at h
  cases hs : P.slots st.cur st.pred j with
  | none => rw [hs] at h; simp at h
  | some u =>
    rw [hs] at h
    simp only at h
    split_ifs at h <;> simp_all [seen]

theorem l2_presAll_launch {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {B : ℕ} (hBn : B ≤ n)
    {t : ℕ} (w : Word d t) (hst : P.run w = some st) (ℓ : Letter d) (st₁ : WalkState V)
    (hstep : P.step st ℓ = some st₁) : P.PresAll st (ℓ.1 ℓ.2) B st₁.R := by
  obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
  intro j _ p hp1 hpB x hx
  refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, P.en_Xat_mem st (List.cons_ne_nil _ _) hx⟩, ?_⟩
  · exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp) (by simp) hx ((P.en_Xat_nil st _).2 rfl)
  · intro hE
    obtain ⟨m, -, hmx⟩ := P.mem_earlier.1 hE
    obtain ⟨x'', -, hX''⟩ := hb.pres [ℓ.1 m] (by simp; omega)
    rw [P.l2_root_slot hX''] at hmx
    cases hmx
    have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx hX''
    simp only [List.cons.injEq] at this
    rw [this.2] at hp1; simp at hp1

theorem l2_presAll_step {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {a : Fin d} {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {t t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V}
    (hP : P.Pre st a B t w' st') (hA : P.PresAll st a B st'.R) (ℓ : Letter d)
    (hstep : P.step st' ℓ = some st'') : P.PresAll st a B st''.R := by
  intro j hj p hp1 hpB x hx
  exact P.en_keep hb a hB1 hBn w' st' st'' hP.run hP.out hP.vout ℓ hstep x
    ⟨j, hj, p, hpB, hx⟩ (hA j hj p hp1 hpB x hx)

theorem l2_endpt_pre (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) {a b : Fin d} (hba : b ≠ a) {B : ℕ} (hB1 : 2 ≤ B) (hBn : B + 2 ≤ n)
    {z : V} (hz : P.Xat st [b] z) (F : Fn d) (Kc : ℝ)
    (hF : ∀ (i₀ : Fin d) (t' : ℕ) (w' : Word d t') (st' : WalkState V) (y : V),
      P.run w' = some st' → st'.cur = z → st'.pred = some y → P.Xat st [b, i₀] y →
        P.SidePres st b i₀ (B - 2) st'.R → F t' w' ≤ Kc) (t : ℕ) :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Pre st a B t w' st' →
      P.PresAll st a B st'.R →
        P.preW g (P.inner st a B) (fun _ => P.atW g {z} F B) k t' w' ≤
          Kc * P.preW g (P.inner st a B) (fun _ => P.atW g {z} (fun _ _ => 1) B) k t' w' := by
  classical
  have hzT : P.InTree st b 0 z := ⟨[], rfl, hz⟩
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [preW]
  | succ k ih =>
    intro t' w' st' hP hA
    have I := P.run_inv w' st' hP.run
    simp only [preW, hP.run, if_neg hP.out]
    rw [← am_avgL_smul]
    refine am_avgL_mono fun ℓ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
    by_cases hl : P.live (ext w' ℓ)
    · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hP.run] at hst''; exact hst''
      have hA'' := P.l2_presAll_step hb (by omega) (by omega) hP hA ℓ hstep
      by_cases hin : st''.cur ∈ P.inner st a B
      · cases k with
        | zero => simp [preW]
        | succ k =>
          simp only [preW, hst'', if_pos hin]
          have hcv : st'.cur ≠ st.cur := fun h => hP.vout (h ▸ I.cur_mem)
          obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
          have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
            hP.vout (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
          have hfar : P.Far st b B u :=
            P.l2_far_entry hb hba (by omega) hP.out (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1
          by_cases hT : P.InTree st b B u
          · obtain ⟨p₀, hp₀, hX⟩ := hT
            obtain ⟨i₀, p₁, rfl⟩ : ∃ i₀ p₁, p₀ = i₀ :: p₁ := by
              cases p₀ with
              | nil => simp at hp₀; omega
              | cons i₀ p₁ => exact ⟨i₀, p₁, rfl⟩
            have hp₁ : p₁.length + 1 = B := by simpa using hp₀
            refine P.l2_atW_route hd hg hb p₁ hp₁ hBn hz F Kc (hF i₀) B le_rfl (t' + 1) (ext w' ℓ)
              _ hst'' (by rw [List.take_of_length_le (by simp; omega)]; exact hX)
              (fun h => absurd h (lt_irrefl _)) ?_ hv'
            intro i hi p' hp' x hx'
            exact hA'' b hba (i :: p') (by simp) (by simp only [List.length_cons]; omega) x hx'
          · have hfar' : P.Far st b (B + 1) u := by
              intro k' hk' hk''
              rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
              · exact hfar k' h hk''
              · subst h; exact hT hk''
            rw [P.l2_atW_zero hg hb hzT F B (by omega) _ _ _ hst'' hv' hfar',
              P.l2_atW_zero hg hb hzT _ B (by omega) _ _ _ hst'' hv' hfar', mul_zero]
      · exact ih (t' + 1) (ext w' ℓ) st'' (P.en_pre_step hb a (by omega) (by omega) hP ℓ hstep hin) hA''
    · rw [P.preW_dead _ _ _ k _ hl, P.preW_dead _ _ _ k _ hl, mul_zero]

/-- **L2-ENDPT, proof.** -/
theorem l2_endpt_proof (hd : 2 ≤ d) : ∀ η : ℝ, 0 < η → ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ (R M Nf : ℕ),
    2 * B + 4 ≤ Nf / 3 → ∀ {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
      (w : Word d t) (st : WalkState V), P.run w = some st → (P.toTree hd).FullR Nf w →
        ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 →
          P.cleanL hd R M B (P.sqrtOccF hd) w ℓ b ≤
            (1 + η) * Real.sqrt (l2pe d) * P.cleanL hd R M B (fun _ _ => 1) w ℓ b := by
  intro η hη
  obtain ⟨C, hC⟩ := near_fixed_point hd
  have hq := qd_pos hd
  have hl := lamc_pos hd
  set hfun : ℝ → ℝ := fun δ => lamc d * (qd d + δ) ^ (d - 1) / (1 + lamc d * (qd d + δ) ^ (d - 1))
    with hfun_def
  have hcont : ContinuousAt hfun 0 := by
    have h0 : 1 + lamc d * (qd d + 0) ^ (d - 1) ≠ 0 := by positivity
    simp only [hfun_def]
    fun_prop (disch := exact h0)
  have hpe : hfun 0 = l2pe d := by
    simp only [hfun_def, add_zero]; rw [pe_eq hd]; rfl
  have hpe0 : 0 < l2pe d := by
    unfold l2pe
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by linarith) (by nlinarith)
  have hlt : hfun 0 < (1 + η) ^ 2 * l2pe d := by
    rw [hpe]
    have h1 : (1 : ℝ) < (1 + η) ^ 2 := by nlinarith
    calc l2pe d = 1 * l2pe d := by ring
      _ < (1 + η) ^ 2 * l2pe d := mul_lt_mul_of_pos_right h1 hpe0
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hlt))
  obtain ⟨Nn, hNn⟩ := exists_nat_gt ((max C 0 / ε₀) ^ 2)
  refine ⟨Nn + 3, fun B hB R M Nf hN V _ P t w st hst hfar ℓ b hb => ?_⟩
  set δ : ℝ := max C 0 / Real.sqrt ((B - 2 : ℕ) + 1) with hδ
  have hsB : 0 < Real.sqrt (((B - 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hδ0 : 0 ≤ δ := by positivity
  have hδε : δ < ε₀ := by
    rw [hδ, div_lt_iff₀ hsB]
    have h1 : max C 0 / ε₀ < Real.sqrt (((B - 2 : ℕ) : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ max C 0 / ε₀)]
      apply Real.sqrt_lt_sqrt (by positivity)
      have : (Nn : ℝ) ≤ ((B - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nn ≤ B - 2)
      linarith
    rw [div_lt_iff₀ hε₀] at h1; linarith
  have hKc : hfun δ < (1 + η) ^ 2 * l2pe d := by
    apply hball; rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδε
  set Kc : ℝ := Real.sqrt (hfun δ) with hKcdef
  have hKcle : Kc ≤ (1 + η) * Real.sqrt (l2pe d) := by
    rw [hKcdef, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + η), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hKc.le
  have hball' := P.en_ball hd Nf w st hst hfar
  have hBn : B + 2 ≤ Nf / 3 := by omega
  -- the target of `b` is a root of the ball
  obtain ⟨z, hzR, hzX⟩ := hball'.pres [b] (by simp; omega)
  have hz := P.l2_root_slot hzX
  have hc0 : 0 ≤ P.cleanL hd R M B (fun _ _ => 1) w ℓ b := by
    unfold cleanL; rw [hst]; simp only [hz]
    exact P.preW_nonneg (P.lFac_nonneg hd R M) _ _
      (fun _ _ _ => P.atW_nonneg (P.lFac_nonneg hd R M) _ (fun _ _ => zero_le_one) _ _ _) _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKcle hc0)
  unfold cleanL
  rw [hst]
  simp only [hz]
  by_cases hl' : P.live (ext w ℓ)
  · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl'
    have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
    have hpre := P.en_pre_launch hball' (B := B) (by omega) w hst ℓ st₁ hstep
    have hA := P.l2_presAll_launch hball' (B := B) (by omega) w hst ℓ st₁ hstep
    refine P.l2_endpt_pre hd (P.lFac_nonneg hd R M) hball' hb (by omega) hBn hzX (P.sqrtOccF hd) Kc
      ?_ t P.S.card (t + 1) (ext w ℓ) st₁ hpre hA
    intro i₀ t' w' st' y hr hzc hy hyX hpres
    have hocc := P.l2_endpoint_occ hd hball' (K := B - 2) (by omega) hC w' st' hr (hzc ▸ hzX) hy hyX
      hpres
    show Real.sqrt ((P.toTree hd).occ w') ≤ Kc
    exact Real.sqrt_le_sqrt hocc
  · rw [P.preW_dead _ _ _ _ _ hl', P.preW_dead _ _ _ _ _ hl', mul_zero]

end DirectedProblem

end CritFPTAS
