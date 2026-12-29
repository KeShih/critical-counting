import CritFPTAS.ScaleL2Hlow

/-!
# Lemma 2 (round 6, prover round 2): the inward route and L2-H

Source: `proof/scale.md` §4 lines 105–124. Design: `HYPM-design.md`, "Round 6 handoff".

* `atW_far_zero`: from a vertex at depth `≥ m + h + 1` of the tree of `b` (or outside it) the walk
  cannot be at depth `h` of that tree after `m` moves;
* `RouteInv`: the invariant along the inward route of an entry path `qf = b :: p₀` (levels are
  lengths of paths from the launch: the launch vertex has level `0`, the root of `b` level `1`);
  `route_move`: a live move from the route goes inward (and keeps the invariant) or outward;
* `atW_route_le`: comparison of exact-time values along the route from a comparison at the
  endpoint;
* `l2_hlow_proof`: **L2-H** (`l2_hlow` in `ScaleL2Geo`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## Vanishing far from the target depth -/

theorem atW_far_zero {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V} {n : ℕ}
    (hb : P.Ball st n) {b : Fin d} {h : ℕ} {T : Set V} (hT : ∀ y ∈ T, P.InTree st b h y)
    (F : Fn d) :
    ∀ (m : ℕ), m + h + 1 ≤ n → ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V),
      P.run w' = some st' → st.cur ∉ st'.R → P.Far st b (m + h + 1) st'.cur →
        P.atW g T F m t' w' = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ t' w' st' hr _ hfar
    have hzc : st'.cur ∉ T := fun h' => hfar h (by omega) (hT _ h')
    simp [atW, hr, hzc]
  | succ m ih =>
    intro hm t' w' st' hr hv hfar
    have I := P.run_inv w' st' hr
    rw [show m + 1 + h + 1 = m + h + 1 + 1 by omega] at hfar
    simp only [atW, hr]
    have e : ∀ ℓ, g t' w' ℓ * P.atW g T F m (t' + 1) (ext w' ℓ) = 0 := by
      intro ℓ
      by_cases hl : P.live (ext w' ℓ)
      · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hr] at hst''; exact hst''
        obtain ⟨u, hu, -, rfl⟩ := P.step_eq_some hstep
        have hcv : st'.cur ≠ st.cur := fun h => hv (h ▸ I.cur_mem)
        have hv' : st.cur ∉ ((st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2) := fun h =>
          hv (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
        rw [ih (by omega) (t' + 1) (ext w' ℓ) _ hst'' hv'
          (P.l2_far_step hb (by omega) hfar (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1),
          mul_zero]
      · rw [P.atW_dead _ _ _ m _ hl, mul_zero]
    simp only [e]
    unfold avgL; simp

/-- A vertex at the end of a path of length `K` is not at depth `< K - 1` of any tree. -/
theorem far_of_Xat {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q : List (Fin d)} {x : V}
    (hx : P.Xat st q x) (hq : q.length ≤ n) (b : Fin d) {m : ℕ} (hm : m + 1 ≤ q.length) :
    P.Far st b m x := by
  intro k hk ⟨p, hp, hX⟩
  have := hb.inj _ _ (by simp; omega) hq x hX hx
  have := congrArg List.length this
  simp at this; omega

/-- A vertex at depth `B` of the tree of `b₀` is not at depth `≤ B` of another tree. -/
theorem far_other {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b₀ b : Fin d} (hne : b ≠ b₀)
    {p₀ : List (Fin d)} {x : V} (hx : P.Xat st (b₀ :: p₀) x) (hq : p₀.length + 1 ≤ n) :
    P.Far st b (p₀.length + 1) x := by
  intro k hk ⟨p, hp, hX⟩
  have := hb.inj _ _ (by simp; omega) (by simp; omega) x hX hx
  simp only [List.cons.injEq] at this
  exact hne this.1

/-! ## Linearity of the value functionals -/

theorem avgL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Letter d → ℝ) :
    avgL (fun ℓ => ∑ i ∈ s, f i ℓ) = ∑ i ∈ s, avgL (f i) := by
  unfold avgL; rw [Finset.sum_comm, Finset.mul_sum]

theorem preW_sum {ι : Type*} (s : Finset ι) (g : Factor d) (Mk : Set V) (E : ι → ℕ → Fn d) :
    ∀ (k t' : ℕ) (w' : Word d t'), P.preW g Mk (fun k t w => ∑ i ∈ s, E i k t w) k t' w' =
      ∑ i ∈ s, P.preW g Mk (E i) k t' w'
  | 0, _, _ => by simp [preW]
  | k + 1, t', w' => by
    classical
    cases hr : P.run w' with
    | none => simp [preW, hr]
    | some st' =>
      rw [P.preW_succ_of_run hr]
      simp_rw [P.preW_succ_of_run hr]
      by_cases hin : st'.cur ∈ Mk
      · simp only [if_pos hin]
      · simp only [if_neg hin]
        rw [← avgL_finset_sum]
        congr 1; funext ℓ
        rw [preW_sum s g Mk E k, Finset.mul_sum]

theorem preW_smul (c : ℝ) (g : Factor d) (Mk : Set V) (E : ℕ → Fn d) :
    ∀ (k t' : ℕ) (w' : Word d t'), P.preW g Mk (fun k t w => c * E k t w) k t' w' =
      c * P.preW g Mk E k t' w'
  | 0, _, _ => by simp [preW]
  | k + 1, t', w' => by
    classical
    cases hr : P.run w' with
    | none => simp [preW, hr]
    | some st' =>
      rw [P.preW_succ_of_run hr, P.preW_succ_of_run hr]
      by_cases hin : st'.cur ∈ Mk
      · simp only [if_pos hin]
      · simp only [if_neg hin]
        rw [← am_avgL_smul]
        congr 1; funext ℓ
        rw [preW_smul c g Mk E k]; ring

theorem atW_smul (c : ℝ) (g : Factor d) (T : Set V) (F : Fn d) :
    ∀ (m t' : ℕ) (w' : Word d t'), P.atW g T (fun t w => c * F t w) m t' w' =
      c * P.atW g T F m t' w'
  | 0, t', w' => by
    classical
    cases hr : P.run w' with
    | none => simp [atW, hr]
    | some st' =>
      simp only [atW, hr]
      split_ifs <;> simp
  | m + 1, t', w' => by
    classical
    cases hr : P.run w' with
    | none => simp [atW, hr]
    | some st' =>
      rw [P.atW_succ_of_run hr, P.atW_succ_of_run hr, ← am_avgL_smul]
      congr 1; funext ℓ
      rw [atW_smul c g T F m]; ring

/-! ## The inward route -/

/-- **On the inward route** of the path `qf` (from the launch), at level `L` (current vertex the
end of `qf.take L`, entered from the end of `qf.take (L+1)` unless `L = |qf|`): every vertex of the
tree of `qf.head` at a level in `[lo, Lmax]` that is not below `qf.take (L+1)` is present; the
launch vertex is gone; the vertex at level `h` of the route (the obstruction) is gone, erased at
the launch time `t`. -/
structure RouteInv (st : WalkState V) (qf : List (Fin d)) (lo Lmax h t L : ℕ) {t' : ℕ}
    (w' : Word d t') (st' : WalkState V) : Prop where
  run : P.run w' = some st'
  cur : P.Xat st (qf.take L) st'.cur
  pred : L < qf.length → ∃ y, st'.pred = some y ∧ P.Xat st (qf.take (L + 1)) y
  pres : ∀ q' : List (Fin d), lo ≤ q'.length → q'.length ≤ Lmax → q'.head? = qf.head? →
    ¬ (qf.take (L + 1) <+: q') → ∀ x, P.Xat st q' x → x ∈ st'.R
  vout : st.cur ∉ st'.R
  obs : ∀ x, P.Xat st (qf.take h) x → x ∉ st'.R ∧ P.eraseTime w' x = some t

/-- **A move from the route** goes inward (keeping the invariant) or to a child. -/
theorem route_move {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {qf : List (Fin d)}
    (hqf : qf.length + 1 ≤ n) {lo Lmax h t L : ℕ} (hLmax : Lmax ≤ n) (hLq : L + 1 ≤ qf.length)
    {t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V}
    (hR : P.RouteInv st qf lo Lmax h t (L + 1) w' st') {ℓ : Letter d}
    (hstep : P.step st' ℓ = some st'') :
    P.RouteInv st qf lo Lmax h t L (ext w' ℓ) st'' ∨
      ∃ i, P.Xat st (qf.take (L + 1) ++ [i]) st''.cur := by
  have I := P.run_inv w' st' hR.run
  have hrun'' : P.run (ext w' ℓ) = some st'' := by rw [P.run_ext, hR.run]; exact hstep
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
  have hlen : (qf.take (L + 1)).length = L + 1 := by simp; omega
  have hne : qf.take (L + 1) ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
  rcases P.en_nbr hb hne (by omega) hR.cur (I.sub huR) (P.slot_adj _ _ _ _ hu).1 with hin | hout
  · left
    rw [l2_dropLast_take _ _ (by omega)] at hin
    refine ⟨hrun'', hin, fun _ => ⟨st'.cur, rfl, hR.cur⟩, ?_, ?_, ?_⟩
    · intro q' hlo hhi hhd hpre x hx
      have hpre' : ¬ (qf.take (L + 1 + 1) <+: q') := fun h' =>
        hpre ((List.take_prefix_take_left (by omega)).trans h')
      have hx₀ := hR.pres q' hlo hhi hhd hpre' x hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hx₀⟩, fun hE => ?_⟩
      · rintro rfl
        have := hb.inj _ _ (by omega) (by rw [hlen]; omega) _ hx hR.cur
        exact hpre (by rw [this])
      · obtain ⟨j, hj, hjx⟩ := P.mem_earlier.1 hE
        rcases P.en_nbr hb hne (by omega) hR.cur (I.sub hx₀) (P.slot_adj _ _ _ _ hjx).1 with
          h1 | ⟨i, h1⟩
        · rw [l2_dropLast_take _ _ (by omega)] at h1
          have hxu : x = u := P.en_Xat_unique st h1 hin
          subst hxu
          have := ℓ.1.injective (P.slot_inj _ _ _ _ _ hjx hu)
          exact absurd this (ne_of_lt hj)
        · have := hb.inj _ _ (by omega) (by simp; omega) _ hx h1
          exact hpre (by rw [this]; exact List.prefix_append _ _)
    · exact fun hv => hR.vout (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hv).1)
    · intro x hx
      obtain ⟨h1, h2⟩ := hR.obs x hx
      exact ⟨fun h' => h1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h').1),
        by rw [P.en_eraseTime_out w' ℓ st' hR.run x h1]; exact h2⟩
  · right; exact hout

theorem route_head {qf : List (Fin d)} {b : Fin d} (hqf : qf.head? = some b) {L : ℕ}
    (hL : 1 ≤ L) (q : List (Fin d)) : (qf.take L ++ q).head? = some b := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  cases qf with
  | nil => simp at hqf
  | cons c qf' => simp at hqf; simp [hqf]

/-- **Comparison along the route.** If `F₁ ≤ F₂` at the route rows of level `e`, then the
exact-time values at the target `T` (which contains the route vertex of level `e` and lies at
depth `e - 1` of the tree of `b`) compare in the same way from every route row. -/
theorem atW_route_le {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {st : WalkState V} {n : ℕ}
    (hb : P.Ball st n) {b : Fin d} {qf : List (Fin d)} (hhd : qf.head? = some b)
    (hqf : qf.length + 1 ≤ n) {lo Lmax h t e : ℕ} (hLmax : Lmax ≤ n) (he : 1 ≤ e)
    {T : Set V} (hT : ∀ y ∈ T, P.InTree st b (e - 1) y)
    (hTe : ∀ x, P.Xat st (qf.take e) x → x ∈ T) (F₁ F₂ : Fn d)
    (hF : ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V),
      P.RouteInv st qf lo Lmax h t e w' st' → F₁ t' w' ≤ F₂ t' w') :
    ∀ (m : ℕ), e + m ≤ qf.length → ∀ (t' : ℕ) (w' : Word d t') (st' : WalkState V),
      P.RouteInv st qf lo Lmax h t (e + m) w' st' →
        P.atW g T F₁ m t' w' ≤ P.atW g T F₂ m t' w' := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ t' w' st' hR
    have hin : st'.cur ∈ T := hTe _ (by simpa using hR.cur)
    simp only [atW, hR.run, if_pos hin]
    exact hF t' w' st' (by simpa using hR)
  | succ m ih =>
    intro hm t' w' st' hR
    rw [P.atW_succ_of_run hR.run, P.atW_succ_of_run hR.run]
    refine am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
    by_cases hl : P.live (ext w' ℓ)
    · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hR.run] at hst''; exact hst''
      rw [show e + (m + 1) = (e + m) + 1 by omega] at hR
      rcases P.route_move hb hqf hLmax (by omega) hR hstep with hR' | ⟨i, hX⟩
      · exact ih (by omega) _ _ _ hR'
      · have hv : st.cur ∉ st''.R := fun h' => hR.vout ((P.en_step_sub hstep).1 h')
        have hfar : P.Far st b (m + (e - 1) + 1) st''.cur :=
          P.far_of_Xat hb hX (by simp; omega) b (by simp; omega)
        rw [P.atW_far_zero hg hb hT F₁ m (by omega) _ _ _ hst'' hv hfar,
          P.atW_far_zero hg hb hT F₂ m (by omega) _ _ _ hst'' hv hfar]
    · rw [P.atW_dead _ _ _ m _ hl, P.atW_dead _ _ _ m _ hl]

end DirectedProblem

end CritFPTAS
