import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [F-SHORT] `short_charged` (obligation `scforest`)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean`, theorem `short_charged` (v2). Proved here as
`CritFPTAS.SCForest.N.short_charged` with the node-file signature of the plan (report §11.2,
`scratch/scforest/plan/PlanSigs.lean`): the frozen binders and conclusion verbatim, plus the two
`may_assume` hypotheses `H_cond_path_mass : RouteMassStmt d` (unused) and
`H_ear_traj : EarTrajStmt d`. `short_charged_proof` is the same theorem under the name of the
task.

Source (forest.md §2.1): "The short case `r_e ≤ C₁h`, with `C₁` a large fixed constant, costs
`C h Z`. Indeed at each `j` charge the probability of first failure during the next `2C₁h+4` steps.
The conditional expected sum of these probabilities from any stopping time is at most `2C₁h+4`,
since on any realized walk there are at most this many successful starts. Restart gives a uniform
exponential moment after division by `h`. Given `j`, the ear specifies one attempted trajectory of
mass `d^{-N}`, first failing on the terminal pivot. It is disjoint from other such events up to
bounded multiplicity since the middle edge has at most two possible positions given `N`. For all
integer `h ≤ n` take the maximum of the normalized costs, incurring only a polynomial factor in the
exponential moment. Larger `h` give no new edges."

## Proof

Constants (fixed before the problem): rate `c = 1/(2(2K+4))`, exponent `C₁ = 2 + 1/(2 log 2)`,
multiplier `C₂ = d^4`.

1. **Arms** (`arm`, `arm_spec`): in a breadth-first forest, the arm `[x, par x, …, root]` of a
   rooted vertex has `r(x) + 1` vertices, is a nodup `H`-chain ending at `treeRoot x ∈ X`, and all
   its vertices have the tree root of `x`.
2. **The ear** (`ear`, `ear_spec`): for a different-owner chord `xy` whose later owner is the pivot
   `v_j` (chronological index `j`), the list `(arm x).reverse ++ arm y ++ P_j` (newest first) is a
   live list of `G[S]` extending `P_j`, of length `j + r(x) + r(y) + 3`, whose head `treeRoot x` is
   adjacent to its earlier owner `v_i ∈ P_j`, not its predecessor: a failing extension of
   [EAR-TRAJ]. Distinct chords give distinct ears (`ear_inj`: the split point of the list is where
   the tree root changes), so no multiplicity factor is needed.
3. **The window** (`window_sum`): by [EAR-TRAJ] (i) the ears at departure `j` of length
   `j + m + 1` have total mass `d^{-(m+1)} ≤ Pr(T = j+m+1 | 𝓕_j)`, and the sum over `m < ρ`
   telescopes to `bareWindow P ρ j = Pr(T ≤ j + ρ | 𝓕_j)` on live rows.
4. **Weights**: adjacent vertices have depths differing by at most one, so
   `N_e = r(x)+r(y)+3 ≤ 2r_e + 4` and `d^{-2r_e} ≤ d^4 d^{-N_e}`; `N_e - 1 < ρ_h = min(2Kh+4, n+1)`
   (`|σ| ≤ |S| ≤ n`).
5. **One prefix** (`per_prefix`): `shortW K h ≤ d^4 (1 + Σ_{s<N, live} bareWindow ρ_h s)`.
6. **The charge**: `Z_h = 1 + cumSum (bareWindow ρ_h)` has rate `1/(2ρ_h)` (`bare_window_unifRem`,
   `isCharge_of_unifRem`); `Z = max_{h ≤ n} Z_h/(h+1)` has rate `c` and moment
   `≤ (n+1)(2n+2)^{1+1/(2 log 2)} ≤ (2n+2)^{C₁}`; for `h > n`, `ρ_h = ρ_n`.

`H_cond_path_mass` is not used (it is in the signature because the plan lists it in `may_assume`).

## Reused (root)

`SCGreen.bare_window_unifRem`, `SCForest.isCharge_of_unifRem`, `DirectedProblem.bareSurv_bounds`,
`SCGreen.bare_path_mass_spec`, `SCGreen.barePath_wpre`, `SCGreen.class_supermart_wpre_wpre`,
`SCGreen.bareDisp_prefixDom_live_of_ne_nil`, `SCGreen.bareDisp_prefixDom_wpre_tail`,
`SCGreen.bareDisp_prefixDom_wpre_self`, `Walks.mem_liveSet`; Mathlib
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_image`, `Finset.sum_image_le_of_nonneg`,
`Finset.exists_mem_eq_sup'`, `List.append_eq_append_iff`, `List.isChain_append`,
`List.nodup_append`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## 1. Breadth-first forests: depths and arms (generic graph `H`, root set `X`) -/

section bfs

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

private lemma depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

private lemma depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) : depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

private lemma depth_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (depth_le_walk hi Walk.nil)

private lemma mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hx
  rw [h0] at hp
  have := Walk.eq_of_length_eq_zero hp
  subst this
  exact hi

private lemma rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) : Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- Adjacent vertices have depths differing by at most one. -/
private lemma depth_adj_le {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) :
    depth H X y ≤ depth H X x + 1 := by
  obtain ⟨i, hi, p, hp⟩ := depth_spec hx
  have := depth_le_walk hi (Walk.cons hxy p)
  simp only [Walk.length_cons] at this
  omega

/-- The arm `[x, par x, …]` with `k + 1` vertices (used with `k = r(x)`). -/
private def arm (par : V → Option V) : ℕ → V → List V
  | 0, x => [x]
  | k + 1, x => x :: arm par k ((par x).getD x)

private lemma arm_cons (par : V → Option V) (k : ℕ) (x : V) : ∃ rest, arm par k x = x :: rest := by
  cases k <;> exact ⟨_, rfl⟩

private lemma treeRoot_step {par : V → Option V} {x p : V} (hp : par x = some p)
    (hdep : depth H X p + 1 = depth H X x) :
    treeRoot H X par x = treeRoot H X par p := by
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply]
  simp [hp]

/-- **Arms.** For a rooted `x` of depth `k`, the arm has `k+1` vertices, is a nodup `H`-chain ending
at `treeRoot x ∈ X`, and all its vertices are rooted, of depth `≤ k`, in the tree of `x`. -/
private lemma arm_spec {par : V → Option V} (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (x : V), Rooted H X x → depth H X x = k →
      (arm par k x).length = k + 1 ∧ (arm par k x).IsChain H.Adj ∧ (arm par k x).Nodup ∧
      (arm par k x).getLast? = some (treeRoot H X par x) ∧ treeRoot H X par x ∈ X ∧
      (∀ v ∈ arm par k x, Rooted H X v ∧ treeRoot H X par v = treeRoot H X par x ∧
        depth H X v ≤ k)
  | 0, x, hx, h0 => by
    have hX : x ∈ X := mem_of_depth_zero hx h0
    have htr : treeRoot H X par x = x := by simp [treeRoot, h0]
    refine ⟨rfl, List.isChain_singleton _, List.nodup_singleton _, by simp [arm, htr],
      by rw [htr]; exact hX, ?_⟩
    intro v hv
    simp only [arm, List.mem_singleton] at hv
    subst hv
    exact ⟨hx, rfl, h0.le⟩
  | k + 1, x, hx, hk => by
    have hxX : x ∉ X := fun h => by rw [depth_mem h] at hk; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hpr : Rooted H X p := rooted_of_adj hx hadj.symm
    have hpk : depth H X p = k := by omega
    have htr := treeRoot_step hp hdep
    obtain ⟨hlen, hch, hnd, hlast, hX, hmem⟩ := arm_spec hpar k p hpr hpk
    have harm : arm par (k + 1) x = x :: arm par k p := by simp [arm, hp]
    obtain ⟨rest, hrest⟩ := arm_cons par k p
    rw [harm]
    refine ⟨by simp [hlen], ?_, ?_, ?_, by rw [htr]; exact hX, ?_⟩
    · rw [hrest] at hch ⊢
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
      have := (hmem x hm).2.2
      omega
    · rw [hrest] at hlast ⊢
      rw [List.getLast?_cons_cons, hlast, htr]
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨hx, rfl, hk.le⟩
      · obtain ⟨h1, h2, h3⟩ := hmem v hv
        exact ⟨h1, h2.trans htr.symm, by omega⟩

end bfs

/-! ## 2. The ear of a different-owner chord -/

section ear

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- The ear from the later owner: `(arm x).reverse ++ arm y ++ P_j` (newest first), i.e. the walk
`v_j → treeRoot y → ⋯ → y → x → ⋯ → treeRoot x` appended to the prefix `P_j`. -/
private noncomputable def ear (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x y : V)
    (Pj : List V) : List V :=
  (arm par (depth H X x) x).reverse ++ (arm par (depth H X y) y ++ Pj)

/-- Two splittings of one list into tree-constant blocks with different trees coincide. -/
private lemma split_unique {α β : Type*} (f : α → β) {A B A' B' : List α} {a b a' b' : β}
    (hA : ∀ v ∈ A, f v = a) (hB : ∀ v ∈ B, f v = b) (hA' : ∀ v ∈ A', f v = a')
    (hB' : ∀ v ∈ B', f v = b') (hab : a ≠ b) (hab' : a' ≠ b') (hA0 : A ≠ []) (hA0' : A' ≠ [])
    (h : A ++ B = A' ++ B') : A = A' ∧ B = B' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
  · cases c with
    | nil => simp only [List.append_nil, List.nil_append] at hc1 hc2; exact ⟨hc1.symm, hc2⟩
    | cons v c =>
      exfalso
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil A hA0
      have h1 : f u = a := hA u hu
      have h2 : f u = a' := hA' u (by rw [hc1]; exact List.mem_append_left _ hu)
      have h3 : f v = b := hB v (by rw [hc2]; simp)
      have h4 : f v = a' := hA' v (by rw [hc1]; simp)
      exact hab (by rw [← h1, h2, ← h4, h3])
  · cases c with
    | nil => simp only [List.append_nil, List.nil_append] at hc1 hc2; exact ⟨hc1, hc2.symm⟩
    | cons v c =>
      exfalso
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil A' hA0'
      have h1 : f u = a' := hA' u hu
      have h2 : f u = a := hA u (by rw [hc1]; exact List.mem_append_left _ hu)
      have h3 : f v = b' := hB' v (by rw [hc2]; simp)
      have h4 : f v = a := hA v (by rw [hc1]; simp)
      exact hab' (by rw [← h1, h2, ← h4, h3])

/-- **Distinct chords give distinct ears.** -/
private lemma ear_inj (hpar : IsBFSForest H X par) {x y x' y' : V} (hx : Rooted H X x)
    (hy : Rooted H X y) (hx' : Rooted H X x') (hy' : Rooted H X y')
    (hne : treeRoot H X par x ≠ treeRoot H X par y)
    (hne' : treeRoot H X par x' ≠ treeRoot H X par y') {Pj : List V}
    (h : ear H X par x y Pj = ear H X par x' y' Pj) : x = x' ∧ y = y' := by
  obtain ⟨-, -, -, -, -, mx⟩ := arm_spec hpar _ x hx rfl
  obtain ⟨-, -, -, -, -, my⟩ := arm_spec hpar _ y hy rfl
  obtain ⟨-, -, -, -, -, mx'⟩ := arm_spec hpar _ x' hx' rfl
  obtain ⟨-, -, -, -, -, my'⟩ := arm_spec hpar _ y' hy' rfl
  obtain ⟨rx, hrx⟩ := arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := arm_cons par (depth H X y) y
  obtain ⟨rx', hrx'⟩ := arm_cons par (depth H X x') x'
  obtain ⟨ry', hry'⟩ := arm_cons par (depth H X y') y'
  have h1 : ((arm par (depth H X x) x).reverse ++ arm par (depth H X y) y) ++ Pj =
      ((arm par (depth H X x') x').reverse ++ arm par (depth H X y') y') ++ Pj := by
    simpa only [ear, List.append_assoc] using h
  have h2 := List.append_cancel_right h1
  obtain ⟨e1, e2⟩ := split_unique (treeRoot H X par)
    (fun v hv => (mx v (List.mem_reverse.1 hv)).2.1) (fun v hv => (my v hv).2.1)
    (fun v hv => (mx' v (List.mem_reverse.1 hv)).2.1) (fun v hv => (my' v hv).2.1) hne hne'
    (by simp [hrx]) (by simp [hrx']) h2
  have e1' := List.reverse_injective e1
  rw [hrx, hrx'] at e1'
  rw [hry, hry'] at e2
  exact ⟨(List.cons.inj e1').1, (List.cons.inj e2).1⟩

/-- **The ear is a failing extension of `P_j`** ([EAR-TRAJ] hypotheses), of length
`r(x) + r(y) + 2 + |P_j|`. -/
private lemma ear_spec {d : ℕ} (P : DirectedProblem V d) (hpar : IsBFSForest H X par)
    (hHG : ∀ a b, H.Adj a b → P.GS.Adj a b) (vs : List V) (hout : ∀ v, Rooted H X v → v ∉ vs)
    (asg : V → V) (hasg : ∀ i ∈ X, asg i ∈ vs ∧ P.GS.Adj (asg i) i)
    {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x) (hy : Rooted H X y)
    (hne : treeRoot H X par x ≠ treeRoot H X par y)
    {Pj : List V} (hPj : IsLive P.GS P.root Pj) (hsub : ∀ v ∈ Pj, v ∈ vs)
    (hhead : Pj.head? = some (asg (treeRoot H X par y)))
    (hz : asg (treeRoot H X par x) ∈ Pj) :
    ear H X par x y Pj ∈ liveSet P.GS P.root ∧ Pj <:+ ear H X par x y Pj ∧
      asg (treeRoot H X par x) ∈ ear H X par x y Pj ∧
      (∀ v, (ear H X par x y Pj).head? = some v → P.GS.Adj v (asg (treeRoot H X par x))) ∧
      (ear H X par x y Pj).tail.head? ≠ some (asg (treeRoot H X par x)) ∧
      (ear H X par x y Pj).length = depth H X x + depth H X y + 2 + Pj.length := by
  obtain ⟨lx, cx, nx, gx, Xx, mx⟩ := arm_spec hpar _ x hx rfl
  obtain ⟨ly, cy, ny, gy, Xy, my⟩ := arm_spec hpar _ y hy rfl
  obtain ⟨rx, hrx⟩ := arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := arm_cons par (depth H X y) y
  have hσ : ear H X par x y Pj =
      (arm par (depth H X x) x).reverse ++ (arm par (depth H X y) y ++ Pj) := rfl
  have hA0 : (arm par (depth H X x) x).reverse ≠ [] := by simp [hrx]
  have hPj0 : Pj ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  obtain ⟨hPlast, hPnd, hPch⟩ := hPj
  have hAout : ∀ v ∈ arm par (depth H X x) x, v ∉ vs := fun v hv => hout v (mx v hv).1
  have hBout : ∀ v ∈ arm par (depth H X y) y, v ∉ vs := fun v hv => hout v (my v hv).1
  have hzvs : asg (treeRoot H X par x) ∈ vs := hsub _ hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walks.mem_liveSet]
    refine ⟨?_, ?_, ?_⟩
    · rw [hσ, List.getLast?_append_of_ne_nil _ (by simp [hPj0]),
        List.getLast?_append_of_ne_nil _ hPj0, hPlast]
    · rw [hσ, List.nodup_append, List.nodup_append]
      refine ⟨List.nodup_reverse.2 nx, ⟨ny, hPnd, ?_⟩, ?_⟩
      · intro a ha b hb hab
        subst hab
        exact hBout a ha (hsub a hb)
      · intro a ha b hb hab
        subst hab
        rw [List.mem_reverse] at ha
        rcases List.mem_append.1 hb with hb | hb
        · exact hne (((mx a ha).2.1).symm.trans ((my a hb).2.1))
        · exact hAout a ha (hsub a hb)
    · rw [hσ, List.isChain_append, List.isChain_append]
      refine ⟨?_, ⟨cy.imp (fun a b h => hHG a b h), hPch, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact cx.imp (fun a b h => (hHG a b h).symm)
      · intro a ha b hb
        rw [gy] at ha
        rw [hhead] at hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        subst ha hb
        exact (hasg _ Xy).2.symm
      · intro a ha b hb
        rw [List.getLast?_reverse, hrx] at ha
        rw [List.head?_append, hry] at hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, Option.some_or] at ha hb
        subst ha hb
        exact hHG _ _ hxy
  · rw [hσ, ← List.append_assoc]
    exact List.suffix_append _ _
  · rw [hσ]
    exact List.mem_append_right _ (List.mem_append_right _ hz)
  · intro v hv
    rw [hσ, List.head?_append, List.head?_reverse, gx] at hv
    simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact (hasg _ Xx).2.symm
  · intro hv
    rw [hσ, List.tail_append_of_ne_nil hA0, List.head?_append] at hv
    cases hT : (arm par (depth H X x) x).reverse.tail with
    | nil =>
      rw [hT, hry] at hv
      simp only [List.head?_nil, List.cons_append, List.head?_cons, Option.none_or,
        Option.some.injEq] at hv
      exact hBout y (by rw [hry]; exact List.mem_cons_self) (hv ▸ hzvs)
    | cons a rest =>
      rw [hT] at hv
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at hv
      have ha : a ∈ (arm par (depth H X x) x).reverse :=
        List.mem_of_mem_tail (by rw [hT]; exact List.mem_cons_self)
      exact hAout a (List.mem_reverse.1 ha) (hv ▸ hzvs)
  · rw [hσ]
    simp only [List.length_append, List.length_reverse, lx, ly]
    omega

end ear

/-! ## 3. Live lists, prefixes and the window -/

section walk

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma live_mem_S (P : DirectedProblem V d) : ∀ (σ : List V), σ.IsChain P.GS.Adj →
    σ.getLast? = some P.root → ∀ v ∈ σ, v ∈ P.S
  | [], _, _, v, hv => by simp at hv
  | [a], _, hl, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at hv
    rw [hv, hl]
    exact P.root_mem
  | a :: b :: rest, hc, hl, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hc.1.2.1
    · exact live_mem_S P (b :: rest) hc.2 hl v hv

/-- A live list of `G[S]` has at most `|S|` vertices. -/
private lemma live_length_le (P : DirectedProblem V d) {σ : List V}
    (hσ : IsLive P.GS P.root σ) : σ.length ≤ P.S.card := by
  have hsub : ∀ v ∈ σ, v ∈ P.S := live_mem_S P σ hσ.2.2 hσ.1
  rw [← List.toFinset_card_of_nodup hσ.2.1]
  exact Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.1 hv))

/-- Prefixes of a bare-live prefix are bare-live, with the bare path dropped accordingly. -/
private lemma pre_live (P : DirectedProblem V d) {N : ℕ} (w : Word d N) {t : ℕ} (ht : t ≤ N)
    (hl : P.bareLiveP t (wpre w t ht)) {j : ℕ} (hjt : j ≤ t) :
    P.bareLiveP j (wpre w j (hjt.trans ht)) ∧
      barePath P (wpre w j (hjt.trans ht)) = (barePath P (wpre w t ht)).drop (t - j) := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hl
  have hlen := (bare_path_mass_spec P _ bs hbs).2.1
  have hP : barePath P (wpre w j (hjt.trans ht)) = (barePath P (wpre w t ht)).drop (t - j) := by
    have := barePath_wpre P (wpre w t ht) hl j hjt
    rwa [class_supermart_wpre_wpre] at this
  refine ⟨bareDisp_prefixDom_live_of_ne_nil P _ ?_, hP⟩
  rw [hP]
  intro h
  have := congrArg List.length h
  simp only [List.length_drop, hlen, List.length_nil] at this
  omega

open Classical in
/-- `cumSum` as a sum over the prefixes. -/
private lemma cumSum_eq (live : LiveP d) (a : Fn d) : ∀ (N : ℕ) (w : Word d N),
    cumSum live a N w = ∑ s ∈ range N, preVal (fun s u => if live s u then a s u else 0) w s
  | 0, w => by simp [cumSum]
  | N + 1, w => by
    rw [Finset.sum_range_succ]
    simp only [cumSum]
    rw [cumSum_eq live a N (Fin.tail w)]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ N := (Finset.mem_range.1 hs).le
      unfold preVal
      rw [dif_pos hs', dif_pos (hs'.trans (Nat.le_succ N)),
        bareDisp_prefixDom_wpre_tail w s hs' (hs'.trans (Nat.le_succ N))]
    · unfold preVal
      rw [dif_pos (Nat.le_succ N), ← bareDisp_prefixDom_wpre_tail w N le_rfl (Nat.le_succ N),
        bareDisp_prefixDom_wpre_self]

/-- **The window.** Failing extensions of `P_j` of length `< j + 1 + ρ` have total mass at most
`bareWindow P ρ j = Pr(T ≤ j + ρ | 𝓕_j)` ([EAR-TRAJ] (i) at each lag `m < ρ`, telescoped). -/
private lemma window_sum (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (R : Finset (List V × V))
    (hR : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)
    (ρ : ℕ) (hlen : ∀ σz ∈ R, j + 1 ≤ σz.1.length ∧ σz.1.length < j + 1 + ρ) :
    ∑ σz ∈ R, ((d : ℝ)⁻¹) ^ (σz.1.length - j) ≤ bareWindow P ρ j u := by
  have hET := (H_ear_traj P u hu R hR).1
  rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := range ρ)
    (g := fun σz => σz.1.length - j - 1)
    (fun σz hσz => by have := hlen σz hσz; simp only [Finset.mem_range]; omega)]
  have hsurv0 : P.bareSurv 0 j u = 1 := by
    show P.bareInd j u = 1
    unfold DirectedProblem.bareInd
    rw [if_pos (show P.bareLiveP j u from hu)]
  have htel : ∑ m ∈ range ρ, bareLagT P m j u = bareWindow P ρ j u := by
    unfold bareLagT bareWindow
    rw [Finset.sum_range_sub' (fun m => P.bareSurv m j u) ρ, hsurv0]
  rw [← htel]
  refine Finset.sum_le_sum fun m _ => le_trans (le_of_eq ?_) (hET m)
  have hfil : R.filter (fun σz => σz.1.length - j - 1 = m) =
      R.filter (fun σz => σz.1.length = j + m + 1) :=
    Finset.filter_congr fun σz hσz => by have := hlen σz hσz; omega
  rw [hfil]
  refine Finset.sum_congr rfl fun σz hσz => ?_
  have := (Finset.mem_filter.1 hσz).2
  rw [show σz.1.length - j = m + 1 by omega]

/-- `d^{-2 min(a,b)} ≤ d^4 d^{-(a+b+3)}` when `|a - b| ≤ 1`. -/
private lemma weight_le (hd : 2 ≤ d) {a b m : ℕ} (hab : a + b + 3 ≤ 2 * min a b + 4)
    (hm : m = a + b + 3) :
    ((d : ℝ)⁻¹) ^ (2 * min a b) ≤ (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ m := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have h1 : ((d : ℝ)⁻¹) ^ (2 * min a b + 4) ≤ ((d : ℝ)⁻¹) ^ m :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have h2 : ((d : ℝ)⁻¹) ^ (2 * min a b) = (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (2 * min a b + 4) := by
    rw [pow_add, mul_comm ((d : ℝ) ^ 4), mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow,
      mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end walk

/-! ## 4. One prefix -/

section onePrefix

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

open Classical in
/-- Oriented different-owner short chords `(x, y)`: the owner of `y` is the later pivot. -/
private noncomputable def shD (H : SimpleGraph V) (X : Finset V) (l : List V)
    (par : V → Option V) (asg : V → V) (K h : ℕ) : Finset (V × V) :=
  univ.filter (fun p => s(p.1, p.2) ∈ chords H X par ∧ ¬ SameOwner H X par asg s(p.1, p.2) ∧
    edgeDepth H X s(p.1, p.2) ≤ K * h ∧ ownIdx H X l par asg p.1 < ownIdx H X l par asg p.2)

private lemma mem_shD {H : SimpleGraph V} {X : Finset V} {l : List V} {par : V → Option V}
    {asg : V → V} {K h : ℕ} {p : V × V} :
    p ∈ shD H X l par asg K h ↔ (s(p.1, p.2) ∈ chords H X par ∧
      ¬ SameOwner H X par asg s(p.1, p.2) ∧ edgeDepth H X s(p.1, p.2) ≤ K * h ∧
      ownIdx H X l par asg p.1 < ownIdx H X l par asg p.2) := by
  unfold shD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma pivIdx_ne {l : List V} {a b : V} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    pivIdx l a ≠ pivIdx l b := by
  unfold pivIdx
  have h1 := List.idxOf_lt_length_of_mem ha
  have h2 := List.idxOf_lt_length_of_mem hb
  have h3 : l.idxOf a ≠ l.idxOf b := fun h => hab ((List.idxOf_inj ha).1 h)
  omega

/-- **One departure.** The oriented short chords whose later owner has index `j` cost at most
`d^4 · bareWindow P ρ j (P_j)`. -/
private lemma per_dep (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (H : SimpleGraph V) (X : Finset V) (l : List V)
    {t : ℕ} (hlen : l.length = t + 1) (par : V → Option V) (asg : V → V)
    (hpar : IsBFSForest H X par) (hHG : ∀ a b, H.Adj a b → P.GS.Adj a b)
    (hout : ∀ v, Rooted H X v → v ∉ l) (hasg : ∀ i ∈ X, asg i ∈ l ∧ P.GS.Adj (asg i) i)
    (K h ρ : ℕ) (hρ : min (2 * K * h + 4) (P.S.card + 1) ≤ ρ)
    {j : ℕ} (hjt : j ≤ t) (u : Word d j) (hu : (P.bareRun u).isSome = true)
    (hPj : barePath P u = l.drop (t - j)) :
    ∑ p ∈ (shD H X l par asg K h).filter (fun p => ownIdx H X l par asg p.2 = j),
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(p.1, p.2)) ≤ (d : ℝ) ^ 4 * bareWindow P ρ j u := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
  have hPlive : IsLive P.GS P.root (barePath P u) := (bare_path_mass_spec P u bs hbs).1
  have hsub : ∀ v ∈ barePath P u, v ∈ l := fun v hv => by
    rw [hPj] at hv; exact List.mem_of_mem_drop hv
  have hPjlen : (barePath P u).length = j + 1 := by
    rw [hPj, List.length_drop, hlen]; omega
  set Dj := (shD H X l par asg K h).filter (fun p => ownIdx H X l par asg p.2 = j) with hDj
  have hfacts : ∀ p ∈ Dj, H.Adj p.1 p.2 ∧ Rooted H X p.1 ∧ Rooted H X p.2 ∧
      treeRoot H X par p.1 ≠ treeRoot H X par p.2 ∧
      (barePath P u).head? = some (asg (treeRoot H X par p.2)) ∧
      asg (treeRoot H X par p.1) ∈ barePath P u ∧
      min (depth H X p.1) (depth H X p.2) ≤ K * h := by
    intro p hp
    obtain ⟨hp1, hpj⟩ := Finset.mem_filter.1 hp
    obtain ⟨hch, hso, hdep, hlt⟩ := mem_shD.1 hp1
    obtain ⟨hE, hR, -⟩ := (Finset.mem_filter.1 hch).2
    have hadj : H.Adj p.1 p.2 := (SimpleGraph.mem_edgeSet H).1 hE
    have hx : Rooted H X p.1 := hR p.1 (Sym2.mem_mk_left _ _)
    have hy : Rooted H X p.2 := hR p.2 (Sym2.mem_mk_right _ _)
    have htr : treeRoot H X par p.1 ≠ treeRoot H X par p.2 :=
      fun e => hso ⟨p.1, p.2, rfl, Or.inl e⟩
    have hXx := (arm_spec hpar _ p.1 hx rfl).2.2.2.2.1
    have hXy := (arm_spec hpar _ p.2 hy rfl).2.2.2.2.1
    have hox := (hasg _ hXx).1
    have hoy := (hasg _ hXy).1
    have hjy : pivIdx l (asg (treeRoot H X par p.2)) = j := hpj
    have hix : pivIdx l (asg (treeRoot H X par p.1)) < j := hpj ▸ hlt
    unfold pivIdx at hjy hix
    have h1 := List.idxOf_lt_length_of_mem hox
    have h2 := List.idxOf_lt_length_of_mem hoy
    rw [hlen] at h1 h2 hjy hix
    have hty : t - j = l.idxOf (asg (treeRoot H X par p.2)) := by omega
    refine ⟨hadj, hx, hy, htr, ?_, ?_, ?_⟩
    · rw [hPj, List.head?_drop, hty, List.getElem?_idxOf hoy]
    · rw [hPj]
      have hk : l[(t - j) + (l.idxOf (asg (treeRoot H X par p.1)) - (t - j))]? =
          some (asg (treeRoot H X par p.1)) := by
        rw [show (t - j) + (l.idxOf (asg (treeRoot H X par p.1)) - (t - j)) =
          l.idxOf (asg (treeRoot H X par p.1)) by omega]
        exact List.getElem?_idxOf hox
      rw [← List.getElem?_drop] at hk
      exact List.mem_of_getElem? hk
    · simpa only [edgeDepth, Sym2.lift_mk] using hdep
  let g : V × V → List V × V := fun p =>
    (ear H X par p.1 p.2 (barePath P u), asg (treeRoot H X par p.1))
  have hspec : ∀ p ∈ Dj, _ := fun p hp => by
    obtain ⟨hadj, hx, hy, htr, hhd, hz, -⟩ := hfacts p hp
    exact ear_spec P hpar hHG l hout asg hasg hadj hx hy htr hPlive hsub hhd hz
  have hR : ∀ σz ∈ Dj.image g, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧
      σz.2 ∈ σz.1 ∧ (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧
      σz.1.tail.head? ≠ some σz.2 := by
    intro σz hσz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσz
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hspec p hp
    exact ⟨h1, h2, h3, h4, h5⟩
  have hL : ∀ σz ∈ Dj.image g, j + 1 ≤ σz.1.length ∧ σz.1.length < j + 1 + ρ := by
    intro σz hσz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσz
    obtain ⟨hadj, hx, hy, htr, hhd, hz, hmin⟩ := hfacts p hp
    obtain ⟨h1, -, -, -, -, h6⟩ := hspec p hp
    have hS := live_length_le P ((Walks.mem_liveSet _).1 h1)
    have hd1 := depth_adj_le hy hadj
    have hd2 := depth_adj_le hx hadj.symm
    simp only [g] at h6 hS ⊢
    rw [h6, hPjlen] at hS ⊢
    rw [Nat.mul_assoc] at hρ
    generalize K * h = c at hmin hρ
    omega
  have hW : ∀ p ∈ Dj, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(p.1, p.2)) ≤
      (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((g p).1.length - j) := by
    intro p hp
    obtain ⟨hadj, hx, hy, htr, hhd, hz, -⟩ := hfacts p hp
    obtain ⟨-, -, -, -, -, h6⟩ := hspec p hp
    have hd1 := depth_adj_le hy hadj
    have hd2 := depth_adj_le hx hadj.symm
    simp only [edgeDepth, Sym2.lift_mk]
    exact weight_le hd (by omega) (by simp only [g]; rw [h6, hPjlen]; omega)
  have hinj : Set.InjOn g Dj := by
    intro p hp p' hp' he
    obtain ⟨-, hx, hy, htr, -, -, -⟩ := hfacts p (Finset.mem_coe.1 hp)
    obtain ⟨-, hx', hy', htr', -, -, -⟩ := hfacts p' (Finset.mem_coe.1 hp')
    have he1 : ear H X par p.1 p.2 (barePath P u) = ear H X par p'.1 p'.2 (barePath P u) :=
      congrArg Prod.fst he
    obtain ⟨e1, e2⟩ := ear_inj hpar hx hy hx' hy' htr htr' he1
    exact Prod.ext e1 e2
  calc ∑ p ∈ Dj, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(p.1, p.2))
      ≤ ∑ p ∈ Dj, (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((g p).1.length - j) := Finset.sum_le_sum hW
    _ = (d : ℝ) ^ 4 * ∑ σz ∈ Dj.image g, ((d : ℝ)⁻¹) ^ (σz.1.length - j) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (d : ℝ) ^ 4 * bareWindow P ρ j u :=
        mul_le_mul_of_nonneg_left (window_sum hd H_ear_traj P u hu _ hR ρ hL) (by positivity)

/-- `x` rooted in `H = G[S] − V(P_t)` from `X = N(P_t) ∖ P_t` lies off the path. -/
private lemma rooted_not_mem (P : DirectedProblem V d) (vs : Finset V) {x : V}
    (hx : Rooted (extG P vs) (extRoots P vs) x) : x ∉ vs := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hx
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1
  | cons h _ => exact h.2.1

/-- **One prefix.** `shortW K h ≤ d^4 (1 + Σ_{s < N, bare-live} bareWindow ρ s)` for every
`ρ ≥ min(2Kh+4, |S|+1)`. -/
private lemma per_prefix (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N)
    (hl : P.bareLiveP t (wpre w t ht)) (par : V → Option V) (asg : V → V)
    (hpar : IsBFSForest (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par)
    (hasg : IsAssignment P.GS (barePath P (wpre w t ht)).toFinset
      (exX P (barePath P (wpre w t ht))) asg)
    (K h ρ : ℕ) (hρ : min (2 * K * h + 4) (P.S.card + 1) ≤ ρ) :
    shortW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par asg K h ≤
      (d : ℝ) ^ 4 * (1 + cumSum P.bareLiveP (bareWindow P ρ) N w) := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hl
  have hlen : (barePath P (wpre w t ht)).length = t + 1 := (bare_path_mass_spec P _ bs hbs).2.1
  have hpre := fun {j : ℕ} (hjt : j ≤ t) => pre_live P w ht hl hjt
  generalize hL : barePath P (wpre w t ht) = l at hpar hasg hlen hpre ⊢
  have hHG : ∀ a b, (exH P l).Adj a b → P.GS.Adj a b := fun a b hab => hab.1
  have hout : ∀ v, Rooted (exH P l) (exX P l) v → v ∉ l := fun v hv hvl =>
    rooted_not_mem P l.toFinset hv (List.mem_toFinset.2 hvl)
  have hasg' : ∀ i ∈ exX P l, asg i ∈ l ∧ P.GS.Adj (asg i) i := fun i hi =>
    ⟨List.mem_toFinset.1 (hasg i hi).1, (hasg i hi).2⟩
  set D := shD (exH P l) (exX P l) l par asg K h with hD
  have hdpos : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
  -- Step A: chords to oriented pairs
  have hA : shortW (exH P l) (exX P l) d par asg K h ≤
      ∑ p ∈ D, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) := by
    unfold shortW
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity))
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hch, hso, hdep⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_image]
      have hR := (Finset.mem_filter.1 hch).2.2.1
      have ha : Rooted (exH P l) (exX P l) a := hR a (Sym2.mem_mk_left _ _)
      have hb : Rooted (exH P l) (exX P l) b := hR b (Sym2.mem_mk_right _ _)
      have hown : asg (treeRoot (exH P l) (exX P l) par a) ≠
          asg (treeRoot (exH P l) (exX P l) par b) := fun e => hso ⟨a, b, rfl, Or.inr e⟩
      have hXa := (arm_spec hpar _ a ha rfl).2.2.2.2.1
      have hXb := (arm_spec hpar _ b hb rfl).2.2.2.2.1
      have hne : ownIdx (exH P l) (exX P l) l par asg a ≠ ownIdx (exH P l) (exX P l) l par asg b :=
        pivIdx_ne (hasg' _ hXa).1 (hasg' _ hXb).1 hown
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), mem_shD.2 ⟨hch, hso, hdep, hlt⟩, rfl⟩
      · refine ⟨(b, a), mem_shD.2 ⟨?_, ?_, ?_, hgt⟩, Sym2.eq_swap⟩
        · rw [Sym2.eq_swap]; exact hch
        · rw [Sym2.eq_swap]; exact hso
        · rw [Sym2.eq_swap]; exact hdep
  -- Step B: group by the later owner
  have hB := Finset.sum_fiberwise_of_maps_to (s := D) (t := range (t + 1))
    (g := fun p => ownIdx (exH P l) (exX P l) l par asg p.2) (fun p _ => by
      simp only [Finset.mem_range, ownIdx, pivIdx, hlen]; omega)
    (fun p => ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)))
  -- Step C: each departure
  have hC : ∀ j ∈ range (t + 1),
      ∑ p ∈ D.filter (fun p => ownIdx (exH P l) (exX P l) l par asg p.2 = j),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) ≤
      (d : ℝ) ^ 4 * preVal (bareWindow P ρ) w j := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨hu, hPj⟩ := hpre hjt
    unfold preVal
    rw [dif_pos (hjt.trans ht)]
    exact per_dep hd H_ear_traj P (exH P l) (exX P l) l hlen par asg hpar hHG hout hasg' K h ρ hρ
      hjt _ hu hPj
  -- Step D: the departures add up to the cumulative window charge
  have hD' : ∑ j ∈ range (t + 1), preVal (bareWindow P ρ) w j ≤
      1 + cumSum P.bareLiveP (bareWindow P ρ) N w := by
    rw [cumSum_eq, Finset.sum_range_succ, add_comm]
    refine add_le_add ?_ ?_
    · unfold preVal
      rw [dif_pos ht]
      unfold bareWindow
      linarith [(P.bareSurv_bounds hd ρ t (wpre w t ht)).1]
    · calc ∑ j ∈ range t, preVal (bareWindow P ρ) w j
          = ∑ j ∈ range t, preVal (fun s u => if P.bareLiveP s u then bareWindow P ρ s u else 0)
              w j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjt : j ≤ t := (Finset.mem_range.1 hj).le
            unfold preVal
            rw [dif_pos (hjt.trans ht), dif_pos (hjt.trans ht)]
            beta_reduce
            rw [if_pos (hpre hjt).1]
        _ ≤ ∑ j ∈ range N, preVal (fun s u => if P.bareLiveP s u then bareWindow P ρ s u else 0)
              w j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
              fun j _ _ => ?_
            unfold preVal
            split_ifs with h1
            · beta_reduce
              split_ifs
              · unfold bareWindow
                linarith [(P.bareSurv_bounds hd ρ j (wpre w j h1)).2]
              · exact le_rfl
            · exact le_rfl
  calc shortW (exH P l) (exX P l) d par asg K h
      ≤ ∑ p ∈ D, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) := hA
    _ = ∑ j ∈ range (t + 1), ∑ p ∈ D.filter (fun p => ownIdx (exH P l) (exX P l) l par asg p.2 = j),
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) := hB.symm
    _ ≤ ∑ j ∈ range (t + 1), (d : ℝ) ^ 4 * preVal (bareWindow P ρ) w j := Finset.sum_le_sum hC
    _ = (d : ℝ) ^ 4 * ∑ j ∈ range (t + 1), preVal (bareWindow P ρ) w j := by rw [Finset.mul_sum]
    _ ≤ (d : ℝ) ^ 4 * (1 + cumSum P.bareLiveP (bareWindow P ρ) N w) :=
        mul_le_mul_of_nonneg_left hD' hdpos

end onePrefix

/-! ## 5. The charge: maximum over the scales `h ≤ n` -/

/-- The window at scale `h`: `ρ_h = min(2Kh+4, n+1)`. -/
private def rhoW (K n h : ℕ) : ℕ := min (2 * K * h + 4) (n + 1)

private lemma rhoW_pos (K n h : ℕ) : 1 ≤ rhoW K n h := by unfold rhoW; omega

private lemma rhoW_le (K n h : ℕ) : rhoW K n h ≤ 2 * K * h + 4 := min_le_left _ _

private lemma rhoW_large (K n h : ℕ) (hnh : n ≤ h) : rhoW K n h = rhoW K n n := by
  unfold rhoW
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  · have h1 : n ≤ K * n := Nat.le_mul_of_pos_left n hK
    have h2 : K * n ≤ K * h := Nat.mul_le_mul_left K hnh
    rw [Nat.mul_assoc, Nat.mul_assoc]
    rw [min_eq_right (by omega), min_eq_right (by omega)]

/-- The charge at scale `h`: `Z_h = 1 + Σ_{s<N, bare-live} bareWindow ρ_h s`. -/
private noncomputable def ZrW {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (K n N h : ℕ) (w : Word d N) : ℝ :=
  1 + cumSum P.bareLiveP (bareWindow P (rhoW K n h)) N w

/-- The charge: `Z = max_{h ≤ n} Z_h / (h + 1)`. -/
private noncomputable def ZW {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (K n N : ℕ) (w : Word d N) : ℝ :=
  (range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    (fun h => ZrW P K n N h w / ((h : ℝ) + 1))

/-- **[F-SHORT] Short ears** (forest.md §2.1), node-file form (report §11.2): the frozen statement
of `short_charged` with the `may_assume` hypotheses `H_cond_path_mass` (unused) and
`H_ear_traj`. -/
theorem short_charged {d : ℕ} (hd : 2 ≤ d) (K : ℕ) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (shortQ d K) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (2 * (2 * (K : ℝ) + 4)), 2 + 1 / (2 * Real.log 2), (d : ℝ) ^ 4, by positivity,
    by positivity, ?_⟩
  intro V _ _ P n hn N
  have hWnn : ∀ r t (w : Word d t), 0 ≤ bareWindow P r t w := fun r t w => by
    unfold bareWindow; linarith [(P.bareSurv_bounds hd r t w).2]
  have hch : ∀ h, IsCharge d N n (1 / (2 * (rhoW K n h : ℝ)))
      (1 + 1 / (2 * (rhoW K n h : ℝ) * Real.log 2)) (ZrW P K n N h) := fun h =>
    isCharge_of_unifRem P (bareWindow P (rhoW K n h)) (hWnn _)
      (by exact_mod_cast (rhoW_pos K n h)) (bare_window_unifRem P hd (rhoW K n h)) N n
  have hZr1 : ∀ h w, 1 ≤ ZrW P K n N h w := fun h w => (hch h).1 w
  have hZge : ∀ w h, h ≤ n → ZrW P K n N h w / ((h : ℝ) + 1) ≤ ZW P K n N w := fun w h hh =>
    Finset.le_sup' (fun h => ZrW P K n N h w / ((h : ℝ) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
  have hZ1 : ∀ w, 1 ≤ ZW P K n N w := fun w => by
    have := hZge w 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_add, div_one] at this
    linarith [hZr1 0 w]
  refine ⟨ZW P K n N, ⟨hZ1, ?_⟩, ?_⟩
  · -- the exponential moment
    have hexp : ∀ w, Real.exp (1 / (2 * (2 * (K : ℝ) + 4)) * ZW P K n N w) ≤
        ∑ h ∈ range (n + 1), Real.exp (1 / (2 * (rhoW K n h : ℝ)) * ZrW P K n N h w) := by
      intro w
      obtain ⟨h₀, hh₀, he⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
        (fun h => ZrW P K n N h w / ((h : ℝ) + 1))
      have hZ : ZW P K n N w = ZrW P K n N h₀ w / ((h₀ : ℝ) + 1) := he
      rw [hZ]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun h => Real.exp (1 / (2 * (rhoW K n h : ℝ)) * ZrW P K n N h w))
        (fun _ _ => (Real.exp_pos _).le) hh₀)
      refine Real.exp_le_exp.2 ?_
      have hZ0 : 0 ≤ ZrW P K n N h₀ w := by linarith [hZr1 h₀ w]
      have hρ1 : (1 : ℝ) ≤ rhoW K n h₀ := by exact_mod_cast rhoW_pos K n h₀
      have hρ2 : (rhoW K n h₀ : ℝ) ≤ (2 * K + 4) * (h₀ + 1) := by
        have h1 : ((rhoW K n h₀ : ℕ) : ℝ) ≤ ((2 * K * h₀ + 4 : ℕ) : ℝ) := by
          exact_mod_cast rhoW_le K n h₀
        push_cast at h1
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
        nlinarith
      have e1 : 1 / (2 * (2 * (K : ℝ) + 4)) * (ZrW P K n N h₀ w / ((h₀ : ℝ) + 1)) =
          ZrW P K n N h₀ w / (2 * ((2 * K + 4) * (h₀ + 1))) := by
        field_simp
      have e2 : 1 / (2 * (rhoW K n h₀ : ℝ)) * ZrW P K n N h₀ w =
          ZrW P K n N h₀ w / (2 * (rhoW K n h₀ : ℝ)) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_left hZ0 (by positivity) (by linarith)
    have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    calc ∑ w : Word d N, mass d N * Real.exp (1 / (2 * (2 * (K : ℝ) + 4)) * ZW P K n N w)
        ≤ ∑ w : Word d N, mass d N *
            ∑ h ∈ range (n + 1), Real.exp (1 / (2 * (rhoW K n h : ℝ)) * ZrW P K n N h w) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hexp w) (by unfold mass; positivity)
      _ = ∑ h ∈ range (n + 1), ∑ w : Word d N,
            mass d N * Real.exp (1 / (2 * (rhoW K n h : ℝ)) * ZrW P K n N h w) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ h ∈ range (n + 1), (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * Real.log 2)) := by
          refine Finset.sum_le_sum fun h _ => (hch h).2.trans ?_
          refine Real.rpow_le_rpow_of_exponent_le hbase ?_
          have hρ1 : (1 : ℝ) ≤ rhoW K n h := by exact_mod_cast rhoW_pos K n h
          have : 1 / (2 * (rhoW K n h : ℝ) * Real.log 2) ≤ 1 / (2 * Real.log 2) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      _ = ((n : ℝ) + 1) * (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * Real.log 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * Real.log 2)) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * (n : ℝ) + 2) ^ (2 + 1 / (2 * Real.log 2)) := by
          rw [show (2 : ℝ) + 1 / (2 * Real.log 2) = 1 + (1 + 1 / (2 * Real.log 2)) by ring,
            Real.rpow_add (by positivity) 1 (1 + 1 / (2 * Real.log 2)), Real.rpow_one]
  · -- the bound at every prefix and scale
    intro w t ht hl a ha h hh
    obtain ⟨hpar, hasg⟩ := ha
    have hρ : min (2 * K * h + 4) (P.S.card + 1) ≤ rhoW K n h :=
      min_le_min le_rfl (Nat.succ_le_succ hn)
    have hpp := per_prefix hd H_ear_traj P w t ht hl a.1 a.2 hpar hasg K h (rhoW K n h) hρ
    have hZr : ZrW P K n N h w ≤ ((h : ℝ) + 1) * ZW P K n N w := by
      rcases le_or_gt h n with hhn | hhn
      · have := hZge w h hhn
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      · have e : ZrW P K n N h w = ZrW P K n N n w := by
          unfold ZrW; rw [rhoW_large K n h hhn.le]
        have := hZge w n le_rfl
        rw [div_le_iff₀ (by positivity)] at this
        have hn' : (n : ℝ) ≤ h := by exact_mod_cast hhn.le
        have := hZ1 w
        rw [e]
        nlinarith
    show shortW _ _ d a.1 a.2 K h ≤ (d : ℝ) ^ 4 * ((h : ℝ) + 1) * ZW P K n N w
    calc shortW _ _ d a.1 a.2 K h ≤ (d : ℝ) ^ 4 * ZrW P K n N h w := hpp
      _ ≤ (d : ℝ) ^ 4 * (((h : ℝ) + 1) * ZW P K n N w) :=
          mul_le_mul_of_nonneg_left hZr (by positivity)
      _ = (d : ℝ) ^ 4 * ((h : ℝ) + 1) * ZW P K n N w := by ring

/-- The same theorem under the task name (`short_charged_proof`): the frozen statement of
`short_charged` from the frozen statements `cond_path_mass` and `ear_traj` (as the propositions
`RouteMassStmt d` and `EarTrajStmt d` of `SCForestDefsNodes.lean`). -/
theorem short_charged_proof {d : ℕ} (hd : 2 ≤ d) (K : ℕ) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) :
    Charged d (extAdm d) (fun h => (h : ℝ) + 1) (shortQ d K) :=
  short_charged hd K H_cond_path_mass H_ear_traj

end N
end SCForest
end CritFPTAS
