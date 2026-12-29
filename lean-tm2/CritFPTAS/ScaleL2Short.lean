import CritFPTAS.ScaleL2Indep

/-!
# Lemma 2 (round 6, prover round 2): L2-SHORT, the exact shorter-route identity

`l2_short_proof` (= `l2_short` in `ScaleL2Geo`). Two launch letters select the same slot `a`;
the target slot `b` is later in the first (`z` present) and earlier in the second (`z` erased at
the launch). Then the clean value of reaching a depth-one vertex `B - 1` moves after the entry is
exactly `d` times the clean value of reaching `z` `B` moves after the entry.

**The trap of the handoff** (`lW_agree` does not apply to the two bottom configurations, which are
isomorphic but carry different slot labels) is avoided by an explicit computation along the route
(part A): at a route row whose obstruction (the absent vertex `v`, resp. `z`) is at inward distance
`δ`, with everything else present to the depth read by the weights,
* `zTrunc m = zRoute d m δ` (`zTrunc_route`; full side subtrees give `q`, the failed inward slot
  gives `1`),
* `FullR R' ↔ R' < δ` (`fullR_route`),
* the weight of an inward letter is `lamRoute d R M δ` (`lW_route`; it is `1` for `δ > R`),
* each inward move has probability `1/d`, so the exact-time value of reaching the level just
  above the obstruction is `gRoute d R M (δ - 1)` (`atW_route_exact`).
Above depth `m₀ = R + M + 1` the two scenarios are twins (`Twin`, `en_twin_lW`); at depth `m₀`
the explicit values satisfy `gRoute (m₀ - 1) = d · gRoute m₀` because `lamRoute (m₀ + 1) = 1`
(part B).
-/

namespace CritFPTAS

open Finset DeletionTree

/-- `zTrunc m` at a route row whose obstruction is at inward distance `δ`. -/
noncomputable def zRoute (d : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => qd d
  | m + 1, δ => 1 / (1 + lamc d * ((if δ ≤ 1 then 1 else zRoute d m (δ - 1)) * qd d ^ (d - 1)))

/-- The weight of an inward letter at obstruction distance `δ ≥ 2`. -/
noncomputable def lamRoute (d R M δ : ℕ) : ℝ :=
  if R < δ then 1 else
    (d : ℝ) * Real.sqrt ((1 - zRoute d (M + 1) δ) * (1 - zRoute d M (δ - 1)))

/-- The exact-time value of the inward route over `m` moves (obstruction just below the end). -/
noncomputable def gRoute (d R M : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => lamRoute d R M (m + 2) / d * gRoute d R M m

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## A. Explicit values along the route -/

/-- The slots of a route row: one towards the parent, the others towards children. -/
theorem route_slots {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {qf : List (Fin d)}
    {lo Lmax h t L : ℕ} (hL : 1 ≤ L) (hLq : L + 1 ≤ qf.length) (hLn : L + 2 ≤ n) {t' : ℕ}
    {w' : Word d t'} {st' : WalkState V} (hR : P.RouteInv st qf lo Lmax h t L w' st') {i₀ : Fin d}
    (hi₀ : qf.take (L + 1) = qf.take L ++ [i₀]) :
    ∃ j₀ par, P.Xat st (qf.take (L - 1)) par ∧ P.slots st'.cur st'.pred j₀ = some par ∧
      ∀ j, j ≠ j₀ → ∃ i x, i ≠ i₀ ∧ P.slots st'.cur st'.pred j = some x ∧
        P.Xat st (qf.take L ++ [i]) x := by
  have hlen : (qf.take L).length = L := by simp; omega
  have hq : qf.take L ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
  obtain ⟨par, -, hpar⟩ := hb.pres (qf.take (L - 1)) (by simp; omega)
  obtain ⟨y, hy, hyX⟩ := hR.pred (by omega)
  rw [hi₀] at hyX
  have hdl : (qf.take L).dropLast = qf.take (L - 1) := by
    have := l2_dropLast_take qf (L - 1) (by omega)
    rwa [show L - 1 + 1 = L by omega] at this
  obtain ⟨j₀, hj₀, hoth⟩ := P.l2_endpoint_slots hb hq (by rw [hlen]; omega) hR.run hR.cur hy hyX
    (by rw [hdl]; exact hpar)
  exact ⟨j₀, par, hpar, hj₀, hoth⟩

/-- **Outward children of a route row are full.** -/
theorem route_out_full (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {qf : List (Fin d)} {lo Lmax h t L : ℕ} (hLmax : Lmax ≤ n) (hL : 1 ≤ L)
    (hLq : L + 1 ≤ qf.length) (hlo : lo ≤ L + 1) {t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hR : P.RouteInv st qf lo Lmax h t L w' st') {i₀ : Fin d}
    (hi₀ : qf.take (L + 1) = qf.take L ++ [i₀]) {j₀ : Fin d} {par : V}
    (hpar : P.Xat st (qf.take (L - 1)) par) (hj₀ : P.slots st'.cur st'.pred j₀ = some par)
    (hoth : ∀ j, j ≠ j₀ → ∃ i x, i ≠ i₀ ∧ P.slots st'.cur st'.pred j = some x ∧
      P.Xat st (qf.take L ++ [i]) x)
    (π : Equiv.Perm (Fin d)) (j : Fin d) (hj : π j ≠ j₀) (K : ℕ) (hK : L + 1 + K ≤ Lmax) :
    (P.toTree hd).live (ext w' (π, j)) ∧ (P.toTree hd).FullR K (ext w' (π, j)) := by
  have hlen : (qf.take L).length = L := by simp; omega
  have hhd : ∀ r : List (Fin d), (qf.take L ++ r).head? = qf.head? := by
    intro r
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    cases qf with
    | nil => simp at hLq
    | cons c qf' => simp
  have hnb : ∀ i, i ≠ i₀ → ∀ r : List (Fin d), ¬ (qf.take (L + 1) <+: qf.take L ++ i :: r) := by
    intro i hi r hpre
    rw [hi₀, List.prefix_append_right_inj] at hpre
    exact hi (List.cons_prefix_cons.1 hpre).1.symm
  obtain ⟨i, x, hi, hsl, hX⟩ := hoth (π j) hj
  have hxR : x ∈ st'.R := hR.pres (qf.take L ++ [i]) (by simp; omega) (by simp; omega) (hhd _)
    (by simpa using hnb i hi []) x hX
  set st'' : WalkState V := ⟨(st'.R.erase st'.cur) \ P.earlier st' π j, x, some st'.cur⟩
  have hrun'' : P.run (ext w' (π, j)) = some st'' := by
    rw [P.run_ext, hR.run]; unfold step; simp [hsl, hxR, st'']
  refine ⟨(P.en_live_iff _).2 ⟨_, hrun''⟩, ?_⟩
  refine P.l2_down_full hd hb K (qf.take L ++ [i]) (by simp) (by simp; omega) _ st'' hrun'' hX
    ⟨st'.cur, rfl, by simpa using hR.cur⟩ ?_
  intro p'' hp'' x' hx'
  have hx'₀ : x' ∈ st'.R := hR.pres (qf.take L ++ [i] ++ p'') (by simp; omega) (by simp; omega)
    (by rw [List.append_assoc]; exact hhd _) (by simpa using hnb i hi p'') x' hx'
  refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hx'₀⟩, fun hE => ?_⟩
  · exact P.l2_Xat_ne_of_len hb (by simp; omega) (by rw [hlen]; omega) (by simp) hx' hR.cur
  · obtain ⟨m, hm, hmx⟩ := P.mem_earlier.1 hE
    by_cases hmj : π m = j₀
    · rw [hmj, hj₀] at hmx
      cases hmx
      exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp; omega) hx' hpar rfl
    · obtain ⟨i', x₂, -, hsl₂, hX₂⟩ := hoth (π m) hmj
      rw [hsl₂] at hmx
      cases hmx
      have h3 := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx' hX₂
      simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
        List.cons.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have hxx : x' = x := P.en_Xat_unique st (by simpa using hX₂) hX
      subst hxx
      have := π.injective (P.slot_inj _ _ _ _ _ hsl₂ hsl)
      exact absurd this (ne_of_lt hm)

/-- **The inward child of a route row**: dead at the obstruction, otherwise on the route. -/
theorem route_in {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {qf : List (Fin d)}
    (hqf : qf.length + 1 ≤ n) {Lmax h t L : ℕ} (hLmax : Lmax ≤ n) (hhL : h + 1 ≤ L)
    (hLq : L + 1 ≤ qf.length) {t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hR : P.RouteInv st qf (h + 1) Lmax h t L w' st') {par : V}
    (hpar : P.Xat st (qf.take (L - 1)) par) (ℓ : Letter d)
    (hℓ : P.slots st'.cur st'.pred (ℓ.1 ℓ.2) = some par) :
    (L = h + 1 → ¬ P.live (ext w' ℓ)) ∧
    (h + 2 ≤ L → L - 1 ≤ Lmax → ∃ st'', P.run (ext w' ℓ) = some st'' ∧
      P.RouteInv st qf (h + 1) Lmax h t (L - 1) (ext w' ℓ) st'') := by
  constructor
  · intro hL
    have hparR := (hR.obs par (by rw [show h = L - 1 by omega]; exact hpar)).1
    unfold live; rw [P.run_ext, hR.run]; simp [step, hℓ, hparR]
  · intro hL hLm
    have hhd : (qf.take (L - 1)).head? = qf.head? := by
      obtain ⟨L', hL'⟩ : ∃ L', L - 1 = L' + 1 := ⟨L - 2, by omega⟩
      rw [hL']
      cases qf with
      | nil => simp at hLq
      | cons c qf' => simp
    have hparR : par ∈ st'.R := hR.pres _ (by simp; omega) (by simp; omega) hhd
      (fun hpre => by have := hpre.length_le; simp at this; omega) par hpar
    set st'' : WalkState V := ⟨(st'.R.erase st'.cur) \ P.earlier st' ℓ.1 ℓ.2, par, some st'.cur⟩
    have hstep : P.step st' ℓ = some st'' := by unfold step; simp [hℓ, hparR, st'']
    have hrun'' : P.run (ext w' ℓ) = some st'' := by rw [P.run_ext, hR.run]; exact hstep
    refine ⟨st'', hrun'', ?_⟩
    have hR' : P.RouteInv st qf (h + 1) Lmax h t (L - 1 + 1) w' st' := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)]
    rcases P.route_move hb hqf hLmax (by omega) hR' hstep with h1 | ⟨i, h1⟩
    · exact h1
    · exfalso
      have h2 : P.Xat st (qf.take (L - 1)) st''.cur := hpar
      have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) h1 h2
      have := congrArg List.length this
      simp at this; omega

/-- **`zTrunc` on the route.** -/
theorem zTrunc_route (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {qf : List (Fin d)} (hqf : qf.length + 1 ≤ n) {Lmax h t : ℕ} (hLmax : Lmax ≤ n) :
    ∀ (m L : ℕ) {t' : ℕ} (w' : Word d t') (st' : WalkState V),
      P.RouteInv st qf (h + 1) Lmax h t L w' st' → h + 1 ≤ L → L + 1 ≤ qf.length →
        L + m ≤ Lmax → (P.toTree hd).zTrunc m w' = zRoute d m (L - h) := by
  classical
  intro m
  induction m with
  | zero => intro L t' w' st' _ _ _ _; simp [DeletionTree.zTrunc, zRoute]
  | succ m ih =>
    intro L t' w' st' hR hhL hLq hLm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, qf.take (L + 1) = qf.take L ++ [i₀] :=
      ⟨_, take_succ_eq (by omega)⟩
    obtain ⟨j₀, par, hpar, hj₀, hoth⟩ := P.route_slots hb (by omega) hLq (by omega) hR hi₀
    have hprod : ∏ j : Fin d, (if (P.toTree hd).live (ext w' (1, j)) then
        (P.toTree hd).zTrunc m (ext w' (1, j)) else 1) =
        (if L - h ≤ 1 then 1 else zRoute d m (L - h - 1)) * qd d ^ (d - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hin := P.route_in hb hqf hLmax hhL hLq hR hpar (1, j₀) (by simpa using hj₀)
      congr 1
      · by_cases hδ : L - h ≤ 1
        · have hnl : ¬ (P.toTree hd).live (ext w' (1, j₀)) := hin.1 (by omega)
          rw [if_pos hδ, if_neg hnl]
        · rw [if_neg hδ]
          obtain ⟨st'', hrun'', hR''⟩ := hin.2 (by omega) (by omega)
          have hl : (P.toTree hd).live (ext w' (1, j₀)) := (P.en_live_iff _).2 ⟨_, hrun''⟩
          rw [if_pos hl, ih (L - 1) _ st'' hR'' (by omega) (by omega) (by omega)]
          congr 1; omega
      · rw [Finset.prod_congr rfl (g := fun _ => qd d), Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        intro j hj
        have hjj : (1 : Equiv.Perm (Fin d)) j ≠ j₀ := by
          simpa using (Finset.mem_erase.1 hj).1
        obtain ⟨hl, hf⟩ := P.route_out_full hd hb hLmax (by omega) hLq (by omega) hR hi₀ hpar hj₀
          hoth 1 j hjj m (by omega)
        rw [if_pos hl, (P.toTree hd).ep_zTrunc_full hd m _ hf]
    simp only [DeletionTree.zTrunc, zRoute]
    rw [hprod]


/-- **`FullR` on the route**: full to depth `R'` iff the obstruction is farther than `R'`. -/
theorem fullR_route (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {qf : List (Fin d)} (hqf : qf.length + 1 ≤ n) {Lmax h t : ℕ} (hLmax : Lmax ≤ n) :
    ∀ (R' L : ℕ) {t' : ℕ} (w' : Word d t') (st' : WalkState V),
      P.RouteInv st qf (h + 1) Lmax h t L w' st' → h + 1 ≤ L → L + 1 ≤ qf.length →
        L + R' ≤ Lmax → ((P.toTree hd).FullR R' w' ↔ R' < L - h) := by
  intro R'
  induction R' with
  | zero => intro L t' w' st' _ hhL _ _; exact ⟨fun _ => by omega, fun _ => trivial⟩
  | succ R' ih =>
    intro L t' w' st' hR hhL hLq hLm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, qf.take (L + 1) = qf.take L ++ [i₀] :=
      ⟨_, take_succ_eq (by omega)⟩
    obtain ⟨j₀, par, hpar, hj₀, hoth⟩ := P.route_slots hb (by omega) hLq (by omega) hR hi₀
    show (∀ ℓ : Letter d, (P.toTree hd).live (ext w' ℓ) ∧ (P.toTree hd).FullR R' (ext w' ℓ)) ↔ _
    constructor
    · intro hall
      obtain ⟨hl, hf⟩ := hall (1, j₀)
      have hin := P.route_in hb hqf hLmax hhL hLq hR hpar (1, j₀) (by simpa using hj₀)
      by_cases hδ : L = h + 1
      · exact absurd hl (hin.1 hδ)
      · obtain ⟨st'', hrun'', hR''⟩ := hin.2 (by omega) (by omega)
        have := (ih (L - 1) _ st'' hR'' (by omega) (by omega) (by omega)).1 hf
        omega
    · intro hlt ℓ
      by_cases hℓ : ℓ.1 ℓ.2 = j₀
      · have hin := P.route_in hb hqf hLmax hhL hLq hR hpar ℓ (by rw [hℓ]; exact hj₀)
        obtain ⟨st'', hrun'', hR''⟩ := hin.2 (by omega) (by omega)
        exact ⟨(P.en_live_iff _).2 ⟨_, hrun''⟩,
          (ih (L - 1) _ st'' hR'' (by omega) (by omega) (by omega)).2 (by omega)⟩
      · exact P.route_out_full hd hb hLmax (by omega) hLq (by omega) hR hi₀ hpar hj₀ hoth ℓ.1 ℓ.2
          hℓ R' (by omega)

/-- **The weight of an inward letter on the route.** -/
theorem lW_route (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {qf : List (Fin d)} (hqf : qf.length + 1 ≤ n) {Lmax h t L : ℕ} (hLmax : Lmax ≤ n)
    {t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hR : P.RouteInv st qf (h + 1) Lmax h t L w' st') (hhL : h + 2 ≤ L)
    (hLq : L + 1 ≤ qf.length) (hLR : L + R ≤ Lmax) (hLM : L + M + 1 ≤ Lmax) {par : V}
    (hpar : P.Xat st (qf.take (L - 1)) par) (ℓ : Letter d)
    (hℓ : P.slots st'.cur st'.pred (ℓ.1 ℓ.2) = some par) :
    (P.toTree hd).lW R M w' ℓ = lamRoute d R M (L - h) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, qf.take (L + 1) = qf.take L ++ [i₀] :=
    ⟨_, take_succ_eq (by omega)⟩
  obtain ⟨j₀, par', hpar', hj₀, hoth⟩ := P.route_slots hb (by omega) hLq (by omega) hR hi₀
  have hpp : par' = par := P.en_Xat_unique st hpar' hpar
  subst hpp
  have hℓj : ℓ.1 ℓ.2 = j₀ := P.slot_inj _ _ _ _ _ hℓ hj₀
  have hfull := P.fullR_route hd hb hqf hLmax R L w' st' hR (by omega) hLq hLR
  have hin := P.route_in hb hqf hLmax (by omega) hLq hR hpar' ℓ hℓ
  obtain ⟨st'', hrun'', hR''⟩ := hin.2 hhL (by omega)
  have hl : (P.toTree hd).live (ext w' ℓ) := (P.en_live_iff _).2 ⟨_, hrun''⟩
  have hzin : (P.toTree hd).zTrunc M (ext w' ℓ) = zRoute d M (L - h - 1) := by
    rw [P.zTrunc_route hd hb hqf hLmax M (L - 1) _ st'' hR'' (by omega) (by omega) (by omega)]
    congr 1; omega
  unfold DeletionTree.lW lamRoute
  by_cases hF : (P.toTree hd).FullR R w'
  · rw [if_pos hF, if_pos (hfull.1 hF)]
  · rw [if_neg hF, if_neg (fun h' => hF (hfull.2 h')), if_pos hl]
    have hzc : (P.toTree hd).zcT M w' ℓ.1 ℓ.2 = zRoute d M (L - h - 1) := by
      unfold DeletionTree.zcT; rw [if_pos hl]; exact hzin
    have hprod : ∏ j, (P.toTree hd).zcT M w' ℓ.1 j = zRoute d M (L - h - 1) * qd d ^ (d - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ.2), hzc]
      congr 1
      rw [Finset.prod_congr rfl (g := fun _ => qd d), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      intro j hj
      have hjj : ℓ.1 j ≠ j₀ := by
        rw [← hℓj]; exact fun h' => (Finset.mem_erase.1 hj).1 (ℓ.1.injective h')
      obtain ⟨hl', hf'⟩ := P.route_out_full hd hb hLmax (by omega) hLq (by omega) hR hi₀ hpar' hj₀
        hoth ℓ.1 j hjj M (by omega)
      unfold DeletionTree.zcT; rw [if_pos hl', (P.toTree hd).ep_zTrunc_full hd M _ hf']
    have hzp : (P.toTree hd).zParT M w' ℓ.1 = zRoute d (M + 1) (L - h) := by
      unfold DeletionTree.zParT; rw [hprod]
      simp only [zRoute]; rw [if_neg (by omega)]
    rw [hzp, hzc]

/-- **The exact-time value along the route** (each inward move has probability `1/d`). -/
theorem atW_route_exact (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {b : Fin d} {qf : List (Fin d)} (hqf : qf.length + 1 ≤ n) {Lmax h t : ℕ} (hLmax : Lmax ≤ n)
    {T : Set V} (hT : ∀ y ∈ T, P.InTree st b h y)
    (hTe : ∀ x, P.Xat st (qf.take (h + 1)) x → x ∈ T) :
    ∀ (m : ℕ) {t' : ℕ} (w' : Word d t') (st' : WalkState V),
      P.RouteInv st qf (h + 1) Lmax h t (h + 1 + m) w' st' → h + 1 + m + 1 ≤ qf.length →
        h + 1 + m + R ≤ Lmax → h + 1 + m + M + 1 ≤ Lmax →
        P.atW ((P.toTree hd).lFac R M) T (fun _ _ => 1) m t' w' = gRoute d R M m := by
  classical
  intro m
  induction m with
  | zero =>
    intro t' w' st' hR _ _ _
    have hin : st'.cur ∈ T := hTe _ (by simpa using hR.cur)
    simp only [atW, hR.run, if_pos hin, gRoute]
  | succ m ih =>
    intro t' w' st' hR hLq hLR hLM
    set L := h + 1 + (m + 1) with hL
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, qf.take (L + 1) = qf.take L ++ [i₀] :=
      ⟨_, take_succ_eq (by omega)⟩
    obtain ⟨j₀, par, hpar, hj₀, hoth⟩ := P.route_slots hb (by omega) (by omega) (by omega) hR hi₀
    rw [P.atW_succ_of_run hR.run]
    have hR' : P.RouteInv st qf (h + 1) Lmax h t (h + 1 + m + 1) w' st' := by
      rwa [show h + 1 + m + 1 = L by omega]
    have key : ∀ ℓ : Letter d, (P.toTree hd).lFac R M t' w' ℓ *
        P.atW ((P.toTree hd).lFac R M) T (fun _ _ => 1) m (t' + 1) (ext w' ℓ) =
        (fun j => if j = j₀ then lamRoute d R M (m + 2) * gRoute d R M m else 0) (ℓ.1 ℓ.2) := by
      intro ℓ
      by_cases hℓ : ℓ.1 ℓ.2 = j₀
      · simp only [if_pos hℓ]
        have hℓ' : P.slots st'.cur st'.pred (ℓ.1 ℓ.2) = some par := by rw [hℓ]; exact hj₀
        have hlw := P.lW_route hd R M hb hqf hLmax hR (by omega) (by omega) (by omega) (by omega)
          hpar ℓ hℓ'
        have hin := P.route_in hb hqf hLmax (by omega) (by omega) hR hpar ℓ hℓ'
        obtain ⟨st'', hrun'', hR''⟩ := hin.2 (by omega) (by omega)
        rw [show L - 1 = h + 1 + m by omega] at hR''
        show (P.toTree hd).lW R M w' ℓ * _ = _
        rw [hlw, ih _ st'' hR'' (by omega) (by omega) (by omega), show L - h = m + 2 by omega]
      · simp only [if_neg hℓ]
        by_cases hl : P.live (ext w' ℓ)
        · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
          have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hR.run] at hst''; exact hst''
          rcases P.route_move hb hqf hLmax (by omega) hR' hstep with h1 | ⟨i, h1⟩
          · exfalso
            obtain ⟨u, hu, -, hst⟩ := P.step_eq_some hstep
            have hcu : st''.cur = u := by rw [hst]
            have h2 := h1.cur
            rw [hcu] at h2
            have hup : u = par := P.en_Xat_unique st h2 (by
              rw [show h + 1 + m = L - 1 by omega]; exact hpar)
            rw [hup] at hu
            exact hℓ (P.slot_inj _ _ _ _ _ hu hj₀)
          · have hv : st.cur ∉ st''.R := fun h' => hR.vout ((P.en_step_sub hstep).1 h')
            rw [P.atW_far_zero (P.lFac_nonneg hd R M) hb hT _ m (by omega) _ _ _ hst'' hv
              (P.far_of_Xat hb h1 (by simp; omega) b (by simp; omega)), mul_zero]
        · rw [P.atW_dead _ _ _ m _ hl, mul_zero]
    simp only [key]
    rw [ab_avgL_slot hd (fun j => if j = j₀ then lamRoute d R M (m + 2) * gRoute d R M m else 0),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp only [gRoute]
    ring


/-! ## B. Twins above depth `m₀ = R + M + 1`; the entry; the launch -/

/-- **Descent.** On the route of the entry `qf = b :: i₁ :: p₁` (length `B + 1`), twin rows of the
two scenarios at depth `K ≥ m₀` satisfy `atW (K-1) D₁ = d · atW K {z}`. -/
theorem short_desc (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {a b i₁ : Fin d} {p₁ : List (Fin d)} {B t : ℕ} (hp₁ : p₁.length + 1 = B)
    (hBn : B + 2 ≤ n) (hB : 2 * (R + M + 1) + 4 ≤ B) {z : V} (hz : P.Xat st [b] z) :
    ∀ K, R + M + 1 ≤ K → K ≤ B → ∀ (t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V),
      P.Twin st a w₁ w₂ st₁ st₂ →
      P.RouteInv st (b :: i₁ :: p₁) (0 + 1) B 0 t (K + 1) w₁ st₁ →
      P.RouteInv st (b :: i₁ :: p₁) (1 + 1) B 1 t (K + 1) w₂ st₂ →
      P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1) (K - 1)
          t' w₂ = (d : ℝ) * P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) K t' w₁ := by
  classical
  have hqfl : (b :: i₁ :: p₁).length = B + 1 := by simp; omega
  have hT₁ : ∀ y ∈ ({z} : Set V), P.InTree st b 0 y := fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]; exact ⟨[], rfl, hz⟩
  have hTe₁ : ∀ x, P.Xat st ((b :: i₁ :: p₁).take (0 + 1)) x → x ∈ ({z} : Set V) := fun x hx =>
    Set.mem_singleton_iff.2 (P.en_Xat_unique st hx hz)
  have hT₂ : ∀ y ∈ {x | ∃ i : Fin d, P.Xat st [b, i] x}, P.InTree st b 1 y := fun y hy => by
    obtain ⟨i, hi⟩ := hy; exact ⟨[i], rfl, hi⟩
  have hTe₂ : ∀ x, P.Xat st ((b :: i₁ :: p₁).take (1 + 1)) x →
      x ∈ {x | ∃ i : Fin d, P.Xat st [b, i] x} := fun x hx => ⟨i₁, hx⟩
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro _ t' w₁ w₂ st₁ st₂ _ hR₁ hR₂
    have e1 := P.atW_route_exact hd R M hb (b := b) (qf := b :: i₁ :: p₁) (by omega)
      (Lmax := B) (h := 0) (by omega) hT₁ hTe₁ (R + M + 1) w₁ st₁
      (by rwa [show 0 + 1 + (R + M + 1) = R + M + 1 + 1 by omega]) (by omega) (by omega)
      (by omega)
    have e2 := P.atW_route_exact hd R M hb (b := b) (qf := b :: i₁ :: p₁) (by omega)
      (Lmax := B) (h := 1) (by omega) hT₂ hTe₂ (R + M + 1 - 1) w₂ st₂
      (by rwa [show 1 + 1 + (R + M + 1 - 1) = R + M + 1 + 1 by omega]) (by omega) (by omega)
      (by omega)
    rw [e1, e2, show R + M + 1 - 1 = R + M by omega]
    have hlam : lamRoute d R M (R + M + 2) = 1 := by unfold lamRoute; rw [if_pos (by omega)]
    show gRoute d R M (R + M) = (d : ℝ) * (lamRoute d R M (R + M + 2) / d * gRoute d R M (R + M))
    rw [hlam]; field_simp
  | succ K hK ih =>
    intro hKB t' w₁ w₂ st₁ st₂ hT hR₁ hR₂
    have hcurX : P.Xat st ((b :: i₁ :: p₁).take (K + 1 + 1)) st₁.cur := hR₁.cur
    have hout : ∀ k', k' ≤ K → st₁.cur ∉ P.inner st a k' := by
      rintro k' hk' ⟨j, -, p, hp, hX⟩
      have := hb.inj _ _ (by simp; omega) (by simp; omega) _ hX hcurX
      have := congrArg List.length this
      simp at this; omega
    rw [show K + 1 - 1 = (K - 1) + 1 by omega, P.atW_succ_of_run hR₂.run,
      P.atW_succ_of_run hR₁.run, ← am_avgL_smul]
    congr 1; funext ℓ
    have hlw : (P.toTree hd).lW R M w₁ ℓ = (P.toTree hd).lW R M w₂ ℓ :=
      P.en_twin_lW hd hb a (B := R + M + 1) (by omega) (by omega) (by omega) hT
        (hout _ (by omega)) ℓ
    show (P.toTree hd).lW R M w₂ ℓ * _ = (d : ℝ) * ((P.toTree hd).lW R M w₁ ℓ * _)
    rw [hlw, mul_left_comm]
    congr 1
    obtain ⟨hiff, hT'⟩ := P.en_twin_step hb a (B := 1) le_rfl (by omega) hT (hout 1 (by omega)) ℓ
    by_cases hl : P.live (ext w₁ ℓ)
    · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 hl
      obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hiff.1 hl)
      have hstep₁ : P.step st₁ ℓ = some s₁ := by rw [P.run_ext, hT.run₁] at hs₁; exact hs₁
      have hstep₂ : P.step st₂ ℓ = some s₂ := by rw [P.run_ext, hT.run₂] at hs₂; exact hs₂
      have hT'' := hT' s₁ s₂ hs₁ hs₂
      have hv₁ : st.cur ∉ s₁.R := fun h' => hR₁.vout ((P.en_step_sub hstep₁).1 h')
      have hv₂ : st.cur ∉ s₂.R := fun h' => hR₂.vout ((P.en_step_sub hstep₂).1 h')
      rcases P.route_move hb (by omega) (Lmax := B) (by omega) (by omega) hR₁ hstep₁ with
        h1 | ⟨i, h1⟩ <;>
        rcases P.route_move hb (by omega) (Lmax := B) (by omega) (by omega) hR₂ hstep₂ with
          h2 | ⟨i', h2⟩
      · exact ih (by omega) _ _ _ _ _ hT'' h1 h2
      · exfalso
        have h2' : P.Xat st ((b :: i₁ :: p₁).take (K + 1 + 1) ++ [i']) s₁.cur := by
          rw [hT''.cur]; exact h2
        have := hb.inj _ _ (by simp; omega) (by simp; omega) _ h1.cur h2'
        have := congrArg List.length this
        simp at this; omega
      · exfalso
        have h2' : P.Xat st ((b :: i₁ :: p₁).take (K + 1)) s₁.cur := by
          rw [hT''.cur]; exact h2.cur
        have := hb.inj _ _ (by simp; omega) (by simp; omega) _ h1 h2'
        have := congrArg List.length this
        simp at this; omega
      · rw [P.atW_far_zero (P.lFac_nonneg hd R M) hb hT₂ _ (K - 1) (by omega) _ _ _ hs₂ hv₂
            (P.far_of_Xat hb h2 (by simp; omega) b (by simp; omega)),
          P.atW_far_zero (P.lFac_nonneg hd R M) hb hT₁ _ K (by omega) _ _ _ hs₁ hv₁
            (P.far_of_Xat hb h1 (by simp; omega) b (by simp; omega)), mul_zero]
    · rw [P.atW_dead _ _ _ _ _ hl, P.atW_dead _ _ _ _ _ (fun h' => hl (hiff.2 h')), mul_zero]


/-- **At the first entry.** -/
theorem short_entry (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {a b : Fin d} (hba : b ≠ a) {B t : ℕ} (hB : 2 * (R + M + 1) + 4 ≤ B) (hBn : 2 * B + 4 ≤ n)
    {z : V} (hz : P.Xat st [b] z) {S₂ : Finset V} (hzS₂ : z ∉ S₂)
    {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ st₁' st₂' : WalkState V}
    (hP₁ : P.Pre st a B t w₁ st₁) (hP₂ : P.Pre st a B t w₂ st₂)
    (hA₁ : P.PresAll st a B st₁.R) (hA₂ : P.PresAll st a B st₂.R) (hz₁ : z ∈ st₁.R)
    (hsub₂ : st₂.R ⊆ S₂) {ℓ : Letter d} (hs₁ : P.step st₁ ℓ = some st₁')
    (hs₂ : P.step st₂ ℓ = some st₂') (hin : st₁'.cur ∈ P.inner st a B)
    (hT' : P.Twin st a (ext w₁ ℓ) (ext w₂ ℓ) st₁' st₂') :
    P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1) (B - 1)
        (t' + 1) (ext w₂ ℓ) =
      (d : ℝ) * P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) B (t' + 1) (ext w₁ ℓ) := by
  classical
  have I₁ := P.run_inv w₁ st₁ hP₁.run
  have hcv : st₁.cur ≠ st.cur := fun h => hP₁.vout (h ▸ I₁.cur_mem)
  obtain ⟨u, hu, -, hst₁'⟩ := P.step_eq_some hs₁
  have hcur₁ : st₁'.cur = u := by rw [hst₁']
  have hfar : ∀ b', b' ≠ a → P.Far st b' B st₁'.cur := fun b' hb' => by
    rw [hcur₁]
    exact P.l2_far_entry hb hb' (by omega) hP₁.out (I₁.sub I₁.cur_mem) hcv
      (P.slot_adj _ _ _ _ hu).1
  obtain ⟨c, hca, p, hp, hX⟩ := hin
  have hpB : p.length = B := by
    by_contra hne
    exact hfar c hca p.length (by omega) ⟨p, rfl, hX⟩
  have hv₁ : st.cur ∉ st₁'.R := fun h => hP₁.vout ((P.en_step_sub hs₁).1 h)
  have hv₂ : st.cur ∉ st₂'.R := fun h => hP₂.vout ((P.en_step_sub hs₂).1 h)
  have hrun₁ : P.run (ext w₁ ℓ) = some st₁' := by rw [P.run_ext, hP₁.run]; exact hs₁
  have hrun₂ : P.run (ext w₂ ℓ) = some st₂' := by rw [P.run_ext, hP₂.run]; exact hs₂
  have hX₂ : P.Xat st (c :: p) st₂'.cur := by rw [← hT'.cur]; exact hX
  have hT₁ : ∀ y ∈ ({z} : Set V), P.InTree st b 0 y := fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]; exact ⟨[], rfl, hz⟩
  have hT₂ : ∀ y ∈ {x | ∃ i : Fin d, P.Xat st [b, i] x}, P.InTree st b 1 y := fun y hy => by
    obtain ⟨i, hi⟩ := hy; exact ⟨[i], rfl, hi⟩
  by_cases hcb : c = b
  · subst hcb
    obtain ⟨i₁, p₁, rfl⟩ : ∃ i₁ p₁, p = i₁ :: p₁ := by
      cases p with
      | nil => simp at hpB; omega
      | cons i₁ p₁ => exact ⟨i₁, p₁, rfl⟩
    have hp₁ : p₁.length + 1 = B := by simpa using hpB
    have hA₁' := P.l2_presAll_step hb (by omega) (by omega) hP₁ hA₁ ℓ hs₁
    have hA₂' := P.l2_presAll_step hb (by omega) (by omega) hP₂ hA₂ ℓ hs₂
    have hzI : z ∈ P.inner st a (B - 1) := ⟨c, hba, [], by simp, hz⟩
    have hz₁' : z ∈ st₁'.R :=
      P.en_keep hb a (by omega) (by omega) w₁ st₁ st₁' hP₁.run hP₁.out hP₁.vout ℓ hs₁ z hzI hz₁
    have hzR₂ : z ∉ st₂.R := fun h => hzS₂ (hsub₂ h)
    have hcur₁' : P.Xat st ((c :: i₁ :: p₁).take (B + 1)) st₁'.cur := by
      rw [List.take_of_length_le (by simp; omega)]; exact hX
    have hcur₂' : P.Xat st ((c :: i₁ :: p₁).take (B + 1)) st₂'.cur := by
      rw [List.take_of_length_le (by simp; omega)]; exact hX₂
    have hRI₁ : P.RouteInv st (c :: i₁ :: p₁) (0 + 1) B 0 t (B + 1) (ext w₁ ℓ) st₁' := by
      refine ⟨hrun₁, hcur₁', fun h => by simp at h; omega, ?_, hv₁, ?_⟩
      · intro q' hlo hhi hhd _ x hx
        cases q' with
        | nil => simp at hlo
        | cons c' p' =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          rw [hhd] at hx
          by_cases hp0 : p' = []
          · subst hp0; rw [P.en_Xat_unique st hx hz]; exact hz₁'
          · exact hA₁' c hba p' (List.length_pos_iff.2 hp0) (by simp at hhi; omega) x hx
      · intro x hx
        rw [List.take_zero, P.en_Xat_nil] at hx
        subst hx
        refine ⟨hv₁, ?_⟩
        rw [P.en_eraseTime_out w₁ ℓ st₁ hP₁.run _ hP₁.vout]
        rcases hP₁.lab st.cur (Or.inl rfl) with h | h
        · exact absurd h hP₁.vout
        · exact h.2
    have hRI₂ : P.RouteInv st (c :: i₁ :: p₁) (1 + 1) B 1 t (B + 1) (ext w₂ ℓ) st₂' := by
      refine ⟨hrun₂, hcur₂', fun h => by simp at h; omega, ?_, hv₂, ?_⟩
      · intro q' hlo hhi hhd _ x hx
        cases q' with
        | nil => simp at hlo
        | cons c' p' =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          rw [hhd] at hx
          exact hA₂' c hba p' (by simp at hlo; omega) (by simp at hhi; omega) x hx
      · intro x hx
        rw [show (c :: i₁ :: p₁).take 1 = [c] from rfl] at hx
        rw [P.en_Xat_unique st hx hz]
        refine ⟨fun h => hzR₂ ((P.en_step_sub hs₂).1 h), ?_⟩
        rw [P.en_eraseTime_out w₂ ℓ st₂ hP₂.run _ hzR₂]
        rcases hP₂.lab z (Or.inr hzI) with h | h
        · exact absurd h hzR₂
        · exact h.2
    exact P.short_desc hd R M hb (a := a) hp₁ (by omega) hB hz B (by omega) le_rfl _ _ _ _ _ hT'
      hRI₁ hRI₂
  · have hF := P.far_other hb (Ne.symm hcb) hX (by omega)
    rw [hpB] at hF
    have hF₂ := P.far_other hb (Ne.symm hcb) hX₂ (by omega)
    rw [hpB] at hF₂
    rw [P.atW_far_zero (P.lFac_nonneg hd R M) hb hT₂ _ (B - 1) (by omega) _ _ _ hrun₂ hv₂
        (by rw [show B - 1 + 1 + 1 = B + 1 by omega]; exact hF₂),
      P.atW_far_zero (P.lFac_nonneg hd R M) hb hT₁ _ B (by omega) _ _ _ hrun₁ hv₁ hF, mul_zero]

/-- **Before the first entry.** -/
theorem short_pre (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {a b : Fin d} (hba : b ≠ a) {B t : ℕ} (hB : 2 * (R + M + 1) + 4 ≤ B) (hBn : 2 * B + 4 ≤ n)
    {z : V} (hz : P.Xat st [b] z) {S₂ : Finset V} (hzS₂ : z ∉ S₂) :
    ∀ (k t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V), P.Twin st a w₁ w₂ st₁ st₂ →
      P.Pre st a B t w₁ st₁ → P.Pre st a B t w₂ st₂ → P.PresAll st a B st₁.R →
      P.PresAll st a B st₂.R → z ∈ st₁.R → st₂.R ⊆ S₂ →
        P.preW ((P.toTree hd).lFac R M) (P.inner st a B)
            (fun _ => P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x}
              (fun _ _ => 1) (B - 1)) k t' w₂ =
          (d : ℝ) * P.preW ((P.toTree hd).lFac R M) (P.inner st a B)
            (fun _ => P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) B) k t' w₁ := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _; simp [preW]
  | succ k ih =>
    intro t' w₁ w₂ st₁ st₂ hT hP₁ hP₂ hA₁ hA₂ hz₁ hsub₂
    rw [P.preW_succ_of_run hP₂.run, P.preW_succ_of_run hP₁.run, if_neg hP₁.out, ← hT.cur,
      if_neg hP₁.out, ← am_avgL_smul]
    congr 1; funext ℓ
    have hlw : (P.toTree hd).lW R M w₁ ℓ = (P.toTree hd).lW R M w₂ ℓ :=
      P.en_twin_lW hd hb a (by omega) (by omega) (by omega) hT hP₁.out ℓ
    show (P.toTree hd).lW R M w₂ ℓ * _ = (d : ℝ) * ((P.toTree hd).lW R M w₁ ℓ * _)
    rw [hlw, mul_left_comm]
    congr 1
    obtain ⟨hiff, hT'⟩ := P.en_twin_step hb a (by omega) (by omega) hT hP₁.out ℓ
    by_cases hl : P.live (ext w₁ ℓ)
    · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 hl
      obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hiff.1 hl)
      have hstep₁ : P.step st₁ ℓ = some s₁ := by rw [P.run_ext, hP₁.run] at hs₁; exact hs₁
      have hstep₂ : P.step st₂ ℓ = some s₂ := by rw [P.run_ext, hP₂.run] at hs₂; exact hs₂
      have hT'' := hT' s₁ s₂ hs₁ hs₂
      by_cases hin : s₁.cur ∈ P.inner st a B
      · have hin₂ : s₂.cur ∈ P.inner st a B := by rw [← hT''.cur]; exact hin
        cases k with
        | zero => simp [preW]
        | succ k =>
          rw [P.preW_succ_of_run hs₁, if_pos hin, P.preW_succ_of_run hs₂, if_pos hin₂]
          exact P.short_entry hd R M hb hba hB hBn hz hzS₂ hP₁ hP₂ hA₁ hA₂ hz₁ hsub₂ hstep₁ hstep₂
            hin hT''
      · have hin₂ : s₂.cur ∉ P.inner st a B := by rw [← hT''.cur]; exact hin
        have hzI : z ∈ P.inner st a (B - 1) := ⟨b, hba, [], by simp, hz⟩
        exact ih (t' + 1) (ext w₁ ℓ) (ext w₂ ℓ) s₁ s₂ hT''
          (P.en_pre_step hb a (by omega) (by omega) hP₁ ℓ hstep₁ hin)
          (P.en_pre_step hb a (by omega) (by omega) hP₂ ℓ hstep₂ hin₂)
          (P.l2_presAll_step hb (by omega) (by omega) hP₁ hA₁ ℓ hstep₁)
          (P.l2_presAll_step hb (by omega) (by omega) hP₂ hA₂ ℓ hstep₂)
          (P.en_keep hb a (by omega) (by omega) w₁ st₁ s₁ hP₁.run hP₁.out hP₁.vout ℓ hstep₁ z hzI
            hz₁)
          ((P.en_step_sub hstep₂).1.trans hsub₂)
    · rw [P.preW_dead _ _ _ _ _ hl, P.preW_dead _ _ _ _ _ (fun h' => hl (hiff.2 h')), mul_zero]

/-- **L2-SHORT, proof.** -/
theorem l2_short_proof (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w)
    (ℓ₁ ℓ₂ : Letter d) (b : Fin d) (ha : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2) (hb : b ≠ ℓ₁.1 ℓ₁.2)
    (h₁ : ℓ₁.2 < ℓ₁.1.symm b) (h₂ : ℓ₂.1.symm b < ℓ₂.2) :
    P.cleanE hd R M B (fun _ _ => 1) w ℓ₂ b = (d : ℝ) * P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b := by
  classical
  have hball := P.en_ball hd Nf w st hst hfar
  obtain ⟨z, hzR, hzX⟩ := hball.pres [b] (by simp; omega)
  have hz := P.l2_root_slot hzX
  unfold cleanL cleanE
  rw [hst]
  simp only [hz]
  rw [← ha]
  have hlive : P.live (ext w ℓ₁) ↔ P.live (ext w ℓ₂) := by
    unfold live; rw [P.run_ext, P.run_ext, hst]
    simp only [Option.bind_some]
    unfold step; rw [ha]
    cases P.slots st.cur st.pred (ℓ₂.1 ℓ₂.2) with
    | none => rfl
    | some u => by_cases hu : u ∈ st.R <;> simp [hu]
  by_cases hl : P.live (ext w ℓ₁)
  · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 hl
    obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hlive.1 hl)
    have hstep₁ : P.step st ℓ₁ = some s₁ := by rw [P.run_ext, hst] at hs₁; exact hs₁
    have hstep₂ : P.step st ℓ₂ = some s₂ := by rw [P.run_ext, hst] at hs₂; exact hs₂
    have hT := P.en_twin_launch w hst ℓ₁ ℓ₂ ha s₁ s₂ hstep₁ hstep₂
    have hP₁ := P.en_pre_launch hball (B := B) (by omega) w hst ℓ₁ s₁ hstep₁
    have hP₂ := P.en_pre_launch hball (B := B) (by omega) w hst ℓ₂ s₂ hstep₂
    rw [← ha] at hP₂
    have hA₁ := P.l2_presAll_launch hball (B := B) (by omega) w hst ℓ₁ s₁ hstep₁
    have hA₂ := P.l2_presAll_launch hball (B := B) (by omega) w hst ℓ₂ s₂ hstep₂
    rw [← ha] at hA₂
    have hz₁ : z ∈ s₁.R := by
      obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep₁
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hzR⟩, fun hE => ?_⟩
      · intro hzc
        have := hball.inj [b] [] (by simp; omega) (by simp) z hzX ((P.en_Xat_nil st z).2 hzc)
        simp at this
      · obtain ⟨j, hj, hjz⟩ := P.mem_earlier.1 hE
        have := P.slot_inj _ _ _ _ _ hjz hz
        have hj' : j = ℓ₁.1.symm b := by rw [← this]; simp
        rw [hj'] at hj; exact absurd hj (not_lt.2 h₁.le)
    have hz₂ : z ∉ s₂.R := by
      obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep₂
      intro hm
      refine (Finset.mem_sdiff.1 hm).2 (P.mem_earlier.2 ⟨ℓ₂.1.symm b, h₂, ?_⟩)
      simp [hz]
    exact P.short_pre hd R M hball hb hB (by omega) hzX hz₂ P.S.card (t + 1) _ _ s₁ s₂ hT hP₁ hP₂
      hA₁ hA₂ hz₁ subset_rfl
  · rw [P.preW_dead _ _ _ _ _ hl, P.preW_dead _ _ _ _ _ (fun h => hl (hlive.2 h)), mul_zero]

end DirectedProblem

end CritFPTAS
