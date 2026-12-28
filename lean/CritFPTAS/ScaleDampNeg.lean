import CritFPTAS.ScaleLocal
import CritFPTAS.ScaleDampCrit

/-!
# `MomentMax` fails for every negative exponent (the case `p₀ < 0` of `scale_damping`)

`ScaleMain.scale_damping` has no sign hypothesis on `p₀`. For `p₀ < 0` its hypothesis
`∀ P, MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C` is **unsatisfiable**, for every bounded
table, so the case `p₀ < 0` holds vacuously. The witness is the complete `d`-ary tree of height
`h` (`tP d h`), rooted at its root, on which every history of length `≤ h` is live:

* the vacancy at a history of length `t ≤ h` is `vs (h - t)` (the critical tree recursion,
  `tZ`), so `A A^∨ = ∏ d(1 - z) = ∏_{k=1}^{h} d(1 - vs k)` at time `h` (`tProdDP`);
* `(DA)^{p₀} + (A^∨/D)^{p₀} ≥ 2 (A A^∨)^{p₀/2}` for every table (AM–GM; `W = A^∨/D`);
* `∏_{k=1}^{h} d(1 - vs k) → 0` (`CritRec.crit_prod_small`: the fixed point is neutral), so with
  `p₀/2 < 0` the level-`h` moment is unbounded in `h`.

(Remark, not formalized: the conclusion (12) of `scale_damping` also fails for `p₀ < 0` on a
finite-type copy of this family, with `D⁺ = 0`, since `U ≤ 1` and the same AM–GM bound apply. So
the case `p₀ < 0` holds only because the hypothesis is never satisfied.)

This file imports only `ScaleLocal` and `ScaleDampCrit`, so `ScaleMain` can import it; the final
statement `not_momentMax_of_neg` is `∃ h, ¬ MomentMax ((tP d h).toTree hd) ((tP d h).tableFactor tab)
p₀ C` with `MomentMax` (defined in `ScaleMain`) unfolded.
-/

namespace CritFPTAS

open Finset

namespace CritTree

variable {d : ℕ}

/-! ## The complete `d`-ary tree as a directed problem

A vertex is the list of slot indices from it up to the root (newest first); the children of `v`
are `j :: v`, its parent is `v.tail`. -/

/-- Parent–child adjacency. -/
def tAdj (u v : List (Fin d)) : Prop := (u ≠ [] ∧ u.tail = v) ∨ (v ≠ [] ∧ v.tail = u)

theorem tail_ne_self {u : List (Fin d)} (hu : u ≠ []) : u.tail ≠ u := by
  intro h
  have := congrArg List.length h
  cases u with
  | nil => exact hu rfl
  | cons a l => simp at this

/-- The (infinite) `d`-ary tree. -/
def tG (d : ℕ) : SimpleGraph (List (Fin d)) where
  Adj := tAdj
  symm := ⟨fun _ _ (h : tAdj _ _) => Or.symm h⟩
  loopless := ⟨fun u (h : tAdj u u) => by
    rcases h with ⟨hu, h⟩ | ⟨hu, h⟩ <;> exact tail_ne_self hu h⟩

/-- Slots: the children in their own positions; entered from child `j :: v`, slot `j` holds the
parent instead. -/
def tSlots (v : List (Fin d)) (p : Option (List (Fin d))) (j : Fin d) : Option (List (Fin d)) :=
  if p = some (j :: v) then (if v = [] then none else some v.tail) else some (j :: v)

/-- The vertices of height `≤ h`. -/
def tS (d h : ℕ) : Finset (List (Fin d)) :=
  (range (h + 1)).biUnion fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn

theorem mem_tS {h : ℕ} {u : List (Fin d)} : u ∈ tS d h ↔ u.length ≤ h := by
  unfold tS
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    rw [List.length_ofFn]; omega
  · intro hu
    exact ⟨u.length, by omega, u.get, List.ofFn_get u⟩

theorem len_cons_ne_tail (j : Fin d) (v : List (Fin d)) : j :: v ≠ v.tail := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

theorem tSlots_cases {v : List (Fin d)} {p : Option (List (Fin d))} {j : Fin d}
    {u : List (Fin d)} (hs : tSlots v p j = some u) :
    (p = some (j :: v) ∧ v ≠ [] ∧ u = v.tail) ∨ (p ≠ some (j :: v) ∧ u = j :: v) := by
  unfold tSlots at hs
  by_cases h1 : p = some (j :: v)
  · rw [if_pos h1] at hs
    by_cases h2 : v = []
    · rw [if_pos h2] at hs; cases hs
    · rw [if_neg h2] at hs
      exact Or.inl ⟨h1, h2, (Option.some.inj hs).symm⟩
  · rw [if_neg h1] at hs
    exact Or.inr ⟨h1, (Option.some.inj hs).symm⟩

/-- The complete `d`-ary tree of height `h`, rooted at `[]`. -/
noncomputable def tP (d h : ℕ) : DirectedProblem (List (Fin d)) d where
  G := tG d
  decAdj := Classical.decRel _
  S := tS d h
  root := []
  root_mem := mem_tS.2 (Nat.zero_le _)
  slots := tSlots
  slot_adj := by
    intro v p j u hs
    rcases tSlots_cases hs with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩
    · refine ⟨Or.inl ⟨h2, rfl⟩, ?_⟩
      rw [h1]
      intro he
      exact len_cons_ne_tail j v (Option.some.inj he)
    · exact ⟨Or.inr ⟨List.cons_ne_nil _ _, rfl⟩, h1⟩
  slot_inj := by
    intro v p j k u hj hk
    rcases tSlots_cases hj with ⟨h1, _, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases tSlots_cases hk with ⟨h3, _, h4⟩ | ⟨h3, h4⟩
    · rw [h1] at h3
      exact (List.cons.inj (Option.some.inj h3)).1
    · exact absurd h4.symm (len_cons_ne_tail k v)
    · exact absurd h4 (len_cons_ne_tail j v)
    · exact (List.cons.inj h4).1
  slot_cover := by
    intro v p u _ hadj hpu hroot hpadj
    rcases hadj with ⟨hv, hvu⟩ | ⟨hu0, huv⟩
    · cases p with
      | none => exact absurd (hroot rfl) hv
      | some x =>
        rcases hpadj x rfl with ⟨_, hvx⟩ | ⟨hx0, hxv⟩
        · exact absurd (show some x = some u by rw [← hvu, hvx]) hpu
        · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hx0
          simp only [List.tail_cons] at hxv
          subst hxv
          refine ⟨a, ?_⟩
          unfold tSlots
          rw [if_pos rfl, if_neg hv, hvu]
    · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hu0
      simp only [List.tail_cons] at huv
      subst huv
      refine ⟨a, ?_⟩
      unfold tSlots
      rw [if_neg hpu]

/-! ## The walk on the tree -/

/-- The current vertex after a history: the chosen slots, newest first. -/
def tPath {t : ℕ} (w : Word d t) : List (Fin d) := List.ofFn fun i => (w i).1 (w i).2

theorem tPath_length {t : ℕ} (w : Word d t) : (tPath w).length = t := List.length_ofFn

theorem tPath_succ {t : ℕ} (w : Word d (t + 1)) :
    tPath w = (w 0).1 (w 0).2 :: tPath (Fin.tail w) := by
  unfold tPath; rw [List.ofFn_succ]; rfl

theorem tSlots_child {v : List (Fin d)} {p : Option (List (Fin d))} {j : Fin d}
    (hp : ∀ x, p = some x → x.length < v.length + 1) : tSlots v p j = some (j :: v) := by
  unfold tSlots
  rw [if_neg]
  intro he
  have := hp _ he
  simp at this

/-- The run invariant on the tree of height `h`. -/
theorem tRun {h : ℕ} : ∀ {t : ℕ}, t ≤ h → ∀ w : Word d t, ∃ st : WalkState (List (Fin d)),
    (tP d h).run w = some st ∧ st.cur = tPath w ∧ (∀ x, st.pred = some x → x.length < t) ∧
      ∀ u : List (Fin d), u.length ≤ h → tPath w <:+ u → u ∈ st.R
  | 0, _, w => ⟨⟨tS d h, [], none⟩, rfl, by simp [tPath], by simp,
      fun u hu _ => mem_tS.2 hu⟩
  | t + 1, hth, w => by
    obtain ⟨st, hrun, hcur, hpred, hR⟩ := tRun (h := h) (by omega) (Fin.tail w)
    have hlen : st.cur.length = t := by rw [hcur, tPath_length]
    have hsl : ∀ j : Fin d, (tP d h).slots st.cur st.pred j = some (j :: st.cur) := fun j =>
      tSlots_child fun x hx => by rw [hlen]; have := hpred x hx; omega
    have hpw : tPath w = (w 0).1 (w 0).2 :: st.cur := by rw [tPath_succ, hcur]
    have hmem : (w 0).1 (w 0).2 :: st.cur ∈ st.R :=
      hR _ (by simp [hlen]; omega) (by rw [hcur]; exact List.suffix_cons _ _)
    have hstep : (tP d h).step st (w 0) = some ⟨(st.R.erase st.cur) \ (tP d h).earlier st (w 0).1 (w 0).2,
        (w 0).1 (w 0).2 :: st.cur, some st.cur⟩ := by
      unfold DirectedProblem.step
      rw [hsl]
      simp only [if_pos hmem]
    refine ⟨⟨(st.R.erase st.cur) \ (tP d h).earlier st (w 0).1 (w 0).2, (w 0).1 (w 0).2 :: st.cur,
      some st.cur⟩, ?_, hpw.symm, ?_, ?_⟩
    · show ((tP d h).run (Fin.tail w)).bind (fun st => (tP d h).step st (w 0)) = _
      rw [hrun]; exact hstep
    · intro x hx
      cases hx
      omega
    · intro u hu hsuf
      rw [mem_sdiff, mem_erase]
      have hsuf' : tPath (Fin.tail w) <:+ u :=
        (show tPath (Fin.tail w) <:+ tPath w by rw [tPath_succ]; exact List.suffix_cons _ _).trans
          hsuf
      have hle := hsuf.length_le
      rw [tPath_length] at hle
      refine ⟨⟨?_, hR u hu hsuf'⟩, ?_⟩
      · intro he; rw [he, hlen] at hle; omega
      · intro hE
        obtain ⟨k, hk, hku⟩ := (tP d h).mem_earlier.1 hE
        rw [hsl] at hku
        cases hku
        have heq := hsuf.eq_of_length (by simp [tPath_length, hlen])
        rw [hpw] at heq
        have := (w 0).1.injective (List.cons.inj heq).1
        exact absurd hk (by rw [this]; exact lt_irrefl _)

theorem tLive {h t : ℕ} (hth : t ≤ h) (w : Word d t) : (tP d h).live w := by
  obtain ⟨st, hrun, -⟩ := tRun hth w
  show ((tP d h).run w).isSome = true
  rw [hrun]; rfl

theorem tDead {h : ℕ} (w : Word d h) (ℓ : Letter d) : ¬ (tP d h).live (ext w ℓ) := by
  obtain ⟨st, hrun, hcur, hpred, -⟩ := tRun (le_refl h) w
  have hlen : st.cur.length = h := by rw [hcur, tPath_length]
  have hsl : (tP d h).slots st.cur st.pred (ℓ.1 ℓ.2) = some (ℓ.1 ℓ.2 :: st.cur) :=
    tSlots_child fun x hx => by rw [hlen]; have := hpred x hx; omega
  have hsub := ((tP d h).run_inv w st hrun).sub
  have hnot : ℓ.1 ℓ.2 :: st.cur ∉ st.R := fun hm => by
    have := mem_tS.1 (hsub hm)
    simp [hlen] at this
  have hstep : (tP d h).step st ℓ = none := by
    unfold DirectedProblem.step
    rw [hsl]
    simp only [if_neg hnot]
  unfold DirectedProblem.live
  rw [DirectedProblem.run_ext, hrun]
  simp [hstep]

/-! ## Vacancies and `∏ d(1 - z)` on the tree -/

open Classical in
theorem tZ (hd : 2 ≤ d) {h : ℕ} : ∀ k t (w : Word d t), t + k = h →
    ((tP d h).toTree hd).z w = CritRec.vs d k := by
  intro k
  induction k with
  | zero =>
    intro t w htk
    have hth : t = h := by omega
    subst hth
    have hrec := ((tP d t).toTree hd).recurrence w (tLive le_rfl w) 1
    have hp : ∏ j : Fin d, ((if ((tP d t).toTree hd).live (ext w ((1 : Equiv.Perm (Fin d)), j))
        then ((tP d t).toTree hd).z (ext w (1, j)) else 1) / qd d) = (1 / qd d) ^ d := by
      calc _ = ∏ _j : Fin d, (1 / qd d) := prod_congr rfl fun j _ => by
            rw [if_neg (show ¬ ((tP d t).toTree hd).live (ext w (1, j)) from tDead w _)]
        _ = (1 / qd d) ^ d := by rw [prod_const, card_univ, Fintype.card_fin]
    rw [hp] at hrec
    show _ = 1 / (1 + 1 / ((d : ℝ) * qd d) * (1 / qd d) ^ d)
    rw [← hrec, one_div_one_div]
  | succ k ih =>
    intro t w htk
    have hrec := ((tP d h).toTree hd).recurrence w (tLive (by omega) w) 1
    have hp : ∏ j : Fin d, ((if ((tP d h).toTree hd).live (ext w ((1 : Equiv.Perm (Fin d)), j))
        then ((tP d h).toTree hd).z (ext w (1, j)) else 1) / qd d) =
          (CritRec.vs d k / qd d) ^ d := by
      calc _ = ∏ _j : Fin d, (CritRec.vs d k / qd d) := prod_congr rfl fun j _ => by
            rw [if_pos (show ((tP d h).toTree hd).live (ext w (1, j)) from tLive (by omega) _),
              ih (t + 1) _ (by omega)]
        _ = (CritRec.vs d k / qd d) ^ d := by rw [prod_const, card_univ, Fintype.card_fin]
    rw [hp] at hrec
    show _ = CritRec.vstep d (CritRec.vs d k)
    unfold CritRec.vstep
    rw [← hrec, one_div_one_div]

theorem tProdDP_aux (hd : 2 ≤ d) {h : ℕ} : ∀ t, t ≤ h → ∀ w : Word d t,
    ((tP d h).toTree hd).prodDP t w = ∏ s ∈ range t, (d : ℝ) * (1 - CritRec.vs d (h - s))
  | 0, _, w => by simp [DeletionTree.prodDP]
  | t + 1, hth, w => by
    show ((tP d h).toTree hd).prodDP t (Fin.tail w) *
      ((d : ℝ) * (1 - ((tP d h).toTree hd).z (Fin.tail w))) = _
    rw [tProdDP_aux hd t (by omega), tZ hd (h - t) t (Fin.tail w) (by omega), prod_range_succ]

theorem tProdDP (hd : 2 ≤ d) {h : ℕ} (w : Word d h) :
    ((tP d h).toTree hd).prodDP h w = ∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1)) := by
  rw [tProdDP_aux hd h le_rfl, ← prod_range_reflect]
  refine prod_congr rfl fun s hs => ?_
  have := mem_range.1 hs
  congr 3
  omega

/-! ## The moment lower bound -/

theorem tAw_pos (hd : 2 ≤ d) {N : ℕ} (T : DeletionTree d N) :
    ∀ t (w : Word d t), T.live w → 0 < T.Aw t w ∧ 0 < T.Avee t w
  | 0, w, _ => by simp [DeletionTree.Aw, DeletionTree.Avee]
  | t + 1, w, hw => by
    have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
    have hwt : T.live (Fin.tail w) := T.live_of_ext (Fin.tail w) (w 0) (by rw [hext]; exact hw)
    obtain ⟨h1, h2⟩ := tAw_pos hd T t (Fin.tail w) hwt
    have hq := qd_pos hd
    constructor
    · show 0 < T.Aw t (Fin.tail w) * (T.z (Fin.tail w) / qd d) *
        ∏ j ∈ univ.filter (fun j => j < (w 0).2), T.zc (Fin.tail w) (w 0).1 j / qd d
      exact mul_pos (mul_pos h1 (div_pos (T.z_pos _ hwt) hq))
        (prod_pos fun j _ => div_pos (T.zc_pos _ _ _) hq)
    · show 0 < T.Avee t (Fin.tail w) * T.Bw (Fin.tail w) (w 0).1 (w 0).2
      unfold DeletionTree.Bw
      exact mul_pos h2 (prod_pos fun j _ => div_pos (T.zc_pos _ _ _) hq)

theorem tDw_pos (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), 0 < Dw b t w
  | 0, w => by simp [Dw]
  | t + 1, w => by
    simp only [Dw]
    exact mul_pos (tDw_pos b hb t _) (hb _ _ _)

theorem tf_pos {V : Type*} [DecidableEq V] (P : DirectedProblem V d) {r : ℕ} (tab : LocalTable d r)
    {Cb : ℝ} (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb) :
    ∀ t w ℓ, 0 < P.tableFactor tab t w ℓ := by
  intro t w ℓ
  unfold DirectedProblem.tableFactor
  split
  · split_ifs
    · exact lt_of_lt_of_le (inv_pos.2 (by linarith)) (htab _ _).1
    · exact one_pos
  · exact one_pos

/-- AM–GM for real powers. -/
theorem rpow_amgm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    2 * (a * b) ^ (p / 2) ≤ a ^ p + b ^ p := by
  rw [Real.mul_rpow ha.le hb.le]
  have ea : a ^ p = a ^ (p / 2) * a ^ (p / 2) := by
    rw [← Real.rpow_add ha]; ring_nf
  have eb : b ^ p = b ^ (p / 2) * b ^ (p / 2) := by
    rw [← Real.rpow_add hb]; ring_nf
  rw [ea, eb]
  nlinarith [sq_nonneg (a ^ (p / 2) - b ^ (p / 2))]

theorem lmf_ge_self {live : LiveP d} {F : Fn d} {t : ℕ} (w : Word d t) (hw : live t w) :
    F t w ≤ liveMax live F t w := by
  cases t with
  | zero =>
    simp only [liveMaxFrom]
    rw [if_pos ⟨rfl, hw⟩]; exact le_max_right _ _
  | succ t =>
    simp only [liveMaxFrom]
    rw [if_pos ⟨Nat.zero_le _, hw⟩]; exact le_max_right _ _

theorem sum_mass (hd : 2 ≤ d) (t : ℕ) : ∑ _w : Word d t, mass d t = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  unfold mass
  have hc : Fintype.card (Letter d) = d.factorial * d := by
    simp [Fintype.card_prod, Fintype.card_perm]
  rw [hc]
  have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by push_cast at this; exact this.ne'), one_pow]

/-- The level-`h` moment on the tree of height `h` is at least `2 (∏_{k=1}^{h} d(1-vs k))^{p₀/2}`,
for every table. -/
theorem tMoment_ge (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb) (p₀ : ℝ) (h : ℕ) :
    2 * (∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1))) ^ (p₀ / 2) ≤
      nomE (liveMax ((tP d h).toTree hd).liveP (fun t w =>
        ((tP d h).toTree hd).exactA ((tP d h).tableFactor tab) t w ^ p₀ +
        ((tP d h).toTree hd).W ((tP d h).tableFactor tab) t w ^ p₀)) h := by
  set T := (tP d h).toTree hd with hT
  set b := (tP d h).tableFactor tab with hb
  have hbpos : ∀ t w ℓ, 0 < b t w ℓ := tf_pos _ tab hCb htab
  unfold nomE
  calc 2 * (∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1))) ^ (p₀ / 2)
      = ∑ _w : Word d h, mass d h *
          (2 * (∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1))) ^ (p₀ / 2)) := by
        rw [← sum_mul, sum_mass hd, one_mul]
    _ ≤ _ := by
        refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by unfold mass; positivity)
        have hw : T.live w := tLive le_rfl w
        refine le_trans ?_ (lmf_ge_self (live := T.liveP) w hw)
        have hD := tDw_pos b hbpos h w
        obtain ⟨hA, hAv⟩ := tAw_pos hd T h w hw
        have hW : T.W b h w = T.Avee h w / Dw b h w := T.W_eq_Avee_div_Dw b hbpos h w
        have hprod : T.exactA b h w * T.W b h w =
            ∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1)) := by
          rw [hW, ← tProdDP hd w, ← T.Aw_mul_Avee hd h w hw]
          unfold DeletionTree.exactA
          field_simp
        rw [← hprod]
        exact rpow_amgm (by unfold DeletionTree.exactA; positivity)
          (by rw [hW]; positivity) p₀

/-- **`MomentMax` is unsatisfiable for `p₀ < 0`**: for every bounded table and every constant `C`
there is a complete `d`-ary tree on which the level moment exceeds `C`. The conclusion is
`∃ h, ¬ MomentMax ((tP d h).toTree hd) ((tP d h).tableFactor tab) p₀ C` (`MomentMax` unfolded). -/
theorem not_momentMax_of_neg (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {Cb p₀ : ℝ} (C : ℝ)
    (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb) (hp₀ : p₀ < 0) :
    ∃ h : ℕ, ¬ ∀ n : ℕ, nomE (liveMax ((tP d h).toTree hd).liveP (fun t w =>
        ((tP d h).toTree hd).exactA ((tP d h).tableFactor tab) t w ^ p₀ +
        ((tP d h).toTree hd).W ((tP d h).tableFactor tab) t w ^ p₀)) n ≤ C := by
  have hC1 : 0 < |C| + 1 := by positivity
  set ε : ℝ := (|C| + 1) ^ (2 / p₀) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hC1 _
  obtain ⟨h, hQ⟩ := CritRec.crit_prod_small hd hε0
  have hQ0 := CritRec.cr_prod_pos hd h
  have hexp : ε ^ (p₀ / 2) = |C| + 1 := by
    rw [hε, ← Real.rpow_mul hC1.le]
    have hp0 : p₀ ≠ 0 := hp₀.ne
    have : 2 / p₀ * (p₀ / 2) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hmono : ε ^ (p₀ / 2) ≤ (∏ k ∈ range h, (d : ℝ) * (1 - CritRec.vs d (k + 1))) ^ (p₀ / 2) :=
    Real.rpow_le_rpow_of_nonpos hQ0 hQ (by linarith)
  refine ⟨h, fun hM => ?_⟩
  have h1 := hM h
  have h2 := tMoment_ge hd tab hCb htab p₀ h
  have h3 := le_abs_self C
  linarith

end CritTree

end CritFPTAS
