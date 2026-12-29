import CritFPTAS.GeomG2Defs
import CritFPTAS.SCCutsPreN_p5

/-!
# GEOM-G2: proof of the node `row_good` (`GeomG2N_row_good`, sorry-free)

Source `proof/geometry.md:27` ("For the other targets … at most `C(1+a)d^{δr−a}`"); design log
`formalization/reports/COMP-T12.md` §4.3.

Reused: `GeomG2.{witArms_arm, card_pivots_near, card_ball_le, witMassK_nonneg, pathOfList,
pathOfList_support, list_eq_of_acyclic_induce, aG2, delta0, badT}`,
`SCCutsPre.N.p5_aux.{card_pfrom_ext_le, isChain_of_prefix, head?_of_prefix}`,
`SCLevels.{arms, mem_arms}`, `SC.Phi.Geo3.{aPlus, aOf, capTestP, ballLv}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-- Forward arm mass bound via `SCCutsPre.N.p5_aux.card_pfrom_ext_le` (`levels.md:59`). -/
private lemma card_arms_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ u, G.degree u ≤ d + 1) (v : ℕ → V) (i m : ℕ) :
    ((SCLevels.arms G v i m).card : ℝ) * ((d : ℝ)⁻¹) ^ m ≤ ((d : ℝ) + 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  cases m with
  | zero =>
    have hsub : SCLevels.arms G v i 0 ⊆ {[v i]} := by
      intro A hA
      obtain ⟨⟨hhead, -, -, -⟩, hlen⟩ := (SCLevels.mem_arms G).1 hA
      rcases A with _ | ⟨x, _ | _⟩ <;> simp at hhead hlen ⊢
      exact hhead
    have hcard : ((SCLevels.arms G v i 0).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hsub).trans (by simp)
    simp only [pow_zero, mul_one]
    exact hcard.trans (by rw [le_div_iff₀ hd0]; linarith)
  | succ k =>
    have hsub : SCLevels.arms G v i (k + 1) ⊆
        (G.neighborFinset (v i)).biUnion (fun w =>
          (Walks.pfrom G (v i)).filter
            (fun l => [v i, w] <+: l ∧ l.length = ([v i, w] : List V).length + k)) := by
      intro A hA
      obtain ⟨⟨hhead, hnd, hch, -⟩, hlen⟩ := (SCLevels.mem_arms G).1 hA
      rcases A with _ | ⟨x, _ | ⟨w, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        subst x
        have hadj : G.Adj (v i) w := (List.isChain_cons_cons.1 hch).1
        refine mem_biUnion.2 ⟨w, (SimpleGraph.mem_neighborFinset G (v i) w).2 hadj, ?_⟩
        refine mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨rfl, hnd, hch⟩, ⟨rest, rfl⟩, ?_⟩
        simp only [List.length_cons, List.length_nil] at hlen ⊢
        omega
    have hcard : (SCLevels.arms G v i (k + 1)).card ≤ (d + 1) * d ^ k := by
      calc (SCLevels.arms G v i (k + 1)).card
          ≤ ∑ w ∈ G.neighborFinset (v i),
              ((Walks.pfrom G (v i)).filter
                (fun l => [v i, w] <+: l ∧ l.length = ([v i, w] : List V).length + k)).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _w ∈ G.neighborFinset (v i), d ^ k :=
            sum_le_sum fun w _ =>
              SCCutsPre.N.p5_aux.card_pfrom_ext_le G hdeg (v i) [v i, w] (by simp) k
        _ = G.degree (v i) * d ^ k := by
            rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (d + 1) * d ^ k := Nat.mul_le_mul_right _ (hdeg (v i))
    calc ((SCLevels.arms G v i (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1)
        ≤ (((d + 1) * d ^ k : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ((d : ℝ) + 1) * ((d : ℝ) * (d : ℝ)⁻¹) ^ k * (d : ℝ)⁻¹ := by
          push_cast; rw [mul_pow, pow_succ]; ring
      _ = ((d : ℝ) + 1) / d := by
          rw [mul_inv_cancel₀ hd0.ne', one_pow, mul_one, div_eq_mul_inv]

/-- A good target `o ∉ badT m` (`m ≥ 1`) fails `capTestP` at radius `m` (`levels.md:46`). -/
private lemma not_capTestP_of_good {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : ℕ → V} {N m o : ℕ}
    (hm : 1 ≤ m) (ho : o ∈ range (N + 1) \ badT G v N m) :
    ¬ SC.Phi.Geo3.capTestP G v N o m := by
  classical
  intro ht
  obtain ⟨hor, honb⟩ := mem_sdiff.1 ho
  apply honb
  unfold badT
  refine mem_filter.2 ⟨hor, ?_⟩
  unfold SC.Phi.Geo3.aPlus SC.Phi.Geo3.aOf
  have hex : ∃ r, 1 ≤ r ∧ SC.Phi.Geo3.capTestP G v N o r := ⟨m, hm, ht⟩
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hm, ht⟩

/-- Every vertex of a simple path `E` lies within `|E| − 1` of its last vertex. -/
private lemma edist_last_le_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {E : List V} {y w : V} (hnd : E.Nodup) (hch : E.IsChain G.Adj)
    (hhd : E.head? = some y) (hlt : E.getLast? = some w) :
    ∀ x ∈ E, G.edist w x ≤ ((E.length - 1 : ℕ) : ℕ∞) := by
  let p : G.Walk y w := (pathOfList hnd hch hhd hlt : G.Walk y w)
  have hsupp : p.support = E := pathOfList_support hnd hch hhd hlt
  have hlen : p.length = E.length - 1 := by
    simp [p, pathOfList, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]
  intro x hx
  have hxr : x ∈ p.reverse.support := by
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse, hsupp]
  calc G.edist w x
      ≤ ((p.reverse.takeUntil x hxr).length : ℕ∞) := SimpleGraph.edist_le _
    _ ≤ (p.reverse.length : ℕ∞) := by
        exact_mod_cast SimpleGraph.Walk.length_takeUntil_le_length _ hxr
    _ = ((E.length - 1 : ℕ) : ℕ∞) := by rw [SimpleGraph.Walk.length_reverse, hlen]

/-- At most `8a + 1` good targets (`a_o^+ > 4a`) lie within distance `2a` of a vertex
(`geometry.md:27`). -/
private lemma card_good_near_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : ℕ → V} {N a : ℕ} (ha : 1 ≤ a) (y : V) :
    ((range (N + 1) \ badT G v N (4 * a)).filter
      (fun o => G.edist y (v o) ≤ ((2 * a : ℕ) : ℕ∞))).card ≤ 8 * a + 1 := by
  classical
  set T := (range (N + 1) \ badT G v N (4 * a)).filter
    (fun o => G.edist y (v o) ≤ ((2 * a : ℕ) : ℕ∞))
  by_cases hne : T.Nonempty
  · obtain ⟨o₀, ho₀⟩ := hne
    obtain ⟨ho₀g, ho₀d⟩ := mem_filter.1 ho₀
    have hnot := not_capTestP_of_good G (by omega : 1 ≤ 4 * a) ho₀g
    have hsub : T ⊆ Icc (o₀ - 4 * a) (o₀ + 4 * a) := by
      intro o ho
      obtain ⟨hog, hod⟩ := mem_filter.1 ho
      have hoN : o ≤ N := Nat.lt_succ_iff.mp (mem_range.1 (sdiff_subset hog))
      have hdist : G.edist (v o₀) (v o) ≤ ((4 * a : ℕ) : ℕ∞) := by
        calc G.edist (v o₀) (v o)
            ≤ G.edist (v o₀) y + G.edist y (v o) := SimpleGraph.edist_triangle
          _ = G.edist y (v o₀) + G.edist y (v o) := by rw [SimpleGraph.edist_comm]
          _ ≤ ((2 * a : ℕ) : ℕ∞) + ((2 * a : ℕ) : ℕ∞) := add_le_add ho₀d hod
          _ = ((4 * a : ℕ) : ℕ∞) := by norm_cast; ring
      have hnolag : ¬ (o + 4 * a < o₀ ∨ o₀ + 4 * a < o) := fun hlag =>
        hnot (Or.inr ⟨o, hoN, hlag, hdist⟩)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    calc T.card ≤ (Icc (o₀ - 4 * a) (o₀ + 4 * a)).card := card_le_card hsub
      _ = o₀ + 4 * a + 1 - (o₀ - 4 * a) := Nat.card_Icc _ _
      _ ≤ 8 * a + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]
    omega

/-- Small-`r` / large-`D` threshold: if `a = 0` or `a < D`, then `a ≤ 2 C₀` (`geometry.md:27`). -/
private lemma aG2_le_two_C0 {Cm C0 r : ℕ} (hCm : 1 ≤ Cm) {δ : ℝ} (hδ : 0 < δ)
    (hδ0 : δ ≤ delta0 Cm) (h : ¬ (1 ≤ aG2 Cm r ∧ ⌊δ * r + C0⌋₊ ≤ aG2 Cm r)) :
    aG2 Cm r ≤ 2 * C0 := by
  set a := aG2 Cm r
  by_cases ha0 : a = 0
  · omega
  · have hlt : a < ⌊δ * r + C0⌋₊ := by omega
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ (⌊δ * r + C0⌋₊ : ℝ) := by exact_mod_cast (show a + 1 ≤ _ by omega)
    have h2 : (⌊δ * r + C0⌋₊ : ℝ) ≤ δ * r + C0 := Nat.floor_le (by positivity)
    have hrle : (r : ℝ) ≤ (64 * (Cm : ℝ)) * ((a : ℝ) + 1) := by
      have hdiv := Nat.div_add_mod r (64 * Cm)
      have hmod := Nat.mod_lt r (show 0 < 64 * Cm by omega)
      have hnat : r ≤ 64 * Cm * (a + 1) := by
        change 64 * Cm * a + r % (64 * Cm) = r at hdiv
        rw [Nat.mul_add_one]
        omega
      exact_mod_cast hnat
    have hδr : δ * (r : ℝ) ≤ (4 / 25 : ℝ) * ((a : ℝ) + 1) := by
      have hCm0 : (0 : ℝ) < Cm := by exact_mod_cast hCm
      unfold delta0 SCGeom.gammaG1 at hδ0
      calc δ * (r : ℝ)
          ≤ (1 / (4 * (Cm : ℝ)) / 100) * ((64 * (Cm : ℝ)) * ((a : ℝ) + 1)) :=
            mul_le_mul hδ0 hrle (Nat.cast_nonneg r) (by positivity)
        _ = (4 / 25 : ℝ) * ((a : ℝ) + 1) := by field_simp; ring
    push_cast at h1
    have haR : (a : ℝ) ≤ ((2 * C0 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) C0]
    exact_mod_cast haR

/-- Splitting a witness arm `A` at `r − a`: its prefix is an `(r−a)`-arm and its `a`-step extension
stays inside the `4a`-ball of `v o`, with `edist y (v o) ≤ 2a` (`geometry.md:27`). -/
private lemma witArm_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : ℕ → V} {geo : V → V → List V}
    {δ : ℝ} {C0 i o r a D : ℕ} (ha1 : 1 ≤ a) (har : a + 1 ≤ r) (hDa : D ≤ a)
    (hD : D = ⌊δ * r + C0⌋₊) {A : List V} (hA : A ∈ witArms G v geo δ C0 i o r) :
    let P := A.take (r - a + 1)
    let E := A.drop (r - a)
    P ∈ SCLevels.arms G v i (r - a) ∧ E.Nodup ∧ E.IsChain G.Adj ∧
      E.head? = some (P.getLastD (v i)) ∧
      (∃ w, A.getLast? = some w ∧ E.getLast? = some w ∧ G.edist w (v o) ≤ (D : ℕ∞)) ∧
      (∀ x ∈ E, x ∈ SC.Phi.Geo3.ballLv G (v o) (4 * a)) ∧
      G.edist (P.getLastD (v i)) (v o) ≤ ((2 * a : ℕ) : ℕ∞) := by
  intro P E
  obtain ⟨hArm, w, hlast, hw⟩ := witArms_arm G hA
  rw [← hD] at hw
  obtain ⟨⟨hhead, hnd, hch, hfirst⟩, hlen⟩ := (SCLevels.mem_arms G).1 hArm
  have hPlen : P.length = r - a + 1 := by
    simp only [P, List.length_take, hlen]
    omega
  have hPne : P ≠ [] := by intro h; simp [h] at hPlen
  have hElen : E.length = a + 1 := by
    simp only [E, List.length_drop, hlen]
    omega
  have hEne : E ≠ [] := by intro h; simp [h] at hElen
  have hParm : P ∈ SCLevels.arms G v i (r - a) := by
    refine (SCLevels.mem_arms G).2 ⟨⟨?_, hnd.sublist (List.take_sublist _ _),
      SCCutsPre.N.p5_aux.isChain_of_prefix (List.take_prefix _ _) hch, ?_⟩, hPlen⟩
    · rw [SCCutsPre.N.p5_aux.head?_of_prefix (List.take_prefix _ _) hPne, hhead]
    · intro hi
      have h1 : P[1]? = A[1]? := by
        simp only [P, List.getElem?_take, if_pos (show 1 < r - a + 1 by omega)]
      rw [h1]
      exact hfirst hi
  have hEnd : E.Nodup := hnd.sublist (List.drop_sublist _ _)
  have hEch : E.IsChain G.Adj := by
    have hch' : (A.take (r - a) ++ E).IsChain G.Adj := by rwa [List.take_append_drop]
    exact (List.isChain_append.1 hch').2.1
  have hEhd : E.head? = some (P.getLastD (v i)) := by
    have h1 : E.head? = A[r - a]? := by
      rw [List.head?_eq_getElem?]
      simp [E]
    have h2 : P.getLast? = A[r - a]? := by
      rw [List.getLast?_eq_getElem?, hPlen]
      simp only [P, Nat.add_sub_cancel, List.getElem?_take, if_pos (show r - a < r - a + 1 by omega)]
    rw [h1, ← h2, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPne]
    rfl
  have hElt : E.getLast? = some w := by
    have h1 := List.getLast?_append_of_ne_nil (A.take (r - a)) hEne
    rw [List.take_append_drop] at h1
    rw [← h1, hlast]
  have hdist2a : ∀ x ∈ E, G.edist (v o) x ≤ ((2 * a : ℕ) : ℕ∞) := by
    intro x hx
    have hwx : G.edist w x ≤ (a : ℕ∞) := by
      have := edist_last_le_of_mem hEnd hEch hEhd hElt x hx
      simpa [hElen] using this
    calc G.edist (v o) x
        ≤ G.edist (v o) w + G.edist w x := SimpleGraph.edist_triangle
      _ = G.edist w (v o) + G.edist w x := by rw [SimpleGraph.edist_comm]
      _ ≤ (D : ℕ∞) + (a : ℕ∞) := add_le_add hw hwx
      _ ≤ (a : ℕ∞) + (a : ℕ∞) := add_le_add (by exact_mod_cast hDa) le_rfl
      _ = ((2 * a : ℕ) : ℕ∞) := by norm_cast; ring
  have hEball : ∀ x ∈ E, x ∈ SC.Phi.Geo3.ballLv G (v o) (4 * a) := fun x hx =>
    (hdist2a x hx).trans (by exact_mod_cast (by omega : 2 * a ≤ 4 * a))
  have hy_mem : P.getLastD (v i) ∈ E := by
    rcases E with _ | ⟨x, xs⟩
    · simp at hEhd
    · simp only [List.head?_cons, Option.some.injEq] at hEhd
      rw [← hEhd]
      exact List.mem_cons_self
  have hy_dist : G.edist (P.getLastD (v i)) (v o) ≤ ((2 * a : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm]
    exact hdist2a _ hy_mem
  exact ⟨hParm, hEnd, hEch, hEhd, ⟨w, hlast, hElt, hw⟩, hEball, hy_dist⟩

/-- Proof of the node `row_good` (`geometry.md:27`). -/
theorem row_good_proof {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp C0 : ℕ) :
    ∀ δ : ℝ, 0 < δ → δ ≤ delta0 Cm → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (i r : ℕ),
          ∑ o ∈ range (N + 1) \ badT G v N (4 * aG2 Cm r),
              witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ aG2 Cm r := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  intro δ hδ hδ0
  refine ⟨3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * C0), by positivity,
    fun V _ _ G _ hdeg v N hbb geo hgeo i r => ?_⟩
  set a := aG2 Cm r
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊δ * r + C0⌋₊ := ⟨_, rfl⟩
  have hDle : (d : ℝ) ^ D ≤ (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) C0, ← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have := Nat.floor_le (show (0 : ℝ) ≤ δ * r + C0 by positivity)
    rw [← hD] at this
    linarith
  have hterm : ∀ o, witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
      ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) := by
    intro o
    unfold witMassK
    split_ifs
    · exact le_rfl
    · positivity
  by_cases hmain : 1 ≤ a ∧ D ≤ a
  · -- Main regime: `a ≥ 1` and `D ≤ a`
    obtain ⟨ha1, hDa⟩ := hmain
    have h64a : 64 * a ≤ r := by
      have h1 : 64 * Cm * a ≤ r := Nat.mul_div_le r (64 * Cm)
      have h2 : 64 * a ≤ 64 * Cm * a := by
        have : 64 * 1 ≤ 64 * Cm := by omega
        calc 64 * a = (64 * 1) * a := by ring
          _ ≤ (64 * Cm) * a := Nat.mul_le_mul_right a this
      exact h2.trans h1
    have har : a + 1 ≤ r := by omega
    set Good := range (N + 1) \ badT G v N (4 * a)
    -- Every witness arm maps to its `(r - a)`-prefix in `SCLevels.arms G v i (r - a)`
    have hmaps : ∀ o, ∀ A ∈ witArms G v geo δ C0 i o r,
        A.take (r - a + 1) ∈ SCLevels.arms G v i (r - a) := fun o A hA =>
      (witArm_split G ha1 har hDa hD hA).1
    -- For each `(P, o)` with `o` good, multiplicity-one gives at most `3 d^D` witness arms
    have hfib_le : ∀ o ∈ Good, ∀ P ∈ SCLevels.arms G v i (r - a),
        ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card ≤
          3 * d ^ D := by
      intro o ho P _
      have hnot := not_capTestP_of_good G (by omega : 1 ≤ 4 * a) ho
      have hAcyc : (G.induce (SC.Phi.Geo3.ballLv G (v o) (4 * a))).IsAcyclic := by
        by_contra hc; exact hnot (Or.inl hc)
      refine le_trans ?_ (card_ball_le G hd hdeg (v o) D)
      refine card_le_card_of_injOn (fun A : List V => A.getLastD (v o)) (fun A hA => ?_)
        (fun A₁ hA₁ A₂ hA₂ heq => ?_)
      · simp only [coe_filter, Set.mem_ofPred_eq] at hA
        obtain ⟨_, _, _, _, ⟨w, hlast, _, hw⟩, _, _⟩ := witArm_split G ha1 har hDa hD hA.1
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        simpa [List.getLastD_eq_getLast?, hlast] using hw
      · simp only [coe_filter, Set.mem_ofPred_eq] at hA₁ hA₂
        obtain ⟨_, hnd₁, hch₁, hhd₁, ⟨w₁, hlast₁, hlt₁, _⟩, hball₁, _⟩ :=
          witArm_split G ha1 har hDa hD hA₁.1
        obtain ⟨_, hnd₂, hch₂, hhd₂, ⟨w₂, hlast₂, hlt₂, _⟩, hball₂, _⟩ :=
          witArm_split G ha1 har hDa hD hA₂.1
        have hw12 : w₁ = w₂ := by
          simpa [List.getLastD_eq_getLast?, hlast₁, hlast₂] using heq
        subst hw12
        rw [hA₁.2] at hhd₁
        rw [hA₂.2] at hhd₂
        have hEeq : A₁.drop (r - a) = A₂.drop (r - a) :=
          list_eq_of_acyclic_induce hAcyc hnd₁ hch₁ hhd₁ hlt₁ hnd₂ hch₂ hhd₂ hlt₂ hball₁ hball₂
        have htake : A₁.take (r - a) = A₂.take (r - a) := by
          have h1 : A₁.take (r - a) = (A₁.take (r - a + 1)).take (r - a) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have h2 : A₂.take (r - a) = (A₂.take (r - a + 1)).take (r - a) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [h1, h2, hA₁.2, hA₂.2]
        rw [← List.take_append_drop (r - a) A₁, ← List.take_append_drop (r - a) A₂, htake, hEeq]
    -- Count witness arms over good targets via prefixes `P`
    have hcount : ∑ o ∈ Good, (witArms G v geo δ C0 i o r).card ≤
        (SCLevels.arms G v i (r - a)).card * ((1 + r) * (3 * d ^ D)) := by
      calc ∑ o ∈ Good, (witArms G v geo δ C0 i o r).card
          = ∑ o ∈ Good, ∑ P ∈ SCLevels.arms G v i (r - a),
              ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card :=
            sum_congr rfl fun o _ => Finset.card_eq_sum_card_fiberwise (hmaps o)
        _ = ∑ P ∈ SCLevels.arms G v i (r - a), ∑ o ∈ Good,
              ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card :=
            sum_comm
        _ ≤ ∑ _P ∈ SCLevels.arms G v i (r - a), ((1 + r) * (3 * d ^ D)) := by
            refine sum_le_sum fun P hP => ?_
            set T := Good.filter (fun o => G.edist (P.getLastD (v i)) (v o) ≤ ((2 * a : ℕ) : ℕ∞))
            have hzero : ∀ o ∈ Good, o ∉ T →
                ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card = 0 := by
              intro o ho hnotT
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro A hA
              obtain ⟨hAw, hAP⟩ := mem_filter.1 hA
              have hdist := (witArm_split G ha1 har hDa hD hAw).2.2.2.2.2.2
              rw [hAP] at hdist
              exact hnotT (mem_filter.2 ⟨ho, hdist⟩)
            calc ∑ o ∈ Good,
                  ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card
                = ∑ o ∈ T,
                  ((witArms G v geo δ C0 i o r).filter (fun A => A.take (r - a + 1) = P)).card :=
                  (sum_subset (filter_subset _ _) hzero).symm
              _ ≤ ∑ _o ∈ T, (3 * d ^ D) :=
                  sum_le_sum fun o ho => hfib_le o (mem_filter.1 ho).1 P hP
              _ = T.card * (3 * d ^ D) := by rw [sum_const, smul_eq_mul]
              _ ≤ (8 * a + 1) * (3 * d ^ D) :=
                  Nat.mul_le_mul_right _ (card_good_near_le G ha1 (P.getLastD (v i)))
              _ ≤ (1 + r) * (3 * d ^ D) := Nat.mul_le_mul_right _ (by omega)
        _ = (SCLevels.arms G v i (r - a)).card * ((1 + r) * (3 * d ^ D)) := by
            rw [sum_const, smul_eq_mul]
    have hcountR : ∑ o ∈ Good, ((witArms G v geo δ C0 i o r).card : ℝ) ≤
        ((SCLevels.arms G v i (r - a)).card : ℝ) * ((1 + (r : ℝ)) * (3 * (d : ℝ) ^ D)) := by
      exact_mod_cast hcount
    have hpref := card_arms_le G hd hdeg v i (r - a)
    have hdC0 : (d : ℝ) ^ C0 ≤ (d : ℝ) ^ (3 * C0) :=
      pow_le_pow_right₀ hd1 (by omega)
    calc ∑ o ∈ Good, witMassK G v N d Cm Cdisp C0 geo δ i o r
        ≤ ∑ o ∈ Good, ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) :=
          sum_le_sum fun o _ => hterm o
      _ = ((d : ℝ)⁻¹) ^ r * ∑ o ∈ Good, ((witArms G v geo δ C0 i o r).card : ℝ) := by
          rw [mul_sum]
      _ ≤ ((d : ℝ)⁻¹) ^ r *
            (((SCLevels.arms G v i (r - a)).card : ℝ) * ((1 + (r : ℝ)) * (3 * (d : ℝ) ^ D))) :=
          mul_le_mul_of_nonneg_left hcountR (by positivity)
      _ = (((SCLevels.arms G v i (r - a)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - a)) *
            ((1 + (r : ℝ)) * (3 * (d : ℝ) ^ D)) * ((d : ℝ)⁻¹) ^ a := by
          have hpow : ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ (r - a) * ((d : ℝ)⁻¹) ^ a := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : a ≤ r)]
          rw [hpow]; ring
      _ ≤ (((d : ℝ) + 1) / d) * ((1 + (r : ℝ)) * (3 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r)))) *
            ((d : ℝ)⁻¹) ^ a := by gcongr
      _ ≤ (((d : ℝ) + 1) / d) * ((1 + (r : ℝ)) * (3 * ((d : ℝ) ^ (3 * C0) * (d : ℝ) ^ (δ * r)))) *
            ((d : ℝ)⁻¹) ^ a := by gcongr
      _ = 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * C0) * (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) *
            ((d : ℝ)⁻¹) ^ a := by ring
  · -- Small-`r` regime: `a = 0` or `D > a`, hence `a ≤ 2 C₀`
    have ha_le : a ≤ 2 * C0 := aG2_le_two_C0 hCm hδ hδ0 (by rwa [← hD])
    have hcount : ∑ o ∈ range (N + 1), (witArms G v geo δ C0 i o r).card ≤
        (SCLevels.arms G v i r).card * (3 * d ^ D) := by
      have hsub : ∀ o, witArms G v geo δ C0 i o r ⊆ SCLevels.arms G v i r := fun o A hA =>
        (witArms_arm G hA).1
      calc ∑ o ∈ range (N + 1), (witArms G v geo δ C0 i o r).card
          = ∑ o ∈ range (N + 1), ∑ A ∈ SCLevels.arms G v i r,
              if A ∈ witArms G v geo δ C0 i o r then 1 else 0 := by
            refine sum_congr rfl fun o _ => ?_
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (hsub o), card_eq_sum_ones]
        _ = ∑ A ∈ SCLevels.arms G v i r,
              ((range (N + 1)).filter (fun o => A ∈ witArms G v geo δ C0 i o r)).card := by
            rw [sum_comm]
            refine sum_congr rfl fun A _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ _A ∈ SCLevels.arms G v i r, (3 * d ^ D) := by
            refine sum_le_sum fun A _ => ?_
            refine le_trans (card_le_card ?_) (card_pivots_near G hd hdeg hbb (A.getLastD (v i)) D)
            intro o ho
            obtain ⟨hor, hAw⟩ := mem_filter.1 ho
            obtain ⟨_, w, hlast, hw⟩ := witArms_arm G hAw
            rw [← hD] at hw
            refine mem_filter.2 ⟨hor, ?_⟩
            simpa [List.getLastD_eq_getLast?, hlast] using hw
        _ = (SCLevels.arms G v i r).card * (3 * d ^ D) := by rw [sum_const, smul_eq_mul]
    have hcountR : ∑ o ∈ range (N + 1), ((witArms G v geo δ C0 i o r).card : ℝ) ≤
        ((SCLevels.arms G v i r).card : ℝ) * (3 * (d : ℝ) ^ D) := by
      exact_mod_cast hcount
    have hrow : ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
        3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
      have harm := card_arms_le G hd hdeg v i r
      calc ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r
          ≤ ∑ o ∈ range (N + 1), ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) :=
            sum_le_sum fun o _ => hterm o
        _ = ((d : ℝ)⁻¹) ^ r * ∑ o ∈ range (N + 1), ((witArms G v geo δ C0 i o r).card : ℝ) := by
            rw [mul_sum]
        _ ≤ ((d : ℝ)⁻¹) ^ r * (((SCLevels.arms G v i r).card : ℝ) * (3 * (d : ℝ) ^ D)) :=
            mul_le_mul_of_nonneg_left hcountR (by positivity)
        _ = (((SCLevels.arms G v i r).card : ℝ) * ((d : ℝ)⁻¹) ^ r) * (3 * (d : ℝ) ^ D) := by ring
        _ ≤ (((d : ℝ) + 1) / d) * (3 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r))) := by gcongr
        _ = 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by ring
    have hda : (1 : ℝ) ≤ (d : ℝ) ^ (2 * C0) * ((d : ℝ)⁻¹) ^ a := by
      have h1 : (d : ℝ) ^ a ≤ (d : ℝ) ^ (2 * C0) := pow_le_pow_right₀ hd1 ha_le
      calc (1 : ℝ) = ((d : ℝ) * (d : ℝ)⁻¹) ^ a := by rw [mul_inv_cancel₀ hd0.ne', one_pow]
        _ = (d : ℝ) ^ a * ((d : ℝ)⁻¹) ^ a := mul_pow _ _ _
        _ ≤ (d : ℝ) ^ (2 * C0) * ((d : ℝ)⁻¹) ^ a :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    calc ∑ o ∈ range (N + 1) \ badT G v N (4 * a), witMassK G v N d Cm Cdisp C0 geo δ i o r
        ≤ ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset
            fun o _ _ => witMassK_nonneg G v N d Cm Cdisp C0 geo δ i o r
      _ ≤ 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := hrow
      _ = 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) * 1 * 1 := by ring
      _ ≤ 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) *
            (1 + (r : ℝ)) * ((d : ℝ) ^ (2 * C0) * ((d : ℝ)⁻¹) ^ a) := by gcongr
      _ = 3 * (((d : ℝ) + 1) / d) * ((d : ℝ) ^ C0 * (d : ℝ) ^ (2 * C0)) *
            (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ a := by ring
      _ = 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * C0) *
            (1 + (r : ℝ)) * (d : ℝ) ^ (δ * r) * ((d : ℝ)⁻¹) ^ a := by
          rw [← pow_add, show C0 + 2 * C0 = 3 * C0 by omega]

end CritFPTAS.GeomG2.N
