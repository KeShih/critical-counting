import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node (21): `ext21_proof : Ext23Stmt d → Ext21Stmt d`

Proves `ext21_proof {d : ℕ} (hd : 2 ≤ d) (h23 : Ext23Stmt d) : Ext21Stmt d`, the template
`ext21_node` of `WalksT2Sub.lean` (same type, checked by `pp.all`; also restated under the template
name `ext21_node`). The only `may_assume` statement, (23), is the explicit hypothesis `h23`.

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 209–211: "Uniformly over the graph, `S`, and
`z ∉ S`, `Σ_{x∉S} G^S(z,x) Σ_{b∈S} Π_b(x)² ≤ C_d`"; proof lines 218–241. Design report:
`reports/WALKS15-design.md` §8 (node 9).

## Proof (the exterior walk from `z`, vertex start, original slots)

Write `L = liveSet (exG G S) z`, `D = (d+1)/d`, `m(l) = π(l)·stepP(l)` (mass of one failed arrival
after the display `l`), `Φ(σ) = Σ_b Π_b(head σ)²`, `Ψ(σ) = Σ_b p_b(σ)²` with
`p_b(σ) = pAllow … (head σ) (pred σ) b |V|` the allowed part of `Π_b` (all lengths).

* **(vii) visitation** (`w15bE21_main`, step A): `G^S(z,x) ≤ D·h^S_z(x)` (`green_le_visit` on
  `exG G S`), so the left side is at most `D Σ_{σ∈L} π(σ) Φ(σ)` (`sum_live_eq_visit`).
* **(i) recursion** (`w15bE21_rec`): `Π_b(x) ≤ p_b + Π_b(y)/d` (paths with first step to the
  predecessor `y` are `x :: γ'`, `γ'` counted by `Π_b(y)`); at the start `Π_b(z) ≤ p_b`
  (`w15bE21_start`).
* **(ii) squaring** (`w15bE21_Phi_step`, `w15bE21_path`, `w15bE21_stepB`): `(u+v)² ≤ 2u²+2v²`,
  `2/d² ≤ 1/2`, the pathwise invariant `Σ_j Φ(P_j) + Φ(P_t) ≤ 4 Σ_j Ψ(P_j)`, and
  `Σ_σ π(σ) F(σ) = Σ_l Pr(P=l) Σ_{σ ⊑ l} F(σ)` (`w15bE21_sum_pref`): `Σ π Φ ≤ 4 Σ π Ψ`.
* **(iii) windows** (`w15bE21_pW`, window index `k = ⌊log₂ length⌋`): `p ≤ Σ_k p^{(k)}`
  (`w15bE21_pAllow_le_sum`), `Σ_{i≤k} p^{(i)} ≤ p^{(<2·2^k)}` (`w15bE21_cum_le`),
  `(Σ_k a_k)² ≤ 2 Σ_k a_k Σ_{i≤k} a_i` (`w15bE21_sq_sum_le`).
* **(v) (23)** at the prefix (`w15bE21_stepC`):
  `π(σ)Ψ(σ) ≤ 2C₂₃ Σ_b Σ_k p_b^{(k)}(σ) R_k(σ,b)`, `R_k` = right side of (23) at `r = 2^k`
  (`w15bE21_R`).
* **Moving to the failed arrival** (`w15bE21_swap`, `w15bE21_Rswap`): the prefixes `σ = P_j` with
  `T − j < 2r` of a display `l` are `l.drop i`, `i + 1 < 2r`.
* **Scales 1, 2**: `p^{(k)} ≤ G(x,b) ≤ √B` (`gw_le_green`, `green_le_sqrt`), at most four prefixes
  per display, Kraft `Σ_b Π_b(w) ≤ D` (`w15bE21_piSum_le`, adapted from `w15bJump_kraft`), and
  `m(l)·|failArr l| ≤ Pr(P = l)` (`w15bE21_fail_le_disp`, slot count `w15bE21_count`), `Σ Pr = 1`.
* **(iv), (vi) scales `r ≥ 4`**: `p^{(k)} ≤ G_{[r,2r)}(x,b) ≤ (2/r) A_r(x) A_r(b)` (`dyadic_cut`,
  `cut_le_A`; unrestricted `G` paths dominate). Per display (`w15bE21_perl`), Cauchy–Schwarz in `r`
  for each target `b` (`w15bE21_cs`): `Σ_r A_r(b)² ≤ 4B` (`sum_A2_le`) and
  `Σ_r ((2/r) Σ_{i<T, i+1<2r} A_r(X_{T−1−i}))² ≤ 48 + 8 Σ_{j<T} H(X_j)` (`w15bE21_beta`: steps 5–6 of
  the proof of `Walks.sum_tail_le`, with `diagJ_le`, `offJ`, `Hc`); then `√(48+8X) ≤ 49 + 8X`
  (instead of Jensen; `E X` is bounded) and Kraft. Finally
  `E Σ_{j<T} H(X_j) ≤ Σ_v G(z,v)(D(v)+H(v)) ≤ C₁₄` (`w15bE21_Hsum`: exterior displays are displays
  of `G`, `visit ≤ G`, (14) = `green_cycle_H_bound`).

Constant (before the graph): `C = 8D·max(C₂₃,0)·(8D√B + 2D√B(49 + 8C₁₄))`, `B` from
`green_square_sum`, `C₁₄` from `green_cycle_H_bound`, `C₂₃` from `h23`.

## Reused (exact names)
CritFPTAS root: `Walks.green_square_sum`, `Walks.green_cycle_H_bound`, `Walks.green_le_visit`,
`Walks.visit_le_green`, `Walks.sum_live_eq_visit`, `Walks.sum_prefix_eq_disp`, `Walks.sum_disp`,
`Walks.disp_nonneg`, `Walks.disp`, `Walks.freshNbrs`, `Walks.live_ne_nil`, `Walks.mem_liveSet`,
`Walks.liveWt_nonneg`, `Walks.liveWt_singleton`, `Walks.singleton_live`, `Walks.suffix_start`,
`Walks.sum_ext_le_of_antichain`, `Walks.prefCharge`, `Walks.prefCharge_cons`, `Walks.sufCls`,
`Walks.sum_le_of_inj`, `Walks.pl`, `Walks.mem_pl`, `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.sum_pfrom`,
`Walks.getLastD_eq_iff`, `Walks.ne_nil_of_head`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.gw`,
`Walks.gw_le_green`, `Walks.green_le_sqrt`, `Walks.greenFn_nonneg`, `Walks.inD`, `Walks.dyadic_cut`,
`Walks.cut_le_A`, `Walks.A2`, `Walks.sum_A2_le`, `Walks.diagJ_le`, `Walks.offJ`, `Walks.offJ_nonneg`,
`Walks.Hc`, `Walks.Hc_nonneg`, `Walks.cycD_nonneg`, `Walks.sum_half_pow_pred_le`; the proofs of
`Walks.sum_suffix_eq` (generalized: `w15bE21_sum_suffix`), `Walks.sum_tail_le` steps 5–6 (adapted:
`w15bE21_beta`), `Walks.disp_ge_backs` (pattern of `w15bE21_count`). Copied from sibling node files
(not importable, §8.1): `w15bExt23_liveWt_cons` (verbatim as `w15bE21_liveWt_cons`), the Kraft block
`w15bJump_pfrom_rev_live`, `w15bJump_live_rev_pfrom`, `w15bJump_wd_eq`, `w15bJump_kraft` (length
hypothesis restricted to `pfrom G x`), the antichain pattern of `w15bJump_ear_antichain`.
Mathlib: `SimpleGraph.degree_le_of_le`, `Real.sum_mul_le_sqrt_mul_sqrt`, `Real.sqrt_le_iff`, `Nat.log`, `Nat.pow_log_le_self`,
`Nat.lt_pow_succ_log_self`, `Nat.log_le_self`, `Finset.sum_ite_eq`, `Finset.sum_range_add_sum_Ico`.

No hypotheses beyond `h23` (the `may_assume` statement); no `sorry`, no new axiom.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section ext21

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The exterior walk -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma w15bE21_live_G {S : Finset V} {a : V} {l : List V} (h : IsLive (exG G S) a l) :
    IsLive G a l :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ _ h => h.1⟩

lemma w15bE21_liveSet_sub (S : Finset V) (a : V) : liveSet (exG G S) a ⊆ liveSet G a :=
  fun _ hl => (mem_liveSet G).2 (w15bE21_live_G ((mem_liveSet _).1 hl))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- All vertices of a live exterior display started outside `S` lie outside `S`. -/
lemma w15bE21_out {S : Finset V} {z : V} (hz : z ∉ S) :
    ∀ {l : List V}, l.getLast? = some z → l.IsChain (exG G S).Adj → ∀ x ∈ l, x ∉ S
  | [], _, _, x, hx => absurd hx (by simp)
  | [y], hl, _, x, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    simp only [List.mem_singleton] at hx
    rw [hx, hl]; exact hz
  | y :: y' :: t, hl, hc, x, hx => by
    have h1 := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (show G.Adj x y' ∧ x ∉ S ∧ y' ∉ S from h1.1).2.1
    · exact w15bE21_out hz (by rwa [List.getLast?_cons_cons] at hl) h1.2 x hx

lemma w15bE21_live_out {S : Finset V} {z : V} (hz : z ∉ S) {l : List V}
    (hl : l ∈ liveSet (exG G S) z) : ∀ x ∈ l, x ∉ S := by
  have h := (mem_liveSet _).1 hl
  exact w15bE21_out hz h.1 h.2.2

/-- `exG G S ≤ G`, so degrees only drop (Mathlib `SimpleGraph.degree_le_of_le`). -/
lemma w15bE21_degree_le (S : Finset V) (v : V) : (exG G S).degree v ≤ G.degree v :=
  SimpleGraph.degree_le_of_le fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
/-- One more prescribed slot after a nonempty display: `π(w :: l) = π(l) · stepP l`
(verbatim from `w15bExt23_liveWt_cons`). -/
lemma w15bE21_liveWt_cons (d : ℕ) (w : V) {l : List V} (hl : l ≠ []) :
    liveWt d (w :: l) = liveWt d l * stepP d l := by
  have h1 : 1 ≤ l.length := List.length_pos_iff.2 hl
  unfold liveWt stepP
  simp only [List.length_cons]
  rw [if_neg (by omega)]
  by_cases h : l.length ≤ 1
  · rw [if_pos h, if_pos h, show l.length + 1 - 2 = 0 by omega, pow_zero, one_mul, mul_one]
  · rw [if_neg h, if_neg h, show l.length + 1 - 2 = (l.length - 2) + 1 by omega, pow_succ,
      mul_assoc]

omit [Fintype V] [DecidableEq V] in
lemma w15bE21_stepP_nonneg (d : ℕ) (l : List V) : 0 ≤ stepP d l := by
  unfold stepP; split_ifs <;> positivity

/-- **Slot count.** At a live exterior display, the fresh exterior neighbours and the failed
arrivals (`failArr`: arrivals in `S` and repeats) occupy distinct non-incoming slots. -/
lemma w15bE21_count {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {S : Finset V} {a : V}
    {l : List V} (hl : IsLive (exG G S) a l) :
    (((freshNbrs (exG G S) l).card : ℝ) + (failArr G S l).card) * stepP d l ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], _ =>
    have hdisj : Disjoint (freshNbrs (exG G S) [x]) (failArr G S [x]) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [freshNbrs, failArr, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu hu'
      have h1 := (show G.Adj x u ∧ x ∉ S ∧ u ∉ S from hu.1).2.2
      rcases hu'.2.2 with h | h
      · exact h1 h
      · simp at h
    have hsub : freshNbrs (exG G S) [x] ∪ failArr G S [x] ⊆ G.neighborFinset x := by
      intro u hu
      rw [Finset.mem_union] at hu
      simp only [freshNbrs, failArr, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
      rcases hu with hu | hu
      · exact (show G.Adj x u ∧ x ∉ S ∧ u ∉ S from hu.1).1
      · exact hu.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hc : ((freshNbrs (exG G S) [x]).card : ℝ) + (failArr G S [x]).card ≤ d + 1 := by
      have := hdeg x
      exact_mod_cast (by omega : (freshNbrs (exG G S) [x]).card + (failArr G S [x]).card ≤ d + 1)
    simp only [stepP, List.length_singleton, le_refl, if_true]
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  | x :: y :: t, hl =>
    have hadj : G.Adj x y :=
      (show G.Adj x y ∧ x ∉ S ∧ y ∉ S from (List.isChain_cons_cons.1 hl.2.2).1).1
    have hdisj : Disjoint (freshNbrs (exG G S) (x :: y :: t)) (failArr G S (x :: y :: t)) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [freshNbrs, failArr, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu hu'
      have h1 := (show G.Adj x u ∧ x ∉ S ∧ u ∉ S from hu.1).2.2
      rcases hu'.2.2 with h | h
      · exact h1 h
      · exact hu.2 (List.mem_cons_of_mem _ h)
    have hsub : freshNbrs (exG G S) (x :: y :: t) ∪ failArr G S (x :: y :: t) ⊆
        (G.neighborFinset x).erase y := by
      intro u hu
      rw [Finset.mem_union] at hu
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      simp only [freshNbrs, failArr, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
      rcases hu with hu | hu
      · refine ⟨?_, (show G.Adj x u ∧ x ∉ S ∧ u ∉ S from hu.1).1⟩
        rintro rfl
        exact hu.2 (by simp)
      · refine ⟨?_, hu.1⟩
        rintro rfl
        exact hu.2.1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hc : ((freshNbrs (exG G S) (x :: y :: t)).card : ℝ) + (failArr G S (x :: y :: t)).card
        ≤ d := by
      have := hdeg x
      exact_mod_cast (by omega : (freshNbrs (exG G S) (x :: y :: t)).card +
        (failArr G S (x :: y :: t)).card ≤ d)
    simp only [stepP, List.length_cons]
    rw [if_neg (by omega), mul_inv_le_iff₀ hd0]; linarith

/-- **A failed arrival is a stop.** `π(l) · stepP(l) · |failArr l| ≤ Pr(P = l)` for the exterior
walk. -/
lemma w15bE21_fail_le_disp {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {S : Finset V}
    {a : V} {l : List V} (hl : IsLive (exG G S) a l) :
    liveWt d l * stepP d l * (failArr G S l).card ≤ disp (exG G S) d l := by
  have hne : l ≠ [] := live_ne_nil hl
  unfold disp
  have hw : ∀ u, liveWt d (u :: l) = liveWt d l * stepP d l := fun u => w15bE21_liveWt_cons d u hne
  simp only [hw, Finset.sum_const, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (w15bE21_count hd hdeg hl) (liveWt_nonneg d l)
  linarith

/-- **Total failed-arrival mass.** -/
lemma w15bE21_sum_fail_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (a : V) :
    ∑ l ∈ liveSet (exG G S) a, liveWt d l * stepP d l * (failArr G S l).card ≤ 1 := by
  rw [← sum_disp (G := exG G S) (d := d) a]
  exact Finset.sum_le_sum fun l hl => w15bE21_fail_le_disp hd hdeg ((mem_liveSet _).1 hl)

/-! ### Kraft for the first-hit weights `Π_b` (adapted copy of `w15bJump_kraft`) -/

lemma w15bE21_pfrom_rev_live {x : V} {γ : List V} (h : γ ∈ pfrom G x) :
    γ.reverse ∈ liveSet G x := by
  rw [mem_pfrom] at h
  rw [mem_liveSet]
  exact ⟨by rw [List.getLast?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

lemma w15bE21_live_rev_pfrom {x : V} {l : List V} (h : l ∈ liveSet G x) :
    l.reverse ∈ pfrom G x := by
  rw [mem_liveSet] at h
  rw [mem_pfrom]
  exact ⟨by rw [List.head?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

omit [Fintype V] [DecidableEq V] in
/-- `wd = ((d+1)/d) · liveWt` on lists with at least one edge (verbatim `w15bJump_wd_eq`). -/
lemma w15bE21_wd_eq {d : ℕ} (hd : 1 ≤ d) {l : List V} (hl : 2 ≤ l.length) :
    wd d l = ((d : ℝ) + 1) / d * liveWt d l := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold wd liveWt
  rw [if_neg (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]
  field_simp

/-- **Kraft for prefix-free path families** (`w15bJump_kraft`, with the length hypothesis only on
`pfrom G x`): simple paths from `x` with at least one edge, no one a proper prefix of another,
carry total weight `Σ d^{-|γ|} ≤ (d+1)/d`. -/
theorem w15bE21_kraft {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (F : List V → Prop) [DecidablePred F] (h2 : ∀ γ ∈ pfrom G x, F γ → 2 ≤ γ.length)
    (hF : ∀ γ γ' : List V, γ <+: γ' → F γ → F γ' → γ = γ') :
    ∑ γ ∈ (pfrom G x).filter F, wd d γ ≤ ((d : ℝ) + 1) / d := by
  have hrev : ∑ γ ∈ (pfrom G x).filter F, wd d γ =
      ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse), wd d l := by
    refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [mem_filter] at hγ ⊢
      have hl := w15bE21_pfrom_rev_live hγ.1
      exact ⟨hl, suffix_start ((mem_liveSet G).1 hl), by rw [List.reverse_reverse]; exact hγ.2⟩
    · intro l hl
      rw [mem_filter] at hl ⊢
      exact ⟨w15bE21_live_rev_pfrom hl.1, hl.2.2⟩
    · intro γ _; exact List.reverse_reverse γ
    · intro l _; exact List.reverse_reverse l
    · intro γ _; simp [wd]
  rw [hrev]
  have hw : ∀ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse),
      wd d l = ((d : ℝ) + 1) / d * liveWt d l := by
    intro l hl
    rw [mem_filter] at hl
    have h := h2 _ (w15bE21_live_rev_pfrom hl.1) hl.2.2
    rw [List.length_reverse] at h
    exact w15bE21_wd_eq hd h
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  have hK := sum_ext_le_of_antichain hd hdeg x (fun l => F l.reverse)
    (fun l l' _ hs h h' => List.reverse_injective (hF _ _ (List.reverse_prefix.2 hs) h h'))
    [x] ((mem_liveSet G).1 (singleton_live x))
  rw [liveWt_singleton] at hK
  have hpos : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  calc ((d : ℝ) + 1) / d * ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse),
        liveWt d l ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left hK hpos
    _ = ((d : ℝ) + 1) / d := mul_one _

omit [Fintype V] [DecidableEq V] in
/-- First-hit paths from `w ∉ S` (end in `S`, no earlier vertex in `S`) are prefix-free. -/
lemma w15bE21_hit_antichain (S : Finset V) {w : V} (hw : w ∉ S) (γ γ' : List V) (hs : γ <+: γ')
    (h : γ.getLastD w ∈ S ∧ ∀ c ∈ γ.dropLast, c ∉ S)
    (h' : γ'.getLastD w ∈ S ∧ ∀ c ∈ γ'.dropLast, c ∉ S) : γ = γ' := by
  obtain ⟨t, rfl⟩ := hs
  rcases t with _ | ⟨c, t⟩
  · simp
  · exfalso
    have hγ : γ ≠ [] := by
      rintro rfl
      exact hw (by simpa using h.1)
    have hlast : γ.getLastD w = γ.getLast hγ := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hγ]; rfl
    have hmem : γ.getLast hγ ∈ (γ ++ c :: t).dropLast := by
      rw [List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_left _ (List.getLast_mem hγ)
    exact h'.2 _ hmem (hlast ▸ h.1)

lemma w15bE21_piSum_eq (d : ℕ) (S : Finset V) (w : V) :
    ∑ b ∈ S, piB G d S b w = ∑ γ ∈ (pfrom G w).filter
      (fun γ => γ.getLastD w ∈ S ∧ ∀ c ∈ γ.dropLast, c ∉ S), wd d γ := by
  have e : ∀ y, ∑ γ ∈ pl G w y,
      (if γ.getLastD w ∈ S ∧ (∀ c ∈ γ.dropLast, c ∉ S) then wd d γ else 0) =
        if y ∈ S then piB G d S y w else 0 := by
    intro y
    have hl : ∀ γ ∈ pl G w y, γ.getLastD w = y := fun γ hγ =>
      (getLastD_eq_iff (ne_nil_of_head (mem_pl.1 hγ).1)).2 (mem_pl.1 hγ).2.1
    by_cases hy : y ∈ S
    · rw [if_pos hy, piB, sum_filter]
      refine sum_congr rfl fun γ hγ => ?_
      rw [hl γ hγ]
      by_cases hA : ∀ c ∈ γ.dropLast, c ∉ S
      · rw [if_pos ⟨hy, hA⟩, if_pos hA]
      · rw [if_neg (fun h => hA h.2), if_neg hA]
    · rw [if_neg hy]
      exact sum_eq_zero fun γ hγ => by rw [hl γ hγ, if_neg (fun h => hy h.1)]
  symm
  rw [sum_filter, sum_pfrom, sum_congr rfl fun y _ => e y, Finset.sum_ite_mem, univ_inter]

/-- **Kraft for first hits** (walks.md line 207: "The disjoint first-hit interpretation gives
`Σ_b Π_b(x) ≤ (d+1)/d` everywhere"). -/
lemma w15bE21_piSum_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (w : V) : ∑ b ∈ S, piB G d S b w ≤ ((d : ℝ) + 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [w15bE21_piSum_eq]
  by_cases hw : w ∈ S
  · have hsub : (pfrom G w).filter (fun γ => γ.getLastD w ∈ S ∧ ∀ c ∈ γ.dropLast, c ∉ S) ⊆
        {[w]} := by
      intro γ hγ
      rw [mem_filter, mem_pfrom] at hγ
      rw [mem_singleton]
      obtain ⟨⟨h1, -, -⟩, -, h3⟩ := hγ
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1
      rcases t with _ | ⟨c, t⟩
      · rfl
      · exact absurd hw (h3 w (by simp [List.dropLast_cons_cons]))
    calc _ ≤ ∑ γ ∈ ({[w]} : Finset (List V)), wd d γ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wd_nonneg d _
      _ = 1 := by simp [wd]
      _ ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
  · refine w15bE21_kraft hd hdeg w _ ?_ ?_
    · intro γ hγ hF
      rw [mem_pfrom] at hγ
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hγ.1
      rcases t with _ | ⟨c, t⟩
      · exact absurd hF.1 (by simpa using hw)
      · simp
    · intro γ γ' hs h h'
      exact w15bE21_hit_antichain S hw γ γ' hs h h'

/-! ### Nonnegativity -/

lemma w15bE21_piB_nonneg (d : ℕ) (S : Finset V) (b x : V) : 0 ≤ piB G d S b x :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bE21_pAllow_nonneg (d : ℕ) (S : Finset V) (x : V) (q : Option V) (b : V) (r : ℕ) :
    0 ≤ pAllow G d S x q b r :=
  sum_nonneg fun _ _ => wd_nonneg d _

/-! ### The incoming-edge recursion (walks.md line 219) -/

lemma w15bE21_shape {S : Finset V} {x y b : V} {γ : List V}
    (hγ : γ ∈ ((pl G x b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S)).filter
      (fun γ => γ[1]? = some y)) : ∃ t, γ = x :: y :: t := by
  rw [mem_filter, mem_filter] at hγ
  obtain ⟨⟨hpl, -⟩, h1⟩ := hγ
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 (mem_pl.1 hpl).1
  rcases t with _ | ⟨c, t⟩
  · simp at h1
  · have hc : c = y := by simpa using h1
    exact ⟨t, by rw [hc]⟩

/-- `Π_b(X_j) ≤ p_{j,b} + d⁻¹ Π_b(X_{j-1})` (walks.md line 219): the paths whose first step is to
the predecessor `y` are `x :: γ'` with `γ'` counted by `Π_b(y)`. -/
lemma w15bE21_rec (d : ℕ) (S : Finset V) (x y b : V) :
    piB G d S b x ≤ pAllow G d S x (some y) b (Fintype.card V) + piB G d S b y / d := by
  unfold piB pAllow
  rw [← sum_filter_add_sum_filter_not ((pl G x b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S))
    (fun γ => γ[1]? = some y)]
  have h1 : ∑ γ ∈ ((pl G x b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S)).filter
      (fun γ => ¬ γ[1]? = some y), wd d γ ≤ ∑ γ ∈ (pl G x b).filter (fun γ =>
        (∀ c ∈ γ.dropLast, c ∉ S) ∧ γ.length ≤ 2 * Fintype.card V ∧ γ[1]? ≠ some y), wd d γ := by
    refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
    rw [mem_filter, mem_filter] at hγ
    rw [mem_filter]
    have hlen : γ.length ≤ Fintype.card V := (mem_pl.1 hγ.1.1).2.2.1.length_le_card
    exact ⟨hγ.1.1, hγ.1.2, by omega, hγ.2⟩
  have h2 : ∑ γ ∈ ((pl G x b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S)).filter
      (fun γ => γ[1]? = some y), wd d γ ≤
        (∑ γ ∈ (pl G y b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S), wd d γ) / d := by
    rw [sum_div]
    refine sum_le_of_inj List.tail (fun _ _ => div_nonneg (wd_nonneg d _) (Nat.cast_nonneg _))
      ?_ ?_ ?_
    · intro γ hγ
      obtain ⟨t, rfl⟩ := w15bE21_shape hγ
      rw [mem_filter, mem_filter] at hγ
      obtain ⟨⟨hpl, hA⟩, -⟩ := hγ
      obtain ⟨-, hl, hnd, hch⟩ := mem_pl.1 hpl
      simp only [List.tail_cons]
      rw [mem_filter, mem_pl]
      refine ⟨⟨rfl, by rwa [List.getLast?_cons_cons] at hl, (List.nodup_cons.1 hnd).2,
        (List.isChain_cons_cons.1 hch).2⟩, fun e he => hA e ?_⟩
      rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he
    · intro γ hγ γ' hγ' h
      obtain ⟨t, rfl⟩ := w15bE21_shape hγ
      obtain ⟨t', rfl⟩ := w15bE21_shape hγ'
      simp only [List.tail_cons] at h
      rw [h]
    · intro γ hγ
      obtain ⟨t, rfl⟩ := w15bE21_shape hγ
      simp only [List.tail_cons, wd, List.length_cons]
      apply le_of_eq
      rw [show t.length + 1 + 1 - 1 = (t.length + 1 - 1) + 1 by omega, pow_succ, div_eq_mul_inv]
  linarith

/-- At the vertex start (no incoming edge) the allowed part is all of `Π_b`. -/
lemma w15bE21_start (d : ℕ) (S : Finset V) {x b : V} (hxb : x ≠ b) :
    piB G d S b x ≤ pAllow G d S x none b (Fintype.card V) := by
  unfold piB pAllow
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  obtain ⟨hh, hl, hnd, -⟩ := mem_pl.1 hγ.1
  have hlen : γ.length ≤ Fintype.card V := hnd.length_le_card
  refine ⟨hγ.1, hγ.2, by omega, ?_⟩
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
  rcases t with _ | ⟨c, t⟩
  · exact absurd (by simpa using hl) hxb
  · simp

/-! ### Dyadic windows of the allowed part (walks.md line 221) -/

/-- The allowed part of `Π_b(x)` (first step not to `q`) with length in the dyadic window
`[2^k, 2^{k+1})`, indexed by `k = ⌊log₂ length⌋`. -/
noncomputable def w15bE21_pW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V)
    (x : V) (q : Option V) (b : V) (k : ℕ) : ℝ :=
  ∑ γ ∈ (pl G x b).filter (fun γ => ((∀ c ∈ γ.dropLast, c ∉ S) ∧ γ[1]? ≠ q ∧ 2 ≤ γ.length) ∧
      Nat.log 2 (γ.length - 1) = k), wd d γ

lemma w15bE21_pW_nonneg (d : ℕ) (S : Finset V) (x : V) (q : Option V) (b : V) (k : ℕ) :
    0 ≤ w15bE21_pW G d S x q b k :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bE21_sum_pW (d : ℕ) (S : Finset V) (x : V) (q : Option V) (b : V) (t : Finset ℕ) :
    ∑ k ∈ t, w15bE21_pW G d S x q b k = ∑ γ ∈ (pl G x b).filter (fun γ =>
      ((∀ c ∈ γ.dropLast, c ∉ S) ∧ γ[1]? ≠ q ∧ 2 ≤ γ.length) ∧
        Nat.log 2 (γ.length - 1) ∈ t), wd d γ := by
  unfold w15bE21_pW
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  by_cases hC : (∀ c ∈ γ.dropLast, c ∉ S) ∧ γ[1]? ≠ q ∧ 2 ≤ γ.length
  · simp only [and_iff_right hC]
    exact sum_ite_eq t _ _
  · rw [if_neg fun h => hC h.1]
    exact sum_eq_zero fun k _ => if_neg fun h => hC h.1

/-- All lengths: `p_{j,b} ≤ Σ_k p_{j,b}^{[2^k, 2^{k+1})}`. -/
lemma w15bE21_pAllow_le_sum (d : ℕ) (S : Finset V) {x b : V} (hxb : x ≠ b) (q : Option V) :
    pAllow G d S x q b (Fintype.card V) ≤
      ∑ k ∈ range (Fintype.card V), w15bE21_pW G d S x q b k := by
  rw [w15bE21_sum_pW]
  unfold pAllow
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  obtain ⟨hpl, hA, -, hq⟩ := hγ
  have hpl' := mem_pl.1 hpl
  have hlen : γ.length ≤ Fintype.card V := hpl'.2.2.1.length_le_card
  have h2 : 2 ≤ γ.length := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hpl'.1
    rcases t with _ | ⟨c, t⟩
    · exact absurd (by simpa using hpl'.2.1) hxb
    · simp
  refine ⟨hpl, ⟨hA, hq, h2⟩, ?_⟩
  rw [mem_range]
  have := Nat.log_le_self 2 (γ.length - 1)
  omega

/-- Windows up to `k` have length `< 2^{k+1}`: `Σ_{i ≤ k} p^{[2^i,2^{i+1})} ≤ p^{(<2·2^k)}`. -/
lemma w15bE21_cum_le (d : ℕ) (S : Finset V) (x : V) (q : Option V) (b : V) (k : ℕ) :
    ∑ i ∈ range (k + 1), w15bE21_pW G d S x q b i ≤ pAllow G d S x q b (2 ^ k) := by
  rw [w15bE21_sum_pW]
  unfold pAllow
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  obtain ⟨hpl, ⟨hA, hq, h2⟩, hk⟩ := hγ
  rw [mem_range] at hk
  refine ⟨hpl, hA, ?_, hq⟩
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (γ.length - 1)
  have h3 : 2 ^ (Nat.log 2 (γ.length - 1)).succ ≤ 2 ^ (k + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-- A window is part of the unrestricted dyadic Green window `G_{[2^k, 2^{k+1})}(x, b)`. -/
lemma w15bE21_pW_le_gw (d : ℕ) (S : Finset V) (x : V) (q : Option V) (b : V) (k : ℕ) :
    w15bE21_pW G d S x q b k ≤ gw G d (inD k) x b := by
  unfold w15bE21_pW gw
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  obtain ⟨hpl, ⟨-, -, h2⟩, hk⟩ := hγ
  refine ⟨hpl, ?_, ?_⟩
  · have := Nat.pow_log_le_self 2 (show γ.length - 1 ≠ 0 by omega)
    rw [hk] at this; exact this
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (γ.length - 1)
    rw [hk] at this; exact this

/-- `(Σ_k a_k)² ≤ 2 Σ_k a_k Σ_{i ≤ k} a_i` for `a ≥ 0` (place the longer path in its window). -/
lemma w15bE21_sq_sum_le (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    (∑ k ∈ range N, a k) ^ 2 ≤ 2 * ∑ k ∈ range N, a k * ∑ i ∈ range (k + 1), a i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : ∑ k ∈ range (N + 1), a k = ∑ k ∈ range N, a k + a N := sum_range_succ _ _
    have e2 : ∑ k ∈ range (N + 1), a k * ∑ i ∈ range (k + 1), a i =
        ∑ k ∈ range N, a k * ∑ i ∈ range (k + 1), a i + a N * (∑ k ∈ range N, a k + a N) := by
      rw [sum_range_succ, e1]
    have h0 : 0 ≤ ∑ k ∈ range N, a k := sum_nonneg fun k _ => ha k
    rw [e1, e2]
    nlinarith [ha N]

/-! ### Sums over the prefixes of a display -/

/-- Sums over the live suffixes of a display, indexed by the number of dropped vertices
(the general form of `Walks.sum_suffix_eq`, same proof). -/
lemma w15bE21_sum_suffix {E : SimpleGraph V} [DecidableRel E.Adj] (a : V) {Q : List V}
    (hQ : IsLive E a Q) (F : List V → ℝ) :
    ∑ τ ∈ liveSet E a, (if τ <:+ Q then F τ else 0) = ∑ k ∈ range Q.length, F (Q.drop k) := by
  rw [← sum_filter]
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
    exact congrArg F (List.suffix_iff_eq_drop.1 hl.2)

omit [Fintype V] [DecidableEq V] in
lemma w15bE21_pref_eq (F : List V → ℝ) :
    ∀ Q : List V, prefCharge F Q = ∑ k ∈ range Q.length, F (Q.drop k)
  | [] => by simp
  | x :: Q => by
    rw [prefCharge_cons, w15bE21_pref_eq F Q, List.length_cons, sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero]
    ring

/-- `Σ_σ π(σ) F(σ) = E Σ_{j<T} F(P_j)` (prefix sums along the stopped display). -/
lemma w15bE21_sum_pref {E : SimpleGraph V} [DecidableRel E.Adj] (d : ℕ) (a : V)
    (F : List V → ℝ) :
    ∑ σ ∈ liveSet E a, liveWt d σ * F σ = ∑ l ∈ liveSet E a, disp E d l * prefCharge F l := by
  rw [sum_prefix_eq_disp (G := E) (d := d) a F]
  refine sum_congr rfl fun l hl => ?_
  rw [w15bE21_sum_suffix a ((mem_liveSet E).1 hl) F, w15bE21_pref_eq]

/-- **Swapping the prefix and the display** in the right side of (23): the prefix `σ = P_j` with
`T − j < 2r` is `l.drop i` with `i = T − 1 − j`, `i + 1 < 2r`. -/
lemma w15bE21_swap {E : SimpleGraph V} [DecidableRel E.Adj] (a : V) (r : ℕ)
    (h : List V → List V → ℝ) :
    ∑ σ ∈ liveSet E a, ∑ l ∈ (sufCls E a σ).filter (fun l => l.length + 1 < 2 * r + σ.length),
        h σ l =
      ∑ l ∈ liveSet E a, ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * r),
        h (l.drop i) l := by
  calc _ = ∑ σ ∈ liveSet E a, ∑ l ∈ liveSet E a, (if σ <:+ l then
        (if l.length + 1 < 2 * r + σ.length then h σ l else 0) else 0) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [sufCls, filter_filter, sum_filter]
        refine sum_congr rfl fun l _ => ?_
        by_cases h1 : σ <:+ l <;> by_cases h2 : l.length + 1 < 2 * r + σ.length <;> simp [h1, h2]
    _ = ∑ l ∈ liveSet E a, ∑ σ ∈ liveSet E a, (if σ <:+ l then
        (if l.length + 1 < 2 * r + σ.length then h σ l else 0) else 0) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun l hl => ?_
        rw [w15bE21_sum_suffix a ((mem_liveSet E).1 hl)
          (fun σ => if l.length + 1 < 2 * r + σ.length then h σ l else 0), sum_filter]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        simp only [List.length_drop]
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-! ### Step (ii): squaring the recursion along the display -/

/-- `Σ_{b∈S} Π_b(X_j)²` at the prefix `σ = P_j` (current vertex `σ.headD z`). -/
noncomputable def w15bE21_Phi (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V)
    (z : V) (σ : List V) : ℝ :=
  ∑ b ∈ S, piB G d S b (σ.headD z) ^ 2

/-- `Σ_{b∈S} p_{j,b}²` at the prefix `σ = P_j` (all lengths; predecessor `σ.tail.head?`). -/
noncomputable def w15bE21_Psi (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V)
    (z : V) (σ : List V) : ℝ :=
  ∑ b ∈ S, pAllow G d S (σ.headD z) σ.tail.head? b (Fintype.card V) ^ 2

lemma w15bE21_Phi_nonneg (d : ℕ) (S : Finset V) (z : V) (σ : List V) :
    0 ≤ w15bE21_Phi G d S z σ :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma w15bE21_Psi_nonneg (d : ℕ) (S : Finset V) (z : V) (σ : List V) :
    0 ≤ w15bE21_Psi G d S z σ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- One step of the squared recursion: `(u+v)² ≤ 2u² + 2v²` and `2/d² ≤ 1/2`. -/
lemma w15bE21_Phi_step {d : ℕ} (hd : 2 ≤ d) (S : Finset V) (z x y : V) (t : List V) :
    w15bE21_Phi G d S z (x :: y :: t) ≤
      2 * w15bE21_Psi G d S z (x :: y :: t) + (1 / 2) * w15bE21_Phi G d S z (y :: t) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold w15bE21_Phi w15bE21_Psi
  simp only [List.headD_cons, List.tail_cons, List.head?_cons]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := w15bE21_rec (G := G) d S x y b
  have h0 := w15bE21_piB_nonneg (G := G) d S b x
  have hp := w15bE21_pAllow_nonneg (G := G) d S x (some y) b (Fintype.card V)
  have hy := w15bE21_piB_nonneg (G := G) d S b y
  have hu : piB G d S b y / d ≤ piB G d S b y / 2 :=
    div_le_div_of_nonneg_left hy (by norm_num) hd2
  have hu0 : 0 ≤ piB G d S b y / d := div_nonneg hy (by positivity)
  have h1 := pow_le_pow_left₀ h0 h 2
  have h2 : (pAllow G d S x (some y) b (Fintype.card V) + piB G d S b y / d) ^ 2 ≤
      2 * pAllow G d S x (some y) b (Fintype.card V) ^ 2 + 2 * (piB G d S b y / d) ^ 2 := by
    nlinarith [sq_nonneg (pAllow G d S x (some y) b (Fintype.card V) - piB G d S b y / d)]
  have h3 := pow_le_pow_left₀ hu0 hu 2
  have h4 : (piB G d S b y / 2) ^ 2 = piB G d S b y ^ 2 / 4 := by ring
  linarith

/-- At the start: `Π_b(z) = p_{0,b}`. -/
lemma w15bE21_Phi_start (d : ℕ) {S : Finset V} (z : V) {x : V} (hx : x ∉ S) :
    w15bE21_Phi G d S z [x] ≤ w15bE21_Psi G d S z [x] := by
  unfold w15bE21_Phi w15bE21_Psi
  simp only [List.headD_cons, List.tail_cons, List.head?_nil]
  refine sum_le_sum fun b hb => ?_
  have hxb : x ≠ b := fun h => hx (h ▸ hb)
  exact pow_le_pow_left₀ (w15bE21_piB_nonneg d S b x) (w15bE21_start d S hxb) 2

/-- **Step (ii), pathwise** (walks.md lines 220–221: "Squaring by `(u+v)² ≤ 2u²+2v²` and using
`2/d² < 1` shows that the sum over `j,b` of `Π_b(X_j)²` is at most a constant times the sum of
`p_{j,b}²`"): along a display, `Σ_j Φ(P_j) + Φ(P_t) ≤ 4 Σ_j Ψ(P_j)`. -/
lemma w15bE21_path {d : ℕ} (hd : 2 ≤ d) (S : Finset V) (z : V) :
    ∀ Q : List V, Q ≠ [] → (∀ x ∈ Q, x ∉ S) →
      prefCharge (w15bE21_Phi G d S z) Q + w15bE21_Phi G d S z Q ≤
        4 * prefCharge (w15bE21_Psi G d S z) Q
  | [], h, _ => absurd rfl h
  | [x], _, hS => by
    have h1 := w15bE21_Phi_start (G := G) d z (hS x (by simp))
    have h2 := w15bE21_Psi_nonneg (G := G) d S z [x]
    simp only [prefCharge_cons, prefCharge_nil]
    linarith
  | x :: y :: t, _, hS => by
    have ih := w15bE21_path hd S z (y :: t) (by simp) fun c hc => hS c (List.mem_cons_of_mem _ hc)
    have h1 := w15bE21_Phi_step (G := G) hd S z x y t
    rw [prefCharge_cons, prefCharge_cons (w15bE21_Psi G d S z)]
    linarith

/-- **Step (ii) in expectation**: `E Σ_{j<T} Σ_b Π_b(X_j)² ≤ 4 E Σ_{j<T} Σ_b p_{j,b}²`. -/
lemma w15bE21_stepB {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    {z : V} (hz : z ∉ S) :
    ∑ σ ∈ liveSet (exG G S) z, liveWt d σ * w15bE21_Phi G d S z σ ≤
      4 * ∑ σ ∈ liveSet (exG G S) z, liveWt d σ * w15bE21_Psi G d S z σ := by
  have hd1 : 1 ≤ d := by omega
  have hdegE : ∀ v, (exG G S).degree v ≤ d + 1 := fun v => (w15bE21_degree_le S v).trans (hdeg v)
  rw [w15bE21_sum_pref (E := exG G S) d z, w15bE21_sum_pref (E := exG G S) d z, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hD := disp_nonneg (G := exG G S) z hd1 hdegE hl
  have hP := w15bE21_path (G := G) hd S z l (live_ne_nil ((mem_liveSet _).1 hl))
    (w15bE21_live_out hz hl)
  have h0 := w15bE21_Phi_nonneg (G := G) d S z l
  have h2 : prefCharge (w15bE21_Phi G d S z) l ≤ 4 * prefCharge (w15bE21_Psi G d S z) l := by
    linarith
  calc disp (exG G S) d l * prefCharge (w15bE21_Phi G d S z) l
      ≤ disp (exG G S) d l * (4 * prefCharge (w15bE21_Psi G d S z) l) :=
        mul_le_mul_of_nonneg_left h2 hD
    _ = 4 * (disp (exG G S) d l * prefCharge (w15bE21_Psi G d S z) l) := by ring

/-! ### Steps (iii)–(v): windows, the dyadic cut and (23) -/

/-- The right side of (23) at the prefix `σ`, target `b`, scale `r = 2^k`. -/
noncomputable def w15bE21_R (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V)
    (z : V) (k : ℕ) (σ : List V) (b : V) : ℝ :=
  ∑ l ∈ (sufCls (exG G S) z σ).filter (fun l => l.length + 1 < 2 * 2 ^ k + σ.length),
    liveWt d l * stepP d l * ∑ w ∈ failArr G S l, piB G d S b w

lemma w15bE21_R_nonneg (d : ℕ) (S : Finset V) (z : V) (k : ℕ) (σ : List V) (b : V) :
    0 ≤ w15bE21_R G d S z k σ b :=
  sum_nonneg fun l _ => mul_nonneg (mul_nonneg (liveWt_nonneg d l) (w15bE21_stepP_nonneg d l))
    (sum_nonneg fun w _ => w15bE21_piB_nonneg d S b w)

/-- **The right side of (23), summed over the prefixes**: weights `c` on the prefix and `e` on the
target `b` pass to the failed arrival. -/
lemma w15bE21_Rswap (d : ℕ) (S : Finset V) (z : V) (k : ℕ) (c : List V → ℝ) (e : V → ℝ) :
    ∑ σ ∈ liveSet (exG G S) z, c σ * ∑ b ∈ S, e b * w15bE21_R G d S z k σ b =
      ∑ l ∈ liveSet (exG G S) z, liveWt d l * stepP d l *
        (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * e b) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k), c (l.drop i) := by
  have e1 : ∀ σ, c σ * ∑ b ∈ S, e b * w15bE21_R G d S z k σ b =
      ∑ l ∈ (sufCls (exG G S) z σ).filter (fun l => l.length + 1 < 2 * 2 ^ k + σ.length),
        c σ * (liveWt d l * stepP d l * ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * e b) := by
    intro σ
    unfold w15bE21_R
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun b _ => ?_
    ring
  rw [sum_congr rfl fun σ _ => e1 σ, w15bE21_swap z (2 ^ k) (fun σ l => c σ * (liveWt d l *
    stepP d l * ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * e b))]
  refine sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul]
  ring

/-- **Step (iii)–(v) at one prefix**: `π(σ) Σ_b p_b² ≤ 2 C Σ_b Σ_k p_b^{[2^k,2^{k+1})} R_k(σ,b)`. -/
lemma w15bE21_stepC (d : ℕ) (S : Finset V) (z : V) {C23 : ℝ}
    (h23 : ∀ b ∈ S, ∀ r : ℕ, ∀ τ ∈ liveSet (exG G S) z,
      liveWt d τ * pAllow G d S (τ.headD z) τ.tail.head? b r ≤
        C23 * ∑ l ∈ (sufCls (exG G S) z τ).filter (fun l => l.length + 1 < 2 * r + τ.length),
          liveWt d l * stepP d l * ∑ w ∈ failArr G S l, piB G d S b w)
    {σ : List V} (hσ : σ ∈ liveSet (exG G S) z) (hx : σ.headD z ∉ S) :
    liveWt d σ * w15bE21_Psi G d S z σ ≤ 2 * C23 * ∑ b ∈ S, ∑ k ∈ range (Fintype.card V),
      w15bE21_pW G d S (σ.headD z) σ.tail.head? b k * w15bE21_R G d S z k σ b := by
  unfold w15bE21_Psi
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun b hb => ?_
  set x := σ.headD z
  set q := σ.tail.head?
  set a : ℕ → ℝ := fun k => w15bE21_pW G d S x q b k with ha_def
  have ha : ∀ k, 0 ≤ a k := fun k => w15bE21_pW_nonneg d S x q b k
  have hxb : x ≠ b := fun h => hx (h ▸ hb)
  have h1 := w15bE21_pAllow_le_sum (G := G) d S hxb q
  have h2 := w15bE21_sq_sum_le a ha (Fintype.card V)
  have hp0 := w15bE21_pAllow_nonneg (G := G) d S x q b (Fintype.card V)
  have hL := liveWt_nonneg d σ
  have h3 : pAllow G d S x q b (Fintype.card V) ^ 2 ≤
      2 * ∑ k ∈ range (Fintype.card V), a k * pAllow G d S x q b (2 ^ k) := by
    calc pAllow G d S x q b (Fintype.card V) ^ 2 ≤ (∑ k ∈ range (Fintype.card V), a k) ^ 2 :=
          pow_le_pow_left₀ hp0 h1 2
      _ ≤ 2 * ∑ k ∈ range (Fintype.card V), a k * ∑ i ∈ range (k + 1), a i := h2
      _ ≤ 2 * ∑ k ∈ range (Fintype.card V), a k * pAllow G d S x q b (2 ^ k) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (w15bE21_cum_le d S x q b k) (ha k)
  calc liveWt d σ * pAllow G d S x q b (Fintype.card V) ^ 2
      ≤ liveWt d σ * (2 * ∑ k ∈ range (Fintype.card V), a k * pAllow G d S x q b (2 ^ k)) :=
        mul_le_mul_of_nonneg_left h3 hL
    _ = 2 * ∑ k ∈ range (Fintype.card V), a k * (liveWt d σ * pAllow G d S x q b (2 ^ k)) := by
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ 2 * ∑ k ∈ range (Fintype.card V), a k * (C23 * w15bE21_R G d S z k σ b) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (h23 b hb (2 ^ k) σ hσ) (ha k)
    _ = 2 * C23 * ∑ k ∈ range (Fintype.card V), a k * w15bE21_R G d S z k σ b := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by ring

/-! ### Step (vi): the scale sum at the failed target (adapted from `Walks.sum_tail_le`) -/

/-- Steps 5–6 of the proof of `Walks.sum_tail_le` (walks.md (20), second line), verbatim up to
the index condition `k + 1 < 2·2^j`: for any `z_0, …, z_{n-1}`,
`Σ_{r ≥ 4} ((2/r) Σ_{k<n, k+1<2r} A_r(z_k))² ≤ 48 + 8 Σ_k H(z_k)`. -/
lemma w15bE21_beta {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (n : ℕ) (z : ℕ → V) :
    ∑ j ∈ Ico 2 (Fintype.card V), ((2 / 2 ^ j) * ∑ k ∈ (range n).filter (fun k => k + 1 < 2 * 2 ^ j),
      Real.sqrt (A2 G d j (z k))) ^ 2 ≤ 48 + 8 * ∑ k ∈ range n, Hc G d (z k) := by
  set N := Fintype.card V
  set X := ∑ k ∈ range n, Hc G d (z k) with hX
  set K : ℕ → Finset ℕ := fun j => (range n).filter (fun k => k + 1 < 2 * 2 ^ j)
  set β : ℕ → ℝ := fun j => (2 / 2 ^ j) * ∑ k ∈ K j, Real.sqrt (A2 G d j (z k))
  have hb : ∀ j ∈ Ico 2 N, β j ^ 2 ≤ 48 * (1 / 2 : ℝ) ^ (j - 1) +
      8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k) := by
    intro j hj
    have hj2 : 2 ≤ j := (mem_Ico.1 hj).1
    have hKc : ((K j).card : ℝ) ≤ 2 ^ (j + 1) := by
      have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have : K j ⊆ range (2 ^ (j + 1)) := by
        intro k hk; simp only [K, mem_filter, mem_range] at hk; rw [mem_range]; omega
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    have hcs : (∑ k ∈ K j, Real.sqrt (A2 G d j (z k))) ^ 2 ≤
        (K j).card * ∑ k ∈ K j, A2 G d j (z k) := by
      refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
      congr 1
      exact sum_congr rfl fun k _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hdiag : ∀ k, diagJ G d j (z k) ≤ 3 * (1 / 2 : ℝ) ^ (j - 1) := by
      intro k
      refine (diagJ_le hd hdeg (z k)).trans ?_
      have : j - 1 ≤ 2 ^ (j - 2) := by
        have := Nat.lt_two_pow_self (n := j - 2); omega
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
      linarith
    have hA : ∑ k ∈ K j, A2 G d j (z k) ≤
        2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) + ∑ k ∈ range n, offJ G d j (z k) := by
      have e : ∀ k, A2 G d j (z k) = diagJ G d j (z k) + offJ G d j (z k) := by
        intro k; unfold offJ; ring
      simp only [e, sum_add_distrib]
      have h1 : ∑ k ∈ K j, diagJ G d j (z k) ≤ (K j).card * (3 * (1 / 2 : ℝ) ^ (j - 1)) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun k _ => hdiag k
      have h2 : ∑ k ∈ K j, offJ G d j (z k) ≤ ∑ k ∈ range n, offJ G d j (z k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => offJ_nonneg d j _
      have h3 : (K j).card * (3 * (1 / 2 : ℝ) ^ (j - 1)) ≤
          2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) :=
        mul_le_mul_of_nonneg_right hKc (by positivity)
      linarith
    have hS0 : 0 ≤ ∑ k ∈ K j, A2 G d j (z k) :=
      sum_nonneg fun k _ => sum_nonneg fun _ _ => sq_nonneg _
    have hfac : (2 / (2 : ℝ) ^ j) ^ 2 * 2 ^ (j + 1) = 8 * (1 / 2) ^ j := by
      rw [one_div_pow, pow_succ]; field_simp; ring
    calc β j ^ 2 = (2 / (2 : ℝ) ^ j) ^ 2 * (∑ k ∈ K j, Real.sqrt (A2 G d j (z k))) ^ 2 := by
          simp only [β]; ring
      _ ≤ (2 / (2 : ℝ) ^ j) ^ 2 * ((K j).card * ∑ k ∈ K j, A2 G d j (z k)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (2 / (2 : ℝ) ^ j) ^ 2 * (2 ^ (j + 1) * ∑ k ∈ K j, A2 G d j (z k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKc hS0) (by positivity)
      _ = 8 * (1 / 2 : ℝ) ^ j * ∑ k ∈ K j, A2 G d j (z k) := by rw [← hfac]; ring
      _ ≤ 8 * (1 / 2 : ℝ) ^ j * (2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) +
            ∑ k ∈ range n, offJ G d j (z k)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 48 * (1 / 2 : ℝ) ^ (j - 1) + 8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k) := by
          rw [← mul_sum]
          have : (1 / 2 : ℝ) ^ j * 2 ^ (j + 1) = 2 := by
            rw [one_div_pow, pow_succ]; field_simp
          linear_combination (24 * (1 / 2 : ℝ) ^ (j - 1)) * this
  calc ∑ j ∈ Ico 2 N, β j ^ 2 ≤ ∑ j ∈ Ico 2 N, (48 * (1 / 2 : ℝ) ^ (j - 1) +
        8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k)) := sum_le_sum hb
    _ = 48 * ∑ j ∈ Ico 2 N, (1 / 2 : ℝ) ^ (j - 1) + 8 * X := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, hX]
        rfl
    _ ≤ 48 + 8 * X := by linarith [sum_half_pow_pred_le N]

/-- **Cauchy–Schwarz in the scale** at one target `b` (walks.md line 237: "The vector in
parentheses, indexed by `r`, has Euclidean norm at most `2√B Σ_b Π_b(w)` by Section 2.3"). -/
lemma w15bE21_cs {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (n : ℕ) (z : ℕ → V) (b : V) :
    ∑ j ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d j b) * ((2 / 2 ^ j) *
      ∑ k ∈ (range n).filter (fun k => k + 1 < 2 * 2 ^ j), Real.sqrt (A2 G d j (z k))) ≤
        2 * Real.sqrt B * (49 + 8 * ∑ k ∈ range n, Hc G d (z k)) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h1 : ∑ j ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d j b) ^ 2 ≤ 4 * B := by
    have e : ∀ j, Real.sqrt (A2 G d j b) ^ 2 = A2 G d j b :=
      fun j => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_congr rfl fun j _ => e j]
    exact sum_A2_le d hB b
  have h2 := w15bE21_beta hd hdeg n z
  set X := ∑ k ∈ range n, Hc G d (z k) with hX
  have hX0 : 0 ≤ X := sum_nonneg fun k _ => Hc_nonneg d _
  have h4B : Real.sqrt (4 * B) = 2 * Real.sqrt B := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : Real.sqrt (∑ j ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d j b) ^ 2) ≤
      2 * Real.sqrt B := h4B ▸ Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt (∑ j ∈ Ico 2 (Fintype.card V), ((2 / 2 ^ j) *
      ∑ k ∈ (range n).filter (fun k => k + 1 < 2 * 2 ^ j), Real.sqrt (A2 G d j (z k))) ^ 2) ≤
        49 + 8 * X := by
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)

/-! ### Assembly -/

lemma w15bE21_head_out {S : Finset V} {z : V} (hz : z ∉ S) {σ : List V}
    (hσ : σ ∈ liveSet (exG G S) z) : σ.headD z ∉ S := by
  rcases σ with _ | ⟨x, σ'⟩
  · exact hz
  · exact w15bE21_live_out hz hσ x (by simp)

/-- **Step (vi) at one display** `l`: the scale sum at the failed arrivals. -/
lemma w15bE21_perl {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (S : Finset V) (z : V) (l : List V) :
    ∑ k ∈ Ico 2 (Fintype.card V),
        (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * Real.sqrt (A2 G d k b)) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
            (2 / 2 ^ k * Real.sqrt (A2 G d k ((l.drop i).headD z))) ≤
      (failArr G S l).card * (((d : ℝ) + 1) / d) * (2 * Real.sqrt B *
        (49 + 8 * ∑ i ∈ range l.length, Hc G d ((l.drop i).headD z))) := by
  have hd1 : 1 ≤ d := by omega
  set zf : ℕ → V := fun i => (l.drop i).headD z with hzf
  set W : ℝ := 2 * Real.sqrt B * (49 + 8 * ∑ i ∈ range l.length, Hc G d (zf i)) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ ∑ i ∈ range l.length, Hc G d (zf i) := sum_nonneg fun i _ => Hc_nonneg d _
    positivity
  have hcs : ∀ b, ∑ k ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d k b) * ((2 / 2 ^ k) *
      ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k), Real.sqrt (A2 G d k (zf i))) ≤
        W := fun b => w15bE21_cs hd hdeg hB l.length zf b
  have e : ∑ k ∈ Ico 2 (Fintype.card V),
        (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * Real.sqrt (A2 G d k b)) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
            (2 / 2 ^ k * Real.sqrt (A2 G d k (zf i))) =
      ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w *
        ∑ k ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d k b) * ((2 / 2 ^ k) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
            Real.sqrt (A2 G d k (zf i))) := by
    have hKk : ∀ k, ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
        (2 / 2 ^ k * Real.sqrt (A2 G d k (zf i))) = (2 / 2 ^ k) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
            Real.sqrt (A2 G d k (zf i)) := fun k => (mul_sum _ _ _).symm
    simp only [hKk, sum_mul]
    rw [Finset.sum_comm (s := Ico 2 (Fintype.card V))]
    refine sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm (s := Ico 2 (Fintype.card V))]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  calc ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w *
        ∑ k ∈ Ico 2 (Fintype.card V), Real.sqrt (A2 G d k b) * ((2 / 2 ^ k) *
          ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
            Real.sqrt (A2 G d k (zf i)))
      ≤ ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * W :=
        sum_le_sum fun w _ => sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hcs b) (w15bE21_piB_nonneg d S b w)
    _ = ∑ w ∈ failArr G S l, (∑ b ∈ S, piB G d S b w) * W := by simp only [sum_mul]
    _ ≤ ∑ w ∈ failArr G S l, ((d : ℝ) + 1) / d * W :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (w15bE21_piSum_le hd1 hdeg S w) hW0
    _ = (failArr G S l).card * (((d : ℝ) + 1) / d) * W := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- `E Σ_{j<T} H(X_j) ≤ Σ_v G(z,v)(D(v) + H(v))` for the exterior walk (walks.md line 239: "using
(14) and `G^S ≤ G` on exterior vertices"). -/
lemma w15bE21_Hsum {d : ℕ} (hd1 : 1 ≤ d) (S : Finset V) (z : V) :
    ∑ l ∈ liveSet (exG G S) z, disp (exG G S) d l *
        ∑ i ∈ range l.length, Hc G d ((l.drop i).headD z) ≤
      ∑ v, greenFn G d z v * (cycD G d v + Hc G d v) := by
  have e : ∀ l : List V, ∑ i ∈ range l.length, Hc G d ((l.drop i).headD z) =
      prefCharge (fun σ => Hc G d (σ.headD z)) l :=
    fun l => (w15bE21_pref_eq (fun σ => Hc G d (σ.headD z)) l).symm
  simp only [e]
  rw [← w15bE21_sum_pref (E := exG G S) d z]
  calc ∑ σ ∈ liveSet (exG G S) z, liveWt d σ * Hc G d (σ.headD z)
      ≤ ∑ σ ∈ liveSet G z, liveWt d σ * Hc G d (σ.headD z) :=
        sum_le_sum_of_subset_of_nonneg (w15bE21_liveSet_sub S z)
          fun σ _ _ => mul_nonneg (liveWt_nonneg d σ) (Hc_nonneg d _)
    _ = ∑ v, visit G d z v * Hc G d v := sum_live_eq_visit (G := G) (d := d) z _
    _ ≤ ∑ v, greenFn G d z v * (cycD G d v + Hc G d v) := by
        refine sum_le_sum fun v _ => ?_
        have h1 := visit_le_green (G := G) hd1 z v
        have h2 := Hc_nonneg (G := G) d v
        have h3 := cycD_nonneg (G := G) d v
        have h4 := greenFn_nonneg G d z v
        nlinarith

/-- **(21) at a fixed graph**, with the constants of (T1), (14) and (23) as explicit inputs. -/
theorem w15bE21_main {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B C14 C23 : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (hC23 : 0 ≤ C23) (S : Finset V) (z : V)
    (hz : z ∉ S)
    (h23 : ∀ b ∈ S, ∀ r : ℕ, ∀ τ ∈ liveSet (exG G S) z,
      liveWt d τ * pAllow G d S (τ.headD z) τ.tail.head? b r ≤
        C23 * ∑ l ∈ (sufCls (exG G S) z τ).filter (fun l => l.length + 1 < 2 * r + τ.length),
          liveWt d l * stepP d l * ∑ w ∈ failArr G S l, piB G d S b w)
    (hC14 : ∑ v, greenFn G d z v * (cycD G d v + Hc G d v) ≤ C14) :
    ∑ x ∈ Sᶜ, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 ≤
      8 * (((d : ℝ) + 1) / d) * C23 * (8 * (((d : ℝ) + 1) / d) * Real.sqrt B +
        2 * (((d : ℝ) + 1) / d) * Real.sqrt B * (49 + 8 * C14)) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set D : ℝ := ((d : ℝ) + 1) / d with hD
  have hD0 : 0 ≤ D := by positivity
  set L := liveSet (exG G S) z with hL
  set N := Fintype.card V with hN
  have hdegE : ∀ v, (exG G S).degree v ≤ d + 1 :=
    fun v => (w15bE21_degree_le S v).trans (hdeg v)
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  -- Step A: Green function of the exterior ≤ (d+1)/d × visitation of the exterior walk
  have hA : ∑ x ∈ Sᶜ, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 ≤
      D * ∑ σ ∈ L, liveWt d σ * w15bE21_Phi G d S z σ := by
    have hQ : ∀ x, 0 ≤ ∑ b ∈ S, piB G d S b x ^ 2 := fun x => sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ x ∈ Sᶜ, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2
        ≤ ∑ x, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
            mul_nonneg (greenFn_nonneg _ d z x) (hQ x)
      _ ≤ ∑ x, D * visit (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 :=
          sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (green_le_visit (G := exG G S) hd1 z x) (hQ x)
      _ = D * ∑ x, visit (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = D * ∑ σ ∈ L, liveWt d σ * w15bE21_Phi G d S z σ := by
          rw [← sum_live_eq_visit (G := exG G S) (d := d) z]; rfl
  -- Step B: squaring the recursion
  have hBst := w15bE21_stepB hd hdeg S hz
  -- Step C: windows and (23)
  set T : ℕ → List V → V → ℝ := fun k σ b =>
    w15bE21_pW G d S (σ.headD z) σ.tail.head? b k * w15bE21_R G d S z k σ b with hT
  have hT0 : ∀ k σ b, 0 ≤ T k σ b := fun k σ b =>
    mul_nonneg (w15bE21_pW_nonneg _ _ _ _ _ _) (w15bE21_R_nonneg _ _ _ _ _ _)
  have hC : ∑ σ ∈ L, liveWt d σ * w15bE21_Psi G d S z σ ≤
      2 * C23 * ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range N, T k σ b := by
    rw [mul_sum]
    exact sum_le_sum fun σ hσ => w15bE21_stepC d S z h23 hσ (w15bE21_head_out hz hσ)
  -- splitting the scales
  have hsplit : ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range N, T k σ b ≤
      ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range 2, T k σ b + ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ Ico 2 N, T k σ b := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases hN2 : 2 ≤ N
    · rw [sum_range_add_sum_Ico _ hN2]
    · have h1 : ∑ k ∈ range N, T k σ b ≤ ∑ k ∈ range 2, T k σ b :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => hT0 k σ b
      have h2 : 0 ≤ ∑ k ∈ Ico 2 N, T k σ b := sum_nonneg fun k _ => hT0 k σ b
      linarith
  -- scales 1 and 2
  have hsmall : ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range 2, T k σ b ≤ 8 * D * Real.sqrt B := by
    have h1 : ∀ σ b k, T k σ b ≤ Real.sqrt B * w15bE21_R G d S z k σ b := by
      intro σ b k
      have := (w15bE21_pW_le_gw (G := G) d S (σ.headD z) σ.tail.head? b k).trans
        ((gw_le_green _ _ _ _).trans (green_le_sqrt hB _ _))
      exact mul_le_mul_of_nonneg_right this (w15bE21_R_nonneg _ _ _ _ _ _)
    have h2 : ∀ k ∈ range 2,
        ∑ σ ∈ L, (fun _ => (1 : ℝ)) σ * ∑ b ∈ S, (fun _ => (1 : ℝ)) b *
          w15bE21_R G d S z k σ b ≤ 4 * D := by
      intro k hk
      rw [w15bE21_Rswap d S z k (fun _ => 1) (fun _ => 1)]
      have hY : ∀ l, ∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * (fun _ => (1 : ℝ)) b ≤
          (failArr G S l).card * D := by
        intro l
        simp only [mul_one]
        calc _ ≤ ∑ w ∈ failArr G S l, D := sum_le_sum fun w _ => w15bE21_piSum_le hd1 hdeg S w
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have hK : ∀ l : List V, ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
          (fun _ => (1 : ℝ)) (l.drop i) ≤ 4 := by
        intro l
        simp only [sum_const, nsmul_eq_mul, mul_one]
        have hk2 : k < 2 := mem_range.1 hk
        have h2k : 2 ^ k ≤ 2 := by interval_cases k <;> norm_num
        have hsub : (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k) ⊆ range 4 := by
          intro i hi
          rw [mem_filter, mem_range] at hi
          rw [mem_range]
          omega
        have := card_le_card hsub
        rw [card_range] at this
        exact_mod_cast this
      calc ∑ l ∈ L, liveWt d l * stepP d l *
            (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * (fun _ => (1 : ℝ)) b) *
              ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
                (fun _ => (1 : ℝ)) (l.drop i)
          ≤ ∑ l ∈ L, 4 * D * (liveWt d l * stepP d l * (failArr G S l).card) := by
            refine sum_le_sum fun l _ => ?_
            have hm := mul_nonneg (liveWt_nonneg d l) (w15bE21_stepP_nonneg d l)
            have hK0 : 0 ≤ ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
                (fun _ => (1 : ℝ)) (l.drop i) := sum_nonneg fun _ _ => zero_le_one
            calc liveWt d l * stepP d l *
                  (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * (fun _ => (1 : ℝ)) b) *
                    ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k),
                      (fun _ => (1 : ℝ)) (l.drop i)
                ≤ liveWt d l * stepP d l * ((failArr G S l).card * D) * 4 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hY l) hm) (hK l) hK0
                    (mul_nonneg hm (by positivity))
              _ = 4 * D * (liveWt d l * stepP d l * (failArr G S l).card) := by ring
        _ = 4 * D * ∑ l ∈ L, liveWt d l * stepP d l * (failArr G S l).card := by rw [mul_sum]
        _ ≤ 4 * D * 1 :=
            mul_le_mul_of_nonneg_left (w15bE21_sum_fail_le hd1 hdeg S z) (by positivity)
        _ = 4 * D := mul_one _
    calc ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range 2, T k σ b
        ≤ ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ range 2, Real.sqrt B * w15bE21_R G d S z k σ b :=
          sum_le_sum fun σ _ => sum_le_sum fun b _ => sum_le_sum fun k _ => h1 σ b k
      _ = Real.sqrt B * ∑ k ∈ range 2, ∑ σ ∈ L, (fun _ => (1 : ℝ)) σ *
            ∑ b ∈ S, (fun _ => (1 : ℝ)) b * w15bE21_R G d S z k σ b := by
          rw [sum_congr rfl fun σ _ => sum_comm, sum_comm, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [one_mul, mul_sum]
      _ ≤ Real.sqrt B * ∑ k ∈ range 2, 4 * D :=
          mul_le_mul_of_nonneg_left (sum_le_sum h2) hsB
      _ = 8 * D * Real.sqrt B := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the remaining scales
  have hlarge : ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ Ico 2 N, T k σ b ≤
      2 * D * Real.sqrt B * (49 + 8 * C14) := by
    set X : List V → ℝ := fun l => ∑ i ∈ range l.length, Hc G d ((l.drop i).headD z) with hX
    set c : ℕ → List V → ℝ := fun k σ => 2 / 2 ^ k * Real.sqrt (A2 G d k (σ.headD z)) with hc
    set e : ℕ → V → ℝ := fun k b => Real.sqrt (A2 G d k b) with he
    have h1 : ∀ σ b, ∀ k ∈ Ico 2 N, T k σ b ≤ c k σ * (e k b * w15bE21_R G d S z k σ b) := by
      intro σ b k hk
      have hk2 : 2 ≤ k := (mem_Ico.1 hk).1
      have hp := (w15bE21_pW_le_gw (G := G) d S (σ.headD z) σ.tail.head? b k).trans
        ((dyadic_cut d hk2 _ _).trans
          (mul_le_mul_of_nonneg_left (cut_le_A d k _ _) (by positivity)))
      calc T k σ b ≤ (2 / 2 ^ k * (Real.sqrt (A2 G d k (σ.headD z)) * Real.sqrt (A2 G d k b))) *
            w15bE21_R G d S z k σ b :=
            mul_le_mul_of_nonneg_right hp (w15bE21_R_nonneg _ _ _ _ _ _)
        _ = c k σ * (e k b * w15bE21_R G d S z k σ b) := by simp only [hc, he]; ring
    have hdisp : ∀ l ∈ L, 0 ≤ disp (exG G S) d l := fun l hl => disp_nonneg z hd1 hdegE hl
    have hX0 : ∀ l, 0 ≤ X l := fun l => sum_nonneg fun i _ => Hc_nonneg d _
    calc ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ Ico 2 N, T k σ b
        ≤ ∑ σ ∈ L, ∑ b ∈ S, ∑ k ∈ Ico 2 N, c k σ * (e k b * w15bE21_R G d S z k σ b) :=
          sum_le_sum fun σ _ => sum_le_sum fun b _ => sum_le_sum fun k hk => h1 σ b k hk
      _ = ∑ k ∈ Ico 2 N, ∑ σ ∈ L, c k σ * ∑ b ∈ S, e k b * w15bE21_R G d S z k σ b := by
          rw [sum_congr rfl fun σ _ => sum_comm, sum_comm]
          refine sum_congr rfl fun k _ => sum_congr rfl fun σ _ => ?_
          rw [mul_sum]
      _ = ∑ k ∈ Ico 2 N, ∑ l ∈ L, liveWt d l * stepP d l *
            (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * e k b) *
              ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k), c k (l.drop i) :=
          sum_congr rfl fun k _ => w15bE21_Rswap d S z k (c k) (e k)
      _ = ∑ l ∈ L, liveWt d l * stepP d l * ∑ k ∈ Ico 2 N,
            (∑ w ∈ failArr G S l, ∑ b ∈ S, piB G d S b w * e k b) *
              ∑ i ∈ (range l.length).filter (fun i => i + 1 < 2 * 2 ^ k), c k (l.drop i) := by
          rw [sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ ∑ l ∈ L, liveWt d l * stepP d l * ((failArr G S l).card * D *
            (2 * Real.sqrt B * (49 + 8 * X l))) := by
          refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (liveWt_nonneg d l) (w15bE21_stepP_nonneg d l))
          exact w15bE21_perl hd hdeg hB S z l
      _ ≤ ∑ l ∈ L, disp (exG G S) d l * (D * (2 * Real.sqrt B * (49 + 8 * X l))) := by
          refine sum_le_sum fun l hl => ?_
          have hW : 0 ≤ D * (2 * Real.sqrt B * (49 + 8 * X l)) := by
            have := hX0 l; positivity
          calc liveWt d l * stepP d l * ((failArr G S l).card * D *
                (2 * Real.sqrt B * (49 + 8 * X l)))
              = liveWt d l * stepP d l * (failArr G S l).card *
                  (D * (2 * Real.sqrt B * (49 + 8 * X l))) := by ring
            _ ≤ disp (exG G S) d l * (D * (2 * Real.sqrt B * (49 + 8 * X l))) :=
                mul_le_mul_of_nonneg_right
                  (w15bE21_fail_le_disp hd1 hdeg ((mem_liveSet _).1 hl)) hW
      _ = (2 * D * Real.sqrt B * 49) * ∑ l ∈ L, disp (exG G S) d l +
            (2 * D * Real.sqrt B * 8) * ∑ l ∈ L, disp (exG G S) d l * X l := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun l _ => by ring
      _ ≤ (2 * D * Real.sqrt B * 49) * 1 + (2 * D * Real.sqrt B * 8) * C14 := by
          rw [sum_disp (G := exG G S) (d := d) z]
          have hH := (w15bE21_Hsum (G := G) hd1 S z).trans hC14
          have hc8 : 0 ≤ 2 * D * Real.sqrt B * 8 := by positivity
          linarith [mul_le_mul_of_nonneg_left hH hc8]
      _ = 2 * D * Real.sqrt B * (49 + 8 * C14) := by ring
  -- combine
  have hS0 : 0 ≤ ∑ σ ∈ L, liveWt d σ * w15bE21_Psi G d S z σ :=
    sum_nonneg fun σ _ => mul_nonneg (liveWt_nonneg d σ) (w15bE21_Psi_nonneg d S z σ)
  calc ∑ x ∈ Sᶜ, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2
      ≤ D * ∑ σ ∈ L, liveWt d σ * w15bE21_Phi G d S z σ := hA
    _ ≤ D * (4 * ∑ σ ∈ L, liveWt d σ * w15bE21_Psi G d S z σ) :=
        mul_le_mul_of_nonneg_left hBst hD0
    _ ≤ D * (4 * (2 * C23 * (8 * D * Real.sqrt B + 2 * D * Real.sqrt B * (49 + 8 * C14)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC.trans ?_) (by norm_num))
          hD0
        exact mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hsmall hlarge))
          (by positivity)
    _ = 8 * D * C23 * (8 * D * Real.sqrt B + 2 * D * Real.sqrt B * (49 + 8 * C14)) := by ring

end ext21

/-- **(21)** (walks.md lines 209–211: "Uniformly over the graph, `S`, and `z ∉ S`,
`Σ_{x∉S} G^S(z,x) Σ_{b∈S} Π_b(x)² ≤ C_d`"), from (23). The type is the template `ext21_node` of
`WalksT2Sub.lean`. -/
theorem ext21_proof {d : ℕ} (hd : 2 ≤ d) (h23 : Ext23Stmt d) : Ext21Stmt d := by
  obtain ⟨C23, hC23⟩ := h23
  obtain ⟨B, hB⟩ := green_square_sum.{0} d hd
  obtain ⟨C14, hC14⟩ := green_cycle_H_bound hd
  refine ⟨8 * (((d : ℝ) + 1) / d) * max C23 0 * (8 * (((d : ℝ) + 1) / d) * Real.sqrt B +
    2 * (((d : ℝ) + 1) / d) * Real.sqrt B * (49 + 8 * C14)), fun V _ _ G _ hdeg S z hz => ?_⟩
  refine w15bE21_main hd hdeg (hB V G hdeg) (le_max_right _ _) S z hz ?_ (hC14 V G hdeg z)
  intro b hb r τ hτ
  refine (hC23 V G hdeg S z b hz hb r τ hτ).trans ?_
  refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
  exact sum_nonneg fun l _ => mul_nonneg (mul_nonneg (liveWt_nonneg d l)
    (w15bE21_stepP_nonneg d l)) (sum_nonneg fun w _ => w15bE21_piB_nonneg d S b w)

/-- The template name of `WalksT2Sub.lean` (same type as `ext21_proof`). -/
theorem ext21_node {d : ℕ} (hd : 2 ≤ d) (h23 : Ext23Stmt d) : Ext21Stmt d := ext21_proof hd h23

end W15b
end Walks
end CritFPTAS
