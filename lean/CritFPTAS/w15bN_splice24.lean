import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node `splice24` = walks.md (24) (obligation `w15b`, round 1)

Frozen statement: `Splice24Stmt` (`lean/CritFPTAS/WalksT2Stmts.lean:141`), template
`splice24_node` (`lean/CritFPTAS/WalksT2Sub.lean:66`). Proved here as `splice24_proof` and
`splice24_node`, both with the verbatim template type `{d : ℕ} (hd : 2 ≤ d) : Splice24Stmt d`.
`may_assume`: none.

Source (walks.md lines 245–249): "`Σ_{y∉S} G^S(x,y) K_{b,r}(y) ≤ 2rB Π_b(x)`. For each pair
`x → y → b` the retained simple path first hits `S` at `b`. The splice lies among the last `2r`
vertices since the second path has length strictly less than `2r`. With the retained path and
splice fixed, all discarded arms summed over `y` cost at most `B`."

Proof (the pattern of `Walks.splice_sq` / `SCGreen.splice_le_proof`, without the doubled weight).
Drop the restriction `y ∉ S` (all terms are nonnegative). A pair is `π : x → y`, a simple path of
`exG G S` (so every vertex of `π` is outside `S`, `w15bS24_out`), and `σ : y → b`, a simple path of
`G` with all vertices but the last outside `S` and `r + 1 ≤ |σ| ≤ 2r` vertices. Let `z` be the first
vertex of `π` lying on `σ` (`first_hit`): `π = A ++ z :: πr`, `σ = Bl ++ z :: σr`, `A` disjoint from
`σ`. The retained path `ρ = A ++ z :: σr : x → b` is a simple path of `G` all of whose vertices but the
last are outside `S` (those of `A` lie on `π`, the others on `σ.dropLast`), so it is counted by
`Π_b(x)`. The splice position `t = |A|` satisfies `|ρ| ≤ t + 2r` (since `|σr| + 1 ≤ |σ| ≤ 2r`), so
there are at most `2r` positions (`w15bS24_card`). The discarded arms `z :: πr` and `z :: rev Bl`
are simple paths of `G` from `z` with a common end; the weights multiply exactly
(`w15bS24_weight`), the map `(ρ, t, α, β) ↦ (π, σ)` is onto the pairs, and the discarded pairs sum
to `Σ_v G(z,v)² ≤ B` (`sum_rows_le`, in `G`: an arm of `exG G S` is an arm of `G`, so no comparison
`G^S ≤ G` is needed). No hypothesis on `d` or on the degrees is used.

Reused (exact names): `Walks.splice_sq` (WalksCycleB:120; the surjectivity step is copied from it,
as already adapted in `SCGreen.splice_le_proof`, `sngreenN_splice_le.lean`), `SCGreen.splice_le_weight`
(copied verbatim as `w15bS24_weight`: its module is not in the official build),
`SCGreen.splice_le_card` (adapted as `w15bS24_card`), `Walks.greenFn_eq_pl`, `Walks.greenFn_nonneg`,
`Walks.pl`, `Walks.mem_pl`, `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`,
`Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_surj`, `Walks.first_hit`,
`Walks.sum_pfrom'`, `Walks.sum_rows_le`, `Walks.getLastD_eq_iff`, `Walks.ne_nil_of_head`,
`Walks.head?_append_cons_eq`, `Walks.getLast?_append_cons_eq`, `Walks.getD_append_cons`; core
`List.dropLast_append_cons`, `List.isChain_cons_cons`, `List.IsChain.imp`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section splice24

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The splice weights multiply exactly: `|π| + |σ| = |ρ| + |α| + |β|` (lengths in edges).
Verbatim copy of `SCGreen.splice_le_weight` (`sngreenN_splice_le.lean`, not in the build). -/
lemma w15bS24_weight (ρ α β : List V) (t : ℕ) (ht : t < ρ.length) (hα : α ≠ [])
    (hβ : β ≠ []) :
    wd d (ρ.take t ++ α) * wd d (β.reverse ++ ρ.drop (t + 1)) =
      wd d ρ * (wd d α * wd d β) := by
  have hα1 := List.length_pos_iff.2 hα
  have hβ1 := List.length_pos_iff.2 hβ
  unfold wd
  rw [List.length_append, List.length_append, List.length_take, List.length_reverse,
    List.length_drop, min_eq_left ht.le, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-- At most `2r` splice positions `t < n` with `n ≤ t + 2r` (the splice lies among the last `2r`
vertices). -/
lemma w15bS24_card (n r : ℕ) : ((range n).filter (fun t => n ≤ t + 2 * r)).card ≤ 2 * r := by
  calc ((range n).filter (fun t => n ≤ t + 2 * r)).card
      ≤ (Finset.Ico (n - 2 * r) n).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_Ico]
        omega
    _ ≤ 2 * r := by
        rw [Nat.card_Ico]
        omega

/-- Every vertex of a walk of `exG G S` starting outside `S` lies outside `S`. -/
lemma w15bS24_out {S : Finset V} : ∀ {l : List V} {x : V}, l.head? = some x → x ∉ S →
    l.IsChain (exG G S).Adj → ∀ v ∈ l, v ∉ S
  | [], _, h, _, _ => by simp at h
  | [a], x, h, hx, _ => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact hx
  | a :: b :: l, x, h, hx, hc => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      rw [List.isChain_cons_cons] at hc
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hx
      · exact w15bS24_out (l := b :: l) rfl hc.1.2.2 hc.2 v hv

/-- **(24)** for a fixed graph (any `d`, no degree hypothesis):
`Σ_{y∉S} G^S(x,y) K_{b,r}(y) ≤ 2rB Π_b(x)`. -/
theorem w15bS24_main {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (S : Finset V)
    (b x : V) (r : ℕ) (hx : x ∉ S) :
    ∑ y ∈ Sᶜ, greenFn (exG G S) d x y * kB G d S b r y ≤ 2 * r * B * piB G d S b x := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB x)
  have hK0 : ∀ y, 0 ≤ kB G d S b r y := fun y => sum_nonneg fun _ _ => wd_nonneg d _
  set S0 := dp (pfrom (exG G S) x) (fun π => (pl G (π.getLastD x) b).filter
    (fun σ => (∀ z ∈ σ.dropLast, z ∉ S) ∧ r + 1 ≤ σ.length ∧ σ.length ≤ 2 * r))
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp ((pl G x b).filter (fun ρ => ∀ z ∈ ρ.dropLast, z ∉ S))
      (fun ρ => (range ρ.length).filter (fun t => ρ.length ≤ t + 2 * r)))
      (fun q => pfrom G (q.1.getD q.2 x)))
      (fun q => pl G (q.1.1.getD q.1.2 x) (q.2.getLastD x)) :=
    ⟨_, rfl⟩
  -- drop the restriction `y ∉ S`
  have e0 : ∑ y ∈ Sᶜ, greenFn (exG G S) d x y * kB G d S b r y ≤
      ∑ y, greenFn (exG G S) d x y * kB G d S b r y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun y _ _ => mul_nonneg (greenFn_nonneg _ _ _ _) (hK0 y)
  refine e0.trans ?_
  -- the pairs `(π, σ)`
  have eL : ∑ y, greenFn (exG G S) d x y * kB G d S b r y =
      ∑ p ∈ S0, wd d p.1 * wd d p.2 := by
    rw [sum_dp, sum_pfrom' (G := exG G S) x x (fun y π =>
      ∑ σ ∈ (pl G y b).filter
        (fun σ => (∀ z ∈ σ.dropLast, z ∉ S) ∧ r + 1 ≤ σ.length ∧ σ.length ≤ 2 * r),
        wd d π * wd d σ)]
    refine sum_congr rfl fun y _ => ?_
    rw [greenFn_eq_pl, sum_mul]
    refine sum_congr rfl fun π _ => ?_
    unfold kB
    rw [mul_sum]
  rw [eL]
  refine (sum_le_of_surj (T := T) (g := fun q => wd d q.1.1.1 * (wd d q.1.2 * wd d q.2))
    (fun q => (q.1.1.1.take q.1.1.2 ++ q.1.2, q.2.reverse ++ q.1.1.1.drop (q.1.1.2 + 1)))
    (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_).trans ?_
  · -- every pair is a splice
    intro p hp
    rw [mem_dp] at hp
    obtain ⟨hπ, hσ⟩ := hp
    obtain ⟨π, σ⟩ := p
    simp only at hπ hσ
    rw [mem_pfrom] at hπ
    obtain ⟨hπ1, hπ2, hπ3⟩ := hπ
    have hout : ∀ v ∈ π, v ∉ S := w15bS24_out hπ1 hx hπ3
    have hπ3G : π.IsChain G.Adj := hπ3.imp fun _ _ h => h.1
    rw [mem_filter] at hσ
    obtain ⟨hσ0, hσS, _, hσr⟩ := hσ
    obtain ⟨hσ1, hσ2, hσ3, hσ4⟩ := mem_pl.1 hσ0
    have hvπ : π.getLastD x ∈ π :=
      List.mem_of_getLast? ((getLastD_eq_iff (ne_nil_of_head hπ1)).1 rfl)
    have hvσ : π.getLastD x ∈ σ := List.mem_of_mem_head? hσ1
    obtain ⟨A, z, πr, hπe, hzσ, hA⟩ := first_hit σ ⟨_, hvπ, hvσ⟩
    obtain ⟨Bl, z', σr, hσe, hz', hBl⟩ := first_hit [z] ⟨z, hzσ, List.mem_singleton_self z⟩
    rw [List.mem_singleton] at hz'
    subst hz' hπe hσe
    have hlast : (A ++ z' :: πr).getLastD x = (z' :: πr).getLastD x := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, getLast?_append_cons_eq]
    simp only [List.length_append, List.length_cons] at hσr
    refine ⟨(((A ++ z' :: σr, A.length), z' :: πr), z' :: Bl.reverse), ?_, ?_⟩
    · rw [hT, mem_dp, mem_dp, mem_dp]
      simp only
      rw [getD_append_cons]
      have hπnd := hπ2
      rw [List.nodup_append] at hπnd
      have hσnd := hσ3
      rw [List.nodup_append] at hσnd
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_filter, mem_pl]
        refine ⟨⟨by rw [head?_append_cons_eq A z' σr πr]; exact hπ1, ?_, ?_, ?_⟩, ?_⟩
        · rw [getLast?_append_cons_eq, ← getLast?_append_cons_eq Bl]; exact hσ2
        · rw [List.nodup_append]
          refine ⟨hπnd.1, hσnd.2.1, fun b hb c hc => ?_⟩
          rintro rfl
          exact hA b hb (List.mem_append_right _ hc)
        · have hπ3G' := hπ3G
          rw [List.isChain_append] at hπ3G' hσ4 ⊢
          refine ⟨hπ3G'.1, hσ4.2.1, fun b hb c hc => ?_⟩
          exact hπ3G'.2.2 b hb c (by simpa using hc)
        · -- all vertices but the last outside `S`
          intro w hw
          rw [List.dropLast_append_cons, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hout w (List.mem_append_left _ hw)
          · exact hσS w (by rw [List.dropLast_append_cons]; exact List.mem_append_right _ hw)
      · rw [mem_filter, mem_range]
        simp only [List.length_append, List.length_cons]
        omega
      · rw [mem_pfrom]
        exact ⟨rfl, hπnd.2.1, (List.isChain_append.1 hπ3G).2.1⟩
      · rw [mem_pl]
        have hpre : (Bl ++ [z']).Nodup ∧ (Bl ++ [z']).IsChain G.Adj := by
          have e : Bl ++ z' :: σr = (Bl ++ [z']) ++ σr := by simp
          rw [e] at hσ3 hσ4
          exact ⟨hσ3.of_append_left, hσ4.left_of_append⟩
        have e2 : z' :: Bl.reverse = (Bl ++ [z']).reverse := by simp
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [e2, List.getLast?_reverse, head?_append_cons_eq Bl z' [] σr, hσ1, hlast]
        · rw [e2]; exact List.nodup_reverse.2 hpre.1
        · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [List.take_left' rfl]
      · rw [show A ++ z' :: σr = (A ++ [z']) ++ σr by simp, List.drop_left' (by simp)]
        simp
  · -- the weights
    intro q hq
    rw [hT, mem_dp, mem_dp, mem_dp] at hq
    obtain ⟨⟨⟨_, ht⟩, hα⟩, hβ⟩ := hq
    rw [mem_filter, mem_range] at ht
    exact (w15bS24_weight _ _ _ _ ht.1 (ne_nil_of_head (mem_pfrom.1 hα).1)
      (ne_nil_of_head (mem_pl.1 hβ).1)).le
  · -- the sum over splices
    rw [hT, sum_dp, sum_dp, sum_dp]
    unfold piB
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    calc ∑ t ∈ (range ρ.length).filter (fun t => ρ.length ≤ t + 2 * r),
          ∑ α ∈ pfrom G (ρ.getD t x), ∑ β ∈ pl G (ρ.getD t x) (α.getLastD x),
            wd d ρ * (wd d α * wd d β)
        ≤ ∑ t ∈ (range ρ.length).filter (fun t => ρ.length ≤ t + 2 * r), wd d ρ * B := by
          refine sum_le_sum fun t _ => ?_
          simp_rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_rows_le hB (ρ.getD t x) x) (wd_nonneg d ρ)
      _ = (((range ρ.length).filter (fun t => ρ.length ≤ t + 2 * r)).card : ℝ) *
            (wd d ρ * B) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * r : ℕ) : ℝ) * (wd d ρ * B) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (wd_nonneg d ρ) hB0)
          exact_mod_cast w15bS24_card ρ.length r
      _ = 2 * r * B * wd d ρ := by push_cast; ring

end splice24

set_option linter.unusedVariables false in
/-- **(24)** (walks.md line 247: "`Σ_{y∉S} G^S(x,y) K_{b,r}(y) ≤ 2rB Π_b(x)`"); verbatim type of
the template `splice24_node` (`WalksT2Sub.lean:66`). -/
theorem splice24_proof {d : ℕ} (hd : 2 ≤ d) : Splice24Stmt d := by
  intro V _ _ G _ B hB S b x r _ hx
  exact w15bS24_main hB S b x r hx

/-- The template name of the prover contract (report §8.1): same name and type as
`WalksT2Sub.splice24_node`. -/
theorem splice24_node {d : ℕ} (hd : 2 ≤ d) : Splice24Stmt d := splice24_proof hd

end W15b
end Walks
end CritFPTAS
