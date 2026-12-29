import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node (23): `ext23_proof : Ext23Stmt d`

Source: `proof/walks.md` lines 226–231: "`p_{j,b}^{(<2r)} ≤ C_d E[1_{T−j<2r} Π_b(w) | F_j]`. In fact
follow the proposed short path until its first failed step in the actual walk. This happens by the
end of the path, since it reaches `S`. The prescribed first-failure arcs are disjoint, with their walk
probabilities equal to their weights up to the initial degree factor. If the failure was at an
earlier vertex outside `S`, the remaining path contributes at most `Π_b(w)` after dropping all
earlier restrictions. If it was in `S`, it must already be at `b`."

Design report: `reports/WALKS15-design.md` §8 (node 7). Statement: `Ext23Stmt` of
`WalksT2Stmts.lean` (frozen); template `ext23_node` of `WalksT2Sub.lean`. The constant is
`C = (d+1)/d` (tight: the Python mirror of §8.5 attains the ratio `1.5` at `d = 2`).

## Proof (the first-failure injection)

Fix the live exterior prefix `τ = x :: t` (current vertex `x`, predecessor `t.head?`). An allowed
short path `γ = [x, γ₁, …, γ_m = b]` (all vertices but the last outside `S`, at most `2r` vertices,
`γ₁ ≠` predecessor) is cut at the first index `k ≥ 1` with `γ_k ∈ τ ∪ S` (it exists, since
`γ_m = b ∈ S`). Writing `γ = x :: (A ++ w :: ρ)` with `A = [γ₁, …, γ_{k−1}]`, `w = γ_k`:
* `l = A.reverse ++ τ` is a live exterior display extending `τ`, with `|l| + 1 − |τ| = k < 2r`;
* `w ∈ failArr G S l` (a `G`-neighbour of the head of `l`, not its predecessor — by simplicity of
  `γ`, or by the allowance at `k = 1` — and in `S` or a repeat);
* `w :: ρ` is counted by `Π_b(w)` (its vertices but the last lie on `γ.dropLast`, so outside `S`);
* `liveWt τ · wd γ ≤ (d+1)/d · liveWt l · stepP l · wd (w :: ρ)`, from `liveWt_append_le` and
  `liveWt (w :: l) = liveWt l · stepP l` (`w15bExt23_liveWt_cons`).
The map `γ ↦ ((l, w), w :: ρ)` is injective (`γ = x :: (A ++ w :: ρ)` is recovered from `l` and
`w :: ρ`), so `sum_le_of_inj` closes the bound.

## Reused (exact names)
`Walks.sum_le_of_inj`, `Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp` (WalksCycleA);
`Walks.fidx`, `Walks.meets`, `Walks.fidx_lt` (WalksCycleD, the first-meeting index, used here with
the list `τ ++ S.toList`); `Walks.getD_of_lt` (WalksCycleC); `Walks.liveWt_append_le`,
`Walks.mem_pl`, `Walks.wd_nonneg` (WalksCycleA); `Walks.mem_liveSet`, `Walks.liveWt_nonneg`
(WalksModel); `Walks.live_ne_nil` (WalksT4); `Walks.mem_sufCls` (Walks15); the decomposition
pattern of `Walks.meet_good_le` (WalksCycleD). Mathlib/core: `List.isChain_append`,
`List.IsChain.imp_of_mem_imp`, `List.isChain_reverse`, `List.nodup_append`,
`List.dropLast_append_of_ne_nil`, `List.getLast?_append_of_ne_nil`, `List.findIdx_getElem`,
`List.not_of_lt_findIdx`, `List.drop_eq_getElem_cons`.

Both names are provided: `ext23_proof` (the round's task) and `ext23_node` (the template name of
`WalksT2Sub.lean`, §8.1); never import this file together with `WalksT2Sub.lean`.

No `sorry`, no new axiom.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section ext23

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- One more prescribed slot after a nonempty display: `π(w :: l) = π(l) · stepP l`. -/
lemma w15bExt23_liveWt_cons (d : ℕ) (w : V) {l : List V} (hl : l ≠ []) :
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
lemma w15bExt23_stepP_nonneg (d : ℕ) (l : List V) : 0 ≤ stepP d l := by
  unfold stepP; split_ifs <;> positivity

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The current vertex of a live exterior prefix started outside `S` is outside `S`. -/
lemma w15bExt23_head_notin {S : Finset V} {z x : V} (hz : z ∉ S) {t : List V}
    (hτ : IsLive (exG G S) z (x :: t)) : x ∉ S := by
  obtain ⟨hl, -, hc⟩ := hτ
  rcases t with _ | ⟨u, t⟩
  · simp only [List.getLast?_singleton, Option.some.injEq] at hl
    rw [hl]; exact hz
  · have h := (List.isChain_cons_cons.1 hc).1
    exact (show G.Adj x u ∧ x ∉ S ∧ u ∉ S from h).2.1

/-- **The first-failure decomposition** of an allowed short path `γ = x :: (A ++ w :: ρ)`, cut at
its first vertex `w` in `τ ∪ S` (`τ = x :: t`): the arc `A` extends the display, `w` is a failed
arrival after it, and `w :: ρ` is counted by `Π_b(w)`. -/
lemma w15bExt23_mem {S : Finset V} {z x b w : V} {t A ρ : List V} (hz : z ∉ S)
    (hτ : IsLive (exG G S) z (x :: t))
    (hγ : x :: (A ++ w :: ρ) ∈ pl G x b)
    (hdl : ∀ c ∈ (x :: (A ++ w :: ρ)).dropLast, c ∉ S)
    (hal : (x :: (A ++ w :: ρ))[1]? ≠ t.head?)
    (hA : ∀ c ∈ A, c ∉ x :: t ++ S.toList)
    (hw : w ∈ x :: t ++ S.toList) :
    A.reverse ++ x :: t ∈ liveSet (exG G S) z ∧ w ∈ failArr G S (A.reverse ++ x :: t) ∧
      w :: ρ ∈ (pl G w b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S) := by
  rw [mem_pl] at hγ
  obtain ⟨-, hlast, hnd, hch⟩ := hγ
  have hxS : x ∉ S := w15bExt23_head_notin hz hτ
  have hA' : ∀ c ∈ A, c ∉ x :: t ∧ c ∉ S := by
    intro c hc
    have := hA c hc
    simp only [List.mem_append, Finset.mem_toList, not_or] at this
    exact this
  have hw' : w ∈ x :: t ∨ w ∈ S := by
    simpa only [List.mem_append, Finset.mem_toList] using hw
  have hnd1 : (A ++ w :: ρ).Nodup := (List.nodup_cons.1 hnd).2
  have hch1 : (A ++ w :: ρ).IsChain G.Adj := hch.tail
  have hAch : A.IsChain G.Adj := hch1.left_of_append
  refine ⟨?_, ?_, ?_⟩
  · -- the display `l = A.reverse ++ τ` is live in the exterior
    obtain ⟨hl, hn, hc⟩ := hτ
    rw [mem_liveSet]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hl
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.2 hnd1.of_append_left, hn, ?_⟩
      intro a ha c hc hac
      rw [List.mem_reverse] at ha
      exact (hA' a ha).1 (hac ▸ hc)
    · refine List.IsChain.append ?_ hc ?_
      · rw [List.isChain_reverse]
        refine hAch.imp_of_mem_imp ?_
        intro a c ha hc hac
        exact (show G.Adj c a ∧ c ∉ S ∧ a ∉ S from ⟨hac.symm, (hA' c hc).2, (hA' a ha).2⟩)
      · intro a ha c hc
        rw [List.getLast?_reverse] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        subst hc
        rcases A with _ | ⟨a', A⟩
        · simp at ha
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
          subst ha
          have hxa : G.Adj x a' := (List.isChain_cons_cons.1 hch).1
          exact (show G.Adj a' x ∧ a' ∉ S ∧ x ∉ S from
            ⟨hxa.symm, (hA' a' List.mem_cons_self).2, hxS⟩)
  · -- `w` is a failed arrival after `l`
    rcases List.eq_nil_or_concat A with rfl | ⟨L, v, rfl⟩
    · have hxw : G.Adj x w := (List.isChain_cons_cons.1 hch).1
      show w ∈ (G.neighborFinset x).filter (fun w => t.head? ≠ some w ∧ (w ∈ S ∨ w ∈ t))
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hxw, ?_, ?_⟩
      · intro h
        apply hal
        rw [h]
        rfl
      · rcases hw' with h | h
        · right
          rcases List.mem_cons.1 h with h | h
          · exact absurd h (G.ne_of_adj hxw).symm
          · exact h
        · left; exact h
    · have e : (L.concat v).reverse ++ x :: t = v :: (L.reverse ++ x :: t) := by simp
      rw [e]
      have hγ' : x :: (L.concat v ++ w :: ρ) = (x :: L) ++ v :: w :: ρ := by simp
      rw [hγ'] at hch hnd
      have hvw : G.Adj v w := by
        have := (List.isChain_append.1 hch).2.1
        exact (List.isChain_cons_cons.1 this).1
      have hwxL : w ∉ x :: L := by
        intro h
        exact (List.nodup_append.1 hnd).2.2 w h w (by simp) rfl
      show w ∈ (G.neighborFinset v).filter
        (fun w => (L.reverse ++ x :: t).head? ≠ some w ∧ (w ∈ S ∨ w ∈ L.reverse ++ x :: t))
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hvw, ?_, ?_⟩
      · intro h
        apply hwxL
        rcases hR : L.reverse with _ | ⟨c, B⟩
        · rw [hR] at h
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h
          rw [← h]; exact List.mem_cons_self
        · rw [hR] at h
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
          have hc : c ∈ L := by rw [← List.mem_reverse, hR]; exact List.mem_cons_self
          rw [← h]; exact List.mem_cons_of_mem _ hc
      · rcases hw' with h | h
        · right; exact List.mem_append_right _ h
        · left; exact h
  · -- the rest `w :: ρ` is counted by `Π_b(w)`
    have e : x :: (A ++ w :: ρ) = (x :: A) ++ w :: ρ := rfl
    rw [e] at hlast hnd hch hdl
    rw [Finset.mem_filter, mem_pl]
    refine ⟨⟨rfl, ?_, hnd.of_append_right, hch.right_of_append⟩, ?_⟩
    · rw [← hlast, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    · intro c hc
      apply hdl c
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact List.mem_append_right _ hc

omit [Fintype V] [DecidableEq V] in
/-- **The weight comparison**: the walk probability of the prescribed first-failure arc equals the
path weight up to the initial degree factor `(d+1)/d`. -/
lemma w15bExt23_wt {d : ℕ} (hd : 1 ≤ d) {x w : V} {t A ρ : List V} :
    liveWt d (x :: t) * wd d (x :: (A ++ w :: ρ)) ≤
      ((d : ℝ) + 1) / d * (liveWt d (A.reverse ++ x :: t) * stepP d (A.reverse ++ x :: t) *
        wd d (w :: ρ)) := by
  have hW := liveWt_append_le (d := d) hd (List.cons_ne_nil x t) (w :: A.reverse)
  rw [List.cons_append, w15bExt23_liveWt_cons d w (by simp)] at hW
  simp only [List.length_cons, List.length_reverse] at hW
  unfold wd
  simp only [List.length_cons, List.length_append, Nat.add_sub_cancel]
  rw [show A.length + (ρ.length + 1) = (A.length + 1) + ρ.length by omega, pow_add]
  calc liveWt d (x :: t) * (((d : ℝ)⁻¹) ^ (A.length + 1) * ((d : ℝ)⁻¹) ^ ρ.length)
      = (liveWt d (x :: t) * ((d : ℝ)⁻¹) ^ (A.length + 1)) * ((d : ℝ)⁻¹) ^ ρ.length := by ring
    _ ≤ (((d : ℝ) + 1) / d * (liveWt d (A.reverse ++ x :: t) * stepP d (A.reverse ++ x :: t))) *
          ((d : ℝ)⁻¹) ^ ρ.length :=
        mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by ring

end ext23

/-- **(23)** (walks.md lines 226–231: "`p_{j,b}^{(<2r)} ≤ C_d E[1_{T−j<2r} Π_b(w) | F_j]`. In fact
follow the proposed short path until its first failed step in the actual walk. … The prescribed
first-failure arcs are disjoint, with their walk probabilities equal to their weights up to the
initial degree factor. If the failure was at an earlier vertex outside `S`, the remaining path
contributes at most `Π_b(w)` … If it was in `S`, it must already be at `b`."), with
`C = (d+1)/d`. -/
theorem ext23_proof {d : ℕ} (hd : 2 ≤ d) : Ext23Stmt d := by
  refine ⟨((d : ℝ) + 1) / d, ?_⟩
  intro V _ _ G _ _hdeg S z b hz hb r τ hτ
  have hd1 : 1 ≤ d := by omega
  have hτl := (mem_liveSet _).1 hτ
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτl)
  have hxS : x ∉ S := w15bExt23_head_notin hz hτl
  simp only [List.headD_cons, List.tail_cons]
  have eR : ((d : ℝ) + 1) / d * ∑ l ∈ (sufCls (exG G S) z (x :: t)).filter
        (fun l => l.length + 1 < 2 * r + (x :: t).length),
        liveWt d l * stepP d l * ∑ w ∈ failArr G S l, piB G d S b w =
      ∑ q ∈ dp (dp ((sufCls (exG G S) z (x :: t)).filter
          (fun l => l.length + 1 < 2 * r + (x :: t).length)) (failArr G S))
          (fun q => (pl G q.2 b).filter (fun γ => ∀ c ∈ γ.dropLast, c ∉ S)),
        ((d : ℝ) + 1) / d * (liveWt d q.1.1 * stepP d q.1.1 * wd d q.2) := by
    simp only [sum_dp, piB, mul_sum]
  rw [eR, pAllow, mul_sum]
  -- the first index of `γ.tail` in `τ ∪ S`
  have hcut : ∀ s : List V, x :: s ∈ pl G x b →
      fidx (x :: t ++ S.toList) s < s.length ∧
      s = s.take (fidx (x :: t ++ S.toList) s) ++
        s.getD (fidx (x :: t ++ S.toList) s) z :: s.drop (fidx (x :: t ++ S.toList) s + 1) ∧
      s.drop (fidx (x :: t ++ S.toList) s) =
        s.getD (fidx (x :: t ++ S.toList) s) z :: s.drop (fidx (x :: t ++ S.toList) s + 1) ∧
      (∀ c ∈ s.take (fidx (x :: t ++ S.toList) s), c ∉ x :: t ++ S.toList) ∧
      s.getD (fidx (x :: t ++ S.toList) s) z ∈ x :: t ++ S.toList := by
    intro s hs
    obtain ⟨-, hlast, -, -⟩ := mem_pl.1 hs
    have hbx : b ∈ x :: s := List.mem_of_getLast? hlast
    have hbs : b ∈ s := by
      rcases List.mem_cons.1 hbx with h | h
      · exact absurd (h ▸ hb) hxS
      · exact h
    have hm : meets (x :: t ++ S.toList) s := ⟨b, hbs, by simp [hb]⟩
    have hi := fidx_lt hm
    rw [getD_of_lt hi]
    refine ⟨hi, ?_, List.drop_eq_getElem_cons hi, ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hc
      exact of_decide_eq_false (List.not_of_lt_findIdx (lt_of_lt_of_le hj (min_le_left _ _)))
    · exact of_decide_eq_true (List.findIdx_getElem (w := hi))
  refine sum_le_of_inj (fun γ => (((γ.tail.take (fidx (x :: t ++ S.toList) γ.tail)).reverse ++
      x :: t, γ.tail.getD (fidx (x :: t ++ S.toList) γ.tail) z),
      γ.tail.drop (fidx (x :: t ++ S.toList) γ.tail)))
    (fun q _ => mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (liveWt_nonneg d _)
      (w15bExt23_stepP_nonneg d _)) (wd_nonneg d _))) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_filter] at hγ
    obtain ⟨hγp, hdl, hlen, hal⟩ := hγ
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 (mem_pl.1 hγp).1
    obtain ⟨hi, hdec, hdrop, hA, hw⟩ := hcut s hγp
    simp only [List.tail_cons]
    rw [hdrop]
    rw [hdec] at hdl hal hγp
    obtain ⟨h1, h2, h3⟩ := w15bExt23_mem hz hτl hγp hdl hal hA hw
    rw [mem_dp, mem_dp]
    refine ⟨⟨?_, h2⟩, h3⟩
    rw [mem_filter, mem_sufCls]
    refine ⟨⟨h1, List.suffix_append _ _⟩, ?_⟩
    simp only [List.length_append, List.length_reverse, List.length_take, List.length_cons,
      min_eq_left hi.le] at hlen ⊢
    omega
  · intro γ hγ γ' hγ' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h1, -⟩, h2⟩ := heq
    have e1 := List.reverse_inj.1 (List.append_cancel_right h1)
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 (mem_pl.1 (mem_filter.1 hγ).1).1
    obtain ⟨s', rfl⟩ := List.head?_eq_some_iff.1 (mem_pl.1 (mem_filter.1 hγ').1).1
    simp only [List.tail_cons] at e1 h2
    rw [← List.take_append_drop (fidx (x :: t ++ S.toList) s) s,
      ← List.take_append_drop (fidx (x :: t ++ S.toList) s') s', e1, h2]
  · intro γ hγ
    rw [mem_filter] at hγ
    obtain ⟨hγp, -, -, -⟩ := hγ
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 (mem_pl.1 hγp).1
    obtain ⟨hi, hdec, hdrop, -, -⟩ := hcut s hγp
    simp only [List.tail_cons]
    rw [hdrop]
    conv_lhs => rw [hdec]
    exact w15bExt23_wt hd1

/-- The template name of `WalksT2Sub.lean` (prover contract, design report §8.1), same type as
`ext23_proof`. This file must therefore never be imported together with `WalksT2Sub.lean`. -/
theorem ext23_node {d : ℕ} (hd : 2 ≤ d) : Ext23Stmt d := ext23_proof hd

end W15b
end Walks
end CritFPTAS
