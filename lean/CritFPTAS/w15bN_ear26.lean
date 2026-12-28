import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node (26): ears ending at the current vertex are first failures

Proves `ear26_proof : Ear26Stmt d` for `2 ≤ d`, the node `ear26_node` of `WalksT2Sub.lean` (same
type; no `may_assume`), and restates it under the template's name `ear26_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 274–277: "At `j<T`, read the ears ending at
`X_j` backwards. Each is a possible nonreverse continuation, with its last step the first failure,
at the corresponding earlier vertex. Thus … `K^{(j)}_{ij,r} ≤ Pr{I=i, r ≤ T−j < 2r | F_j}`
(`i<j`)."

**Proof (an injection).** Let `τ = h :: t` be the live prefix (newest first, `h = X_j`), `y ∈ t`.
An ear `γ ∈ earW G d τ y h r` is a simple path `γ = y :: (e ++ [h])` with nonempty interior `e`
off `τ` and `|γ| ∈ [r+1, 2r]` (`w15bEar26_shape`). Read backwards, `e ++ τ` is a live display
extending `τ` (the walk goes `h → e.getLast → ⋯ → e.head`), and the step from `e.head` to `y` is
a repeated arrival: `y ∈ backs G (e ++ τ)` (`w15bEar26_display`). With `T = |e ++ τ|`,
`T − j = |e ++ τ| + 1 − |τ| = |e| + 1 = |γ| − 1 ∈ [r, 2r)`. The weights match exactly:
`liveWt τ · wd γ = liveWt (e ++ τ) / d` (`w15bEar26_wt`; `|τ| ≥ 2`). The map `γ ↦ e ++ τ` is
injective (cancel `τ`), so `sum_le_of_inj` gives the inequality.

Reused (`CritFPTAS` root): `Walks.sum_le_of_inj`, `Walks.mem_pl`, `Walks.mem_backs_iff`,
`Walks.mem_liveSet`, `Walks.mem_sufCls`, `Walks.liveWt`, `Walks.liveWt_nonneg`, `Walks.wd`; the
list manipulations follow `Walks.charge_meet` (`WalksCycleD.lean`). No hypotheses remain; no
`sorry`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section ear26

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Shape of an ear.** A simple path from `y` to `h` with at least three vertices is
`y :: (e ++ [h])` with a nonempty interior `e`. -/
lemma w15bEar26_shape {y h : V} {γ : List V} (hγ : γ ∈ pl G y h) (h3 : 3 ≤ γ.length) :
    ∃ e : List V, e ≠ [] ∧ γ = y :: (e ++ [h]) := by
  have hγ' := hγ
  rw [mem_pl] at hγ'
  obtain ⟨h1, h2, -, -⟩ := hγ'
  obtain ⟨t, rfl⟩ : ∃ t, γ = y :: t := List.head?_eq_some_iff.1 h1
  rcases List.eq_nil_or_concat t with rfl | ⟨e, b, rfl⟩
  · simp at h3
  · have hb : b = h := by
      simp only [List.concat_eq_append] at h2
      rw [← List.cons_append, List.getLast?_append] at h2
      simpa using h2
    subst hb
    refine ⟨e, ?_, by simp⟩
    rintro rfl
    simp at h3

/-- **The ear read backwards is a first failure.** If `τ = h :: t` is live, `y ∈ t`, and
`y :: (e ++ [h])` is a simple path with nonempty interior `e` off `τ`, then `e ++ τ` is a live
display and the step from its head to `y` is a repeated arrival. -/
lemma w15bEar26_display {a y h : V} {t e : List V} (hτ : IsLive G a (h :: t)) (hy : y ∈ t)
    (hγ : y :: (e ++ [h]) ∈ pl G y h) (he : e ≠ []) (hoff : ∀ z ∈ e, z ∉ h :: t) :
    IsLive G a (e ++ h :: t) ∧ y ∈ backs G (e ++ h :: t) := by
  rw [mem_pl] at hγ
  obtain ⟨-, -, hnd, hch⟩ := hγ
  have hnd' : (e ++ [h]).Nodup := (List.nodup_cons.1 hnd).2
  have hch' : (e ++ [h]).IsChain G.Adj := hch.tail
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hτ.1
  · rw [List.nodup_append]
    refine ⟨hnd'.of_append_left, hτ.2.1, ?_⟩
    intro b hb c hc
    rintro rfl
    exact hoff b hb hc
  · rw [List.isChain_append]
    refine ⟨hch'.left_of_append, hτ.2.2, ?_⟩
    intro u hu b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact (List.isChain_append.1 hch').2.2 u hu h (by simp)
  · obtain ⟨w, e', rfl⟩ : ∃ w e', e = w :: e' := by
      rcases e with _ | ⟨w, e'⟩
      · exact absurd rfl he
      · exact ⟨w, e', rfl⟩
    have hyw : G.Adj w y := by
      have := (List.isChain_cons_cons.1 (by simpa using hch)).1
      exact this.symm
    rw [mem_backs_iff]
    rcases e' with _ | ⟨c, e''⟩
    · exact ⟨w, h, t, rfl, hyw, hy⟩
    · exact ⟨w, c, e'' ++ h :: t, by simp, hyw, by simp [hy]⟩

omit [Fintype V] [DecidableEq V] in
/-- **Weights.** For `|τ| ≥ 2`: `liveWt τ · wd (y :: (e ++ [h])) = liveWt (e ++ τ) / d`. -/
lemma w15bEar26_wt (d : ℕ) {τ e : List V} {y h : V} (hτ : 2 ≤ τ.length) :
    liveWt d τ * wd d (y :: (e ++ [h])) = liveWt d (e ++ τ) / d := by
  obtain ⟨k, hk⟩ : ∃ k, τ.length = k + 2 := ⟨τ.length - 2, by omega⟩
  have h1 : (y :: (e ++ [h])).length - 1 = e.length + 1 := by simp
  have h2 : (e ++ τ).length - 2 = k + e.length := by simp only [List.length_append]; omega
  have h3 : τ.length - 2 = k := by omega
  have h4 : ¬ (e ++ τ).length ≤ 1 := by simp only [List.length_append]; omega
  have h5 : ¬ τ.length ≤ 1 := by omega
  unfold liveWt wd
  rw [if_neg h5, if_neg h4, h1, h2, h3, pow_add, pow_succ, div_eq_mul_inv]
  ring

end ear26

set_option linter.unusedVariables false in
/-- **(26)** (walks.md line 277: "`K^{(j)}_{ij,r} ≤ Pr{I=i, r ≤ T−j < 2r | F_j}` (`i<j`)").
Same type as the template `ear26_node` of `WalksT2Sub.lean`. The injection works for every `d`;
`hd` is kept only to match the template's type. -/
theorem ear26_proof {d : ℕ} (hd : 2 ≤ d) : Ear26Stmt d := by
  intro V _ _ G _ _hdeg a τ hτ y hy r
  rw [mem_liveSet] at hτ
  obtain ⟨h, t, rfl⟩ : ∃ h t, τ = h :: t := by
    rcases τ with _ | ⟨h, t⟩
    · exact absurd hτ.1 (by simp)
    · exact ⟨h, t, rfl⟩
  simp only [List.tail_cons, List.headD_cons] at hy ⊢
  have hlen : 2 ≤ (h :: t).length := by
    have := List.length_pos_of_mem hy
    simp only [List.length_cons]; omega
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold earW
  rw [mul_sum]
  refine sum_le_of_inj (fun γ => γ.tail.dropLast ++ h :: t)
    (fun l _ => div_nonneg (liveWt_nonneg d l) hd0) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_filter] at hγ
    obtain ⟨hγp, h3, hr1, hr2, hoff⟩ := hγ
    obtain ⟨e, he, rfl⟩ := w15bEar26_shape hγp h3
    simp only [List.tail_cons, List.dropLast_concat] at hoff ⊢
    obtain ⟨hl, hb⟩ := w15bEar26_display hτ hy hγp he hoff
    rw [mem_filter, mem_sufCls]
    refine ⟨⟨(mem_liveSet G).2 hl, List.suffix_append _ _⟩, ?_, ?_, hb⟩
    · simp only [List.length_cons, List.length_append, List.length_nil] at hr1 ⊢; omega
    · simp only [List.length_cons, List.length_append, List.length_nil] at hr2 ⊢; omega
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    rw [mem_filter] at hγ₁ hγ₂
    obtain ⟨e₁, -, rfl⟩ := w15bEar26_shape hγ₁.1 hγ₁.2.1
    obtain ⟨e₂, -, rfl⟩ := w15bEar26_shape hγ₂.1 hγ₂.2.1
    simp only [List.tail_cons, List.dropLast_concat] at heq
    rw [List.append_cancel_right heq]
  · intro γ hγ
    rw [mem_filter] at hγ
    obtain ⟨e, -, rfl⟩ := w15bEar26_shape hγ.1 hγ.2.1
    simp only [List.tail_cons, List.dropLast_concat]
    exact (w15bEar26_wt d hlen).le

/-- The template `ear26_node` of `WalksT2Sub.lean` (same name, same type), for `w15bFinal.lean`,
which imports the proof files and never `WalksT2Sub`. -/
theorem ear26_node {d : ℕ} (hd : 2 ≤ d) : Ear26Stmt d := ear26_proof hd

end W15b
end Walks
end CritFPTAS
