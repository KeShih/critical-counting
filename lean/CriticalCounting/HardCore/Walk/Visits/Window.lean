import CriticalCounting.HardCore.Walk.Visits.Collision

/-!
# Restricted visits: the collision lower bound summed over the windows of a trace

Paper, Appendix C.1:

> [...] Averaging over the `d` slots and dropping the last `l` positions gives total raw
> collision probability, summed over the next-`l`-step windows of the displayed trace, at least
> `((d − 1)(k − 1) − 2Δ − Δm/l)/(2d) − l`.

## Setting

`IsTrace G S T c`: `c 0` is a simple path with at least two vertices and head in `S`, and
`c (t + 1) ∈ Good G S 1 (c t)` for `t < T` (one excursion to a new vertex of `S`). The trace
vertex is `tσ c v₀ t = head (c t)`, its incoming neighbour `tin c v₀ t`, `Γ = tΓ S T c` the set of
vertices of `S` on `c T`; the launches are the darts `σ t → p`, `0 < t < T`, `p ≠ tin t`
(`tJ`), indexed by `⟨t, p⟩`.

## Main result

* `window_sum_ge`: `Σ_{t < T + 1 − l} (1 − gm G d S l (c t)) ≥
  ((d − 1)(T − 1) − (d + 1)(c₀ + 1) − (d + 1)|S|/l)/(2d) − (l − 1)`
  for graphs of maximum degree `≤ d + 1`, `d ≥ 1`, `l ≥ 1`, where `c₀` is the number of vertices of
  `S` on `c 0`. (`1 − gm G d S l (c t)` is the raw collision probability of the window of `l`
  letters after time `t`, `Visits/Letters.lean`.)

## Deviations

Constants as in `Visits/Collision.lean`; `T` letters correspond to the paper's `k − 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

variable (G) in
/-- A trace of `T` excursions. -/
structure IsTrace (S : Finset V) (T : ℕ) (c : ℕ → List V) : Prop where
  inv0 : Inv G S (c 0)
  step : ∀ t < T, c (t + 1) ∈ Good G S 1 (c t)

/-- The trace vertex at time `t`. -/
def tσ (c : ℕ → List V) (v₀ : V) (t : ℕ) : V := (c t).headD v₀

/-- The incoming neighbour of the trace vertex at time `t`. -/
def tin (c : ℕ → List V) (v₀ : V) (t : ℕ) : V := (c t).tail.headD v₀

/-- The trace vertex set `Γ`: the vertices of `S` on `c T`. -/
def tΓ (S : Finset V) (T : ℕ) (c : ℕ → List V) : Finset V := (c T).toFinset.filter (· ∈ S)

variable (G) in
/-- Launch slots at time `t`: neighbours of `σ t` other than the incoming one. -/
def tPt (c : ℕ → List V) (v₀ : V) (t : ℕ) : Finset V :=
  (G.neighborFinset (tσ c v₀ t)).erase (tin c v₀ t)

variable (G) in
/-- All launches `⟨t, p⟩`, `0 < t < T`. -/
def tJ (T : ℕ) (c : ℕ → List V) (v₀ : V) : Finset (Σ _ : ℕ, V) := (Ioo 0 T).sigma (tPt G c v₀)

namespace IsTrace

variable {S : Finset V} {T : ℕ} {c : ℕ → List V}

lemma inv (h : IsTrace G S T c) : ∀ t ≤ T, Inv G S (c t) := by
  intro t
  induction t with
  | zero => intro _; exact h.inv0
  | succ t ih => intro ht; exact (ih (by omega)).of_Good (h.step t (by omega))

lemma suffix (h : IsTrace G S T c) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) : c s <:+ c t := by
  induction t, hst using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ t _ ih => exact (ih (by omega)).trans (mem_Good.1 (h.step t (by omega))).1.1

lemma count (h : IsTrace G S T c) :
    ∀ t ≤ T, (c t).countP (· ∈ S) = (c 0).countP (· ∈ S) + t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [(mem_Good.1 (h.step t (by omega))).2.2, ih (by omega), add_assoc]

lemma shape (h : IsTrace G S T c) (v₀ : V) {t : ℕ} (ht : t ≤ T) :
    c t = tσ c v₀ t :: tin c v₀ t :: (c t).drop 2 := by
  obtain ⟨y, u, r, hr⟩ := exists_take_two (h.inv t ht).2.2.1
  simp only [tσ, tin, hr, List.headD_cons, List.tail_cons, List.drop_succ_cons, List.drop_zero]

lemma σ_mem_S (h : IsTrace G S T c) (v₀ : V) {t : ℕ} (ht : t ≤ T) : tσ c v₀ t ∈ S := by
  have := (h.inv t ht).2.2.2
  rw [h.shape v₀ ht] at this
  exact this

lemma σ_mem (h : IsTrace G S T c) (v₀ : V) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) :
    tσ c v₀ s ∈ c t := by
  refine (h.suffix hst ht).subset ?_
  rw [h.shape v₀ (hst.trans ht)]
  exact List.mem_cons_self

lemma adj_in (h : IsTrace G S T c) (v₀ : V) {t : ℕ} (ht : t ≤ T) :
    G.Adj (tσ c v₀ t) (tin c v₀ t) := by
  have hch := (h.inv t ht).2.1
  rw [h.shape v₀ ht] at hch
  exact (List.isChain_cons_cons.1 hch).1

lemma σ_inj (h : IsTrace G S T c) (v₀ : V) {s t : ℕ} (hs : s ≤ T) (ht : t ≤ T)
    (heq : tσ c v₀ s = tσ c v₀ t) : s = t := by
  have key : ∀ s t, s < t → t ≤ T → tσ c v₀ s ≠ tσ c v₀ t := by
    intro s t hst ht heq
    have hne : c s ≠ c t := by
      intro h'
      have h1 := h.count s (by omega)
      have h2 := h.count t ht
      rw [h'] at h1
      omega
    have hs' : c s <:+ (c t).tail := by
      have := h.suffix hst.le ht
      rw [h.shape v₀ ht] at this ⊢
      rcases List.suffix_cons_iff.1 this with h' | h'
      · exact absurd (h'.trans (h.shape v₀ ht).symm) hne
      · exact h'
    have hmem : tσ c v₀ s ∈ (c t).tail := hs'.subset (by rw [h.shape v₀ (by omega)]; simp)
    have hnd := (h.inv t ht).1
    rw [h.shape v₀ ht] at hnd hmem
    exact (List.nodup_cons.1 hnd).1 (heq ▸ hmem)
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd heq (key s t h' ht)
  · exact h'
  · exact absurd heq.symm (key t s h' hs)

lemma Γ_subset : tΓ S T c ⊆ S := fun _ hy => (mem_filter.1 hy).2

lemma σ_mem_Γ (h : IsTrace G S T c) (v₀ : V) {t : ℕ} (ht : t ≤ T) : tσ c v₀ t ∈ tΓ S T c :=
  mem_filter.2 ⟨List.mem_toFinset.2 (h.σ_mem v₀ ht le_rfl), h.σ_mem_S v₀ ht⟩

lemma Γ_card (h : IsTrace G S T c) : (tΓ S T c).card = (c 0).countP (· ∈ S) + T := by
  rw [← h.count T le_rfl, tΓ, List.filter_toFinset,
    List.toFinset_card_of_nodup ((h.inv T le_rfl).1.filter _), List.countP_eq_length_filter]

lemma J_le (v₀ : V) {a : Σ _ : ℕ, V} (ha : a ∈ tJ G T c v₀) : a.1 ≤ T :=
  (mem_Ioo.1 (mem_sigma.1 ha).1).2.le

lemma J_inj (h : IsTrace G S T c) (v₀ : V) :
    ∀ a ∈ tJ G T c v₀, ∀ b ∈ tJ G T c v₀, tσ c v₀ a.1 = tσ c v₀ b.1 → a.2 = b.2 → a = b := by
  intro a ha b hb h1 h2
  have := h.σ_inj v₀ (J_le v₀ ha) (J_le v₀ hb) h1
  exact Sigma.ext this (heq_of_eq h2)

end IsTrace

/-! ### The pieces of the count -/

section Pieces

variable {S : Finset V} {T : ℕ} {c : ℕ → List V} {l : ℕ}

/-- Survival after time `t` is covered by stopped trials from `σ t` (`Collision.gm_le_Q`). -/
lemma IsTrace.gm_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hl : 1 ≤ l)
    (h : IsTrace G S T c) (v₀ : V) {t : ℕ} (ht : t ≤ T) :
    gm G d S l (c t) ≤ (d : ℝ)⁻¹ * ∑ p ∈ tPt G c v₀ t,
      (ms d (Fut G S (tΓ S T c) l (tσ c v₀ t) p (c t)) +
        ms d (Aj G S (tΓ S T c) l l (tσ c v₀ t) p)) := by
  have hi := h.inv t ht
  rw [h.shape v₀ ht] at hi
  have := gm_le_Q (Γ := tΓ S T c) hd hdeg hl hi
  rw [← h.shape v₀ ht] at this
  exact this

/-- Past returns dominate the paired masses to earlier or equal anchors. -/
lemma IsTrace.past_ge (h : IsTrace G S T c) (v₀ : V) {a : Σ _ : ℕ, V}
    (ha : a ∈ tJ G T c v₀) :
    ∑ b ∈ (tJ G T c v₀).filter (fun b => b.1 ≤ a.1),
        ms d (RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2) ≤
      ms d (Past G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (c a.1)) := by
  have hdisj : (((tJ G T c v₀).filter (fun b => b.1 ≤ a.1) : Finset _) :
      Set (Σ _ : ℕ, V)).PairwiseDisjoint
      (fun b => RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2) := by
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    intro π h1 h2
    simp only [RetD, mem_filter] at h1 h2
    rw [h1.2] at h2
    simp only [List.cons.injEq, and_true] at h2
    exact hne (h.J_inj v₀ b (mem_filter.1 hb).1 b' (mem_filter.1 hb').1 h2.2.1 h2.2.2)
  have hsum : ∑ b ∈ (tJ G T c v₀).filter (fun b => b.1 ≤ a.1),
      ms d (RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2) =
      ms d (((tJ G T c v₀).filter (fun b => b.1 ≤ a.1)).biUnion
        (fun b => RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2)) := by
    rw [ms, sum_biUnion hdisj]; rfl
  rw [hsum]
  refine ms_mono fun π hπ => ?_
  obtain ⟨b, hb, hπ⟩ := mem_biUnion.1 hπ
  rw [mem_filter] at hb
  simp only [RetD, mem_filter] at hπ
  obtain ⟨r, hr⟩ := take_two_eq hπ.2
  simp only [Past, Ret, mem_filter]
  rw [hr]
  refine ⟨⟨hr ▸ hπ.1, h.σ_mem_Γ v₀ (IsTrace.J_le v₀ hb.1)⟩, ?_⟩
  simp only [headIn_cons, mem_sdiff, List.mem_toFinset, not_and, not_not]
  exact fun _ => h.σ_mem v₀ hb.2 (IsTrace.J_le v₀ ha)

/-- Returns not through a launch port. -/
def nonL (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (T : ℕ) (c : ℕ → List V)
    (v₀ : V) (l : ℕ) (a : Σ _ : ℕ, V) : Finset (List V) :=
  (Ret G S (tΓ S T c) l (tσ c v₀ a.1) a.2).filter
    (fun π => ¬ ∃ b ∈ tJ G T c v₀, π.take 2 = [tσ c v₀ b.1, b.2])

/-- Returns split into paired returns and returns through non-launch ports. -/
lemma ret_le (v₀ : V) (a : Σ _ : ℕ, V) :
    ms d (Ret G S (tΓ S T c) l (tσ c v₀ a.1) a.2) ≤
      ∑ b ∈ tJ G T c v₀, ms d (RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2) +
        ms d (nonL G S T c v₀ l a) := by
  set R := Ret G S (tΓ S T c) l (tσ c v₀ a.1) a.2 with hR
  set J := tJ G T c v₀ with hJ
  set E := R.filter (fun π => ∃ b ∈ J, π.take 2 = [tσ c v₀ b.1, b.2]) with hE
  have h1 : ms d R = ms d E + ms d (nonL G S T c v₀ l a) := by
    simp only [nonL, ms, hE]
    rw [sum_filter_add_sum_filter_not]
  rw [h1]
  suffices hE' : ms d E ≤
      ∑ b ∈ J, ms d (RetD G S (tΓ S T c) l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2) by linarith
  have hcov : ∑ π ∈ E, w2 d π ≤
      ∑ b ∈ J, ∑ π ∈ E.filter (fun π => π.take 2 = [tσ c v₀ b.1, b.2]), w2 d π :=
    sum_le_sum_cover E J (fun b π => π.take 2 = [tσ c v₀ b.1, b.2]) (w2 d)
      (fun _ _ => w2_nonneg _) (fun π hπ => (mem_filter.1 hπ).2)
  refine hcov.trans (sum_le_sum fun b _ => ?_)
  refine ms_mono fun π hπ => ?_
  simp only [hE, hR, Ret, RetD, mem_filter] at hπ ⊢
  exact ⟨hπ.1.1.1, hπ.2⟩

/-- **Returns through non-launch ports** (trace ends, old vertices of `S`, incoming ports): total
mass at most `(d + 1)(c₀ + 1) + |I|`. -/
lemma IsTrace.nonL_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (h : IsTrace G S T c)
    (v₀ : V) :
    ∑ a ∈ tJ G T c v₀, ms d (nonL G S T c v₀ l a) ≤
      (d + 1) * ((c 0).countP (· ∈ S) + 1) + (Ioo 0 T).card := by
  set I := Ioo 0 T with hI
  have hIT : ∀ t ∈ I, t ≤ T := fun t ht => (mem_Ioo.1 ht).2.le
  set σI := I.image (tσ c v₀) with hσI
  have hσIΓ : σI ⊆ tΓ S T c := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy; exact h.σ_mem_Γ v₀ (hIT t ht)
  have hσIcard : σI.card = I.card :=
    card_image_of_injOn fun s hs t ht hst => h.σ_inj v₀ (hIT s hs) (hIT t ht) hst
  have hIcard : I.card = T - 1 := by rw [hI, Nat.card_Ioo]; omega
  set D : Finset (V × V) := dartsInto G (tΓ S T c \ σI) ∪ I.image (fun t => (tσ c v₀ t, tin c v₀ t))
    with hD
  have hDcard : D.card ≤ (d + 1) * ((c 0).countP (· ∈ S) + 1) + I.card := by
    calc D.card ≤ (dartsInto G (tΓ S T c \ σI)).card +
          (I.image (fun t => (tσ c v₀ t, tin c v₀ t))).card := card_union_le _ _
      _ ≤ (d + 1) * (tΓ S T c \ σI).card + I.card :=
          add_le_add (card_dartsInto_le hdeg _) card_image_le
      _ ≤ (d + 1) * ((c 0).countP (· ∈ S) + 1) + I.card := by
          have hs : (tΓ S T c \ σI).card ≤ (c 0).countP (· ∈ S) + 1 := by
            rw [card_sdiff_of_subset hσIΓ, h.Γ_card, hσIcard, hIcard]
            omega
          have := Nat.mul_le_mul_left (d + 1) hs
          omega
  have := sum_ms_le_card (d := d) hd hdeg (tJ G T c v₀) (fun a => tσ c v₀ a.1) (fun a => a.2)
    (fun a ha => h.σ_mem_Γ v₀ (IsTrace.J_le v₀ ha)) (h.J_inj v₀) (nonL G S T c v₀ l)
    (fun a _ => (filter_subset _ _).trans (filter_subset _ _)) D ?_
  · have hDc : (D.card : ℝ) ≤ (d + 1) * ((c 0).countP (· ∈ S) + 1) + I.card := by
      exact_mod_cast hDcard
    exact this.trans hDc
  intro a _ π hπ
  simp only [nonL, Ret, mem_filter] at hπ
  obtain ⟨⟨hTr, hhead⟩, hnot⟩ := hπ
  obtain ⟨y, u, r, rfl⟩ := exists_take_two (two_le_of_mem_Tr hTr)
  have hadj : G.Adj y u := (List.isChain_cons_cons.1 (mem_Tr.1 hTr).1.2.2).1
  refine ⟨(y, u), ?_, by simp⟩
  rw [hD, mem_union]
  by_cases hy : y ∈ σI
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    right
    refine mem_image.2 ⟨t, ht, ?_⟩
    by_contra hu
    apply hnot
    refine ⟨⟨t, u⟩, mem_sigma.2 ⟨ht, ?_⟩, by simp⟩
    exact mem_erase.2 ⟨fun h' => hu (by simp only at h'; rw [h']),
      (G.mem_neighborFinset _ _).2 hadj⟩
  · left
    exact mem_dartsInto.2 ⟨mem_sdiff.2 ⟨hhead, hy⟩, hadj⟩

/-- **Surviving mass outside `Γ`** summed over all launches: at most `(d + 1)|S|/l`. -/
lemma IsTrace.surv_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hl : 1 ≤ l)
    (h : IsTrace G S T c) (v₀ : V) :
    ∑ a ∈ tJ G T c v₀, ms d (Aj G S (tΓ S T c) l l (tσ c v₀ a.1) a.2) ≤
      (d + 1) * S.card / l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hOut : ∑ a ∈ tJ G T c v₀, ms d (Out G S (tΓ S T c) l (tσ c v₀ a.1) a.2) ≤
      (d + 1) * S.card := by
    have := sum_ms_le_card (d := d) hd hdeg (tJ G T c v₀) (fun a => tσ c v₀ a.1) (fun a => a.2)
      (fun a ha => h.σ_mem_Γ v₀ (IsTrace.J_le v₀ ha)) (h.J_inj v₀)
      (fun a => Out G S (tΓ S T c) l (tσ c v₀ a.1) a.2)
      (fun a _ => filter_subset _ _) (dartsInto G (S \ tΓ S T c)) ?_
    · refine this.trans ?_
      have h1 := card_dartsInto_le (G := G) hdeg (S \ tΓ S T c)
      have h2 : (S \ tΓ S T c).card ≤ S.card := card_le_card sdiff_subset
      have : (dartsInto G (S \ tΓ S T c)).card ≤ (d + 1) * S.card :=
        h1.trans (Nat.mul_le_mul_left _ h2)
      exact_mod_cast this
    intro a _ π hπ
    simp only [Out, mem_filter] at hπ
    obtain ⟨y, u, r, rfl⟩ := exists_take_two (two_le_of_mem_Tr hπ.1)
    have hadj : G.Adj y u := (List.isChain_cons_cons.1 (mem_Tr.1 hπ.1).1.2.2).1
    exact ⟨(y, u), mem_dartsInto.2 ⟨hπ.2, hadj⟩, by simp⟩
  rw [le_div_iff₀ hl0]
  calc (∑ a ∈ tJ G T c v₀, ms d (Aj G S (tΓ S T c) l l (tσ c v₀ a.1) a.2)) * l
      = ∑ a ∈ tJ G T c v₀, (l : ℝ) * ms d (Aj G S (tΓ S T c) l l (tσ c v₀ a.1) a.2) := by
        rw [sum_mul]; simp [mul_comm]
    _ ≤ ∑ a ∈ tJ G T c v₀, ms d (Out G S (tΓ S T c) l (tσ c v₀ a.1) a.2) :=
        sum_le_sum fun a _ => l_mul_surv_le hd hdeg _ a.2
    _ ≤ _ := hOut

end Pieces

/-! ### Algebra -/

/-- The bookkeeping over launches: with returns `R = F + P` (future + past), `R + Sv ≤ 1`, past
returns dominating the paired masses to earlier anchors, `R ≤ Σ_b Tm + N`, and the pairing
inequality, the launches have total non-future, non-surviving mass at least
`(|J| − Σ Sv − Σ N)/2`. -/
lemma combine {ι : Type*} (J : Finset ι) (pos : ι → ℕ) (F Sv R P N : ι → ℝ)
    (Tm : ι → ι → ℝ) (hRS : ∀ a ∈ J, R a + Sv a ≤ 1) (hRF : ∀ a ∈ J, R a = F a + P a)
    (hPast : ∀ a ∈ J, ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b ≤ P a)
    (hRT : ∀ a ∈ J, R a ≤ ∑ b ∈ J, Tm a b + N a)
    (hpair : ∑ a ∈ J, ∑ b ∈ J, Tm a b ≤
      2 * ∑ a ∈ J, ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b) :
    (J.card : ℝ) / 2 - (∑ a ∈ J, Sv a) / 2 - (∑ a ∈ J, N a) / 2 ≤ ∑ a ∈ J, (1 - F a - Sv a) := by
  have e1 : ∑ a ∈ J, (1 - F a - Sv a) = ∑ a ∈ J, (1 - R a - Sv a) + ∑ a ∈ J, P a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a ha => by rw [hRF a ha]; ring
  have e2 : ∑ a ∈ J, ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b ≤ ∑ a ∈ J, P a :=
    sum_le_sum hPast
  have e3 : ∑ a ∈ J, (R a - N a) ≤ ∑ a ∈ J, ∑ b ∈ J, Tm a b :=
    sum_le_sum fun a ha => by linarith [hRT a ha]
  have e4 : 0 ≤ ∑ a ∈ J, (1 - R a - Sv a) := sum_nonneg fun a ha => by linarith [hRS a ha]
  have e5 : ∑ a ∈ J, (1 - R a - Sv a) + ∑ a ∈ J, (R a - N a) =
      J.card - ∑ a ∈ J, Sv a - ∑ a ∈ J, N a := by
    rw [← sum_add_distrib]
    have : ∀ a ∈ J, 1 - R a - Sv a + (R a - N a) = 1 - Sv a - N a := fun a _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith

/-! ### The collision lower bound -/

variable {S : Finset V} {T : ℕ} {c : ℕ → List V} {l : ℕ}

/-- `Σ_{0<t<T} (d − Q t) ≥ (d|I| − (d + 1)|S|/l − ((d + 1)(c₀ + 1) + |I|))/2`, `Q t` the
non-colliding trial mass from `σ t`. -/
lemma IsTrace.sum_d_sub_Q (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hl : 1 ≤ l)
    (h : IsTrace G S T c) (v₀ : V) :
    ((d : ℝ) * (Ioo 0 T).card - (d + 1) * S.card / l -
        ((d + 1) * ((c 0).countP (· ∈ S) + 1) + (Ioo 0 T).card)) / 2 ≤
      ∑ t ∈ Ioo 0 T, ((d : ℝ) - ∑ p ∈ tPt G c v₀ t,
        (ms d (Fut G S (tΓ S T c) l (tσ c v₀ t) p (c t)) +
          ms d (Aj G S (tΓ S T c) l l (tσ c v₀ t) p))) := by
  set J := tJ G T c v₀ with hJ
  set Γ := tΓ S T c
  have hcomb := combine J (fun a => a.1)
    (fun a => ms d (Fut G S Γ l (tσ c v₀ a.1) a.2 (c a.1)))
    (fun a => ms d (Aj G S Γ l l (tσ c v₀ a.1) a.2))
    (fun a => ms d (Ret G S Γ l (tσ c v₀ a.1) a.2))
    (fun a => ms d (Past G S Γ l (tσ c v₀ a.1) a.2 (c a.1)))
    (fun a => ms d (nonL G S T c v₀ l a))
    (fun a b => ms d (RetD G S Γ l (tσ c v₀ a.1) a.2 (tσ c v₀ b.1) b.2))
    (fun a _ => ret_add_surv_le_one hd hdeg _ _)
    (fun a _ => by simp only [Fut, Past, ms]; rw [sum_filter_add_sum_filter_not])
    (fun a ha => h.past_ge v₀ ha) (fun a _ => ret_le v₀ a)
    (pairing J (fun a => a.1) _ (fun _ _ _ _ => ms_nonneg _) (fun a ha b hb =>
      retD_symm IsTrace.Γ_subset (h.σ_mem_Γ v₀ (IsTrace.J_le v₀ ha))
        (h.σ_mem_Γ v₀ (IsTrace.J_le v₀ hb))))
  have hN := h.nonL_le (l := l) hd hdeg v₀
  have hSv := h.surv_le hd hdeg hl v₀
  have hPt : ∀ t ∈ Ioo 0 T, ((tPt G c v₀ t).card : ℝ) ≤ d := by
    intro t ht
    have hin : tin c v₀ t ∈ G.neighborFinset (tσ c v₀ t) :=
      (G.mem_neighborFinset _ _).2 (h.adj_in v₀ (mem_Ioo.1 ht).2.le)
    have : (tPt G c v₀ t).card ≤ d := by
      rw [tPt, card_erase_of_mem hin, G.card_neighborFinset_eq_degree]
      have := hdeg (tσ c v₀ t)
      omega
    exact_mod_cast this
  have hexp : ∑ t ∈ Ioo 0 T, ((d : ℝ) - ∑ p ∈ tPt G c v₀ t,
        (ms d (Fut G S Γ l (tσ c v₀ t) p (c t)) + ms d (Aj G S Γ l l (tσ c v₀ t) p))) =
      ∑ t ∈ Ioo 0 T, ((d : ℝ) - (tPt G c v₀ t).card) +
        ∑ a ∈ J, (1 - ms d (Fut G S Γ l (tσ c v₀ a.1) a.2 (c a.1)) -
          ms d (Aj G S Γ l l (tσ c v₀ a.1) a.2)) := by
    rw [hJ, tJ, sum_sigma, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_add_distrib]
    ring
  have hJc : (J.card : ℝ) = ∑ t ∈ Ioo 0 T, ((tPt G c v₀ t).card : ℝ) := by
    rw [hJ, tJ, card_sigma]; push_cast; rfl
  have hfirst : 0 ≤ ∑ t ∈ Ioo 0 T, ((d : ℝ) - (tPt G c v₀ t).card) :=
    sum_nonneg fun t ht => by linarith [hPt t ht]
  have hIc : ((Ioo 0 T).card : ℝ) * d = ∑ t ∈ Ioo 0 T, ((d : ℝ) - (tPt G c v₀ t).card) +
      J.card := by
    rw [hJc, ← sum_add_distrib]; simp [sum_const, mul_comm]
  rw [hexp]
  have hN' : ∑ a ∈ J, ms d (nonL G S T c v₀ l a) ≤
      (d + 1) * ((c 0).countP (· ∈ S) + 1) + (Ioo 0 T).card := by exact_mod_cast hN
  linarith

/-- **The collision lower bound along a trace** (Appendix C.1). -/
theorem window_sum_ge (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hl : 1 ≤ l)
    (h : IsTrace G S T c) :
    (((d : ℝ) - 1) * ((T : ℝ) - 1) - ((d : ℝ) + 1) * ((c 0).countP (· ∈ S) + 1) -
        ((d : ℝ) + 1) * S.card / l) / (2 * d) - ((l : ℝ) - 1) ≤
      ∑ t ∈ range (T + 1 - l), (1 - gm G d S l (c t)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨v₀, -, -, -⟩ := exists_take_two h.inv0.2.2.1
  set I := Ioo 0 T with hI
  have hIT : ∀ t ∈ I, t ≤ T := fun t ht => (mem_Ioo.1 ht).2.le
  set Q : ℕ → ℝ := fun t => ∑ p ∈ tPt G c v₀ t,
    (ms d (Fut G S (tΓ S T c) l (tσ c v₀ t) p (c t)) +
      ms d (Aj G S (tΓ S T c) l l (tσ c v₀ t) p)) with hQ
  have hmain : ((d : ℝ) * I.card - (d + 1) * S.card / l -
      ((d + 1) * ((c 0).countP (· ∈ S) + 1) + I.card)) / 2 ≤ ∑ t ∈ I, ((d : ℝ) - Q t) :=
    h.sum_d_sub_Q hd hdeg hl v₀
  have hW : ∀ t ≤ T, gm G d S l (c t) ≤ (d : ℝ)⁻¹ * Q t := fun t ht => h.gm_le hd hdeg hl v₀ ht
  have hQnn : ∀ t, 0 ≤ Q t := fun t =>
    sum_nonneg fun p _ => add_nonneg (ms_nonneg _) (ms_nonneg _)
  have hgm1 : ∀ t ≤ T, gm G d S l (c t) ≤ 1 := fun t ht =>
    gm_le_one hd hdeg S l (h.inv t ht).2.2.1
  have hIcard : I.card = T - 1 := by rw [hI, Nat.card_Ioo]; omega
  have hdrop : ((I.filter (fun t => ¬ t < T + 1 - l)).card : ℝ) ≤ (l : ℝ) - 1 := by
    have hsub : I.filter (fun t => ¬ t < T + 1 - l) ⊆ Ico (T + 1 - l) T := by
      intro t ht
      simp only [mem_filter, hI, mem_Ioo] at ht
      exact mem_Ico.2 ⟨by omega, ht.1.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : (I.filter (fun t => ¬ t < T + 1 - l)).card ≤ l - 1 := by omega
    have h3 : ((I.filter (fun t => ¬ t < T + 1 - l)).card : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hl, Nat.cast_one] at h3
    exact h3
  have hIr : ((T : ℝ) - 1) ≤ I.card := by
    rw [hIcard]
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · subst h0; simp
    · rw [Nat.cast_sub h0]; simp
  have hdm : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : ((d : ℝ) - 1) * ((T : ℝ) - 1) ≤ ((d : ℝ) - 1) * I.card :=
    mul_le_mul_of_nonneg_left hIr hdm
  have hsplit : ∑ t ∈ I, (1 - (d : ℝ)⁻¹ * Q t) =
      ∑ t ∈ I.filter (fun t => t < T + 1 - l), (1 - (d : ℝ)⁻¹ * Q t) +
        ∑ t ∈ I.filter (fun t => ¬ t < T + 1 - l), (1 - (d : ℝ)⁻¹ * Q t) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hlast : ∑ t ∈ I.filter (fun t => ¬ t < T + 1 - l), (1 - (d : ℝ)⁻¹ * Q t) ≤
      ((I.filter (fun t => ¬ t < T + 1 - l)).card : ℝ) := by
    calc _ ≤ ∑ _t ∈ I.filter (fun t => ¬ t < T + 1 - l), (1 : ℝ) :=
          sum_le_sum fun t _ => by
            have : 0 ≤ (d : ℝ)⁻¹ * Q t := mul_nonneg (by positivity) (hQnn t)
            linarith
      _ = _ := by simp
  have hsum : ∑ t ∈ I, (1 - (d : ℝ)⁻¹ * Q t) = (d : ℝ)⁻¹ * ∑ t ∈ I, ((d : ℝ) - Q t) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    field_simp
  have hfilt : ∑ t ∈ I.filter (fun t => t < T + 1 - l), (1 - (d : ℝ)⁻¹ * Q t) ≤
      ∑ t ∈ range (T + 1 - l), (1 - gm G d S l (c t)) := by
    calc _ ≤ ∑ t ∈ I.filter (fun t => t < T + 1 - l), (1 - gm G d S l (c t)) :=
          sum_le_sum fun t ht => by
            have := hW t (hIT t (mem_filter.1 ht).1)
            linarith
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t ht _ => ?_)
          · exact mem_range.2 (mem_filter.1 ht).2
          · have := hgm1 t (by have := mem_range.1 ht; omega)
            linarith
  have hfinal : (((d : ℝ) - 1) * ((T : ℝ) - 1) - ((d : ℝ) + 1) * ((c 0).countP (· ∈ S) + 1) -
        ((d : ℝ) + 1) * S.card / l) / (2 * d) ≤ (d : ℝ)⁻¹ * ∑ t ∈ I, ((d : ℝ) - Q t) := by
    rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ)⁻¹ * (∑ t ∈ I, ((d : ℝ) - Q t)) * (2 * d) =
        2 * ∑ t ∈ I, ((d : ℝ) - Q t) := by
      field_simp
    rw [this]
    linarith
  linarith

end CriticalCounting.HardCore.Walk.Visits
