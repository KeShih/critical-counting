import CritFPTAS.IntegI12
import CritFPTAS.IntegT14

/-!
# (I14) proof DAG: (I12) from an arbitrary start state, with `|S| ≤ n` (draft node T-I12)

Helper for node N-TUBE (`tube_bound`).  Source: `proof/integration.md` line 35 ("the laws have mass
at most one: after summing over the compatible orders, the mass of each simple slot path is at most
`d^{-|P|}`"), used "from any two fixed starts" for the prefix (from the root) and for the internal
suffix (from the dart, ignoring previous erasures).

The proved (I12) `CritFPTAS.intersection_exp_moment` is stated with `Fintype.card V ≤ n` and root
starts.  Here:

* `theorem1_onS` — `IntersectionBound.theorem1_subfamily` for path families inside a vertex set
  `S`, with the bound `C (|S| + 1)^C` (transport to the subtype `{x // x ∈ S}`);
* `pathFrom`, `sitesFrom` — the slot path and the departure sites of a run from a state `st`;
  `pathFrom_inv` — for a state with `cur ∈ R ⊆ S`, the slot path of a live run is a simple path of
  `I12.Gs P`; `fiber_mass_from_le` — mass domination;
* `intersection_exp_moment_from` — (I12) for runs from any such state, with `|S| ≤ n`;
* `run_eq_runFrom_root`, `departSites_eq_sitesFrom` — the root run is the run from
  `⟨S, root, none⟩`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset

/-! ## Theorem 1 on path families inside `S` -/

section OnS

variable {V : Type} [DecidableEq V]

/-- The list of the elements of `Q` lying in `S`, as elements of the subtype. -/
def toSub (S : Finset V) (Q : List V) : List {x // x ∈ S} :=
  Q.filterMap fun x => if h : x ∈ S then some ⟨x, h⟩ else none

theorem map_val_toSub (S : Finset V) : ∀ (Q : List V), (∀ x ∈ Q, x ∈ S) →
    (toSub S Q).map Subtype.val = Q
  | [], _ => rfl
  | a :: Q, hQ => by
    have ha : a ∈ S := hQ a List.mem_cons_self
    have ih := map_val_toSub S Q (fun x hx => hQ x (List.mem_cons_of_mem a hx))
    simp only [toSub, List.filterMap_cons, dif_pos ha, List.map_cons] at ih ⊢
    rw [ih]

theorem length_toSub (S : Finset V) (Q : List V) (hQ : ∀ x ∈ Q, x ∈ S) :
    (toSub S Q).length = Q.length := by
  conv_rhs => rw [← map_val_toSub S Q hQ]
  rw [List.length_map]

theorem toFinset_toSub_map (S : Finset V) (Q : List V) (hQ : ∀ x ∈ Q, x ∈ S) :
    (toSub S Q).toFinset.map (Function.Embedding.subtype (· ∈ S)) = Q.toFinset := by
  conv_rhs => rw [← map_val_toSub S Q hQ]
  ext x
  simp

theorem common_toSub (S : Finset V) (P Q : List V) (hP : ∀ x ∈ P, x ∈ S)
    (hQ : ∀ x ∈ Q, x ∈ S) :
    IntersectionBound.common (toSub S P) (toSub S Q) = IntersectionBound.common P Q := by
  unfold IntersectionBound.common
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), Finset.map_inter,
    toFinset_toSub_map S P hP, toFinset_toSub_map S Q hQ]

theorem wt_toSub (d : ℕ) (S : Finset V) (Q : List V) (hQ : ∀ x ∈ Q, x ∈ S) :
    IntersectionBound.wt d (toSub S Q) = IntersectionBound.wt d Q := by
  unfold IntersectionBound.wt IntersectionBound.plen
  rw [length_toSub S Q hQ]

theorem isSPath_toSub (G : SimpleGraph V) (S : Finset V) (Q : List V) (hQ : ∀ x ∈ Q, x ∈ S)
    (h : IntersectionBound.IsSPath G Q) :
    IntersectionBound.IsSPath (G.comap (Function.Embedding.subtype (· ∈ S))) (toSub S Q) := by
  obtain ⟨hne, hnd, hch⟩ := h
  have hm := map_val_toSub S Q hQ
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [h0, List.map_nil] at hm
    exact hne hm.symm
  · rw [← hm] at hnd
    exact List.Nodup.of_map _ hnd
  · rw [← hm, List.isChain_map] at hch
    exact hch

/-- **Theorem 1 for path families inside `S`** (bound in `|S|` instead of `|V|`). -/
theorem theorem1_onS (d : ℕ) (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), (∀ v, G.degree v ≤ d + 1) →
      ∀ F ⊆ IntersectionBound.spaths G ×ˢ IntersectionBound.spaths G,
      (∀ PQ ∈ F, (∀ x ∈ PQ.1, x ∈ S) ∧ (∀ x ∈ PQ.2, x ∈ S)) →
      ∑ PQ ∈ F, IntersectionBound.wt d PQ.1 * IntersectionBound.wt d PQ.2 *
          Real.exp (c * IntersectionBound.common PQ.1 PQ.2) ≤
        C * ((S.card : ℝ) + 1) ^ C := by
  obtain ⟨c, C, hc, hC, h⟩ := IntersectionBound.theorem1_subfamily d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro V _ _ G _ S hdeg F hF hFS
  classical
  set W := {x // x ∈ S}
  set G' : SimpleGraph W := G.comap (Function.Embedding.subtype (· ∈ S)) with hG'
  have hdeg' : ∀ v : W, G'.degree v ≤ d + 1 := by
    intro v
    refine le_trans ?_ (hdeg v.1)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
      (fun a _ b _ hab => Subtype.ext hab)
    simp only [SimpleGraph.mem_neighborFinset, hG', SimpleGraph.comap_adj,
      Function.Embedding.subtype_apply, Finset.mem_coe] at hu ⊢
    exact hu
  set f : List V × List V → List W × List W := fun PQ => (toSub S PQ.1, toSub S PQ.2) with hf
  have hinj : Set.InjOn f F := by
    intro x hx y hy hxy
    simp only [hf, Prod.mk.injEq] at hxy
    have h1 := map_val_toSub S x.1 (hFS x hx).1
    have h2 := map_val_toSub S x.2 (hFS x hx).2
    have h3 := map_val_toSub S y.1 (hFS y hy).1
    have h4 := map_val_toSub S y.2 (hFS y hy).2
    rw [hxy.1] at h1
    rw [hxy.2] at h2
    exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  have hsub : F.image f ⊆ IntersectionBound.spaths G' ×ˢ IntersectionBound.spaths G' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hxF := Finset.mem_product.1 (hF hx)
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · exact (IntersectionBound.mem_spaths _).2 (isSPath_toSub G S x.1 (hFS x hx).1
        ((IntersectionBound.mem_spaths _).1 hxF.1))
    · exact (IntersectionBound.mem_spaths _).2 (isSPath_toSub G S x.2 (hFS x hx).2
        ((IntersectionBound.mem_spaths _).1 hxF.2))
  have hmain := h W G' hdeg' (F.image f) hsub
  rw [Finset.sum_image hinj] at hmain
  have hcard : (Fintype.card W : ℝ) = S.card := by
    simp [W, Fintype.card_coe]
  rw [hcard] at hmain
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun PQ hPQ => ?_)) hmain
  simp only [hf]
  rw [wt_toSub d S _ (hFS PQ hPQ).1, wt_toSub d S _ (hFS PQ hPQ).2,
    common_toSub S _ _ (hFS PQ hPQ).1 (hFS PQ hPQ).2]

end OnS

/-! ## Runs from a state: slot paths, departure sites, mass domination -/

section FromState

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Current vertex after running `q` from `st` (`st.cur` on dead runs). -/
def curFrom (st : WalkState V) {t : ℕ} (q : Word d t) : V :=
  match runFrom P st q with
  | some s => s.cur
  | none => st.cur

/-- The (reversed) slot path of a run from `st`: the current vertices of all prefixes. -/
def pathFrom (st : WalkState V) : ∀ {t : ℕ}, Word d t → List V
  | 0, _ => [st.cur]
  | _ + 1, q => curFrom P st q :: pathFrom st (Fin.tail q)

/-- The departure sites of a run from `st`: the current vertex at each live prefix. -/
def sitesFrom (st : WalkState V) : ∀ {t : ℕ}, Word d t → Finset V
  | 0, _ => ∅
  | _ + 1, q =>
    (match runFrom P st (Fin.tail q) with
     | some s => insert s.cur
     | none => id) (sitesFrom st (Fin.tail q))

theorem runFrom_succ (st : WalkState V) {t : ℕ} (q : Word d (t + 1)) :
    runFrom P st q = (runFrom P st (Fin.tail q)).bind fun s => P.step s (q 0) := rfl

theorem curFrom_of_run {st : WalkState V} {t : ℕ} {q : Word d t} {s : WalkState V}
    (h : runFrom P st q = some s) : curFrom P st q = s.cur := by
  simp [curFrom, h]

theorem curFrom_mem_pathFrom (st : WalkState V) :
    ∀ {t : ℕ} (q : Word d t), curFrom P st q ∈ pathFrom P st q
  | 0, q => by
    have h : runFrom P st q = some st := rfl
    rw [curFrom_of_run P h]
    exact List.mem_singleton_self _
  | t + 1, q => List.mem_cons_self

theorem sitesFrom_subset (st : WalkState V) :
    ∀ {t : ℕ} (q : Word d t), sitesFrom P st q ⊆ (pathFrom P st q).toFinset
  | 0, q => by simp [sitesFrom]
  | t + 1, q => by
    have ih := sitesFrom_subset st (Fin.tail q)
    show (match runFrom P st (Fin.tail q) with
      | some s => insert s.cur
      | none => id) (sitesFrom P st (Fin.tail q)) ⊆ (curFrom P st q :: pathFrom P st (Fin.tail q)).toFinset
    rw [List.toFinset_cons]
    cases h : runFrom P st (Fin.tail q) with
    | none => exact ih.trans (Finset.subset_insert _ _)
    | some s =>
      refine Finset.insert_subset_iff.2 ⟨?_, ih.trans (Finset.subset_insert _ _)⟩
      have hm := curFrom_mem_pathFrom P st (Fin.tail q)
      rw [curFrom_of_run P h] at hm
      exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hm)

/-- One step from a state with `cur ∈ R ⊆ S`: the invariant is kept, the new current vertex is a
`Gs`-neighbour, and the old current vertex is deleted. -/
theorem step_inv {s s' : WalkState V} {ℓ : Letter d} (hs : P.step s ℓ = some s')
    (hc : s.cur ∈ s.R) (hR : s.R ⊆ P.S) :
    s'.cur ∈ s'.R ∧ s'.R ⊆ P.S ∧ s'.R ⊆ s.R ∧ s.cur ∉ s'.R ∧ (I12.Gs P).Adj s'.cur s.cur := by
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
  have hne : s.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
  have hnE : u ∉ P.earlier s ℓ.1 ℓ.2 := by
    intro hE
    obtain ⟨j, hj, hju⟩ := P.mem_earlier.1 hE
    have := ℓ.1.injective (P.slot_inj _ _ _ _ _ hju hu)
    exact absurd hj (by rw [this]; exact lt_irrefl _)
  have hsub : (s.R.erase s.cur) \ P.earlier s ℓ.1 ℓ.2 ⊆ s.R :=
    sdiff_subset.trans (erase_subset _ _)
  refine ⟨?_, hsub.trans hR, hsub, ?_, ?_⟩
  · simp only [mem_sdiff, mem_erase]
    exact ⟨⟨hne.symm, huR⟩, hnE⟩
  · simp
  · exact ⟨(P.slot_adj _ _ _ _ hu).1.symm, hR huR, hR hc⟩

/-- **The slot path of a live run from a state with `cur ∈ R ⊆ S`** has the current vertex as head,
deleted distinct earlier vertices, and consecutive vertices adjacent in `Gs`. -/
theorem pathFrom_inv (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S) :
    ∀ {t : ℕ} (q : Word d t) (s : WalkState V), runFrom P st q = some s →
      s.cur ∈ s.R ∧ s.R ⊆ P.S ∧ ∃ L : List V, pathFrom P st q = s.cur :: L ∧
        (∀ x ∈ L, x ∉ s.R) ∧ L.Nodup ∧ (pathFrom P st q).IsChain (I12.Gs P).Adj
  | 0, q, s, h => by
    have h0 : runFrom P st q = some st := rfl
    rw [h0] at h
    cases h
    exact ⟨hc, hR, [], rfl, by simp, List.nodup_nil, List.isChain_singleton _⟩
  | t + 1, q, s, h => by
    rw [runFrom_succ] at h
    obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc0, hR0, L0, hL0, hL0R, hL0n, hch⟩ := pathFrom_inv st hc hR (Fin.tail q) s0 h0
    obtain ⟨hc', hR', hsub, hdel, hadj⟩ := step_inv P hs hc0 hR0
    have hcur : curFrom P st q = s.cur := by
      have : runFrom P st q = some s := by rw [runFrom_succ]; exact h
      rw [curFrom_of_run P this]
    refine ⟨hc', hR', s0.cur :: L0, ?_, ?_, ?_, ?_⟩
    · show curFrom P st q :: pathFrom P st (Fin.tail q) = _
      rw [hcur, hL0]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hdel
      · exact fun h' => hL0R x hx (hsub h')
    · exact List.nodup_cons.2 ⟨fun hm => hL0R _ hm hc0, hL0n⟩
    · show (curFrom P st q :: pathFrom P st (Fin.tail q)).IsChain (I12.Gs P).Adj
      rw [hcur, hL0]
      rw [hL0] at hch
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩

theorem isSPath_pathFrom [Fintype V] (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S)
    {t : ℕ} (q : Word d t) (hq : (runFrom P st q).isSome = true) :
    IntersectionBound.IsSPath (I12.Gs P) (pathFrom P st q) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨hcs, -, L, hL, hLR, hLn, hch⟩ := pathFrom_inv P st hc hR q s hs
  refine ⟨by rw [hL]; exact List.cons_ne_nil _ _, ?_, hch⟩
  rw [hL]
  exact List.nodup_cons.2 ⟨fun hm => hLR _ hm hcs, hLn⟩

theorem pathFrom_subset_S (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S)
    {t : ℕ} (q : Word d t) (hq : (runFrom P st q).isSome = true) :
    ∀ x ∈ pathFrom P st q, x ∈ P.S := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨hcs, hRs, L, hL, -, -, hch⟩ := pathFrom_inv P st hc hR q s hs
  intro x hx
  rw [hL] at hx hch
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hRs hcs
  · -- every later vertex is a `Gs`-neighbour of its successor, hence in `S`
    have key : ∀ (a : V) (L : List V), (a :: L).IsChain (I12.Gs P).Adj → ∀ y ∈ L, y ∈ P.S := by
      intro a L
      induction L generalizing a with
      | nil => intro _ y hy; cases hy
      | cons b L ih =>
        intro hch' y hy
        rw [List.isChain_cons_cons] at hch'
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hch'.1.2.2
        · exact ih b hch'.2 y hy
    exact key _ L hch x hx

/-- The departure sites of a live run are deleted from the remaining set. -/
theorem sitesFrom_disjoint (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S) :
    ∀ {t : ℕ} (q : Word d t) (s : WalkState V), runFrom P st q = some s →
      ∀ x ∈ sitesFrom P st q, x ∉ s.R
  | 0, q, s, h, x, hx => by simp [sitesFrom] at hx
  | t + 1, q, s, h, x, hx => by
    rw [runFrom_succ] at h
    obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc0, hR0, -⟩ := pathFrom_inv P st hc hR (Fin.tail q) s0 h0
    obtain ⟨-, -, hsub, hdel, -⟩ := step_inv P hs hc0 hR0
    have hx' : x ∈ insert s0.cur (sitesFrom P st (Fin.tail q)) := by
      have : sitesFrom P st q = (match runFrom P st (Fin.tail q) with
        | some s => insert s.cur
        | none => id) (sitesFrom P st (Fin.tail q)) := rfl
      rw [this, h0] at hx
      exact hx
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    · exact hdel
    · exact fun h' => sitesFrom_disjoint st hc hR (Fin.tail q) s0 h0 x hx' (hsub h')

theorem sitesFrom_succ_of_run (st : WalkState V) {t : ℕ} (q : Word d (t + 1)) {s0 : WalkState V}
    (h0 : runFrom P st (Fin.tail q) = some s0) :
    sitesFrom P st q = insert s0.cur (sitesFrom P st (Fin.tail q)) := by
  show (match runFrom P st (Fin.tail q) with
    | some s => insert s.cur
    | none => id) (sitesFrom P st (Fin.tail q)) = _
  rw [h0]

theorem sitesFrom_subset_S (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S)
    {t : ℕ} (q : Word d t) (hq : (runFrom P st q).isSome = true) : sitesFrom P st q ⊆ P.S := by
  intro x hx
  have h1 := sitesFrom_subset P st q hx
  exact pathFrom_subset_S P st hc hR q hq x (List.mem_toFinset.1 h1)

open Classical in
/-- **Mass domination from a state**: the live runs of length `t` from `st` with a given slot path
have total mass `≤ d^{-t}`. -/
theorem fiber_mass_from_le (st : WalkState V) : ∀ (t : ℕ) (Q : List V),
    ∑ q : Word d t, (if (runFrom P st q).isSome = true ∧ pathFrom P st q = Q then mass d t else 0)
      ≤ ((d : ℝ)⁻¹) ^ t
  | 0, Q => by
    calc ∑ q : Word d 0, (if (runFrom P st q).isSome = true ∧ pathFrom P st q = Q
            then mass d 0 else 0)
        ≤ ∑ _q : Word d 0, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          split_ifs <;> simp [mass]
      _ = ((d : ℝ)⁻¹) ^ 0 := by simp
  | t + 1, Q => by
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have key : ∀ q' : Word d t,
        ∑ ℓ : Letter d, (if (runFrom P st (Fin.cons ℓ q' : Word d (t + 1))).isSome = true ∧
            pathFrom P st (Fin.cons ℓ q' : Word d (t + 1)) = Q
          then mass d (t + 1) else 0) ≤
        (if (runFrom P st q').isSome = true ∧ pathFrom P st q' = Q.tail then mass d t else 0) *
          (d : ℝ)⁻¹ := by
      intro q'
      by_cases hq' : (runFrom P st q').isSome = true ∧ pathFrom P st q' = Q.tail
      · obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.1 hq'.1
        rw [if_pos hq']
        calc ∑ ℓ : Letter d, (if (runFrom P st (Fin.cons ℓ q' : Word d (t + 1))).isSome = true ∧
                pathFrom P st (Fin.cons ℓ q' : Word d (t + 1)) = Q then mass d (t + 1) else 0)
            ≤ ∑ ℓ : Letter d, (if P.slots s0.cur s0.pred (ℓ.1 ℓ.2) = some (Q.headD st.cur) then
                mass d (t + 1) else 0) := by
              refine Finset.sum_le_sum (fun ℓ _ => ?_)
              by_cases hc : (runFrom P st (Fin.cons ℓ q' : Word d (t + 1))).isSome = true ∧
                  pathFrom P st (Fin.cons ℓ q' : Word d (t + 1)) = Q
              · rw [if_pos hc]
                obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hc.1
                have hr : runFrom P st (Fin.cons ℓ q' : Word d (t + 1)) = P.step s0 ℓ := by
                  rw [runFrom_succ]; simp [Fin.tail_cons, hs0]
                rw [hr] at hs
                obtain ⟨u, hu, _, rfl⟩ := P.step_eq_some hs
                have hQ : (Q.headD st.cur) = u := by
                  rw [← hc.2]
                  have : runFrom P st (Fin.cons ℓ q' : Word d (t + 1)) = some _ := hr.trans hs
                  show (curFrom P st (Fin.cons ℓ q' : Word d (t + 1)) :: _).headD st.cur = u
                  simp [curFrom_of_run P this]
                rw [if_pos (by rw [hQ]; exact hu)]
              · rw [if_neg hc]
                split_ifs
                · exact I12.mass_nonneg _
                · exact le_rfl
          _ = ((Finset.univ : Finset (Letter d)).filter
                (fun ℓ => P.slots s0.cur s0.pred (ℓ.1 ℓ.2) = some (Q.headD st.cur))).card *
                mass d (t + 1) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d.factorial : ℝ) * mass d (t + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (I12.mass_nonneg _)
              exact_mod_cast I12.card_letters_le P s0 (Q.headD st.cur)
          _ = mass d t * (d : ℝ)⁻¹ := by
              rw [I12.mass_succ]
              have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
              push_cast
              rw [mul_inv]
              field_simp
      · rw [if_neg hq', zero_mul]
        refine le_of_eq (Finset.sum_eq_zero (fun ℓ _ => ?_))
        rw [if_neg]
        rintro ⟨hl, hQ⟩
        apply hq'
        refine ⟨?_, ?_⟩
        · rw [runFrom_succ, Fin.tail_cons] at hl
          cases h : runFrom P st q' with
          | none => rw [h] at hl; simp at hl
          | some _ => rfl
        · rw [← hQ]
          show pathFrom P st q' = (curFrom P st (Fin.cons ℓ q' : Word d (t + 1)) ::
            pathFrom P st (Fin.tail (Fin.cons ℓ q' : Word d (t + 1)))).tail
          simp [Fin.tail_cons]
    calc _ ≤ ∑ q' : Word d t,
          (if (runFrom P st q').isSome = true ∧ pathFrom P st q' = Q.tail then mass d t else 0) *
            (d : ℝ)⁻¹ :=
          Finset.sum_le_sum (fun q' _ => key q')
      _ = (∑ q' : Word d t, (if (runFrom P st q').isSome = true ∧ pathFrom P st q' = Q.tail
            then mass d t else 0)) * (d : ℝ)⁻¹ := by rw [Finset.sum_mul]
      _ ≤ ((d : ℝ)⁻¹) ^ t * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (fiber_mass_from_le st t Q.tail) hd0
      _ = ((d : ℝ)⁻¹) ^ (t + 1) := by rw [pow_succ]

open Classical in
/-- Fibrewise summation over the slot paths of live runs from `st`. -/
theorem sum_mass_le_sum_wt_from [Fintype V] (st : WalkState V) (t : ℕ) (ψ : List V → ℝ)
    (hψ : ∀ Q, 0 ≤ ψ Q) :
    ∑ q ∈ (Finset.univ : Finset (Word d t)).filter (fun q => (runFrom P st q).isSome = true),
        mass d t * ψ (pathFrom P st q) ≤
      ∑ Q ∈ ((Finset.univ : Finset (Word d t)).filter
          (fun q => (runFrom P st q).isSome = true)).image (pathFrom P st),
        IntersectionBound.wt d Q * ψ Q := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pathFrom P st)
    (t := ((Finset.univ : Finset (Word d t)).filter
      (fun q => (runFrom P st q).isSome = true)).image (pathFrom P st))
    (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine Finset.sum_le_sum (fun Q hQ => ?_)
  obtain ⟨q0, _, hq0⟩ := Finset.mem_image.1 hQ
  have hlen : ∀ {t : ℕ} (q : Word d t), (pathFrom P st q).length = t + 1 := by
    intro t q
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (· + 1) (ih (Fin.tail q))
  have hplen : IntersectionBound.plen Q = t := by
    rw [IntersectionBound.plen, ← hq0, hlen]; rfl
  have hfib : ∑ q ∈ ((Finset.univ : Finset (Word d t)).filter
        (fun q => (runFrom P st q).isSome = true)).filter (fun q => pathFrom P st q = Q),
        mass d t * ψ (pathFrom P st q) =
      (∑ q : Word d t, (if (runFrom P st q).isSome = true ∧ pathFrom P st q = Q
        then mass d t else 0)) * ψ Q := by
    rw [Finset.sum_mul, Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rw [h.2]
    · rw [zero_mul]
  rw [hfib, IntersectionBound.wt, hplen]
  exact mul_le_mul_of_nonneg_right (fiber_mass_from_le P st t Q) (hψ Q)

end FromState

/-! ## (I12) from a state, with `|S| ≤ n` -/

open scoped Classical in
/-- **(I12) from any start state with `cur ∈ R ⊆ S`, bounded in `|S|`.** -/
theorem intersection_exp_moment_from {d : ℕ} (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
        P.S.card ≤ n → ∀ (st : WalkState V), st.cur ∈ st.R → st.R ⊆ P.S → ∀ lX lY : ℕ,
        ∑ qX : Word d lX, ∑ qY : Word d lY,
          (if (runFrom P st qX).isSome = true ∧ (runFrom P st qY).isSome = true then
            mass d lX * mass d lY *
              Real.exp (c * ((sitesFrom P st qX ∩ sitesFrom P st qY).card : ℝ)) else 0) ≤
          C * ((n : ℝ) + 1) ^ C := by
  obtain ⟨c, C, hc, hC, hthm⟩ := theorem1_onS d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro V _ _ P n hn st hcst hRst lX lY
  set LX := (Finset.univ : Finset (Word d lX)).filter
    (fun q => (runFrom P st q).isSome = true) with hLX
  set LY := (Finset.univ : Finset (Word d lY)).filter
    (fun q => (runFrom P st q).isSome = true) with hLY
  set FX := LX.image (pathFrom P st) with hFX
  set FY := LY.image (pathFrom P st) with hFY
  set φ : List V → List V → ℝ :=
    fun A B => Real.exp (c * (IntersectionBound.common A B : ℝ)) with hφdef
  have hφ : ∀ A B, 0 ≤ φ A B := fun A B => (Real.exp_pos _).le
  have hw : ∀ Q : List V, 0 ≤ IntersectionBound.wt d Q :=
    fun Q => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have himg : ∀ (t : ℕ), ((Finset.univ : Finset (Word d t)).filter
      (fun q => (runFrom P st q).isSome = true)).image (pathFrom P st) ⊆
      IntersectionBound.spaths (I12.Gs P) := by
    intro t Q hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    exact (IntersectionBound.mem_spaths _).2
      (isSPath_pathFrom P st hcst hRst q (Finset.mem_filter.1 hq).2)
  have hsub : FX ×ˢ FY ⊆ IntersectionBound.spaths (I12.Gs P) ×ˢ
      IntersectionBound.spaths (I12.Gs P) := Finset.product_subset_product (himg lX) (himg lY)
  have hinS : ∀ (t : ℕ), ∀ Q ∈ ((Finset.univ : Finset (Word d t)).filter
      (fun q => (runFrom P st q).isSome = true)).image (pathFrom P st), ∀ x ∈ Q, x ∈ P.S := by
    intro t Q hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    exact pathFrom_subset_S P st hcst hRst q (Finset.mem_filter.1 hq).2
  have hFS : ∀ PQ ∈ FX ×ˢ FY, (∀ x ∈ PQ.1, x ∈ P.S) ∧ (∀ x ∈ PQ.2, x ∈ P.S) := by
    intro PQ hPQ
    have h := Finset.mem_product.1 hPQ
    exact ⟨hinS lX _ h.1, hinS lY _ h.2⟩
  have hcard : ((P.S.card : ℝ) + 1) ^ C ≤ ((n : ℝ) + 1) ^ C := by
    have : (P.S.card : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow (by positivity) (by linarith) hC.le
  calc ∑ qX : Word d lX, ∑ qY : Word d lY,
          (if (runFrom P st qX).isSome = true ∧ (runFrom P st qY).isSome = true then
            mass d lX * mass d lY *
              Real.exp (c * ((sitesFrom P st qX ∩ sitesFrom P st qY).card : ℝ)) else 0)
      ≤ ∑ qX : Word d lX, ∑ qY : Word d lY, (if (runFrom P st qX).isSome = true then
          (if (runFrom P st qY).isSome = true then
          mass d lX * (mass d lY * φ (pathFrom P st qX) (pathFrom P st qY)) else 0) else 0) := by
        refine Finset.sum_le_sum (fun qX _ => Finset.sum_le_sum (fun qY _ => ?_))
        by_cases hX : (runFrom P st qX).isSome = true
        · by_cases hY : (runFrom P st qY).isSome = true
          · rw [if_pos ⟨hX, hY⟩, if_pos hX, if_pos hY, ← mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (I12.mass_nonneg _) (I12.mass_nonneg _))
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le)
            exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter
              (sitesFrom_subset P st qX) (sitesFrom_subset P st qY))
          · rw [if_neg (fun h => hY h.2), if_pos hX, if_neg hY]
        · rw [if_neg (fun h => hX h.1), if_neg hX]
    _ = ∑ qX ∈ LX, mass d lX *
          ∑ qY ∈ LY, mass d lY * φ (pathFrom P st qX) (pathFrom P st qY) := by
        simp only [hLX, hLY, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun qX _ => ?_)
        split_ifs <;> simp
    _ ≤ ∑ qX ∈ LX, mass d lX *
          ∑ QY ∈ FY, IntersectionBound.wt d QY * φ (pathFrom P st qX) QY := by
        refine Finset.sum_le_sum (fun qX _ => mul_le_mul_of_nonneg_left ?_ (I12.mass_nonneg _))
        exact sum_mass_le_sum_wt_from P st lY (φ (pathFrom P st qX)) (hφ _)
    _ ≤ ∑ QX ∈ FX, IntersectionBound.wt d QX *
          ∑ QY ∈ FY, IntersectionBound.wt d QY * φ QX QY :=
        sum_mass_le_sum_wt_from P st lX (fun QX => ∑ QY ∈ FY, IntersectionBound.wt d QY * φ QX QY)
          (fun QX => Finset.sum_nonneg (fun QY _ => mul_nonneg (hw QY) (hφ QX QY)))
    _ = ∑ PQ ∈ FX ×ˢ FY, IntersectionBound.wt d PQ.1 * IntersectionBound.wt d PQ.2 *
          Real.exp (c * IntersectionBound.common PQ.1 PQ.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun QX _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun QY _ => ?_)
        simp only [hφdef]
        ring
    _ ≤ C * ((P.S.card : ℝ) + 1) ^ C :=
        hthm V (I12.Gs P) P.S (I12.Gs_degree_le P) (FX ×ˢ FY) hsub hFS
    _ ≤ C * ((n : ℝ) + 1) ^ C := mul_le_mul_of_nonneg_left hcard hC.le

/-! ## The root run is the run from `⟨S, root, none⟩` -/

section Root

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The initial state. -/
def rootSt : WalkState V := ⟨P.S, P.root, none⟩

theorem run_eq_runFrom_root : ∀ {t : ℕ} (w : Word d t), P.run w = runFrom P (rootSt P) w
  | 0, _ => rfl
  | t + 1, w => by
    show (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) =
      (runFrom P (rootSt P) (Fin.tail w)).bind fun st => P.step st (w 0)
    rw [run_eq_runFrom_root (Fin.tail w)]

theorem departSites_eq_sitesFrom : ∀ {t : ℕ} (w : Word d t),
    P.departSites w = sitesFrom P (rootSt P) w
  | 0, _ => rfl
  | t + 1, w => by
    show (match P.run (Fin.tail w) with
      | some st => insert st.cur
      | none => id) (P.departSites (Fin.tail w)) =
      (match runFrom P (rootSt P) (Fin.tail w) with
      | some s => insert s.cur
      | none => id) (sitesFrom P (rootSt P) (Fin.tail w))
    rw [run_eq_runFrom_root P (Fin.tail w), departSites_eq_sitesFrom (Fin.tail w)]

/-- A site has a past type iff it is a departure site. -/
theorem pastType_ne_none_iff : ∀ {t : ℕ} (w : Word d t) (v : V),
    P.pastType w v ≠ none ↔ v ∈ P.departSites w
  | 0, _, v => by simp [DirectedProblem.pastType, DirectedProblem.departSites]
  | t + 1, w, v => by
    have ih := pastType_ne_none_iff (Fin.tail w) v
    show (match P.run (Fin.tail w) with
      | some st => if st.cur = v then some (st.pred, w 0) else P.pastType (Fin.tail w) v
      | none => P.pastType (Fin.tail w) v) ≠ none ↔
      v ∈ (match P.run (Fin.tail w) with
      | some st => insert st.cur
      | none => id) (P.departSites (Fin.tail w))
    cases P.run (Fin.tail w) with
    | none => exact ih
    | some st =>
      simp only [Finset.mem_insert]
      by_cases h : st.cur = v
      · simp [h]
      · simp only [h, if_false]
        rw [ih]
        exact ⟨fun h' => Or.inr h', fun h' => h'.resolve_left (Ne.symm h)⟩

end Root

end I14
end CritFPTAS
