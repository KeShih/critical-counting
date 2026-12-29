import CritFPTAS.SCChainDefs
import CritFPTAS.SCN10Defs
import CritFPTAS.ScaleDampLemmas

/-!
# SC-CHAIN node `r7_active_bias` (`proof/chain.md:119–128`)

`(R7)`: `log E_{activeLawI} e^{c D_I} ≤ C (Z + b_* + 𝒴)`. Proof (`chain.md:123`): write the active
pivot marginal as the auxiliary hard-core law (`H_aux`), vacate the set `A` of pivots carrying an
exceptional slot or owning an omitted ordinary root (`|A| ≤ b_*`), which maps auxiliary
configurations into independent sets of `G[S]` with `≤ 2^{|A|}` preimages; compare the two exterior
occupancy vectors by `H_lip` (`≤ (d + 2) b_*` altered root activities), identify the original one
with `condOccOn` (Markov property), and close with `H_P22` and `H_own` (`pathBias ≤ 𝒴 + d + 2`).

Restated (the originals are `private` or outside the allowed imports): `bareStep_some`
(`SCChainN_owner_props.lean:30`), `indepSets_GS_eq` (`SCStaticN_y3.lean:174`),
`card_sdiff_le_bStar`, `biasCharge_nonneg` (`CompT4Lemmas.lean:295, 343`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH Finset

/-! ## §1. Bare-walk structure at the departures -/

section walk

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A successful bare step (`ScaleLocal.lean:1153`; restated from `SCChainN_owner_props.lean:30`). -/
lemma r7_bareStep_some (P : DirectedProblem V d) {bs0 bs : BareState V} {ℓ : Letter d}
    (h : P.bareStep bs0 ℓ = some bs) :
    P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) = some bs.cur ∧ bs.pred = some bs0.cur := by
  unfold DirectedProblem.bareStep at h
  cases hs : P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at h; simp at h
  | some u =>
    rw [hs] at h
    dsimp only at h
    split_ifs at h with hc
    cases h
    exact ⟨rfl, rfl⟩

/-- The arrival vertex of the bare state after `t` moves is the last departed pivot. -/
lemma r7_pred_last (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∀ x, bs.pred = some x → ∃ j : Fin t, j.1 + 1 = t ∧ x = AH.pivAt P w j
  | 0, w, bs, h, x, hx => by
    have h' : (some ⟨{P.root}, P.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h')
    simp at hx
  | t + 1, w, bs, h, x, hx => by
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 hbind
    obtain ⟨-, hpr⟩ := r7_bareStep_some P hstep
    rw [hpr] at hx
    refine ⟨Fin.last t, by simp, ?_⟩
    rw [← Option.some.inj hx]
    unfold AH.pivAt
    rw [AH.bareAt_last, hb0]

/-- Bare state at departure `k`: predecessor `v_{k-1}`, selected slot to `v_{k+1}` or the terminal. -/
lemma r7_bareAt_struct (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w → ∀ k : Fin t,
      ∃ bsk : BareState V, AH.bareAt P w k = some bsk ∧
        (bsk.pred = none → bsk.cur = P.root) ∧
        (∀ x, bsk.pred = some x → P.G.Adj bsk.cur x ∧ ∃ j : Fin t, j.1 + 1 = k.1 ∧ x = AH.pivAt P w j) ∧
        (∀ j : Fin t, j.1 = k.1 + 1 →
          P.slots bsk.cur bsk.pred ((AH.letterAt w k).1 (AH.letterAt w k).2) = some (AH.pivAt P w j)) ∧
        (k.1 + 1 = t →
          P.slots bsk.cur bsk.pred ((AH.letterAt w k).1 (AH.letterAt w k).2) =
            some (SCInterp.termV P w))
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 hbind
    obtain ⟨hsl, -⟩ := r7_bareStep_some P hstep
    have htail : P.bareLiveP t (Fin.tail w) := by
      show (P.bareRun (Fin.tail w)).isSome = true
      rw [hb0]; rfl
    have hterm : SCInterp.termV P w = bs.cur := by unfold SCInterp.termV; rw [hbs]
    have hterm0 : SCInterp.termV P (Fin.tail w) = bs0.cur := by unfold SCInterp.termV; rw [hb0]
    have hlast : AH.pivAt P w (Fin.last t) = bs0.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hb0]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨-, -, -, -, hpn0, hpa0⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], hpn0, ?_, ?_, ?_⟩
      · intro x hx
        refine ⟨(hpa0 x hx).1, ?_⟩
        obtain ⟨j, hj, hxj⟩ := r7_pred_last P (Fin.tail w) bs0 hb0 x hx
        refine ⟨j.castSucc, by simpa using hj, ?_⟩
        rw [AH.pivAt_castSucc]; exact hxj
      · intro j hj
        have := j.isLt
        simp at hj
        omega
      · intro _
        rw [AH.letterAt_last, hsl, hterm]
    · obtain ⟨bsk, hbk, hpn, hpa, hnx, htm⟩ := r7_bareAt_struct P (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbk], hpn, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hadj, j, hj, hxj⟩ := hpa x hx
        refine ⟨hadj, j.castSucc, by simpa using hj, ?_⟩
        rw [AH.pivAt_castSucc]; exact hxj
      · intro j hj
        rw [AH.letterAt_castSucc]
        simp only [Fin.val_castSucc] at hj
        by_cases hjt : j.1 < t
        · have hj' : j = (⟨j.1, hjt⟩ : Fin t).castSucc := Fin.ext (by simp)
          rw [hj', AH.pivAt_castSucc]
          exact hnx ⟨j.1, hjt⟩ (by simpa using hj)
        · have hj' : j = Fin.last t := Fin.ext (by have := j.isLt; simp; omega)
          rw [hj', hlast, ← hterm0]
          exact htm (by omega)
      · intro hk
        have := k'.isLt
        simp at hk
        omega

/-- A `G[S]`-neighbour of `v_k` is `v_{k±1}`, the terminal, or a side-slot target (`Process.lean:33`). -/
lemma r7_nbr (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t)
    {u : V} (hu : P.GS.Adj (AH.pivAt P w k) u) :
    (∃ j : Fin t, j.1 + 1 = k.1 ∧ u = AH.pivAt P w j) ∨
      (∃ j : Fin t, j.1 = k.1 + 1 ∧ u = AH.pivAt P w j) ∨
      (k.1 + 1 = t ∧ u = SCInterp.termV P w) ∨
      ∃ s ∈ AH.sideSlots (AH.letterAt w k), AH.slotAt P w k s = some u := by
  obtain ⟨bsk, hbk, hpn, hpa, hnx, htm⟩ := r7_bareAt_struct P w hw k
  have hpiv : AH.pivAt P w k = bsk.cur := by unfold AH.pivAt; rw [hbk]
  rw [hpiv] at hu
  by_cases hp : bsk.pred = some u
  · exact Or.inl (hpa u hp).2
  · obtain ⟨j, hj⟩ := P.slot_cover bsk.cur bsk.pred u hu.2.2 hu.1 hp hpn
      (fun x hx => (hpa x hx).1)
    by_cases hjs : j = (AH.letterAt w k).1 (AH.letterAt w k).2
    · rw [hjs] at hj
      by_cases hkt : k.1 + 1 < t
      · refine Or.inr (Or.inl ⟨⟨k.1 + 1, hkt⟩, rfl, ?_⟩)
        rw [hnx ⟨k.1 + 1, hkt⟩ rfl] at hj
        exact (Option.some.inj hj).symm
      · have hk1 : k.1 + 1 = t := by have := k.isLt; omega
        refine Or.inr (Or.inr (Or.inl ⟨hk1, ?_⟩))
        rw [htm hk1] at hj
        exact (Option.some.inj hj).symm
    · refine Or.inr (Or.inr (Or.inr ⟨j, ?_, ?_⟩))
      · unfold AH.sideSlots; simp [hjs]
      · unfold AH.slotAt; rw [hbk]; exact hj

end walk

/-! ## §2. The vacated pivot set `A` and the map into independent sets of `G[S]` -/

section vacate

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Vacated pivots: those with an exceptional side slot, and owners of omitted ordinary roots. -/
def r7A (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (Y : Finset V) : Finset V :=
  ((univ : Finset (Fin t)).filter (fun k => (SCInterp.excSlots P w k).Nonempty)).image
      (AH.pivAt P w) ∪
    (SCInterp.ordRoots P w \ Y).image (ownerAsg P w)

/-- `G[S]`-edges at non-terminal path vertices outside `A` are `auxG` edges (`SCChainDefs.lean:233`). -/
lemma r7_auxAdj_of_path (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (Y : Finset V)
    (hdep : (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (depSet P w))
    (huniq : ∀ i ∈ SCInterp.ordRoots P w, ∀ v ∈ (SCGreen.barePath P w).toFinset,
      P.GS.Adj v i ↔ v = ownerAsg P w i)
    {x y : V} (hx : x ∈ (SCGreen.barePath P w).toFinset) (hxT : x ≠ SCInterp.termV P w)
    (hxA : x ∉ r7A P w Y) (hyT : y ≠ SCInterp.termV P w) (hxy : P.GS.Adj x y) :
    (auxG P w Y).Adj x y := by
  have hxd : x ∈ depSet P w := by
    rw [hdep] at hx
    exact (mem_insert.1 hx).resolve_left hxT
  obtain ⟨k, -, rfl⟩ := mem_image.1 hxd
  have hexc : ¬ (SCInterp.excSlots P w k).Nonempty := fun h =>
    hxA (mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)))
  refine ⟨hxy, ?_⟩
  rcases r7_nbr P w hw k hxy with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨-, hyt⟩ | ⟨s, hs, hslot⟩
  · refine Or.inr (Or.inl ⟨⟨j.1, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩)
    exact congrArg (AH.pivAt P w) (Fin.ext (by simp; omega))
  · refine Or.inr (Or.inl ⟨⟨k.1, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩)
    exact congrArg (AH.pivAt P w) (Fin.ext (by simp; omega))
  · exact absurd hyt hyT
  · by_cases hyO : y ∈ SCInterp.ordRoots P w
    · have hown : AH.pivAt P w k = ownerAsg P w y := (huniq y hyO _ hx).1 hxy
      by_cases hyY : y ∈ Y
      · exact Or.inr (Or.inr (Or.inr ⟨hyY, hown⟩))
      · exact absurd (mem_union_right _ (mem_image.2 ⟨y, mem_sdiff.2 ⟨hyO, hyY⟩, hown.symm⟩)) hxA
    · refine absurd ⟨s, mem_filter.2 ⟨hs, fun i hi h => hyO ?_⟩⟩ hexc
      rw [hslot] at h
      cases h
      exact hi

open Classical in
/-- Vacating `A` maps independent sets of `auxG` on `S ∖ {term}` into independent sets of `G[S]`. -/
lemma r7_indep (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (Y : Finset V)
    (hdep : (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (depSet P w))
    (huniq : ∀ i ∈ SCInterp.ordRoots P w, ∀ v ∈ (SCGreen.barePath P w).toFinset,
      P.GS.Adj v i ↔ v = ownerAsg P w i)
    {K : Finset V} (hK : K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w))) :
    K \ r7A P w Y ∈ indepSets P.GS P.S := by
  rw [SCClock.mem_indepSets] at hK ⊢
  obtain ⟨hKT, hKi⟩ := hK
  refine ⟨fun v hv => (mem_erase.1 (hKT (mem_sdiff.1 hv).1)).2, ?_⟩
  intro x hx y hy hxy
  have hx' := mem_sdiff.1 hx
  have hy' := mem_sdiff.1 hy
  have hxT : x ≠ SCInterp.termV P w := (mem_erase.1 (hKT hx'.1)).1
  have hyT : y ≠ SCInterp.termV P w := (mem_erase.1 (hKT hy'.1)).1
  apply hKi x hx'.1 y hy'.1
  by_cases hxl : x ∈ (SCGreen.barePath P w).toFinset
  · exact r7_auxAdj_of_path P w hw Y hdep huniq hxl hxT hx'.2 hyT hxy
  · by_cases hyl : y ∈ (SCGreen.barePath P w).toFinset
    · exact (r7_auxAdj_of_path P w hw Y hdep huniq hyl hyT hy'.2 hxT hxy.symm).symm
    · exact ⟨hxy, Or.inl ⟨hxy, hxl, hyl⟩⟩

/-- `|A| ≤ b_*`: exceptional-slot pivots are counted by `nExc`, omitted ordinary roots by `b_*`. -/
lemma r7_card_A (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    ((r7A P w (retainRoots P w par m)).card : ℝ) ≤ bStar P w par m := by
  have h1 : ((univ : Finset (Fin t)).filter (fun k => (SCInterp.excSlots P w k).Nonempty)).card ≤
      ∑ k : Fin t, (SCInterp.excSlots P w k).card := by
    rw [card_eq_sum_ones]
    calc ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => (SCInterp.excSlots P w k).Nonempty), 1
        ≤ ∑ k ∈ (univ : Finset (Fin t)).filter (fun k => (SCInterp.excSlots P w k).Nonempty),
            (SCInterp.excSlots P w k).card :=
          sum_le_sum fun k hk => card_pos.2 (mem_filter.1 hk).2
      _ ≤ ∑ k : Fin t, (SCInterp.excSlots P w k).card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have h2 : (r7A P w (retainRoots P w par m)).card ≤
      SCInterp.nExc P w + (SCInterp.ordRoots P w \ retainRoots P w par m).card := by
    unfold r7A SCInterp.nExc
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := (univ : Finset (Fin t)).filter
      (fun k => (SCInterp.excSlots P w k).Nonempty)) (f := AH.pivAt P w)
    have := card_image_le (s := SCInterp.ordRoots P w \ retainRoots P w par m) (f := ownerAsg P w)
    omega
  have h3 : ((r7A P w (retainRoots P w par m)).card : ℝ) ≤
      (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) := by
    exact_mod_cast h2
  unfold bStar
  linarith

/-- `|X ∖ Y| ≤ b_*` (restated from `CompT4Lemmas.lean:295`). -/
lemma r7_card_sdiff (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) :
    ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      bStar P w par m := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
        (SCInterp.ordRoots P w \ retainRoots P w par m) := by
    intro x hx
    rw [mem_sdiff] at hx
    by_cases hxO : x ∈ SCInterp.ordRoots P w
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxO, hx.2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx.1, hxO⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
      SCInterp.nExc P w := Nat.le_add_left _ _
  have h4 : ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) ≤
      (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ retainRoots P w par m).card : ℝ) := by
    exact_mod_cast (show _ ≤ _ by omega)
  unfold bStar
  linarith

end vacate

/-! ## §3. Hard-core sums: Markov property, preimage counting, marginal rewriting -/

section hc

variable {V : Type*} [DecidableEq V]

/-- Markov property: configurations with `J ∩ L = ω` are exterior ones with `N(ω)` blocked. -/
lemma r7_markov_sum (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) {T L ω : Finset V}
    (hLT : L ⊆ T) (hωL : ω ⊆ L) (hω : IsIndep G ω) (b₀ : V → ℝ)
    (hb₀ : ∀ v ∈ T \ L, b₀ v = if ∃ a ∈ ω, G.Adj a v then 0 else lam) (f : Finset V → ℝ) :
    ∑ J ∈ indepSets G T, (∏ _v ∈ J, lam) * (if J ∩ L = ω then f J else 0) =
      lam ^ ω.card * ∑ J ∈ indepSets G (T \ L), (∏ v ∈ J, b₀ v) * f (ω ∪ J) := by
  classical
  have hL : ∑ J ∈ indepSets G T, (∏ _v ∈ J, lam) * (if J ∩ L = ω then f J else 0) =
      ∑ J ∈ (indepSets G T).filter (fun J => J ∩ L = ω), lam ^ J.card * f J := by
    rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_const, mul_ite, mul_zero]
  have hR : ∑ J ∈ indepSets G (T \ L), (∏ v ∈ J, b₀ v) * f (ω ∪ J) =
      ∑ J ∈ (indepSets G (T \ L)).filter (fun J => ∀ v ∈ J, ¬ ∃ a ∈ ω, G.Adj a v),
        lam ^ J.card * f (ω ∪ J) := by
    rw [sum_filter]
    refine sum_congr rfl fun J hJ => ?_
    have hJT := (SCClock.mem_indepSets.1 hJ).1
    split_ifs with hc
    · rw [← prod_const]
      congr 1
      exact prod_congr rfl fun v hv => by rw [hb₀ v (hJT hv), if_neg (hc v hv)]
    · push Not at hc
      obtain ⟨v, hv, hva⟩ := hc
      rw [prod_eq_zero hv (by rw [hb₀ v (hJT hv), if_pos hva]), zero_mul]
  rw [hL, hR, mul_sum]
  refine sum_nbij' (fun J => J \ L) (fun J => ω ∪ J) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_filter] at hJ
    obtain ⟨hJ, hJω⟩ := hJ
    obtain ⟨hJT, hJi⟩ := SCClock.mem_indepSets.1 hJ
    refine mem_filter.2 ⟨SCClock.mem_indepSets.2 ⟨sdiff_subset_sdiff hJT le_rfl,
      fun x hx y hy => hJi x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1⟩, ?_⟩
    rintro v hv ⟨a, ha, hav⟩
    have haJ : a ∈ J := by rw [← hJω] at ha; exact (mem_inter.1 ha).1
    exact hJi a haJ v (mem_sdiff.1 hv).1 hav
  · intro J hJ
    rw [mem_filter] at hJ
    obtain ⟨hJ, hJn⟩ := hJ
    obtain ⟨hJT, hJi⟩ := SCClock.mem_indepSets.1 hJ
    refine mem_filter.2 ⟨SCClock.mem_indepSets.2 ⟨?_, ?_⟩, ?_⟩
    · exact union_subset (hωL.trans hLT) (hJT.trans sdiff_subset)
    · intro x hx y hy hxy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hω x hx y hy hxy
      · exact hJn y hy ⟨x, hx, hxy⟩
      · exact hJn x hx ⟨y, hy, hxy.symm⟩
      · exact hJi x hx y hy hxy
    · ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hv | hv, hvL⟩
        · exact hv
        · exact absurd hvL (mem_sdiff.1 (hJT hv)).2
      · intro hv
        exact ⟨Or.inl hv, hωL hv⟩
  · intro J hJ
    have hJω := (mem_filter.1 hJ).2
    ext v
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hv | ⟨hv, -⟩)
      · rw [← hJω] at hv; exact (mem_inter.1 hv).1
      · exact hv
    · intro hv
      by_cases hvL : v ∈ L
      · left; rw [← hJω]; exact mem_inter.2 ⟨hv, hvL⟩
      · right; exact ⟨hv, hvL⟩
  · intro J hJ
    have hJT := (SCClock.mem_indepSets.1 (mem_filter.1 hJ).1).1
    ext v
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨hv | hv, hvL⟩
      · exact absurd (hωL hv) hvL
      · exact hv
    · intro hv
      exact ⟨Or.inr hv, (mem_sdiff.1 (hJT hv)).2⟩
  · intro J hJ
    have hJω := (mem_filter.1 hJ).2
    have hU : ω ∪ J \ L = J := by
      ext v
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (hv | ⟨hv, -⟩)
        · rw [← hJω] at hv; exact (mem_inter.1 hv).1
        · exact hv
      · intro hv
        by_cases hvL : v ∈ L
        · left; rw [← hJω]; exact mem_inter.2 ⟨hv, hvL⟩
        · right; exact ⟨hv, hvL⟩
    have hc : J.card = ω.card + (J \ L).card := by
      rw [← hJω, add_comm]
      exact (card_sdiff_add_card_inter J L).symm
    rw [hU, hc, pow_add]
    ring

/-- Conditional occupancy given `σ_L = ω` equals the exterior occupancy with blocked neighbours. -/
lemma r7_condOccOn_eq (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    {T L ω : Finset V} (hLT : L ⊆ T) (hωL : ω ⊆ L) (hω : IsIndep G ω) (b₀ : V → ℝ)
    (hb₀0 : ∀ v, 0 ≤ b₀ v)
    (hb₀ : ∀ v ∈ T \ L, b₀ v = if ∃ a ∈ ω, G.Adj a v then 0 else lam) {i : V} (hi : i ∉ L) :
    condOccOn G (fun _ => lam) T L ω i = SCClock.hcOcc G b₀ (T \ L) i := by
  have hZ := (SCClock.Zw_pos (G := G) (fun _ => hlam.le) T).ne'
  have hZ0 := (SCClock.Zw_pos (G := G) hb₀0 (T \ L)).ne'
  have hp : lam ^ ω.card ≠ 0 := pow_ne_zero _ hlam.ne'
  unfold condOccOn SCClock.hcOcc SCClock.hcE
  rw [r7_markov_sum G lam hLT hωL hω b₀ hb₀, r7_markov_sum G lam hLT hωL hω b₀ hb₀]
  have hocc : ∀ J : Finset V, SCClock.occ i (ω ∪ J) = SCClock.occ i J := by
    intro J
    unfold SCClock.occ
    have : i ∉ ω := fun h => hi (hωL h)
    simp [this]
  simp_rw [hocc, mul_one]
  change lam ^ ω.card * _ / _ / (lam ^ ω.card * SCClock.Zw G b₀ (T \ L) / _) = _
  field_simp

/-- Preimage counting: `K ↦ K ∖ A` is at most `2^{|A|}`-to-one. -/
lemma r7_sum_sdiff_le (𝒦 𝒥 : Finset (Finset V)) (A : Finset V) (F : Finset V → ℝ)
    (hmap : ∀ K ∈ 𝒦, K \ A ∈ 𝒥) (hF : ∀ J ∈ 𝒥, 0 ≤ F J) :
    ∑ K ∈ 𝒦, F (K \ A) ≤ 2 ^ A.card * ∑ J ∈ 𝒥, F J := by
  have hinj : ∀ K₁ ∈ 𝒦, ∀ K₂ ∈ 𝒦,
      (fun K => (K \ A, K ∩ A)) K₁ = (fun K => (K \ A, K ∩ A)) K₂ → K₁ = K₂ := by
    intro K₁ _ K₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter K₁ A, ← sdiff_union_inter K₂ A, h.1, h.2]
  calc ∑ K ∈ 𝒦, F (K \ A)
      = ∑ p ∈ 𝒦.image (fun K => (K \ A, K ∩ A)), F p.1 := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ 𝒥 ×ˢ A.powerset, F p.1 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨K, hK, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨hmap K hK, mem_powerset.2 inter_subset_right⟩
        · intro p hp _
          exact hF p.1 (mem_product.1 hp).1
    _ = 2 ^ A.card * ∑ J ∈ 𝒥, F J := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun J _ => ?_
        simp only [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- Summing the marginal indicator against `f` gives the expectation of `f ∘ piv`. -/
lemma r7_sum_hcE_ind (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V) {t : ℕ}
    (piv : Finset V → Fin t → Bool) (f : (Fin t → Bool) → ℝ) :
    ∑ I : Fin t → Bool, SCClock.hcE G b T (fun K => if piv K = I then 1 else 0) * f I =
      SCClock.hcE G b T (fun K => f (piv K)) := by
  unfold SCClock.hcE
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

/-- Occupancies lie in `[0, 1]`. -/
lemma r7_hcOcc_mem (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (z : V) : 0 ≤ SCClock.hcOcc G b T z ∧ SCClock.hcOcc G b T z ≤ 1 := by
  have hocc : ∀ J, 0 ≤ SCClock.occ z J ∧ SCClock.occ z J ≤ 1 := by
    intro J; unfold SCClock.occ; split_ifs <;> norm_num
  refine ⟨SCN10.hcE_nonneg hb fun J _ => (hocc J).1, ?_⟩
  have := SCN10.hcE_mono (G := G) hb (T := T) (f := SCClock.occ z) (f' := fun _ => 1)
    fun J _ => (hocc J).2
  rwa [SCClock.hcE_const hb] at this

end hc

/-! ## §4. Activities, labels and the per-configuration bias bound -/

section bias

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `0 ≤ rootAct(y) ≤ λ_c` for `y ∈ [0, 1]` (`SCArmsDefs.lean:87`). -/
lemma r7_rootAct_bd (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ SCArms.rootAct d y ∧ SCArms.rootAct d y ≤ lamc d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : 1 ≤ 1 + y / ((d : ℝ) - 1) := by
    have := div_nonneg h0 hd1.le
    linarith
  have hl := (lamc_pos hd).le
  have hnum0 : 0 ≤ lamc d * (1 - y) := mul_nonneg hl (by linarith)
  unfold SCArms.rootAct
  refine ⟨div_nonneg hnum0 (by linarith), ?_⟩
  calc lamc d * (1 - y) / (1 + y / ((d : ℝ) - 1)) ≤ lamc d * (1 - y) := div_le_self hnum0 hden
    _ ≤ lamc d := by nlinarith

lemma r7_rootAct_one : SCArms.rootAct d 1 = 0 := by unfold SCArms.rootAct; simp

lemma r7_rootAct_zero : SCArms.rootAct d 0 = lamc d := by unfold SCArms.rootAct; simp

/-- Auxiliary activities lie in `[0, λ_c]` (`SCChainDefs.lean:262`). -/
lemma r7_auxAct_bd (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (u : V → ℝ)
    (Y : Finset V) (hu : ∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u v ∧ u v ≤ 1)
    (v : V) : 0 ≤ auxAct P w u Y v ∧ auxAct P w u Y v ≤ lamc d := by
  have hl := (lamc_pos hd).le
  have hq0 := (qd_pos hd).le
  have hq1 := (qd_lt_one hd).le
  unfold auxAct
  split_ifs with h1 h2
  · exact ⟨mul_nonneg hl (pow_nonneg hq0 _), mul_le_of_le_one_right hl (pow_le_one₀ hq0 hq1)⟩
  · exact r7_rootAct_bd hd (hu v h2).1 (hu v h2).2
  · exact ⟨hl, le_rfl⟩

/-- The pivot spin sequence of `K` read at an index `k < t`. -/
lemma r7_boolSeq (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (K : Finset V) {k : ℕ}
    (hk : k < t) :
    AH.boolSeq (fun j : Fin t => decide (AH.pivAt P w j ∈ K)) k =
      if AH.pivAt P w ⟨k, hk⟩ ∈ K then 1 else 0 := by
  unfold AH.boolSeq
  rw [dif_pos hk]
  simp

/-- `∏_{X ∖ Y} ℓ_{u_i}(0) ≤ 2^{|X ∖ Y|}` for labels in `[0, 1]` (`SCChainDefs.lean:273`). -/
lemma r7_prod_ellR_le (hd : 2 ≤ d) (S : Finset V) (u : V → ℝ)
    (hu : ∀ v ∈ S, 0 ≤ u v ∧ u v ≤ 1) :
    0 ≤ ∏ i ∈ S, ellR d (u i) false ∧ ∏ i ∈ S, ellR d (u i) false ≤ 2 ^ S.card := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : ∀ i ∈ S, 0 ≤ ellR d (u i) false ∧ ellR d (u i) false ≤ 2 := by
    intro i hi
    obtain ⟨h0, h1⟩ := hu i hi
    unfold ellR SCSparse.xSpin
    simp only [Bool.false_eq_true, ite_false]
    have h2 : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg h0 (by positivity)
    have h3 : u i * (1 / ((d : ℝ) - 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    constructor <;> linarith
  refine ⟨prod_nonneg fun i hi => (hb i hi).1, ?_⟩
  rw [← prod_const]
  exact prod_le_prod₀ (fun i hi => (hb i hi).1) fun i hi => (hb i hi).2

/-- The `(P22)` exponent at configuration `J` (`SCChainDefs.lean:313`). -/
def r7Psum (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (J : Finset V) : ℝ :=
  ∑ a ∈ (SCGreen.barePath P w).toFinset, if a ∈ J then 0 else
    ∑ x ∈ (SCForest.exX P (SCGreen.barePath P w)).filter (fun x => P.GS.Adj a x),
      (condOccOn P.GS (fun _ => lamc d) P.S (SCGreen.barePath P w).toFinset
        (J ∩ (SCGreen.barePath P w).toFinset) x - pd d) ^ 2

/-- Regrouping a sum over sites by their (unoccupied) owners on the path (`chain.md:123`). -/
lemma r7_sum_le_owner (Yi Xs Ls Kp : Finset V) (own : V → V) (R : V → V → Prop)
    [DecidableRel R] (g : V → ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ i ∈ Yi, own i ∈ Ls ∧ own i ∉ Kp ∧ R (own i) i ∧ i ∈ Xs) :
    ∑ i ∈ Yi, g i ≤ ∑ a ∈ Ls, if a ∈ Kp then 0 else ∑ x ∈ Xs.filter (fun x => R a x), g x := by
  rw [← sum_fiberwise_of_maps_to (g := own) (t := Ls) fun i hi => (h i hi).1]
  refine sum_le_sum fun a _ => ?_
  split_ifs with haK
  · refine le_of_eq (sum_eq_zero fun i hi => ?_)
    obtain ⟨hi, hia⟩ := mem_filter.1 hi
    exact absurd (hia ▸ haK) (h i hi).2.1
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hg x
    intro i hi
    obtain ⟨hi, hia⟩ := mem_filter.1 hi
    obtain ⟨-, -, hR, hX⟩ := h i hi
    exact mem_filter.2 ⟨hX, hia ▸ hR⟩

open Classical in
/-- Per-configuration bound `D_I ≤ 2 Psum(K ∖ A) + 2 C (|X∖Y| + (d+1)|A|)` (`chain.md:123`). -/
lemma r7_D_le (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (Y : Finset V) (u : V → ℝ) {Clip : ℝ} (hClip : 0 ≤ Clip)
    (hlS : (SCGreen.barePath P w).toFinset ⊆ P.S)
    (hdep : (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (depSet P w))
    (hown : ∀ i ∈ SCInterp.ordRoots P w, ∃ hk : ownerIdxNat P w i < t,
      ownerAsg P w i = AH.pivAt P w ⟨ownerIdxNat P w i, hk⟩ ∧
      P.GS.Adj (ownerAsg P w i) i ∧
      ∀ v ∈ (SCGreen.barePath P w).toFinset, P.GS.Adj v i ↔ v = ownerAsg P w i)
    (hYO : Y ⊆ SCInterp.ordRoots P w)
    (hu : ∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u v ∧ u v ≤ 1)
    (hlip : ∀ b₀ b₁ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) → (∀ v, 0 ≤ b₁ v ∧ b₁ v ≤ lamc d) →
      (∀ v, v ∉ SCForest.exX P (SCGreen.barePath P w) → b₀ v = b₁ v) →
      ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
          |SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i -
            SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i| ≤
        Clip * (((SCForest.exX P (SCGreen.barePath P w)).filter (fun v => b₀ v ≠ b₁ v)).card : ℝ))
    {K : Finset V} (hK : K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w))) :
    activeBiasSum P w u Y (fun k => decide (AH.pivAt P w k ∈ K)) ≤
      2 * r7Psum P w (K \ r7A P w Y) +
        2 * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
          ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ))) := by
  have hl := (lamc_pos hd)
  have huniq : ∀ i ∈ SCInterp.ordRoots P w, ∀ v ∈ (SCGreen.barePath P w).toFinset,
      P.GS.Adj v i ↔ v = ownerAsg P w i := fun i hi => (hown i hi).2.2.2
  have hK' := r7_indep P w hw Y hdep huniq hK
  have hYX : Y ⊆ SCForest.exX P (SCGreen.barePath P w) :=
    hYO.trans (SCInterp.ordRoots_subset P w)
  have hXl : ∀ x ∈ SCForest.exX P (SCGreen.barePath P w),
      x ∉ (SCGreen.barePath P w).toFinset ∧ x ∈ P.S := by
    intro x hx
    obtain ⟨hxl, v, -, hvx⟩ := (mem_filter.1 hx).2
    exact ⟨hxl, hvx.2.2⟩
  have hownl : ∀ i ∈ Y, ownerAsg P w i ∈ (SCGreen.barePath P w).toFinset := by
    intro i hi
    obtain ⟨hk, hoa, -⟩ := hown i (hYO hi)
    rw [hdep, hoa]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  -- the two activity vectors
  set X := SCForest.exX P (SCGreen.barePath P w) with hX
  set A := r7A P w Y with hA
  set ω := (K \ A) ∩ (SCGreen.barePath P w).toFinset with hω
  set yI := chainY d u Y (ownerIdxNat P w) (fun _ => 1) (fun k => decide (AH.pivAt P w k ∈ K))
    with hyI
  set b₁ : V → ℝ := SCArms.extAct d X yI with hb₁
  set b₀ : V → ℝ := fun v => if v ∈ X ∧ ∃ a ∈ ω, P.GS.Adj a v then 0 else lamc d with hb₀
  have hyIY : ∀ i (hi : i ∈ Y), yI i =
      if AH.pivAt P w ⟨ownerIdxNat P w i, (hown i (hYO hi)).1⟩ ∈ K then 1 else 0 := by
    intro i hi
    rw [hyI]
    unfold chainY
    rw [if_pos hi, r7_boolSeq P w K (hown i (hYO hi)).1]
    ring
  have hb₁bd : ∀ v, 0 ≤ b₁ v ∧ b₁ v ≤ lamc d := by
    intro v
    rw [hb₁]
    unfold SCArms.extAct
    split_ifs with hvX
    · by_cases hvY : v ∈ Y
      · rw [hyIY v hvY]
        split_ifs
        · rw [r7_rootAct_one]; exact ⟨le_rfl, hl.le⟩
        · rw [r7_rootAct_zero]; exact ⟨hl.le, le_rfl⟩
      · have hv := hu v (mem_sdiff.2 ⟨hvX, hvY⟩)
        have : yI v = u v := by rw [hyI]; unfold chainY; rw [if_neg hvY]
        rw [this]
        exact r7_rootAct_bd hd hv.1 hv.2
    · exact ⟨hl.le, le_rfl⟩
  have hb₀bd : ∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d := by
    intro v
    rw [hb₀]
    dsimp only
    split_ifs
    · exact ⟨le_rfl, hl.le⟩
    · exact ⟨hl.le, le_rfl⟩
  have hb₀X : ∀ v, v ∉ X → b₀ v = b₁ v := by
    intro v hv
    rw [hb₀, hb₁]
    dsimp only
    rw [if_neg (fun h => hv h.1)]
    unfold SCArms.extAct
    rw [if_neg hv]
  -- mismatches only at `X ∖ Y` and at roots owned by `A`
  have hmis1 : ∀ v ∈ Y, b₀ v ≠ b₁ v → ownerAsg P w v ∈ A := by
    intro v hv hne
    by_contra hvA
    apply hne
    obtain ⟨hk, hoa, hadj, hun⟩ := hown v (hYO hv)
    have hvX : v ∈ X := hYX hv
    have hiff : (∃ a ∈ ω, P.GS.Adj a v) ↔ ownerAsg P w v ∈ K := by
      constructor
      · rintro ⟨a, ha, hav⟩
        have ha' := mem_inter.1 ha
        have := (hun a ha'.2).1 hav
        rw [← this]
        exact (mem_sdiff.1 ha'.1).1
      · intro hK
        exact ⟨ownerAsg P w v, mem_inter.2 ⟨mem_sdiff.2 ⟨hK, hvA⟩, hownl v hv⟩, hadj⟩
    rw [hb₀, hb₁]
    dsimp only
    unfold SCArms.extAct
    rw [if_pos hvX, hyIY v hv, ← hoa]
    by_cases hoK : ownerAsg P w v ∈ K
    · rw [if_pos ⟨hvX, hiff.2 hoK⟩, if_pos hoK, r7_rootAct_one]
    · rw [if_neg (fun h => hoK (hiff.1 h.2)), if_neg hoK, r7_rootAct_zero]
  have hmis : ((X.filter (fun v => b₀ v ≠ b₁ v)).card : ℝ) ≤
      ((X \ Y).card : ℝ) + ((d : ℝ) + 1) * (A.card : ℝ) := by
    have hsub : X.filter (fun v => b₀ v ≠ b₁ v) ⊆
        (X \ Y) ∪ A.biUnion (fun a => P.GS.neighborFinset a) := by
      intro v hv
      obtain ⟨hvX, hne⟩ := mem_filter.1 hv
      by_cases hvY : v ∈ Y
      · refine mem_union_right _ (mem_biUnion.2 ⟨ownerAsg P w v, hmis1 v hvY hne, ?_⟩)
        rw [SimpleGraph.mem_neighborFinset]
        exact (hown v (hYO hvY)).2.2.1
      · exact mem_union_left _ (mem_sdiff.2 ⟨hvX, hvY⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (A.biUnion (fun a => P.GS.neighborFinset a)).card ≤ A.card * (d + 1) := by
      refine card_biUnion_le.trans ?_
      calc ∑ a ∈ A, (P.GS.neighborFinset a).card ≤ ∑ _a ∈ A, (d + 1) :=
            sum_le_sum fun a _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le a
        _ = A.card * (d + 1) := by rw [sum_const, smul_eq_mul]
    have h3 : (X.filter (fun v => b₀ v ≠ b₁ v)).card ≤ (X \ Y).card + A.card * (d + 1) := by
      omega
    have h4 : ((X.filter (fun v => b₀ v ≠ b₁ v)).card : ℝ) ≤
        ((X \ Y).card : ℝ) + (A.card : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h3
    linarith
  -- Markov identity on retained roots
  have hωind : IsIndep P.GS ω := by
    have := (SCClock.mem_indepSets.1 hK').2
    exact fun x hx y hy => this x (mem_inter.1 hx).1 y (mem_inter.1 hy).1
  have hmarkov : ∀ i ∈ X, SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i =
      condOccOn P.GS (fun _ => lamc d) P.S (SCGreen.barePath P w).toFinset ω i := by
    intro i hi
    have := r7_condOccOn_eq P.GS hl hlS inter_subset_right hωind b₀ (fun v => (hb₀bd v).1)
      (fun v hv => by
        rw [hb₀]
        dsimp only
        have hvl := (mem_sdiff.1 hv).2
        by_cases h : ∃ a ∈ ω, P.GS.Adj a v
        · have hvX : v ∈ X := by
            obtain ⟨a, ha, hav⟩ := h
            exact mem_filter.2 ⟨mem_univ _, hvl, a, (mem_inter.1 ha).2, hav⟩
          rw [if_pos h, if_pos ⟨hvX, h⟩]
        · rw [if_neg h, if_neg fun h' => h h'.2])
      (hXl i hi).1
    rw [this]
    rfl
  -- assemble
  have hocc1 : ∀ i, 0 ≤ SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i ∧
      SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i ≤ 1 :=
    r7_hcOcc_mem P.GS (fun v => (hb₁bd v).1) _
  have hocc0 : ∀ i, 0 ≤ SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i ∧
      SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i ≤ 1 :=
    r7_hcOcc_mem P.GS (fun v => (hb₀bd v).1) _
  have hYI : activeY Y (ownerIdxNat P w) (fun k => decide (AH.pivAt P w k ∈ K)) ⊆ X :=
    (filter_subset _ _).trans hYX
  unfold activeBiasSum
  dsimp only
  rw [← hX, ← hyI, ← hb₁]
  set Yi := activeY Y (ownerIdxNat P w) (fun k => decide (AH.pivAt P w k ∈ K)) with hYi
  set h₁ := fun i => SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i with hh₁
  set h₀ := fun i => SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i with hh₀
  have hpt : ∀ i ∈ Yi, (h₁ i - pd d) ^ 2 ≤ 2 * (h₀ i - pd d) ^ 2 + 2 * |h₁ i - h₀ i| := by
    intro i _
    have hab : |h₁ i - h₀ i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hocc1 i).1, (hocc1 i).2, (hocc0 i).1, (hocc0 i).2]
    have hsq : (h₁ i - h₀ i) ^ 2 ≤ |h₁ i - h₀ i| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (h₁ i - h₀ i)]
    nlinarith [sq_nonneg (h₁ i - h₀ i - (h₀ i - pd d))]
  have hsum1 : ∑ i ∈ Yi, |h₁ i - h₀ i| ≤
      Clip * (((X \ Y).card : ℝ) + ((d : ℝ) + 1) * (A.card : ℝ)) := by
    calc ∑ i ∈ Yi, |h₁ i - h₀ i| ≤ ∑ i ∈ X, |h₁ i - h₀ i| :=
          sum_le_sum_of_subset_of_nonneg hYI fun _ _ _ => abs_nonneg _
      _ ≤ Clip * ((X.filter (fun v => b₀ v ≠ b₁ v)).card : ℝ) := hlip b₀ b₁ hb₀bd hb₁bd hb₀X
      _ ≤ Clip * (((X \ Y).card : ℝ) + ((d : ℝ) + 1) * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hmis hClip
  have hsum0 : ∑ i ∈ Yi, (h₀ i - pd d) ^ 2 ≤ r7Psum P w (K \ A) := by
    have heq : ∑ i ∈ Yi, (h₀ i - pd d) ^ 2 = ∑ i ∈ Yi,
        (condOccOn P.GS (fun _ => lamc d) P.S (SCGreen.barePath P w).toFinset ω i - pd d) ^ 2 :=
      sum_congr rfl fun i hi => by rw [hh₀]; dsimp only; rw [hmarkov i (hYI hi)]
    rw [heq]
    unfold r7Psum
    refine r7_sum_le_owner Yi X _ (K \ A) (ownerAsg P w) (fun a x => P.GS.Adj a x) _
      (fun _ => sq_nonneg _) ?_
    intro i hi
    obtain ⟨hiY, hi0⟩ := mem_filter.1 hi
    obtain ⟨hk, hoa, hadj, -⟩ := hown i (hYO hiY)
    refine ⟨hownl i hiY, ?_, hadj, hYX hiY⟩
    intro hoK
    rw [r7_boolSeq P w K hk, ← hoa, if_pos (mem_sdiff.1 hoK).1] at hi0
    norm_num at hi0
  calc ∑ i ∈ Yi, (h₁ i - pd d) ^ 2
      ≤ ∑ i ∈ Yi, (2 * (h₀ i - pd d) ^ 2 + 2 * |h₁ i - h₀ i|) := sum_le_sum hpt
    _ = 2 * ∑ i ∈ Yi, (h₀ i - pd d) ^ 2 + 2 * ∑ i ∈ Yi, |h₁ i - h₀ i| := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by linarith

end bias

/-! ## §5. Assembly -/

section assembly

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `𝒴 ≥ 0` (restated from `CompT4Lemmas.lean:343`). -/
lemma r7_biasCharge_nonneg (P : DirectedProblem V d) {t : ℕ} (w : Word d t) :
    0 ≤ AH.biasCharge P t w := by
  unfold AH.biasCharge
  refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
  split
  · exact AH.vertexCost_nonneg P _
  · exact le_rfl

/-- Independent sets of `G[S]` and of `G` inside `S` agree (restated from `SCStaticN_y3.lean:174`). -/
lemma r7_indepSets_GS (P : DirectedProblem V d) : indepSets P.GS P.S = indepSets P.G P.S := by
  ext I
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨hS, hI⟩ => ⟨hS, fun x hx y hy hadj => hI x hx y hy ⟨hadj, hS hx, hS hy⟩⟩,
    fun ⟨hS, hI⟩ => ⟨hS, fun x hx y hy hadj => hI x hx y hy hadj.1⟩⟩

lemma r7_Z_eq (P : DirectedProblem V d) (lam : ℝ) :
    SCClock.Zw P.GS (fun _ => lam) P.S = CritFPTAS.Z P.G lam P.S := by
  rw [SCClock.Zw_const]
  unfold CritFPTAS.Z
  rw [r7_indepSets_GS]

lemma r7_wpre_self {N : ℕ} (w : Word d N) : SCGreen.wpre w N le_rfl = w := by
  funext i
  unfold SCGreen.wpre
  congr 1
  ext
  simp

/-- No ordinary roots before the first departure. -/
lemma r7_ordRoots_zero (P : DirectedProblem V d) (w : Word d 0) : SCInterp.ordRoots P w = ∅ := by
  unfold SCInterp.ordRoots SCInterp.addrCount
  ext i
  simp

/-- The active pivot marginal is a probability vector (`SCChainDefs.lean:185`). -/
lemma r7_sum_activeLawI (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ)
    (Y D : Finset V) (kFun : V → ℕ) (t : ℕ) (hN : auxN H X d u Y D kFun t ≠ 0) :
    ∑ I : Fin t → Bool, activeLawI H X d u Y D kFun t I = 1 := by
  unfold activeLawI
  rw [← sum_div, div_eq_one_iff_eq hN]
  unfold auxN nuExp Jval statExp
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun I _ => ?_
  ring

lemma r7_hcE_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) {f : Finset V → ℝ} (hf : ∀ J, 0 < f J) :
    0 < SCClock.hcE G b T f := by
  unfold SCClock.hcE
  refine div_pos ?_ (SCClock.Zw_pos hb T)
  refine sum_pos' (fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v) (hf J).le)
    ⟨∅, SCClock.empty_mem_indepSets T, ?_⟩
  simp [hf]

lemma r7_pow_eq_exp {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx n)]

open Classical in
/-- The active expectation as an auxiliary hard-core expectation (`H_aux` marginal identity). -/
lemma r7_activeExpI_eq (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (Y : Finset V)
    (u : V → ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] (X D : Finset V)
    (f : (Fin t → Bool) → ℝ)
    (hlaw : ∀ I : Fin t → Bool, activeLawI H X d u Y D (ownerIdxNat P w) t I =
      SCClock.hcE (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
        (fun K => if ∀ k : Fin t, decide (AH.pivAt P w k ∈ K) = I k then 1 else 0)) :
    activeExpI H X d u Y D (ownerIdxNat P w) t f =
      SCClock.hcE (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
        (fun K => f (fun k => decide (AH.pivAt P w k ∈ K))) := by
  unfold activeExpI
  rw [← r7_sum_hcE_ind (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
    (fun K k => decide (AH.pivAt P w k ∈ K)) f]
  refine sum_congr rfl fun I _ => ?_
  rw [hlaw I]
  congr 2
  funext K
  by_cases h : ∀ k : Fin t, decide (AH.pivAt P w k ∈ K) = I k
  · rw [if_pos h, if_pos (funext h)]
  · rw [if_neg h, if_neg (fun h' => h fun k => congrFun h' k)]

open Classical in
/-- Numerator bound (`chain.md:123`): vacate `A`, count preimages, compare activities. -/
lemma r7_E_le (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (Y : Finset V) (u : V → ℝ) {c Clip : ℝ} (hc : 0 < c) (hClip : 0 ≤ Clip)
    (hlS : (SCGreen.barePath P w).toFinset ⊆ P.S)
    (hdep : (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (depSet P w))
    (hown : ∀ i ∈ SCInterp.ordRoots P w, ∃ hk : ownerIdxNat P w i < t,
      ownerAsg P w i = AH.pivAt P w ⟨ownerIdxNat P w i, hk⟩ ∧
      P.GS.Adj (ownerAsg P w i) i ∧
      ∀ v ∈ (SCGreen.barePath P w).toFinset, P.GS.Adj v i ↔ v = ownerAsg P w i)
    (hYO : Y ⊆ SCInterp.ordRoots P w)
    (hu : ∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u v ∧ u v ≤ 1)
    (hlip : ∀ b₀ b₁ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) → (∀ v, 0 ≤ b₁ v ∧ b₁ v ≤ lamc d) →
      (∀ v, v ∉ SCForest.exX P (SCGreen.barePath P w) → b₀ v = b₁ v) →
      ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
          |SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i -
            SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i| ≤
        Clip * (((SCForest.exX P (SCGreen.barePath P w)).filter (fun v => b₀ v ≠ b₁ v)).card : ℝ))
    (H : SimpleGraph V) [DecidableRel H.Adj] (X' D : Finset V)
    (hlaw : ∀ I : Fin t → Bool, activeLawI H X' d u Y D (ownerIdxNat P w) t I =
      SCClock.hcE (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
        (fun K => if ∀ k : Fin t, decide (AH.pivAt P w k ∈ K) = I k then 1 else 0)) :
    activeExpI H X' d u Y D (ownerIdxNat P w) t
        (fun I => Real.exp (c / 2 * activeBiasSum P w u Y I)) ≤
      (2 * max 1 (lamc d)) ^ (r7A P w Y).card *
        Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
          ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ)))) *
        (SCClock.hcE P.GS (fun _ => lamc d) P.S (fun J => Real.exp (c * r7Psum P w J)) *
          SCClock.Zw P.GS (fun _ => lamc d) P.S) /
        SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w)) := by
  have hl := lamc_pos hd
  have hM1 : (1 : ℝ) ≤ max 1 (lamc d) := le_max_left _ _
  have hlM : lamc d ≤ max 1 (lamc d) := le_max_right _ _
  have hauxbd := r7_auxAct_bd hd P w u Y hu
  have hZa := SCClock.Zw_pos (G := auxG P w Y) (fun v => (hauxbd v).1)
    (P.S.erase (SCInterp.termV P w))
  have hZGS := SCClock.Zw_pos (G := P.GS) (fun _ => hl.le) P.S
  have huniq : ∀ i ∈ SCInterp.ordRoots P w, ∀ v ∈ (SCGreen.barePath P w).toFinset,
      P.GS.Adj v i ↔ v = ownerAsg P w i := fun i hi => (hown i hi).2.2.2
  have hGS : SCClock.hcE P.GS (fun _ => lamc d) P.S (fun J => Real.exp (c * r7Psum P w J)) *
      SCClock.Zw P.GS (fun _ => lamc d) P.S =
      ∑ J ∈ indepSets P.GS P.S, (∏ _v ∈ J, lamc d) * Real.exp (c * r7Psum P w J) := by
    unfold SCClock.hcE
    exact div_mul_cancel₀ _ hZGS.ne'
  rw [r7_activeExpI_eq P w Y u H X' D _ hlaw, hGS]
  unfold SCClock.hcE
  refine div_le_div_of_nonneg_right ?_ hZa.le
  have hK1 : ∀ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
      (∏ v ∈ K, auxAct P w u Y v) ≤
        max 1 (lamc d) ^ (r7A P w Y).card * ∏ _v ∈ K \ r7A P w Y, lamc d := by
    intro K _
    calc ∏ v ∈ K, auxAct P w u Y v ≤ ∏ _v ∈ K, lamc d :=
          prod_le_prod₀ (fun v _ => (hauxbd v).1) (fun v _ => (hauxbd v).2)
      _ = lamc d ^ (K \ r7A P w Y).card * lamc d ^ (K ∩ r7A P w Y).card := by
          rw [prod_const, ← pow_add, card_sdiff_add_card_inter]
      _ ≤ lamc d ^ (K \ r7A P w Y).card * max 1 (lamc d) ^ (r7A P w Y).card := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl.le _)
          calc lamc d ^ (K ∩ r7A P w Y).card ≤ max 1 (lamc d) ^ (K ∩ r7A P w Y).card :=
                pow_le_pow_left₀ hl.le hlM _
            _ ≤ max 1 (lamc d) ^ (r7A P w Y).card :=
                pow_le_pow_right₀ hM1 (card_le_card inter_subset_right)
      _ = max 1 (lamc d) ^ (r7A P w Y).card * ∏ _v ∈ K \ r7A P w Y, lamc d := by
          rw [prod_const]; ring
  have hK2 : ∀ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
      Real.exp (c / 2 * activeBiasSum P w u Y (fun k => decide (AH.pivAt P w k ∈ K))) ≤
        Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
          ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ)))) *
          Real.exp (c * r7Psum P w (K \ r7A P w Y)) := by
    intro K hK
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h := r7_D_le hd P w hw Y u hClip hlS hdep hown hYO hu hlip hK
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ c / 2)
    linarith
  have hMexp : 0 ≤ max 1 (lamc d) ^ (r7A P w Y).card *
      Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
        ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ)))) :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  calc ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
        (∏ v ∈ K, auxAct P w u Y v) *
          Real.exp (c / 2 * activeBiasSum P w u Y (fun k => decide (AH.pivAt P w k ∈ K)))
      ≤ ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
          (max 1 (lamc d) ^ (r7A P w Y).card *
            Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
              ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ))))) *
          ((∏ _v ∈ K \ r7A P w Y, lamc d) * Real.exp (c * r7Psum P w (K \ r7A P w Y))) := by
        refine sum_le_sum fun K hK => ?_
        calc (∏ v ∈ K, auxAct P w u Y v) *
              Real.exp (c / 2 * activeBiasSum P w u Y (fun k => decide (AH.pivAt P w k ∈ K)))
            ≤ (max 1 (lamc d) ^ (r7A P w Y).card * ∏ _v ∈ K \ r7A P w Y, lamc d) *
              (Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
                ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ)))) *
                Real.exp (c * r7Psum P w (K \ r7A P w Y))) :=
              mul_le_mul (hK1 K hK) (hK2 K hK) (Real.exp_pos _).le
                (mul_nonneg (pow_nonneg (by linarith) _) (prod_nonneg fun _ _ => hl.le))
          _ = _ := by ring
    _ = (max 1 (lamc d) ^ (r7A P w Y).card *
            Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
              ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ))))) *
          ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
            ((∏ _v ∈ K \ r7A P w Y, lamc d) * Real.exp (c * r7Psum P w (K \ r7A P w Y))) := by
        rw [mul_sum]
    _ ≤ (max 1 (lamc d) ^ (r7A P w Y).card *
            Real.exp (c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ) +
              ((d : ℝ) + 1) * ((r7A P w Y).card : ℝ))))) *
          (2 ^ (r7A P w Y).card * ∑ J ∈ indepSets P.GS P.S,
            (∏ _v ∈ J, lamc d) * Real.exp (c * r7Psum P w J)) := by
        refine mul_le_mul_of_nonneg_left ?_ hMexp
        exact r7_sum_sdiff_le _ _ (r7A P w Y)
          (fun J => (∏ _v ∈ J, lamc d) * Real.exp (c * r7Psum P w J))
          (fun K hK => r7_indep P w hw Y hdep huniq hK)
          (fun J _ => mul_nonneg (prod_nonneg fun _ _ => hl.le) (Real.exp_pos _).le)
    _ = _ := by rw [mul_pow]; ring

/-- Final constant bookkeeping (`P16`: constants chosen before the inputs). -/
lemma r7_arith {d : ℕ} {Aa XY bS Z pB Yb M c Clip C Cb : ℝ} (hA0 : 0 ≤ Aa) (hAb : Aa ≤ bS)
    (hXYb : XY ≤ bS) (hZ : 1 ≤ Z) (hpB : pB ≤ Yb + ((d : ℝ) + 2)) (hY : 0 ≤ Yb)
    (hM : 1 ≤ M) (hc : 0 < c) (hClip : 0 ≤ Clip) (hC : 0 ≤ C) (hCb : 0 ≤ Cb) :
    Aa * Real.log (2 * M) + c * (Clip * (XY + ((d : ℝ) + 1) * Aa)) + C * (Z + pB) + Cb * bS +
        XY * Real.log 2 ≤
      (Real.log (2 * M) + c * Clip * ((d : ℝ) + 2) + Cb + Real.log 2 + C * ((d : ℝ) + 3)) *
        (Z + bS + Yb) := by
  have hL2M : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbS : 0 ≤ bS := hA0.trans hAb
  have hcC : 0 ≤ c * Clip := mul_nonneg hc.le hClip
  have h1 : Aa * Real.log (2 * M) ≤ bS * Real.log (2 * M) := mul_le_mul_of_nonneg_right hAb hL2M
  have h2 : c * (Clip * (XY + ((d : ℝ) + 1) * Aa)) ≤ c * Clip * (((d : ℝ) + 2) * bS) := by
    have h : XY + ((d : ℝ) + 1) * Aa ≤ ((d : ℝ) + 2) * bS := by nlinarith
    calc c * (Clip * (XY + ((d : ℝ) + 1) * Aa)) = c * Clip * (XY + ((d : ℝ) + 1) * Aa) := by ring
      _ ≤ c * Clip * (((d : ℝ) + 2) * bS) := mul_le_mul_of_nonneg_left h hcC
  have h3 : XY * Real.log 2 ≤ bS * Real.log 2 := mul_le_mul_of_nonneg_right hXYb hL2
  have h4 : C * (Z + pB) ≤ C * (((d : ℝ) + 3) * Z + Yb) := by
    have h : Z + pB ≤ ((d : ℝ) + 3) * Z + Yb := by nlinarith
    exact mul_le_mul_of_nonneg_left h hC
  have h5 : 0 ≤ (Real.log (2 * M) + c * Clip * ((d : ℝ) + 2) + Cb + Real.log 2) * Z := by
    have := mul_nonneg hcC (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)
    exact mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ C * ((d : ℝ) + 3) * bS := mul_nonneg (mul_nonneg hC (by linarith)) hbS
  have h7 : 0 ≤ (Real.log (2 * M) + c * Clip * ((d : ℝ) + 2) + Cb + Real.log 2 +
      C * ((d : ℝ) + 2)) * Yb := by
    have := mul_nonneg hcC (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)
    have := mul_nonneg hC (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)
    exact mul_nonneg (by linarith) hY
  nlinarith [h1, h2, h3, h4, h5, h6, h7]

end assembly

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 16 (`proof/chain.md:119–128`): `(R7)` active-bias exponential moment from `(P22)`. -/
theorem r7_active_bias_proof (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_aux : AuxGraphIdStmt d) (H_lip : OccLipCovsumStmt d) (H_P22 : P22Stmt d) :
    R7ActiveBiasStmt d := by
  classical
  obtain ⟨c, C, c₁, C₁, hc, hC, hc₁, hP22⟩ := H_P22
  obtain ⟨Clip, hClip, hlipV⟩ := H_lip
  intro a ha
  obtain ⟨Cb, hCb, hauxa⟩ := H_aux a ha
  obtain ⟨CH, -, hauxV⟩ := hauxa a ha le_rfl
  have hM1 : (1 : ℝ) ≤ max 1 (lamc d) := le_max_left _ _
  have hL2M : 0 ≤ Real.log (2 * max 1 (lamc d)) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC7 : 0 ≤ Real.log (2 * max 1 (lamc d)) + c * Clip * ((d : ℝ) + 2) + Cb + Real.log 2 +
      C * ((d : ℝ) + 3) := by
    have := mul_nonneg (mul_nonneg hc.le hClip) (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)
    have := mul_nonneg hC (by linarith : (0 : ℝ) ≤ (d : ℝ) + 3)
    linarith
  refine ⟨c / 2, _, c₁, C₁, half_pos hc, hC7, hc₁, ?_⟩
  intro V _ _ P n hS hV t
  obtain ⟨Z, hZ, hZb⟩ := hP22 V P n hS hV t
  refine ⟨Z, hZ, ?_⟩
  intro w hlive par L m hbfs
  dsimp only
  intro u hu
  have hbl : P.bareLiveP t w := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    show (P.bareRun w).isSome = true
    rw [hbs]; rfl
  obtain ⟨-, -, hdep, -, -, hown, -, -, -, hpb⟩ := H_own V P w hbl
  obtain ⟨hpb1, hpb2⟩ := hpb hlive
  obtain ⟨hYO, -, -, -, -⟩ := H_ret V P w par m L a u
  obtain ⟨hNpos, -, hT1, -⟩ := hauxV V P w hbl par L m hbfs u hu
  have hu1 : ∀ v ∈ SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m,
      0 ≤ u v ∧ u v ≤ 1 := fun v hv => ⟨(hu.2 v hv).1, by linarith [(hu.2 v hv).2]⟩
  have hlS : (SCGreen.barePath P w).toFinset ⊆ P.S := by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hbl
    obtain ⟨-, -, -, hvis, -, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
    have hsub := (P.bdc_inv w bs hbs).2
    intro x hx
    exact hsub ((hvis x).2 (List.mem_toFinset.1 hx))
  have hbS0 : 0 ≤ bStar P w par m := by unfold bStar; positivity
  have hbias0 := r7_biasCharge_nonneg P w
  have hZ1 : 1 ≤ Z w := hZ.1 w
  have hRHS0 : 0 ≤ (Real.log (2 * max 1 (lamc d)) + c * Clip * ((d : ℝ) + 2) + Cb +
      Real.log 2 + C * ((d : ℝ) + 3)) * (Z w + bStar P w par m + AH.biasCharge P t w) :=
    mul_nonneg hC7 (by linarith)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hO : SCInterp.ordRoots P w = ∅ := r7_ordRoots_zero P w
    have hY0 : retainRoots P w par m = ∅ := by
      apply subset_empty.1
      rw [← hO]
      exact filter_subset _ _
    have hD0 : ∀ I, activeBiasSum P w u (retainRoots P w par m) I = 0 := by
      intro I
      unfold activeBiasSum activeY
      rw [hY0]
      simp
    unfold activeExpI
    simp_rw [hD0, mul_zero, Real.exp_zero, mul_one]
    rw [r7_sum_activeLawI _ _ _ _ _ _ _ hNpos.ne', Real.log_one]
    exact hRHS0
  · obtain ⟨-, hlo, -, hlaw⟩ := hT1 ht
    have hlip : ∀ b₀ b₁ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
        (∀ v, 0 ≤ b₁ v ∧ b₁ v ≤ lamc d) →
        (∀ v, v ∉ SCForest.exX P (SCGreen.barePath P w) → b₀ v = b₁ v) →
        ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
            |SCClock.hcOcc P.GS b₁ (SCClkRows.extV P (SCGreen.barePath P w)) i -
              SCClock.hcOcc P.GS b₀ (SCClkRows.extV P (SCGreen.barePath P w)) i| ≤
          Clip * (((SCForest.exX P (SCGreen.barePath P w)).filter
            (fun v => b₀ v ≠ b₁ v)).card : ℝ) :=
      fun b₀ b₁ h0 h1 hX => hlipV V P w hbl (SCClkRows.extV P (SCGreen.barePath P w)) b₀ b₁
        subset_rfl h0 h1 hX
    have hE := r7_E_le hd P w hbl (retainRoots P w par m) u hc hClip hlS hdep hown
      (filter_subset _ _) hu1 hlip _ _ _ hlaw
    have hauxbd := r7_auxAct_bd hd P w u (retainRoots P w par m) hu1
    have hEpos : 0 < activeExpI (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) d u (retainRoots P w par m)
        (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) par L) (ownerIdxNat P w) t
        (fun I => Real.exp (c / 2 * activeBiasSum P w u (retainRoots P w par m) I)) := by
      rw [r7_activeExpI_eq P w _ u _ _ _ _ hlaw]
      exact r7_hcE_pos _ (fun v => (hauxbd v).1) _ (fun _ => Real.exp_pos _)
    have h22 : SCClock.hcE P.GS (fun _ => lamc d) P.S (fun J => Real.exp (c * r7Psum P w J)) ≤
        Real.exp (C * (Z w + pathBias P (SCGreen.barePath P w))) := by
      have h := hZb w t le_rfl (by rw [r7_wpre_self]; exact hbl)
      rw [r7_wpre_self] at h
      exact h
    have hl := lamc_pos hd
    have hZaux := SCClock.Zw_pos (G := auxG P w (retainRoots P w par m)) (fun v => (hauxbd v).1)
      (P.S.erase (SCInterp.termV P w))
    have hZGS := SCClock.Zw_pos (G := P.GS) (fun _ => hl.le) P.S
    have hZeq := r7_Z_eq P (lamc d)
    have hZG : 0 < CritFPTAS.Z P.G (lamc d) P.S := by rw [← hZeq]; exact hZGS
    have hlo' : CritFPTAS.Z P.G (lamc d) P.S ≤
        Real.exp (Cb * bStar P w par m) * Za P w u (retainRoots P w par m) := by
      have h1 := (le_div_iff₀ hZG).1 hlo
      calc CritFPTAS.Z P.G (lamc d) P.S =
            Real.exp (Cb * bStar P w par m) *
              (Real.exp (-(Cb * bStar P w par m)) * CritFPTAS.Z P.G (lamc d) P.S) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hprod := r7_prod_ellR_le hd _ u hu1
    have hZa_le : Za P w u (retainRoots P w par m) ≤
        2 ^ (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card *
          SCClock.Zw (auxG P w (retainRoots P w par m)) (auxAct P w u (retainRoots P w par m))
            (P.S.erase (SCInterp.termV P w)) := by
      unfold Za
      exact mul_le_mul_of_nonneg_right hprod.2 hZaux.le
    have hratio : SCClock.hcE P.GS (fun _ => lamc d) P.S (fun J => Real.exp (c * r7Psum P w J)) *
          SCClock.Zw P.GS (fun _ => lamc d) P.S /
          SCClock.Zw (auxG P w (retainRoots P w par m)) (auxAct P w u (retainRoots P w par m))
            (P.S.erase (SCInterp.termV P w)) ≤
        Real.exp (C * (Z w + pathBias P (SCGreen.barePath P w))) *
          (Real.exp (Cb * bStar P w par m) *
            2 ^ (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card) := by
      rw [div_le_iff₀ hZaux]
      have hZb' : SCClock.Zw P.GS (fun _ => lamc d) P.S ≤
          Real.exp (Cb * bStar P w par m) *
            2 ^ (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card *
            SCClock.Zw (auxG P w (retainRoots P w par m)) (auxAct P w u (retainRoots P w par m))
              (P.S.erase (SCInterp.termV P w)) := by
        rw [hZeq]
        calc CritFPTAS.Z P.G (lamc d) P.S ≤
              Real.exp (Cb * bStar P w par m) * Za P w u (retainRoots P w par m) := hlo'
          _ ≤ _ := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hZa_le (Real.exp_pos _).le
      calc _ ≤ Real.exp (C * (Z w + pathBias P (SCGreen.barePath P w))) *
            (Real.exp (Cb * bStar P w par m) *
              2 ^ (SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card *
              SCClock.Zw (auxG P w (retainRoots P w par m)) (auxAct P w u (retainRoots P w par m))
                (P.S.erase (SCInterp.termV P w))) :=
            mul_le_mul h22 hZb' hZGS.le (Real.exp_pos _).le
        _ = _ := by ring
    have hEb : activeExpI (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) d u (retainRoots P w par m)
        (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) par L) (ownerIdxNat P w) t
        (fun I => Real.exp (c / 2 * activeBiasSum P w u (retainRoots P w par m) I)) ≤
        Real.exp (((r7A P w (retainRoots P w par m)).card : ℝ) *
            Real.log (2 * max 1 (lamc d)) +
          c * (Clip * (((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) +
            ((d : ℝ) + 1) * ((r7A P w (retainRoots P w par m)).card : ℝ))) +
          C * (Z w + pathBias P (SCGreen.barePath P w)) + Cb * bStar P w par m +
          ((SCForest.exX P (SCGreen.barePath P w) \ retainRoots P w par m).card : ℝ) *
            Real.log 2) := by
      refine hE.trans ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)).trans (le_of_eq ?_)
      rw [r7_pow_eq_exp (by linarith : (0 : ℝ) < 2 * max 1 (lamc d)),
        r7_pow_eq_exp (by norm_num : (0 : ℝ) < 2)]
      simp only [← Real.exp_add]
      congr 1
      ring
    refine ((Real.log_le_iff_le_exp hEpos).2 hEb).trans ?_
    exact r7_arith (Nat.cast_nonneg _) (r7_card_A P w par m) (r7_card_sdiff P w par m) hZ1
      (by rw [hpb1]; linarith) hbias0 hM1 hc hClip hC hCb

end N
end SCChain
end CritFPTAS
