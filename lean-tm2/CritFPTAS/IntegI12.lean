import CritFPTAS.IntegVector

/-!
# (I12): the exponential intersection moment of the walk's departure vectors — proof

Source: `proof/integration.md` §2, first paragraph ("the laws have mass at most one: after summing
over the compatible orders, the mass of each simple slot path is at most `d^{-|P|}`").

This file proves `CritFPTAS.intersection_exp_moment` (stated in `IntegVector.lean`) as
`intersection_exp_moment_proof`, with the same statement, by transporting Theorem (1) of
`intersection.md` (`CritFPTAS.IntersectionBound.theorem1_subfamily`, proved unconditionally) to
the ordered deletion walk:

1. `I12.Gs P`: the graph `G` restricted to edges inside `S`.  Every vertex has `Gs`-degree
   `≤ d + 1` (`I12.Gs_degree_le`): at a vertex `v ∈ S` with some neighbour `x`, the slots of
   `(v, some x)` cover every `S`-neighbour of `v` other than `x` (`slot_cover`).
2. `I12.revPath P w`: the current vertices of all prefixes of a history, most recent first
   (`t + 1` vertices).  For a live history it is an oriented vertex-simple path of `Gs P`
   (`I12.isSPath_revPath`): the walk deletes each departed vertex, and the current vertex stays
   in the remaining set.
3. `departSites w ⊆ (revPath P w).toFinset` (`I12.departSites_subset`), so the intersection count
   of two histories is at most `common` of their paths.
4. Mass domination (`I12.fiber_mass_le`): the total mass `(d!·d)^{-t}` of the live histories with a
   given path is `≤ d^{-t}`: at each step, for each order `π` at most one position selects a
   given target (`slot_inj`), so at most `d!` letters move to it.
5. Fibrewise summation (`I12.sum_mass_le_sum_wt`) and `theorem1_subfamily` on the product of the
   two image families.
-/

namespace CritFPTAS

open Finset

namespace I12

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- `G` restricted to the edges with both ends in `S`. -/
def Gs (P : DirectedProblem V d) : SimpleGraph V where
  Adj u v := P.G.Adj u v ∧ u ∈ P.S ∧ v ∈ P.S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => P.G.loopless.irrefl u h.1⟩

/-- Current vertex of a history (`root` on dead histories). -/
def curOf (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : V :=
  match P.run w with
  | some st => st.cur
  | none => P.root

/-- The (reversed) slot path of a history: the current vertices of all its prefixes, the most
recent first. -/
def revPath (P : DirectedProblem V d) : ∀ {t : ℕ}, Word d t → List V
  | 0, _ => [P.root]
  | _ + 1, w => curOf P w :: revPath P (Fin.tail w)

variable (P : DirectedProblem V d)

theorem revPath_zero (w : Word d 0) : revPath P w = [P.root] := rfl

theorem revPath_succ {t : ℕ} (w : Word d (t + 1)) :
    revPath P w = curOf P w :: revPath P (Fin.tail w) := rfl

theorem length_revPath : ∀ {t : ℕ} (w : Word d t), (revPath P w).length = t + 1
  | 0, w => by simp [revPath_zero]
  | t + 1, w => by simp [revPath_succ, length_revPath (Fin.tail w)]

theorem run_succ {t : ℕ} (w : Word d (t + 1)) :
    P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) := rfl

theorem curOf_of_run {t : ℕ} {w : Word d t} {st : WalkState V} (h : P.run w = some st) :
    curOf P w = st.cur := by
  simp [curOf, h]

theorem curOf_mem_revPath : ∀ {t : ℕ} (w : Word d t), curOf P w ∈ revPath P w
  | 0, w => by
    have h : P.run w = some ⟨P.S, P.root, none⟩ := rfl
    rw [curOf_of_run P h, revPath_zero]
    simp
  | t + 1, w => by
    rw [revPath_succ]
    exact List.mem_cons_self

theorem departSites_subset : ∀ {t : ℕ} (w : Word d t),
    P.departSites w ⊆ (revPath P w).toFinset
  | 0, w => by simp [DirectedProblem.departSites]
  | t + 1, w => by
    have ih := departSites_subset (Fin.tail w)
    rw [revPath_succ, List.toFinset_cons]
    show (match P.run (Fin.tail w) with
      | some st => insert st.cur
      | none => id) (P.departSites (Fin.tail w)) ⊆ _
    cases h : P.run (Fin.tail w) with
    | none =>
      exact ih.trans (Finset.subset_insert _ _)
    | some st =>
      refine Finset.insert_subset_iff.2 ⟨?_, ih.trans (Finset.subset_insert _ _)⟩
      have hm := curOf_mem_revPath P (Fin.tail w)
      rw [curOf_of_run P h] at hm
      exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hm)

/-- The walk invariant for the path: the head is the current vertex, the earlier vertices are
deleted and distinct, and consecutive vertices are adjacent in `Gs`. -/
theorem revPath_inv : ∀ {t : ℕ} (w : Word d t) (st : WalkState V), P.run w = some st →
    ∃ L : List V, revPath P w = st.cur :: L ∧ (∀ x ∈ L, x ∉ st.R) ∧ L.Nodup ∧
      (revPath P w).IsChain (Gs P).Adj
  | 0, w, st, h => by
    have h0 : P.run w = some ⟨P.S, P.root, none⟩ := rfl
    rw [h0] at h
    cases h
    refine ⟨[], rfl, by simp, List.nodup_nil, ?_⟩
    rw [revPath_zero]
    exact List.isChain_singleton _
  | t + 1, w, st, h => by
    rw [run_succ] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    have I0 := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨L0, hL0, hL0R, hL0n, hch⟩ := revPath_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hcur : curOf P w = u := by
      have : P.run w = some ⟨(st0.R.erase st0.cur) \ P.earlier st0 (w 0).1 (w 0).2, u,
          some st0.cur⟩ := by rw [run_succ]; exact h
      rw [curOf_of_run P this]
    refine ⟨st0.cur :: L0, ?_, ?_, ?_, ?_⟩
    · rw [revPath_succ, hcur, hL0]
    · intro x hx
      simp only [List.mem_cons] at hx
      simp only [mem_sdiff, mem_erase]
      rcases hx with rfl | hx
      · exact fun h' => h'.1.1 rfl
      · exact fun h' => hL0R x hx h'.1.2
    · refine List.nodup_cons.2 ⟨fun hm => hL0R _ hm I0.cur_mem, hL0n⟩
    · rw [revPath_succ, hcur, hL0]
      rw [hL0] at hch
      refine List.isChain_cons_cons.2 ⟨⟨(P.slot_adj _ _ _ _ hu).1.symm, I0.sub huR,
        I0.sub I0.cur_mem⟩, hch⟩

/-- The slot path of a live history is an oriented vertex-simple path of `Gs P`. -/
theorem isSPath_revPath [Fintype V] {t : ℕ} (w : Word d t) (hw : P.live w) :
    IntersectionBound.IsSPath (Gs P) (revPath P w) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨L, hL, hLR, hLn, hch⟩ := revPath_inv P w st hst
  have hcur := (P.run_inv w st hst).cur_mem
  refine ⟨by rw [hL]; exact List.cons_ne_nil _ _, ?_, hch⟩
  rw [hL]
  exact List.nodup_cons.2 ⟨fun hm => hLR _ hm hcur, hLn⟩

/-- Every vertex has degree `≤ d + 1` in `Gs P`. -/
theorem Gs_degree_le [Fintype V] [DecidableRel (Gs P).Adj] (v : V) :
    (Gs P).degree v ≤ d + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : ∃ x, (Gs P).Adj v x
  · obtain ⟨x, hx⟩ := hx
    have hsub : (Gs P).neighborFinset v ⊆
        insert x ((Finset.univ : Finset (Fin d)).biUnion
          (fun j => (P.slots v (some x) j).toFinset)) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      by_cases hux : u = x
      · rw [hux]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        obtain ⟨j, hj⟩ := P.slot_cover v (some x) u hu.2.2 hu.1
          (fun h => hux (Option.some.inj h).symm) (fun h => by cases h)
          (fun y hy => by cases hy; exact hx.1)
        exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, by simp [hj]⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have hb : ((Finset.univ : Finset (Fin d)).biUnion
        (fun j => (P.slots v (some x) j).toFinset)).card ≤ d := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j : Fin d, (P.slots v (some x) j).toFinset.card ≤ ∑ _j : Fin d, 1 :=
            Finset.sum_le_sum (fun j _ => by
              cases P.slots v (some x) j <;> simp)
        _ = d := by simp
    omega
  · simp only [not_exists] at hx
    have : (Gs P).neighborFinset v = ∅ := by
      ext u; simp [SimpleGraph.mem_neighborFinset, hx u]
    rw [this]; simp

/-- At most `d!` letters move from a state to a given vertex: for each order, at most one position
selects it. -/
theorem card_letters_le (st : WalkState V) (q : V) :
    ((Finset.univ : Finset (Letter d)).filter
      (fun ℓ => P.slots st.cur st.pred (ℓ.1 ℓ.2) = some q)).card ≤ d.factorial := by
  calc ((Finset.univ : Finset (Letter d)).filter
        (fun ℓ => P.slots st.cur st.pred (ℓ.1 ℓ.2) = some q)).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
        refine Finset.card_le_card_of_injOn (fun ℓ => ℓ.1) (fun _ _ => Finset.mem_univ _) ?_
        intro ℓ hℓ ℓ' hℓ' he
        have h1 : P.slots st.cur st.pred (ℓ.1 ℓ.2) = some q := by simpa using hℓ
        have h2 : P.slots st.cur st.pred (ℓ'.1 ℓ'.2) = some q := by simpa using hℓ'
        have he' : ℓ.1 = ℓ'.1 := he
        rw [← he'] at h2
        have hj := P.slot_inj _ _ _ _ _ h1 h2
        exact Prod.ext he (ℓ.1.injective hj)
    _ = d.factorial := by simp [Fintype.card_perm]

theorem mass_succ (t : ℕ) :
    mass d (t + 1) = mass d t * (((d.factorial * d : ℕ) : ℝ)⁻¹) := by
  simp [mass, pow_succ]

theorem mass_nonneg (t : ℕ) : 0 ≤ mass d t := by
  unfold mass; positivity

open Classical in
/-- **Mass domination**: the live histories of length `t` with a given slot path have total mass
`≤ d^{-t}`. -/
theorem fiber_mass_le : ∀ (t : ℕ) (Q : List V),
    ∑ w : Word d t, (if P.live w ∧ revPath P w = Q then mass d t else 0) ≤ ((d : ℝ)⁻¹) ^ t
  | 0, Q => by
    calc ∑ w : Word d 0, (if P.live w ∧ revPath P w = Q then mass d 0 else 0)
        ≤ ∑ _w : Word d 0, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          split_ifs <;> simp [mass]
      _ = ((d : ℝ)⁻¹) ^ 0 := by simp
  | t + 1, Q => by
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    -- split a history into its last letter and its prefix
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have key : ∀ w' : Word d t,
        ∑ ℓ : Letter d, (if P.live (Fin.cons ℓ w' : Word d (t + 1)) ∧
            revPath P (Fin.cons ℓ w' : Word d (t + 1)) = Q
          then mass d (t + 1) else 0) ≤
        (if P.live w' ∧ revPath P w' = Q.tail then mass d t else 0) * (d : ℝ)⁻¹ := by
      intro w'
      by_cases hw' : P.live w' ∧ revPath P w' = Q.tail
      · obtain ⟨st0, hst0⟩ := Option.isSome_iff_exists.1 hw'.1
        rw [if_pos hw']
        calc ∑ ℓ : Letter d, (if P.live (Fin.cons ℓ w' : Word d (t + 1)) ∧
                revPath P (Fin.cons ℓ w' : Word d (t + 1)) = Q then mass d (t + 1) else 0)
            ≤ ∑ ℓ : Letter d, (if P.slots st0.cur st0.pred (ℓ.1 ℓ.2) = some (Q.headD P.root) then
                mass d (t + 1) else 0) := by
              refine Finset.sum_le_sum (fun ℓ _ => ?_)
              by_cases hc : P.live (Fin.cons ℓ w' : Word d (t + 1)) ∧
                  revPath P (Fin.cons ℓ w' : Word d (t + 1)) = Q
              · rw [if_pos hc]
                obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hc.1
                have hr : P.run (Fin.cons ℓ w' : Word d (t + 1)) = P.step st0 ℓ := by
                  rw [run_succ]; simp [Fin.tail_cons, hst0]
                rw [hr] at hst
                obtain ⟨u, hu, _, rfl⟩ := P.step_eq_some hst
                have hQ : (Q.headD P.root) = u := by
                  rw [← hc.2, revPath_succ]
                  have : P.run (Fin.cons ℓ w' : Word d (t + 1)) = some _ := hr.trans hst
                  simp [curOf_of_run P this]
                rw [if_pos (by rw [hQ]; exact hu)]
              · rw [if_neg hc]
                split_ifs
                · exact mass_nonneg _
                · exact le_rfl
          _ = ((Finset.univ : Finset (Letter d)).filter
                (fun ℓ => P.slots st0.cur st0.pred (ℓ.1 ℓ.2) = some (Q.headD P.root))).card *
                mass d (t + 1) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d.factorial : ℝ) * mass d (t + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)
              exact_mod_cast card_letters_le P st0 (Q.headD P.root)
          _ = mass d t * (d : ℝ)⁻¹ := by
              rw [mass_succ]
              have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
              push_cast
              rw [mul_inv]
              field_simp
      · rw [if_neg hw', zero_mul]
        refine le_of_eq (Finset.sum_eq_zero (fun ℓ _ => ?_))
        rw [if_neg]
        rintro ⟨hl, hQ⟩
        apply hw'
        refine ⟨P.live_of_ext w' ℓ hl, ?_⟩
        rw [← hQ, revPath_succ]
        simp [Fin.tail_cons]
    calc _ ≤ ∑ w' : Word d t,
          (if P.live w' ∧ revPath P w' = Q.tail then mass d t else 0) * (d : ℝ)⁻¹ :=
          Finset.sum_le_sum (fun w' _ => key w')
      _ = (∑ w' : Word d t, (if P.live w' ∧ revPath P w' = Q.tail then mass d t else 0)) *
          (d : ℝ)⁻¹ := by rw [Finset.sum_mul]
      _ ≤ ((d : ℝ)⁻¹) ^ t * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (fiber_mass_le t Q.tail) hd0
      _ = ((d : ℝ)⁻¹) ^ (t + 1) := by rw [pow_succ]

open Classical in
/-- **Fibrewise summation**: summing a nonnegative function of the slot path against the history
mass over the live histories is at most summing it against `w(Q) = d^{-|Q|}` over the image
family of slot paths. -/
theorem sum_mass_le_sum_wt [Fintype V] (t : ℕ) (ψ : List V → ℝ) (hψ : ∀ Q, 0 ≤ ψ Q) :
    ∑ w ∈ (Finset.univ : Finset (Word d t)).filter (fun w => P.live w),
        mass d t * ψ (revPath P w) ≤
      ∑ Q ∈ ((Finset.univ : Finset (Word d t)).filter (fun w => P.live w)).image (revPath P),
        IntersectionBound.wt d Q * ψ Q := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := revPath P)
    (t := ((Finset.univ : Finset (Word d t)).filter (fun w => P.live w)).image (revPath P))
    (fun w hw => Finset.mem_image_of_mem _ hw)]
  refine Finset.sum_le_sum (fun Q hQ => ?_)
  obtain ⟨w0, _, hw0⟩ := Finset.mem_image.1 hQ
  have hplen : IntersectionBound.plen Q = t := by
    rw [IntersectionBound.plen, ← hw0, length_revPath]; rfl
  have hfib : ∑ w ∈ ((Finset.univ : Finset (Word d t)).filter (fun w => P.live w)).filter
        (fun w => revPath P w = Q), mass d t * ψ (revPath P w) =
      (∑ w : Word d t, (if P.live w ∧ revPath P w = Q then mass d t else 0)) * ψ Q := by
    rw [Finset.sum_mul, Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs with h
    · rw [h.2]
    · rw [zero_mul]
  rw [hfib, IntersectionBound.wt, hplen]
  exact mul_le_mul_of_nonneg_right (fiber_mass_le P t Q) (hψ Q)

end I12

open scoped Classical in
/-- **(I12)** (`proof/integration.md` §2, line 35), proved: same statement as
`CritFPTAS.intersection_exp_moment`.  The constants are those of
`CritFPTAS.IntersectionBound.theorem1_subfamily`, applied to the graph `I12.Gs P` (edges of `G`
inside `S`, maximum degree `≤ d + 1`) and the product of the two families of slot paths of live
histories of lengths `lX`, `lY`. -/
theorem intersection_exp_moment_proof (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
        Fintype.card V ≤ n → ∀ lX lY : ℕ,
        ∑ wX : Word d lX, ∑ wY : Word d lY,
          (if P.live wX ∧ P.live wY then
            mass d lX * mass d lY *
              Real.exp (c * ((P.departSites wX ∩ P.departSites wY).card : ℝ)) else 0) ≤
          C * ((n : ℝ) + 1) ^ C := by
  obtain ⟨c, C, hc, hC, hthm⟩ := CritFPTAS.IntersectionBound.theorem1_subfamily d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro V _ _ P n hn lX lY
  set LX := (Finset.univ : Finset (Word d lX)).filter (fun w => P.live w) with hLX
  set LY := (Finset.univ : Finset (Word d lY)).filter (fun w => P.live w) with hLY
  set FX := LX.image (I12.revPath P) with hFX
  set FY := LY.image (I12.revPath P) with hFY
  set φ : List V → List V → ℝ :=
    fun A B => Real.exp (c * (IntersectionBound.common A B : ℝ)) with hφdef
  have hφ : ∀ A B, 0 ≤ φ A B := fun A B => (Real.exp_pos _).le
  have hw : ∀ Q : List V, 0 ≤ IntersectionBound.wt d Q :=
    fun Q => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have hsub : FX ×ˢ FY ⊆ IntersectionBound.spaths (I12.Gs P) ×ˢ
      IntersectionBound.spaths (I12.Gs P) := by
    have himg : ∀ (t : ℕ), ((Finset.univ : Finset (Word d t)).filter
        (fun w => P.live w)).image (I12.revPath P) ⊆ IntersectionBound.spaths (I12.Gs P) := by
      intro t Q hQ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hQ
      exact (IntersectionBound.mem_spaths _).2
        (I12.isSPath_revPath P w (Finset.mem_filter.1 hw).2)
    exact Finset.product_subset_product (himg lX) (himg lY)
  have hcard : ((Fintype.card V : ℝ) + 1) ^ C ≤ ((n : ℝ) + 1) ^ C := by
    have : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow (by positivity) (by linarith) hC.le
  calc ∑ wX : Word d lX, ∑ wY : Word d lY,
          (if P.live wX ∧ P.live wY then
            mass d lX * mass d lY *
              Real.exp (c * ((P.departSites wX ∩ P.departSites wY).card : ℝ)) else 0)
      ≤ ∑ wX : Word d lX, ∑ wY : Word d lY, (if P.live wX then (if P.live wY then
          mass d lX * (mass d lY * φ (I12.revPath P wX) (I12.revPath P wY)) else 0) else 0) := by
        refine Finset.sum_le_sum (fun wX _ => Finset.sum_le_sum (fun wY _ => ?_))
        by_cases hX : P.live wX
        · by_cases hY : P.live wY
          · rw [if_pos ⟨hX, hY⟩, if_pos hX, if_pos hY, ← mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (I12.mass_nonneg _) (I12.mass_nonneg _))
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le)
            exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter
              (I12.departSites_subset P wX) (I12.departSites_subset P wY))
          · rw [if_neg (fun h => hY h.2), if_pos hX, if_neg hY]
        · rw [if_neg (fun h => hX h.1), if_neg hX]
    _ = ∑ wX ∈ LX, mass d lX *
          ∑ wY ∈ LY, mass d lY * φ (I12.revPath P wX) (I12.revPath P wY) := by
        simp only [hLX, hLY, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun wX _ => ?_)
        split_ifs <;> simp
    _ ≤ ∑ wX ∈ LX, mass d lX *
          ∑ QY ∈ FY, IntersectionBound.wt d QY * φ (I12.revPath P wX) QY := by
        refine Finset.sum_le_sum (fun wX _ => mul_le_mul_of_nonneg_left ?_ (I12.mass_nonneg _))
        exact I12.sum_mass_le_sum_wt P lY (φ (I12.revPath P wX)) (hφ _)
    _ ≤ ∑ QX ∈ FX, IntersectionBound.wt d QX *
          ∑ QY ∈ FY, IntersectionBound.wt d QY * φ QX QY :=
        I12.sum_mass_le_sum_wt P lX (fun QX => ∑ QY ∈ FY, IntersectionBound.wt d QY * φ QX QY)
          (fun QX => Finset.sum_nonneg (fun QY _ => mul_nonneg (hw QY) (hφ QX QY)))
    _ = ∑ PQ ∈ FX ×ˢ FY, IntersectionBound.wt d PQ.1 * IntersectionBound.wt d PQ.2 *
          Real.exp (c * IntersectionBound.common PQ.1 PQ.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun QX _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun QY _ => ?_)
        simp only [hφdef]
        ring
    _ ≤ C * ((Fintype.card V : ℝ) + 1) ^ C :=
        hthm V (I12.Gs P) (I12.Gs_degree_le P) (FX ×ˢ FY) hsub
    _ ≤ C * ((n : ℝ) + 1) ^ C := mul_le_mul_of_nonneg_left hcard hC.le

open scoped Classical in
/-- **(I12)** (`proof/integration.md` line 35).  There are constants `c, C > 0` (depending only on
`d`) such that for every directed problem on `n` vertices and all lengths, the exponential moment of
the departure-site intersection count of two independent live histories (under the unnormalized live
mass `mass d l`) is `≤ C (n+1)^C`.  This is `IntersectionBound.theorem1_subfamily` transported to the
ordered deletion walk: summing the orders that give one simple slot path gives mass `≤ d^{-|P|}`, so
the departure sites are the vertices of simple paths and `|departSites wX ∩ departSites wY|` is the
path-intersection count.  The constants `c, C` are **those of**
`CritFPTAS.IntersectionBound.theorem1_subfamily` (a real import dependency); the remaining `sorry`
is only the transport (the live-history → simple-path mass domination). -/
theorem intersection_exp_moment (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
        Fintype.card V ≤ n → ∀ lX lY : ℕ,
        ∑ wX : Word d lX, ∑ wY : Word d lY,
          (if P.live wX ∧ P.live wY then
            mass d lX * mass d lY *
              Real.exp (c * ((P.departSites wX ∩ P.departSites wY).card : ℝ)) else 0) ≤
          C * ((n : ℝ) + 1) ^ C :=
  intersection_exp_moment_proof hd

end CritFPTAS
