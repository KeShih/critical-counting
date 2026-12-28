import CritFPTAS.ScaleL2HlowB

/-!
# Lemma 2 (round 6, prover round 2): the unclean arrivals (L2-UNCLEAN, geometry)

`l2_late_geo_proof` (= `l2_late_geo` in `ScaleL2Geo`): from the first entry into the marked trees,
a first arrival at the root `z` of the tree of `b` at an offset `≥ B + 1` has offset
`≥ L = n - B - 1` (`lateW_shift`: after a move away from `z` the walk keeps moving away inside the
regular ball, because the slots of a vertex entered from its parent are its children, and the depth
is `1`-Lipschitz); the nominal probability of such an arrival is at most the Green tail
`G_{[L,∞)}(x, z)` of `G[S]` (`lateW_le_tailF`, `tailF_le_green`: each move selects a fixed slot with
probability `1/d` and the walk never revisits a vertex), which is `≤ C/L` (`green_tail_bound`).
-/

namespace CritFPTAS

open Finset DeletionTree

/-! ## Simple-path tails on a finite graph -/

section tail

variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ)

/-- `d^{-|γ|}`-weighted simple paths `γ` from `x` to `z` inside `A` (first visit of `z` at the
end), of length `≥ e` and `< k`. -/
noncomputable def tailF (z : W) : ℕ → Finset W → W → ℕ → ℝ
  | 0, _, _, _ => 0
  | k + 1, A, x, e => if x = z then (if e = 0 then 1 else 0)
      else (d : ℝ)⁻¹ * ∑ u ∈ A.filter (G.Adj x), tailF z k (A.erase x) u (e - 1)

theorem tailF_nonneg (z : W) : ∀ (k : ℕ) (A : Finset W) (x : W) (e : ℕ), 0 ≤ tailF G d z k A x e
  | 0, _, _, _ => le_rfl
  | k + 1, A, x, e => by
    simp only [tailF]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun u _ => tailF_nonneg z k _ _ _)

theorem tailF_mono (z : W) : ∀ (k : ℕ) {A A' : Finset W}, A ⊆ A' → ∀ (x : W) (e : ℕ),
    tailF G d z k A x e ≤ tailF G d z k A' x e
  | 0, _, _, _, _, _ => le_rfl
  | k + 1, A, A', h, x, e => by
    simp only [tailF]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ u ∈ A.filter (G.Adj x), tailF G d z k (A.erase x) u (e - 1)
          ≤ ∑ u ∈ A.filter (G.Adj x), tailF G d z k (A'.erase x) u (e - 1) :=
            Finset.sum_le_sum fun u _ => tailF_mono z k (Finset.erase_subset_erase x h) u (e - 1)
        _ ≤ ∑ u ∈ A'.filter (G.Adj x), tailF G d z k (A'.erase x) u (e - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
              (fun u _ _ => tailF_nonneg G d z k _ _ _)

/-- The weight of a path of length `n` in the tail of threshold `e`. -/
noncomputable def tw (e n : ℕ) : ℝ := if e ≤ n then ((d : ℝ)⁻¹) ^ n else 0

theorem tw_nonneg (e n : ℕ) : 0 ≤ tw d e n := by
  unfold tw; split_ifs
  · exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  · exact le_rfl

theorem tw_step (e n : ℕ) : (d : ℝ)⁻¹ * tw d (e - 1) n ≤ tw d e (n + 1) := by
  unfold tw
  by_cases h1 : e - 1 ≤ n
  · rw [if_pos h1, if_pos (by omega : e ≤ n + 1)]; exact le_of_eq (by ring)
  · rw [if_neg h1, mul_zero]
    split_ifs
    · exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    · exact le_rfl

variable [Fintype W]

theorem tailF_le (z : W) : ∀ (k : ℕ) (A : Finset W) (x : W) (e : ℕ), x ∈ A →
    tailF G d z k A x e ≤ ∑ l ∈ (Walks.liveSet G z).filter
      (fun l => l.head? = some x ∧ ∀ y ∈ l, y ∈ A), tw d e (l.length - 1)
  | 0, A, x, e, _ => Finset.sum_nonneg fun l _ => tw_nonneg d e _
  | k + 1, A, x, e, hx => by
    classical
    have hnn : ∀ l ∈ (Walks.liveSet G z).filter (fun l => l.head? = some x ∧ ∀ y ∈ l, y ∈ A),
        0 ≤ tw d e (l.length - 1) := fun l _ => tw_nonneg d e _
    simp only [tailF]
    by_cases hxz : x = z
    · rw [if_pos hxz]
      split_ifs with he
      · subst hxz
        have hmem : [x] ∈ (Walks.liveSet G x).filter
            (fun l => l.head? = some x ∧ ∀ y ∈ l, y ∈ A) := by
          refine Finset.mem_filter.2 ⟨(Walks.mem_liveSet G).2 ⟨by simp, by simp,
            List.isChain_singleton _⟩, by simp, by simpa using hx⟩
        have := Finset.single_le_sum hnn hmem
        simpa [tw, he] using this
      · exact Finset.sum_nonneg hnn
    · rw [if_neg hxz]
      set U := A.filter (G.Adj x) with hU
      set Sf : W → Finset (List W) := fun u => (Walks.liveSet G z).filter
        (fun l => l.head? = some u ∧ ∀ y ∈ l, y ∈ A.erase x) with hSf
      have h1 : ∑ u ∈ U, tailF G d z k (A.erase x) u (e - 1) ≤
          ∑ u ∈ U, ∑ l ∈ Sf u, tw d (e - 1) (l.length - 1) := by
        refine Finset.sum_le_sum fun u hu => tailF_le z k (A.erase x) u (e - 1) ?_
        obtain ⟨huA, hadj⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_erase.2 ⟨(G.ne_of_adj hadj).symm, huA⟩
      refine le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have h2 : ∀ u ∈ U, ∀ l ∈ Sf u, (d : ℝ)⁻¹ * tw d (e - 1) (l.length - 1) ≤
          tw d e ((x :: l).length - 1) := by
        intro u _ l hl
        have hne : l ≠ [] := by
          intro h0; rw [h0] at hl; simp [hSf] at hl
        have : (x :: l).length - 1 = (l.length - 1) + 1 := by
          have := List.length_pos_iff.2 hne; simp; omega
        rw [this]; exact tw_step d e _
      refine le_trans (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun l hl => h2 u hu l hl) ?_
      rw [Finset.sum_sigma']
      have hinj : Set.InjOn (fun s : (Σ _ : W, List W) => x :: s.2) (U.sigma Sf : Set _) := by
        rintro ⟨u, l⟩ hs ⟨u', l'⟩ hs' heq
        simp only [List.cons.injEq, true_and] at heq
        subst heq
        have e1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).2).2.1
        have e2 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hs').2).2.1
        rw [e1] at e2; cases e2; rfl
      have hsi := Finset.sum_image (f := fun l : List W => tw d e (l.length - 1)) hinj
      rw [← hsi]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l hl _ => hnn l hl)
      intro l hl
      obtain ⟨⟨u, l'⟩, hs, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨hu, hl'⟩ := Finset.mem_sigma.1 hs
      obtain ⟨huA, hadj⟩ := Finset.mem_filter.1 hu
      obtain ⟨hlive, hhead, hsub⟩ := Finset.mem_filter.1 hl'
      obtain ⟨hlast, hnd, hch⟩ := (Walks.mem_liveSet G).1 hlive
      cases l' with
      | nil => simp at hhead
      | cons u₀ rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine Finset.mem_filter.2 ⟨(Walks.mem_liveSet G).2 ⟨?_, ?_, ?_⟩, by simp, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hlast
        · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
          exact (Finset.mem_erase.1 (hsub x hm)).1 rfl
        · exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact Finset.mem_of_mem_erase (hsub y hy)

theorem tailF_le_green (z : W) (k : ℕ) (A : Finset W) (x : W) (e : ℕ) (hx : x ∈ A) :
    tailF G d z k A x e ≤ Walks.greenTail G d e x z := by
  classical
  refine le_trans (tailF_le G d z k A x e hx) ?_
  have h1 : ∑ l ∈ (Walks.liveSet G z).filter (fun l => l.head? = some x ∧ ∀ y ∈ l, y ∈ A),
      tw d e (l.length - 1) ≤ ∑ l ∈ (Walks.liveSet G z).filter (fun l => l.head? = some x),
      tw d e (l.length - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun l hl => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2.1⟩)
      (fun l _ _ => tw_nonneg d e _)
  refine le_trans h1 (le_of_eq ?_)
  rw [← Walks.sum_path_eq_sum_live G (tw d e) x z]
  unfold Walks.greenTail
  rw [Finset.sum_filter]
  rfl

end tail

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-! ## `G[S]` on the subtype of `S` -/

/-- The graph of the problem induced on `S`, as a graph on the subtype. -/
def GW : SimpleGraph {x // x ∈ P.S} where
  Adj u v := P.G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => P.G.loopless.irrefl v.1 h⟩

instance : DecidableRel P.GW.Adj := fun u v => inferInstanceAs (Decidable (P.G.Adj u.1 v.1))

theorem GW_degree_le (u : {x // x ∈ P.S}) : P.GW.degree u ≤ d + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : ∃ x, P.G.Adj u.1 x
  · obtain ⟨x, hux⟩ := hx
    have hsub : (P.GW.neighborFinset u).map (Function.Embedding.subtype _) ⊆
        insert x ((Finset.univ : Finset (Fin d)).biUnion
          fun j => (P.slots u.1 (some x) j).toFinset) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      rw [SimpleGraph.mem_neighborFinset] at hv
      by_cases hvx : v.1 = x
      · exact Finset.mem_insert.2 (Or.inl hvx)
      · obtain ⟨j, hj⟩ := P.slot_cover u.1 (some x) v.1 v.2 hv
          (fun h => hvx (Option.some.inj h).symm) (fun h => by cases h)
          (fun y hy => by cases hy; exact hux)
        refine Finset.mem_insert.2 (Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩))
        simp [hj]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map] at h1
    refine h1.trans ((Finset.card_insert_le _ _).trans ?_)
    have hb : ((Finset.univ : Finset (Fin d)).biUnion
        fun j => (P.slots u.1 (some x) j).toFinset).card ≤ d := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j : Fin d, (P.slots u.1 (some x) j).toFinset.card ≤ ∑ _j : Fin d, 1 :=
            Finset.sum_le_sum fun j _ => by cases P.slots u.1 (some x) j <;> simp
        _ = d := by simp
    omega
  · push Not at hx
    have : P.GW.neighborFinset u = ∅ := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun h => hx v.1 h
    rw [this]; simp

/-! ## The deletion walk is dominated by simple paths -/

open Classical in
theorem lateW_succ_of_run {g : Factor d} {z : V} {F : Fn d} {e k t' : ℕ} {w' : Word d t'}
    {st' : WalkState V} (hr : P.run w' = some st') :
    P.lateW g z F e (k + 1) t' w' = if st'.cur = z then (if e = 0 then F t' w' else 0)
      else avgL (fun ℓ => g t' w' ℓ * P.lateW g z F (e - 1) k (t' + 1) (ext w' ℓ)) := by
  rw [lateW.eq_2, hr]

theorem lateW_le_tailF (hd : 2 ≤ d) {z : V} (hzS : z ∈ P.S) :
    ∀ (k e t' : ℕ) (w' : Word d t') (st' : WalkState V) (x : {x // x ∈ P.S}),
      P.run w' = some st' → x.1 = st'.cur →
      P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) e k t' w' ≤
        tailF P.GW d ⟨z, hzS⟩ k (st'.R.subtype (· ∈ P.S)) x e := by
  classical
  intro k
  induction k with
  | zero => intro e t' w' st' x _ _; simp [lateW, tailF]
  | succ k ih =>
    intro e t' w' st' x hr hx
    have I := P.run_inv w' st' hr
    rw [P.lateW_succ_of_run hr]
    simp only [tailF]
    by_cases hz : st'.cur = z
    · have : x = ⟨z, hzS⟩ := Subtype.ext (hx.trans hz)
      rw [if_pos hz, if_pos this]
    · have hxz : x ≠ ⟨z, hzS⟩ := fun h => hz (by rw [← hx, h])
      rw [if_neg hz, if_neg hxz]
      set A := st'.R.subtype (· ∈ P.S) with hA
      set h : Fin d → ℝ := fun j => ∑ u ∈ A.filter (P.GW.Adj x),
        if P.slots st'.cur st'.pred j = some u.1 then
          tailF P.GW d ⟨z, hzS⟩ k (A.erase x) u (e - 1) else 0 with hh
      have hnn : ∀ j, ∀ u ∈ A.filter (P.GW.Adj x), 0 ≤
          (if P.slots st'.cur st'.pred j = some u.1 then
            tailF P.GW d ⟨z, hzS⟩ k (A.erase x) u (e - 1) else 0) := by
        intro j u _; split_ifs
        · exact tailF_nonneg _ _ _ _ _ _ _
        · exact le_rfl
      have hle : ∀ ℓ : Letter d, 1 * P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) (e - 1) k (t' + 1)
          (ext w' ℓ) ≤ h (ℓ.1 ℓ.2) := by
        intro ℓ
        rw [one_mul]
        by_cases hl : P.live (ext w' ℓ)
        · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
          have hstep : P.step st' ℓ = some st'' := by
            rw [P.run_ext, hr] at hst''; exact hst''
          obtain ⟨u, hu, huR, hst⟩ := P.step_eq_some hstep
          have huS : u ∈ P.S := I.sub huR
          have h1 := ih (e - 1) (t' + 1) (ext w' ℓ) st'' ⟨u, huS⟩ hst'' (by rw [hst])
          have hsub : st''.R.subtype (· ∈ P.S) ⊆ A.erase x := by
            intro y hy
            rw [Finset.mem_subtype, hst] at hy
            obtain ⟨h1, -⟩ := Finset.mem_sdiff.1 hy
            obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h1
            refine Finset.mem_erase.2 ⟨fun hyx => h2 (by rw [hyx, hx]), Finset.mem_subtype.2 h3⟩
          refine le_trans h1 (le_trans (tailF_mono _ _ _ k hsub _ _) ?_)
          have hmem : (⟨u, huS⟩ : {x // x ∈ P.S}) ∈ A.filter (P.GW.Adj x) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_subtype.2 huR, ?_⟩
            show P.G.Adj x.1 u
            rw [hx]; exact (P.slot_adj _ _ _ _ hu).1
          have := Finset.single_le_sum (hnn (ℓ.1 ℓ.2)) hmem
          rw [if_pos hu] at this
          exact this
        · rw [P.lateW_dead _ _ _ _ k _ hl]
          exact Finset.sum_nonneg (hnn _)
      refine le_trans (am_avgL_mono hle) ?_
      rw [ab_avgL_slot hd h, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [hh, Finset.sum_comm]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j => P.slots st'.cur st'.pred j = some u.1)).card ≤ 1 :=
        Finset.card_le_one.2 fun j hj j' hj' =>
          P.slot_inj _ _ _ _ _ (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hj').2
      have h0 := tailF_nonneg P.GW d ⟨z, hzS⟩ k (A.erase x) u (e - 1)
      have hc : ((Finset.univ.filter (fun j => P.slots st'.cur st'.pred j = some u.1)).card : ℝ)
          ≤ 1 := by exact_mod_cast hcard
      nlinarith

/-! ## Geometry: no arrival at offsets in `[B+1, L)` -/

theorem lateW_shift {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) {F : Fn d}
    (hF : ∀ t w, 0 ≤ F t w) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b : Fin d} {z : V}
    (hz : P.Xat st [b] z) {c₀ B : ℕ} (hc₀ : 1 ≤ c₀) (hBn : B + 3 ≤ n) (hc₀n : c₀ + 2 * B + 1 ≤ n) :
    ∀ (k e e' t' : ℕ) (w' : Word d t') (st' : WalkState V), P.run w' = some st' →
      st.cur ∉ st'.R →
      ((∃ m, m + 1 ≤ n ∧ P.Far st b m st'.cur ∧ e' ≤ max e m) ∨
       (∃ q : List (Fin d), q ≠ [] ∧ P.Xat st (b :: q) st'.cur ∧ q.length + 2 ≤ n ∧
          (∃ y, st'.pred = some y ∧ P.Xat st (b :: q).dropLast y) ∧
          e' ≤ max e (2 * n - 3 - q.length)) ∨
       (∃ q : List (Fin d), P.Xat st (b :: q) st'.cur ∧ q.length ≤ B ∧ e = q.length + 1 ∧
          e' = c₀ + q.length)) →
      P.lateW g z F e k t' w' ≤ P.lateW g z F e' k t' w' := by
  classical
  have hzT : P.InTree st b 0 z := ⟨[], rfl, hz⟩
  intro k
  induction k with
  | zero => intro e e' t' w' st' _ _ _; simp [lateW]
  | succ k ih =>
    intro e e' t' w' st' hr hv hS
    have I := P.run_inv w' st' hr
    have hcS : st'.cur ∈ P.S := I.sub I.cur_mem
    have hcv : st'.cur ≠ st.cur := fun h => hv (h ▸ I.cur_mem)
    rw [P.lateW_succ_of_run hr, P.lateW_succ_of_run hr]
    by_cases hcz : st'.cur = z
    · rw [if_pos hcz, if_pos hcz]
      have hF0 : 0 ≤ (if e' = 0 then F t' w' else 0) := by split_ifs; exact hF _ _; exact le_rfl
      rcases hS with ⟨m, hm, hfar, he⟩ | ⟨q, hq, hX, hqn, -, -⟩ | ⟨q, hX, hqB, he, -⟩
      · have hm0 : m = 0 := by
          by_contra h0; exact hfar 0 (by omega) (hcz ▸ hzT)
        subst hm0
        by_cases he0 : e = 0
        · rw [if_pos he0, if_pos (by omega)]
        · rw [if_neg he0]; exact hF0
      · rw [hcz] at hX
        have := hb.inj _ _ (by simp; omega) (by simp; omega) z hX hz
        simp at this; exact absurd this hq
      · rw [if_neg (by omega)]; exact hF0
    · rw [if_neg hcz, if_neg hcz]
      refine am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left ?_ (hg _ _ _)
      by_cases hl : P.live (ext w' ℓ)
      · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ = some st'' := by rw [P.run_ext, hr] at hst''; exact hst''
        obtain ⟨u, hu, huR, hst⟩ := P.step_eq_some hstep
        have hv'' : st.cur ∉ st''.R := fun h => hv ((P.en_step_sub hstep).1 h)
        have hcur'' : st''.cur = u := by rw [hst]
        have hpred'' : st''.pred = some st'.cur := by rw [hst]
        have hadj : P.G.Adj st'.cur u := (P.slot_adj _ _ _ _ hu).1
        refine ih (e - 1) (e' - 1) (t' + 1) (ext w' ℓ) st'' hst'' hv'' ?_
        rw [hcur'']
        rcases hS with ⟨m, hm, hfar, he⟩ | ⟨q, hq, hX, hqn, ⟨y, hy, hyX⟩, he⟩ |
            ⟨q, hX, hqB, he, he'⟩
        · -- far
          left
          refine ⟨m - 1, by omega, ?_, by omega⟩
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · subst h0; intro k hk; omega
          · exact P.l2_far_step hb (by omega) (by rwa [Nat.sub_add_cancel hpos]) hcS hcv hadj
        · -- moving away from the root
          obtain ⟨x', hsl, hX', -⟩ := P.l2_child_slot hb (List.cons_ne_nil b q)
            (by simp; omega) hX hyX (ℓ.1 ℓ.2)
          rw [← hy, hu] at hsl
          cases hsl
          by_cases hqn' : q.length + 1 + 2 ≤ n
          · right; left
            refine ⟨q ++ [ℓ.1 ℓ.2], by simp, by simpa using hX', by simp; omega,
              ⟨st'.cur, hpred'', by
                rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]; exact hX⟩,
              by simp; omega⟩
          · left
            refine ⟨n - 1, by omega, P.far_of_Xat hb hX' (by simp; omega) b (by simp; omega),
              by omega⟩
        · -- on the inward route
          rcases P.en_nbr hb (List.cons_ne_nil b q) (by simp; omega) hX (I.sub huR) hadj with
            h1 | ⟨i, h1⟩
          · right; right
            by_cases hq0 : q = []
            · subst hq0
              simp only [List.dropLast_singleton] at h1
              rw [P.en_Xat_nil] at h1
              exact absurd (h1 ▸ huR) hv
            · rw [List.dropLast_cons_of_ne_nil hq0] at h1
              have hpos := List.length_pos_iff.2 hq0
              refine ⟨q.dropLast, h1, by simp; omega, by simp; omega, by simp; omega⟩
          · right; left
            refine ⟨q ++ [i], by simp, by simpa using h1, by simp; omega,
              ⟨st'.cur, hpred'', by
                rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]; exact hX⟩,
              by simp; omega⟩
      · rw [P.lateW_dead _ _ _ _ k _ hl, P.lateW_dead _ _ _ _ k _ hl]


/-! ## Assembly -/

theorem hitProb_dead (Mk : Set V) (k : ℕ) {t : ℕ} (w : Word d t) (h : ¬ P.live w) :
    P.hitProb Mk k t w = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [hitProb, P.en_run_none w h]

/-- The walk up to the first entry with an entry value `≤ c` is at most `c` times the entry
probability. -/
theorem preW_le_hit {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (a : Fin d) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {t : ℕ} (E : ℕ → Fn d) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V) (ℓ' : Letter d) (st'' : WalkState V),
      P.Pre st a B t w' st' → P.step st' ℓ' = some st'' → st''.cur ∈ P.inner st a B →
        E k (t' + 1) (ext w' ℓ') ≤ c) :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Pre st a B t w' st' →
      P.preW (fun _ _ _ => 1) (P.inner st a B) E k t' w' ≤
        c * P.hitProb (P.inner st a B) k t' w' := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [preW, hitProb]
  | succ k ih =>
    intro t' w' st' hP
    rw [P.preW_succ_of_run hP.run, if_neg hP.out]
    simp only [hitProb, hP.run, if_neg hP.out]
    rw [← am_avgL_smul]
    refine am_avgL_mono fun ℓ' => ?_
    rw [one_mul]
    by_cases hl : P.live (ext w' ℓ')
    · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
      have hstep : P.step st' ℓ' = some st'' := by rw [P.run_ext, hP.run] at hst''; exact hst''
      by_cases hin : st''.cur ∈ P.inner st a B
      · cases k with
        | zero => simp [preW, hitProb]
        | succ k =>
          rw [P.preW_succ_of_run hst'', if_pos hin]
          simp only [hitProb, hst'', if_pos hin, mul_one]
          exact hE (k + 1) t' w' st' ℓ' st'' hP hstep hin
      · exact ih (t' + 1) (ext w' ℓ') st'' (P.en_pre_step hb a hB1 hBn hP ℓ' hstep hin)
    · rw [P.preW_dead _ _ _ k _ hl, P.hitProb_dead _ k _ hl, mul_zero]

/-- **L2-UNCLEAN, geometry, proof.** -/
theorem l2_late_geo_proof (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B Nf : ℕ), 1 ≤ B →
    2 * B + 4 ≤ Nf / 3 →
    ∀ {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
      (st : WalkState V), P.run w = some st → (P.toTree hd).FullR Nf w →
        ∀ (ℓ : Letter d) (b : Fin d), b ≠ ℓ.1 ℓ.2 →
          P.lateL B (fun _ _ _ => 1) w ℓ b ≤
            C / ((Nf / 3 - B - 1 : ℕ) : ℝ) *
              P.hitProb (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ) := by
  obtain ⟨C, hC⟩ := Walks.green_tail_bound d hd
  refine ⟨max C 0, le_max_right _ _, fun B Nf hB1 hN V _ P t w st hst hfar ℓ b hba => ?_⟩
  classical
  have hball := P.en_ball hd Nf w st hst hfar
  set n := Nf / 3 with hn
  set L := n - B - 1 with hLdef
  obtain ⟨z, hzR, hzX⟩ := hball.pres [b] (by simp; omega)
  have hz := P.l2_root_slot hzX
  have hzS : z ∈ P.S := hball.sub hzR
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hGT : ∀ x : {x // x ∈ P.S}, Walks.greenTail P.GW d L x ⟨z, hzS⟩ ≤ max C 0 / L := by
    intro x
    have h1 := hC {x // x ∈ P.S} P.GW (P.GW_degree_le) L x ⟨z, hzS⟩
    rw [le_div_iff₀ hL]
    have h2 := le_max_left C 0
    linarith [mul_comm (L : ℝ) (Walks.greenTail P.GW d L x ⟨z, hzS⟩)]
  have hc0 : 0 ≤ max C 0 / (L : ℝ) := div_nonneg (le_max_right _ _) hL.le
  unfold lateL
  rw [hst]
  simp only [hz]
  by_cases hl' : P.live (ext w ℓ)
  · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl'
    have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
    refine P.preW_le_hit hball (ℓ.1 ℓ.2) hB1 (by omega) (t := t) _ hc0 ?_ P.S.card (t + 1)
      (ext w ℓ) st₁ (P.en_pre_launch hball (by omega) w hst ℓ st₁ hstep)
    intro k t' w' st' ℓ' st'' hP hstep' hin
    have I := P.run_inv w' st' hP.run
    have hrun'' : P.run (ext w' ℓ') = some st'' := by rw [P.run_ext, hP.run]; exact hstep'
    have hv'' : st.cur ∉ st''.R := fun h => hP.vout ((P.en_step_sub hstep').1 h)
    have I'' := P.run_inv _ st'' hrun''
    have hcv : st'.cur ≠ st.cur := fun h => hP.vout (h ▸ I.cur_mem)
    obtain ⟨u, hu, -, hst''⟩ := P.step_eq_some hstep'
    have hcur'' : st''.cur = u := by rw [hst'']
    have hfarB : P.Far st b B st''.cur := by
      rw [hcur'']
      exact P.l2_far_entry hball hba (by omega) hP.out (I.sub I.cur_mem) hcv
        (P.slot_adj _ _ _ _ hu).1
    -- the geometric shift `B + 1 → L`
    have hshift : P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) (B + 1) k (t' + 1) (ext w' ℓ') ≤
        P.lateW (fun _ _ _ => 1) z (fun _ _ => 1) L k (t' + 1) (ext w' ℓ') := by
      refine P.lateW_shift (fun _ _ _ => zero_le_one) (fun _ _ => zero_le_one) hball hzX
        (c₀ := n - 2 * B - 1) (B := B) (by omega) (by omega) (by omega) k (B + 1) L (t' + 1)
        (ext w' ℓ') st'' hrun'' hv'' ?_
      obtain ⟨c, hcb, p, hp, hX⟩ := hin
      by_cases hcb' : c = b
      · subst hcb'
        have hpB : p.length = B := by
          by_contra hne
          exact hfarB p.length (by omega) ⟨p, rfl, hX⟩
        right; right
        exact ⟨p, hX, by omega, by omega, by omega⟩
      · left
        refine ⟨n - 1, by omega, ?_, by omega⟩
        intro k' hk' ⟨p', hp', hX'⟩
        have := hball.inj _ _ (by simp; omega) (by simp; omega) _ hX' hX
        simp only [List.cons.injEq] at this
        exact hcb' this.1.symm
    refine le_trans hshift (le_trans (P.lateW_le_tailF hd hzS k L (t' + 1) (ext w' ℓ') st''
      ⟨st''.cur, I''.sub I''.cur_mem⟩ hrun'' rfl) ?_)
    refine le_trans (tailF_le_green P.GW d ⟨z, hzS⟩ k _ _ L ?_) (hGT _)
    exact Finset.mem_subtype.2 I''.cur_mem
  · rw [P.preW_dead _ _ _ _ _ hl', P.hitProb_dead _ _ _ hl', mul_zero]

end DirectedProblem

end CritFPTAS
