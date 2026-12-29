import CritFPTAS.ScaleLocal

/-!
# WALKS-14-BARE: the remaining cycle charge of the bare walk (walks.md line 203)

Source: `proof/walks.md` §2 line ~203 ("the conditional expected remaining charge at any current
vertex is bounded by (14) because the future visitation probabilities are dominated by its Green
row") and `proof/scale.md` §6.

**Statement.** `bareCycle_unif_proof` is exactly `DirectedProblem.bareCycle_unif` of
`ScaleLocal.lean`: there is `C = C_d` such that on every directed problem, from every history `w`
and for every horizon `k`, the expected sum of the cycle charges `D(v_s) = cycleSum G[S] d v_s` over
the bare-live rows among the next `k` rows is at most `C`.

**Proof.** Fix a bare-live history with bare state `(Vis, c, p)`. A future bare-live history of
length `t + j` displays a simple path `c = y_0, y_1, …, y_j` in `G[S]` (the bare walk fails on a
vertex outside `S` and on a visited vertex), and a fixed next vertex is selected with probability
at most `1/d` (each vertex occupies at most one slot, `slot_inj`, and a fixed slot is selected with
probability `1/d`). Hence the remaining charge is at most
`Σ_{simple paths c → v in G[S]} d^{-length} D(v) = Σ_v G(c,v) D(v) ≤ C_d` (walks.md (14), proved as
`green_cycle_bound`; `G[S]` has maximum degree `≤ d+1` by `GS_degree_le`).

Formally the paths are the live prefixes `Walks.liveSet G[S] c` of `WalksModel.lean` (vertex lists,
newest first, ending at `c`), and the induction on the horizon carries the current prefix `l`:
`d^{-(|l|-1)} · remSum ≤ Σ_{l' ⊒ l} d^{-(|l'|-1)} D(head l')` (`bdc_main`), the sum ranging over
live prefixes having `l` as a suffix. The extensions `u :: l` for distinct `u` have disjoint
suffix classes.
-/

namespace CritFPTAS

open Finset

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- A successful bare move. -/
theorem bdc_step {bs bs' : BareState V} {ℓ : Letter d} (h : P.bareStep bs ℓ = some bs') :
    ∃ u, P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u ∧ u ∈ P.S ∧ u ∉ bs.visited ∧
      bs' = ⟨insert u bs.visited, u, some bs.cur⟩ := by
  unfold bareStep at h
  cases hs : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | none => rw [hs] at h; simp at h
  | some u =>
    rw [hs] at h
    dsimp only at h
    split_ifs at h with hc
    exact ⟨u, rfl, hc.1, hc.2, (Option.some.inj h).symm⟩

/-- Bare invariant: the current vertex is visited and the visited set lies in `S`. -/
theorem bdc_inv : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S
  | 0, w, bs, h => by
    have h' : (some ⟨{P.root}, P.root, none⟩ : Option (BareState V)) = some bs := h
    cases (Option.some.inj h')
    exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.2 P.root_mem⟩
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := h
    cases hb : P.bareRun (Fin.tail w) with
    | none => rw [hb] at h'; simp at h'
    | some bs0 =>
      rw [hb] at h'
      simp only [Option.bind_some] at h'
      obtain ⟨_, hS0⟩ := bdc_inv (Fin.tail w) bs0 hb
      obtain ⟨u, -, huS, -, rfl⟩ := P.bdc_step h'
      exact ⟨Finset.mem_insert_self _ _, Finset.insert_subset huS hS0⟩

/-- `remSum` vanishes at bare-dead histories. -/
theorem bdc_remSum_dead (e : Fn d) : ∀ (k t : ℕ) (w : Word d t), ¬ P.bareLiveP t w →
    remSum P.bareLiveP e k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, h => by
    rw [remSum, if_neg h]

/-- `remSum` of a nonnegative function is nonnegative. -/
theorem bdc_remSum_nonneg (hd : 2 ≤ d) (e : Fn d) (he : ∀ t w, 0 ≤ e t w) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ remSum P.bareLiveP e k t w
  | 0, _, _ => le_refl _
  | k + 1, t, w => by
    rw [remSum]
    split_ifs
    · exact add_nonneg (he t w)
        (DeletionTree.am_avgL_nonneg fun ℓ => bdc_remSum_nonneg hd e he k (t + 1) (ext w ℓ))
    · exact le_refl _

end DirectedProblem

/-- The slot average: `E_ℓ φ(π(i)) = (1/d) Σ_j φ(j)`. -/
theorem bdc_avgL_slot {d : ℕ} (hd : 2 ≤ d) (φ : Fin d → ℝ) :
    DeletionTree.avgL (fun ℓ : Letter d => φ (ℓ.1 ℓ.2)) = (1 / d) * ∑ j, φ j := by
  rw [DeletionTree.am_avgL_eq]
  have h : ∀ π : Equiv.Perm (Fin d), ∑ i, φ (π i) = ∑ j, φ j := fun π => Equiv.sum_comp π φ
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  push_cast
  field_simp

theorem bdc_cycleSum_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) : 0 ≤ cycleSum G d v := by
  unfold cycleSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Walks.greenTail_nonneg G d 2 u v))

section PathSums

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Weight of a live prefix: `d^{-(|l|-1)} D(head l)`. -/
noncomputable def bdcF (l : List V) : ℝ :=
  ((d : ℝ)⁻¹) ^ (l.length - 1) * l.head?.elim 0 (cycleSum G d)

/-- Sum of `bdcF` over the live prefixes from `c` extending `l` (having `l` as a suffix). -/
noncomputable def bdcB (c : V) (l : List V) : ℝ :=
  ∑ l' ∈ (Walks.liveSet G c).filter (fun l' => l <:+ l'), bdcF G d l'

theorem bdcF_nonneg (l : List V) : 0 ≤ bdcF G d l := by
  unfold bdcF
  refine mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) ?_
  cases l.head? with
  | none => exact le_refl _
  | some v => exact bdc_cycleSum_nonneg G d v

theorem bdcB_nonneg (c : V) (l : List V) : 0 ≤ bdcB G d c l :=
  Finset.sum_nonneg fun l' _ => bdcF_nonneg G d l'

/-- The full sum over live prefixes is the Green-weighted cycle charge. -/
theorem bdc_sum_live (c : V) :
    ∑ l ∈ Walks.liveSet G c, bdcF G d l = ∑ v, Walks.greenFn G d c v * cycleSum G d v := by
  have e1 : ∀ l : List V, bdcF G d l =
      ∑ v, if l.head? = some v then ((d : ℝ)⁻¹) ^ (l.length - 1) * cycleSum G d v else 0 := by
    intro l
    unfold bdcF
    cases h : l.head? with
    | none => simp
    | some v0 =>
      simp only [Option.elim_some, Option.some.injEq]
      rw [Finset.sum_ite_eq]
      simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, Walks.greenFn_symm G d c v, Walks.greenFn,
    Walks.sum_path_eq_sum_live G (fun n => ((d : ℝ)⁻¹) ^ n) v c]

end PathSums

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- One step of the path bound: the prefix `l` collects its own weight plus the suffix classes of
its admissible one-step extensions. -/
theorem bdc_split [Fintype V] (c : V) (l : List V) (hl : l ∈ Walks.liveSet P.GS c) (x : V)
    (hx : l.head? = some x) (N : Finset V) (hN : ∀ u ∈ N, u :: l ∈ Walks.liveSet P.GS c) :
    ((d : ℝ)⁻¹) ^ (l.length - 1) * cycleSum P.GS d x + ∑ u ∈ N, bdcB P.GS d c (u :: l) ≤
      bdcB P.GS d c l := by
  classical
  set L := Walks.liveSet P.GS c
  set A := L.filter (fun l' => l <:+ l')
  set Au : V → Finset (List V) := fun u => L.filter (fun l' => u :: l <:+ l')
  have hlA : l ∈ A := Finset.mem_filter.2 ⟨hl, List.suffix_refl l⟩
  have hFl : bdcF P.GS d l = ((d : ℝ)⁻¹) ^ (l.length - 1) * cycleSum P.GS d x := by
    unfold bdcF; rw [hx]; rfl
  have hdisj : Set.PairwiseDisjoint (↑N : Set V) Au := by
    intro u _ u' _ huu'
    refine Finset.disjoint_left.2 fun l' h1 h2 => huu' ?_
    have s1 := (Finset.mem_filter.1 h1).2
    have s2 := (Finset.mem_filter.1 h2).2
    have := (List.suffix_of_suffix_length_le s1 s2 (by simp)).eq_of_length (by simp)
    exact (List.cons.inj this).1
  have hsub : N.biUnion Au ⊆ A.erase l := by
    intro l' hl'
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hl'
    obtain ⟨hl'L, hs⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hl'L, (List.suffix_cons u l).trans hs⟩⟩
    rintro rfl
    have := hs.length_le
    simp at this
  have hB : ∀ u, bdcB P.GS d c (u :: l) = ∑ l' ∈ Au u, bdcF P.GS d l' := fun u => rfl
  calc ((d : ℝ)⁻¹) ^ (l.length - 1) * cycleSum P.GS d x + ∑ u ∈ N, bdcB P.GS d c (u :: l)
      = bdcF P.GS d l + ∑ l' ∈ N.biUnion Au, bdcF P.GS d l' := by
        rw [hFl, Finset.sum_biUnion hdisj]; rfl
    _ ≤ bdcF P.GS d l + ∑ l' ∈ A.erase l, bdcF P.GS d l' := by
        exact add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l' _ _ => bdcF_nonneg P.GS d l') _
    _ = bdcB P.GS d c l := Finset.add_sum_erase A _ hlA

/-- **Path bound by induction on the horizon.** From a bare-live history whose current vertex is
the head of the live prefix `l` (all of whose vertices are visited),
`d^{-(|l|-1)} · remSum ≤ Σ_{l' ⊒ l} d^{-(|l'|-1)} D(head l')`. -/
theorem bdc_main [Fintype V] (hd : 2 ≤ d) (c : V) : ∀ (k t : ℕ) (w : Word d t) (bs : BareState V)
    (l : List V), P.bareRun w = some bs → l ∈ Walks.liveSet P.GS c → l.head? = some bs.cur →
    (∀ x ∈ l, x ∈ bs.visited) →
    ((d : ℝ)⁻¹) ^ (l.length - 1) * remSum P.bareLiveP P.bareCycleCharge k t w ≤ bdcB P.GS d c l
  | 0, t, w, bs, l, _, _, _, _ => by
    simp only [remSum, mul_zero]; exact bdcB_nonneg P.GS d c l
  | k + 1, t, w, bs, l, hrun, hl, hhead, hvis => by
    classical
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hlive : P.bareLiveP t w := by show (P.bareRun w).isSome = true; rw [hrun]; rfl
    have he : P.bareCycleCharge t w = cycleSum P.GS d bs.cur := by
      unfold bareCycleCharge; rw [hrun]
    obtain ⟨hcv, hvS⟩ := P.bdc_inv w bs hrun
    have hlne : l ≠ [] := by rintro rfl; simp at hhead
    have hlen : 1 ≤ l.length := List.length_pos_iff.2 hlne
    set ω : ℝ := ((d : ℝ)⁻¹) ^ (l.length - 1) with hω
    have hω0 : 0 ≤ ω := pow_nonneg (inv_nonneg.2 hd0.le) _
    set N : Finset V := univ.filter (fun u => P.GS.Adj bs.cur u ∧ u ∉ bs.visited) with hN
    -- live prefixes extend by admissible neighbours
    have hext : ∀ u ∈ N, u :: l ∈ Walks.liveSet P.GS c := by
      intro u hu
      obtain ⟨hadj, hnv⟩ := (Finset.mem_filter.1 hu).2
      rw [Walks.mem_liveSet] at hl ⊢
      obtain ⟨hlast, hnd, hch⟩ := hl
      obtain ⟨x, l'', rfl⟩ := List.exists_cons_of_ne_nil hlne
      have hx : x = bs.cur := by simpa using hhead
      subst hx
      refine ⟨?_, List.nodup_cons.2 ⟨fun hm => hnv (hvis u hm), hnd⟩, ?_⟩
      · rw [List.getLast?_cons_cons]; exact hlast
      · exact List.isChain_cons_cons.2 ⟨hadj.symm, hch⟩
    set H : Fin d → ℝ := fun j => ∑ u ∈ N,
      if P.slots bs.cur bs.pred j = some u then bdcB P.GS d c (u :: l) else 0 with hH
    have hH0 : ∀ j, 0 ≤ H j := fun j => Finset.sum_nonneg fun u _ => by
      split_ifs
      · exact bdcB_nonneg P.GS d c _
      · exact le_refl _
    -- each next letter
    have hstep : ∀ ℓ : Letter d,
        ω * remSum P.bareLiveP P.bareCycleCharge k (t + 1) (ext w ℓ) ≤ d * H (ℓ.1 ℓ.2) := by
      intro ℓ
      cases hb : P.bareStep bs ℓ with
      | none =>
        have hdead : ¬ P.bareLiveP (t + 1) (ext w ℓ) := by
          show ¬ (P.bareRun (ext w ℓ)).isSome = true
          rw [P.bareRun_ext, hrun]; simp [hb]
        rw [P.bdc_remSum_dead _ k (t + 1) _ hdead, mul_zero]
        exact mul_nonneg hd0.le (hH0 _)
      | some bs' =>
        obtain ⟨u, hs, huS, hnv, rfl⟩ := P.bdc_step hb
        have hrun' : P.bareRun (ext w ℓ) = some ⟨insert u bs.visited, u, some bs.cur⟩ := by
          rw [P.bareRun_ext, hrun]; simpa using hb
        have hadj : P.GS.Adj bs.cur u :=
          ⟨(P.slot_adj _ _ _ _ hs).1, hvS hcv, huS⟩
        have huN : u ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hnv⟩
        have ih := bdc_main hd c k (t + 1) (ext w ℓ) _ (u :: l) hrun' (hext u huN) rfl
          (fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hvis y hy))
        have hHu : H (ℓ.1 ℓ.2) = bdcB P.GS d c (u :: l) := by
          simp only [hH, hs, Option.some.injEq]
          rw [Finset.sum_ite_eq]; rw [if_pos huN]
        rw [hHu]
        have hpow : ((d : ℝ)⁻¹) ^ ((u :: l).length - 1) = ω * (d : ℝ)⁻¹ := by
          rw [hω, ← pow_succ]; congr 1; simp; omega
        rw [hpow] at ih
        have : ω * remSum P.bareLiveP P.bareCycleCharge k (t + 1) (ext w ℓ) =
            d * (ω * (d : ℝ)⁻¹ * remSum P.bareLiveP P.bareCycleCharge k (t + 1) (ext w ℓ)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left ih hd0.le
    -- sum over slots: each neighbour occupies at most one slot
    have hslots : ∑ j, H j ≤ ∑ u ∈ N, bdcB P.GS d c (u :: l) := by
      simp only [hH]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (univ.filter (fun j => P.slots bs.cur bs.pred j = some u)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb =>
          P.slot_inj _ _ _ _ _ (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      have h1 : ((univ.filter (fun j => P.slots bs.cur bs.pred j = some u)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      have := bdcB_nonneg P.GS d c (u :: l)
      nlinarith
    have havg : ω * DeletionTree.avgL
        (fun ℓ => remSum P.bareLiveP P.bareCycleCharge k (t + 1) (ext w ℓ)) ≤
        ∑ u ∈ N, bdcB P.GS d c (u :: l) := by
      rw [← DeletionTree.am_avgL_smul]
      refine (DeletionTree.am_avgL_mono hstep).trans ?_
      rw [DeletionTree.am_avgL_smul, bdc_avgL_slot hd H]
      refine le_trans (le_of_eq ?_) hslots
      field_simp
    have hsplit := P.bdc_split c l hl bs.cur hhead N hext
    rw [remSum, if_pos hlive, he, mul_add]
    linarith

/-- **WALKS-14-BARE** (walks.md line 203): the expected remaining cycle charge of the bare walk
from any history is bounded by a constant depending only on `d`. -/
theorem bdc_unif (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d), UnifRem P.bareLiveP P.bareCycleCharge C := by
  obtain ⟨C, hC⟩ := green_cycle_bound hd
  refine ⟨max C 0, fun V _ _ P k t w => ?_⟩
  cases hrun : P.bareRun w with
  | none =>
    have hdead : ¬ P.bareLiveP t w := by
      show ¬ (P.bareRun w).isSome = true; rw [hrun]; simp
    rw [P.bdc_remSum_dead _ k t w hdead]
    exact le_max_right _ _
  | some bs =>
    obtain ⟨hcv, -⟩ := P.bdc_inv w bs hrun
    have hl : [bs.cur] ∈ Walks.liveSet P.GS bs.cur := by
      rw [Walks.mem_liveSet]
      exact ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
    have hmain := P.bdc_main hd bs.cur k t w bs [bs.cur] hrun hl rfl
      (fun y hy => by rw [List.mem_singleton.1 hy]; exact hcv)
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul] at hmain
    refine hmain.trans ?_
    refine le_trans ?_ (le_trans (hC V P.GS P.GS_degree_le bs.cur) (le_max_left _ _))
    rw [← bdc_sum_live]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l' _ _ => bdcF_nonneg P.GS d l'

end DirectedProblem

/-- **WALKS-14-BARE** (`ScaleLocal.bareCycle_unif`, walks.md line 203), proved. -/
theorem bareCycle_unif_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d), UnifRem P.bareLiveP P.bareCycleCharge C :=
  DirectedProblem.bdc_unif hd


namespace DirectedProblem

/-- **WALKS-14-BARE** (walks.md line 203: "the conditional expected remaining charge at any current
vertex ... is bounded by (14) because the future visitation probabilities are dominated by its Green
row"). -/
theorem bareCycle_unif {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d), UnifRem P.bareLiveP P.bareCycleCharge C :=
  bareCycle_unif_proof hd

end DirectedProblem

end CritFPTAS
