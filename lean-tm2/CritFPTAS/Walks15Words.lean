import CritFPTAS.Walks15
import CritFPTAS.ScaleDampLemmas

/-!
# WALKS-15, part (15), on the words model ("live words with their original masses")

Source: `proof/walks.md` lines 127–132 ("… the stopped path satisfies
`E exp(c_d Σ_{v∈P}(D(v)+H(v))) ≤ C_d`. … The charges are nonnegative, so the same bound on
expectations holds on restricting to live words with their original masses.") and line 203
("The conditional expected remaining charge at any current vertex, including that vertex, is
bounded by (14) because the future visitation probabilities are dominated by its Green row.
Ordering the indices of every power as in the opening paragraph gives (15)."); `proof/scale.md`
§6 (the bare walk on words: "These facts apply also on live erasure paths, which are prefixes of
bare paths"). Design report: `reports/WALKS15-design.md`.

**Reuse.** This file adapts the proved WALKS-14-BARE argument of `ScaleDampCycle.lean`
(`bdcF`, `bdcB`, `bdc_sum_live`, `bdc_split`, `bdc_main`, `bdc_unif`) from the cycle charge
`cycleSum` to an arbitrary nonnegative vertex charge `g` (here `g = D + H = chargeDH`), reusing its
helpers `bdc_inv`, `bdc_step`, `bdc_remSum_dead`, `bdc_avgL_slot` unchanged, and closes with the
main-line ordered moment lemma `ordered_moments` (`ScaleDefs.lean`) and the live-versus-bare
comparison `sdl_remSum_le_bare`, `live_bare` (`ScaleDampLemmas.lean`, `ScaleLocal.lean`).

The words model is the directed problem `P` (`Process.lean`): words `w : Word d t` with the nominal
mass `(d!·d)^{-t}`, the bare walk `P.bareRun` on `G[S]` and the ordered deletion walk `P.run`. The
expectation `nomE (fun t w => exp(c·cumSum live e t w)) n` is
`E exp(c Σ_{s < min(n,T)} e(P_s))` over the original (nominal) masses.
-/

namespace CritFPTAS

open Finset

section W15PathSums

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
  (g : V → ℝ)

/-- Weight of a live prefix: `d^{-(|l|-1)} D(head l)`. -/
noncomputable def w15F (l : List V) : ℝ :=
  ((d : ℝ)⁻¹) ^ (l.length - 1) * l.head?.elim 0 g

/-- Sum of `w15F` over the live prefixes from `c` extending `l` (having `l` as a suffix). -/
noncomputable def w15B (c : V) (l : List V) : ℝ :=
  ∑ l' ∈ (Walks.liveSet G c).filter (fun l' => l <:+ l'), w15F d g l'

theorem w15F_nonneg (hg : ∀ v, 0 ≤ g v) (l : List V) : 0 ≤ w15F d g l := by
  unfold w15F
  refine mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) ?_
  cases l.head? with
  | none => exact le_refl _
  | some v => exact hg v

theorem w15B_nonneg (hg : ∀ v, 0 ≤ g v) (c : V) (l : List V) : 0 ≤ w15B G d g c l :=
  Finset.sum_nonneg fun l' _ => w15F_nonneg d g hg l'

/-- The full sum over live prefixes is the Green-weighted cycle charge. -/
theorem w15_sum_live (c : V) :
    ∑ l ∈ Walks.liveSet G c, w15F d g l = ∑ v, Walks.greenFn G d c v * g v := by
  have e1 : ∀ l : List V, w15F d g l =
      ∑ v, if l.head? = some v then ((d : ℝ)⁻¹) ^ (l.length - 1) * g v else 0 := by
    intro l
    unfold w15F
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

end W15PathSums

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Bare-live words are prefix closed. -/
theorem w15_bareLive_of_ext {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (h : P.bareLiveP (t + 1) (ext w ℓ)) : P.bareLiveP t w := by
  have h' : (P.bareRun (ext w ℓ)).isSome = true := h
  show (P.bareRun w).isSome = true
  rw [P.bareRun_ext] at h'
  cases hb : P.bareRun w with
  | none => rw [hb] at h'; simp at h'
  | some bs => rfl

/-- A vertex charge read at the current vertex of the bare walk (`0` on bare-dead words). -/
noncomputable def bareVtxCharge [Fintype V] (g : V → ℝ) : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => g bs.cur
  | none => 0

theorem bareChargeDH_eq [Fintype V] : P.bareChargeDH = P.bareVtxCharge (Walks.chargeDH P.GS d) :=
  rfl


/-- One step of the path bound: the prefix `l` collects its own weight plus the suffix classes of
its admissible one-step extensions. -/
theorem w15_split [Fintype V] (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (c : V) (l : List V) (hl : l ∈ Walks.liveSet P.GS c) (x : V)
    (hx : l.head? = some x) (N : Finset V) (hN : ∀ u ∈ N, u :: l ∈ Walks.liveSet P.GS c) :
    ((d : ℝ)⁻¹) ^ (l.length - 1) * g x + ∑ u ∈ N, w15B P.GS d g c (u :: l) ≤
      w15B P.GS d g c l := by
  classical
  set L := Walks.liveSet P.GS c
  set A := L.filter (fun l' => l <:+ l')
  set Au : V → Finset (List V) := fun u => L.filter (fun l' => u :: l <:+ l')
  have hlA : l ∈ A := Finset.mem_filter.2 ⟨hl, List.suffix_refl l⟩
  have hFl : w15F d g l = ((d : ℝ)⁻¹) ^ (l.length - 1) * g x := by
    unfold w15F; rw [hx]; rfl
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
  have hB : ∀ u, w15B P.GS d g c (u :: l) = ∑ l' ∈ Au u, w15F d g l' := fun u => rfl
  calc ((d : ℝ)⁻¹) ^ (l.length - 1) * g x + ∑ u ∈ N, w15B P.GS d g c (u :: l)
      = w15F d g l + ∑ l' ∈ N.biUnion Au, w15F d g l' := by
        rw [hFl, Finset.sum_biUnion hdisj]; rfl
    _ ≤ w15F d g l + ∑ l' ∈ A.erase l, w15F d g l' := by
        exact add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l' _ _ => w15F_nonneg d g hg l') _
    _ = w15B P.GS d g c l := Finset.add_sum_erase A _ hlA

/-- **Path bound by induction on the horizon.** From a bare-live history whose current vertex is
the head of the live prefix `l` (all of whose vertices are visited),
`d^{-(|l|-1)} · remSum ≤ Σ_{l' ⊒ l} d^{-(|l'|-1)} D(head l')`. -/
theorem w15_main [Fintype V] (hd : 2 ≤ d) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (c : V) : ∀ (k t : ℕ) (w : Word d t) (bs : BareState V)
    (l : List V), P.bareRun w = some bs → l ∈ Walks.liveSet P.GS c → l.head? = some bs.cur →
    (∀ x ∈ l, x ∈ bs.visited) →
    ((d : ℝ)⁻¹) ^ (l.length - 1) * remSum P.bareLiveP (P.bareVtxCharge g) k t w ≤ w15B P.GS d g c l
  | 0, t, w, bs, l, _, _, _, _ => by
    simp only [remSum, mul_zero]; exact w15B_nonneg P.GS d g hg c l
  | k + 1, t, w, bs, l, hrun, hl, hhead, hvis => by
    classical
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hlive : P.bareLiveP t w := by show (P.bareRun w).isSome = true; rw [hrun]; rfl
    have he : (P.bareVtxCharge g) t w = g bs.cur := by
      unfold bareVtxCharge; rw [hrun]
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
      if P.slots bs.cur bs.pred j = some u then w15B P.GS d g c (u :: l) else 0 with hH
    have hH0 : ∀ j, 0 ≤ H j := fun j => Finset.sum_nonneg fun u _ => by
      split_ifs
      · exact w15B_nonneg P.GS d g hg c _
      · exact le_refl _
    -- each next letter
    have hstep : ∀ ℓ : Letter d,
        ω * remSum P.bareLiveP (P.bareVtxCharge g) k (t + 1) (ext w ℓ) ≤ d * H (ℓ.1 ℓ.2) := by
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
        have ih := w15_main hd g hg c k (t + 1) (ext w ℓ) _ (u :: l) hrun' (hext u huN) rfl
          (fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hvis y hy))
        have hHu : H (ℓ.1 ℓ.2) = w15B P.GS d g c (u :: l) := by
          simp only [hH, hs, Option.some.injEq]
          rw [Finset.sum_ite_eq]; rw [if_pos huN]
        rw [hHu]
        have hpow : ((d : ℝ)⁻¹) ^ ((u :: l).length - 1) = ω * (d : ℝ)⁻¹ := by
          rw [hω, ← pow_succ]; congr 1; simp; omega
        rw [hpow] at ih
        have : ω * remSum P.bareLiveP (P.bareVtxCharge g) k (t + 1) (ext w ℓ) =
            d * (ω * (d : ℝ)⁻¹ * remSum P.bareLiveP (P.bareVtxCharge g) k (t + 1) (ext w ℓ)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left ih hd0.le
    -- sum over slots: each neighbour occupies at most one slot
    have hslots : ∑ j, H j ≤ ∑ u ∈ N, w15B P.GS d g c (u :: l) := by
      simp only [hH]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (univ.filter (fun j => P.slots bs.cur bs.pred j = some u)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb =>
          P.slot_inj _ _ _ _ _ (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      have h1 : ((univ.filter (fun j => P.slots bs.cur bs.pred j = some u)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      have := w15B_nonneg P.GS d g hg c (u :: l)
      nlinarith
    have havg : ω * DeletionTree.avgL
        (fun ℓ => remSum P.bareLiveP (P.bareVtxCharge g) k (t + 1) (ext w ℓ)) ≤
        ∑ u ∈ N, w15B P.GS d g c (u :: l) := by
      rw [← DeletionTree.am_avgL_smul]
      refine (DeletionTree.am_avgL_mono hstep).trans ?_
      rw [DeletionTree.am_avgL_smul, bdc_avgL_slot hd H]
      refine le_trans (le_of_eq ?_) hslots
      field_simp
    have hsplit := P.w15_split g hg c l hl bs.cur hhead N hext
    rw [remSum, if_pos hlive, he, mul_add]
    linarith


/-- **Remaining vertex charge of the bare walk** (walks.md line 203, generic form of
`bdc_unif`): if `Σ_v G_{G[S]}(c,v) g(v) ≤ B` for every `c`, the expected remaining charge from every
word is at most `B`. -/
theorem w15_unif [Fintype V] (hd : 2 ≤ d) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ c : V, ∑ v, Walks.greenFn P.GS d c v * g v ≤ B) :
    UnifRem P.bareLiveP (P.bareVtxCharge g) B := by
  intro k t w
  cases hrun : P.bareRun w with
  | none =>
    have hdead : ¬ P.bareLiveP t w := by
      show ¬ (P.bareRun w).isSome = true; rw [hrun]; simp
    rw [P.bdc_remSum_dead _ k t w hdead]
    exact hB0
  | some bs =>
    obtain ⟨hcv, -⟩ := P.bdc_inv w bs hrun
    have hl : [bs.cur] ∈ Walks.liveSet P.GS bs.cur := by
      rw [Walks.mem_liveSet]
      exact ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
    have hmain := P.w15_main hd g hg bs.cur k t w bs [bs.cur] hrun hl rfl
      (fun y hy => by rw [List.mem_singleton.1 hy]; exact hcv)
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul] at hmain
    refine hmain.trans ?_
    refine le_trans ?_ (hB bs.cur)
    rw [← w15_sum_live]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l' _ _ => w15F_nonneg d g hg l'

end DirectedProblem

/-- **WALKS-15 (15)**, words model (walks.md lines 127–132, 203; scale.md §6): constants first,
then every directed problem `P` and every horizon `n`, with the original nominal masses:
`E exp(c Σ_{s < min(n,T)} (D+H)(v_s)) ≤ C` both for the bare walk (charges at the current vertex of
bare-live words) and for the ordered deletion walk restricted to live words (charges at the current
vertex of live words). `D + H` is computed in `G[S]`, the graph in which the bare walk moves. -/
theorem walks15_words {d : ℕ} (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      nomE (fun t w => Real.exp (c * cumSum P.bareLiveP P.bareChargeDH t w)) n ≤ C ∧
      nomE (fun t w => Real.exp (c * cumSum P.liveP P.liveChargeDH t w)) n ≤ C := by
  obtain ⟨C14, hC14⟩ := Walks.green_cycle_H_bound hd
  set M : ℝ := max C14 1 with hMdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set θ : ℝ := 1 / (2 * M) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M = 1 / 2 := by rw [hθdef]; field_simp
  refine ⟨θ, 2, hθ0, fun V _ _ P n => ?_⟩
  have hg0 : ∀ v, 0 ≤ Walks.chargeDH P.GS d v := fun v =>
    add_nonneg (Walks.cycD_nonneg d v) (Walks.Hc_nonneg d v)
  have hunif : UnifRem P.bareLiveP P.bareChargeDH M := by
    rw [P.bareChargeDH_eq]
    exact P.w15_unif hd _ hg0 hM0.le
      (fun c => le_trans (hC14 V P.GS P.GS_degree_le c) (le_max_left _ _))
  have hbare0 : ∀ t (w : Word d t), 0 ≤ P.bareChargeDH t w := by
    intro t w; unfold DirectedProblem.bareChargeDH
    cases P.bareRun w with
    | none => exact le_rfl
    | some bs => exact hg0 _
  have hlive0 : ∀ t (w : Word d t), 0 ≤ P.liveChargeDH t w := by
    intro t w; unfold DirectedProblem.liveChargeDH
    cases P.run w with
    | none => exact le_rfl
    | some st => exact hg0 _
  have e2 : 1 / (1 - θ * M) = 2 := by rw [hθM]; norm_num
  have hlt : θ * M < 1 := by rw [hθM]; norm_num
  constructor
  · have h := ordered_moments P.bareLiveP (fun t w ℓ h => P.w15_bareLive_of_ext w ℓ h)
      P.bareChargeDH hbare0 (M := M) (θ := θ) hunif hθ0.le hlt n
    rwa [e2] at h
  · have hrem : ∀ k t (w : Word d t), remSum P.liveP P.liveChargeDH k t w ≤ M := by
      intro k t w
      have h1 : remSum P.liveP P.liveChargeDH k t w ≤ remSum P.liveP P.bareChargeDH k t w := by
        refine s1_remSum_mono P.liveP 0 (fun t _ w hw => ?_) k t w (Nat.zero_le _)
        obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (P.run w).isSome = true from hw)
        obtain ⟨bs, hbs, hcur, -⟩ := P.live_bare w st hst
        unfold DirectedProblem.liveChargeDH DirectedProblem.bareChargeDH
        rw [hst, hbs]; simp only [hcur]; exact le_rfl
      exact h1.trans ((P.sdl_remSum_le_bare _ hbare0 k t w).trans (hunif k t w))
    have h := ordered_moments P.liveP (fun t w ℓ h => P.live_of_ext w ℓ h)
      P.liveChargeDH hlive0 (M := M) (θ := θ) hrem hθ0.le hlt n
    rwa [e2] at h

end CritFPTAS
