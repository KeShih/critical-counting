import CritFPTAS.SCClkSibMajN_presc_bulk_trans
import CritFPTAS.SCClkSibMajN_presc_bulk_prim

/-!
# SIB-MAJ `presc_bulk`, part INST: a bulk pivot in the canonical local form (sorry-free helper)

For a bulk pivot `n = 2R+1+s` (`SM.IsBulk … d R D A k n`, `D ≥ 2R+2`) with `pos i = L.x (i+s)`:
* `pb_inst_wdist`: the window `L.x (n ± t)`, `t ≤ 2R+2`, is a geodesic (`pb_path_dist`);
* `pb_inst_PBInst`: `(restr G T, L.x n, pos)` is a `PBInst` of radius `D`;
* `pb_inst_eq`: `presAssigned = asg (restr G T) (Icc 1 (4R+1)) pos 2 …` (far pivots dropped by
  `asg_local`, reindexed by `asg_shift`);
* `pb_ball_sub_avail`: the ball of radius `r ≤ D` lies in the available set;
* `pb_edist_ball`: short distances are the same in `G[B]` and in `G[T]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

open SCClkRows

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Distances of short walks that stay inside the ball are the same in `G[B]` and `G[T]`. -/
theorem pb_edist_ball (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) (r : ℕ)
    {u z : V} (hu : u ∈ T) {a b : ℕ} (hxu : (restr G T).edist x u ≤ a)
    (huz : (restr G T).edist u z ≤ b) (hab : a + b ≤ r) :
    (restr G (pbBall G T x r)).edist u z = (restr G T).edist u z := by
  have hBT : pbBall G T x r ⊆ T := filter_subset _ _
  refine le_antisymm ?_ (SimpleGraph.edist_anti (fun _ _ h => ⟨h.1, hBT h.2.1, hBT h.2.2⟩))
  have hne : (restr G T).edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top b) huz
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  have hsupp : ∀ w ∈ p.support, w ∈ pbBall G T x r := by
    intro w hw
    have h1 : (restr G T).edist u w ≤ p.length := pb_supp_le p hw
    have h1' : (restr G T).edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) h1
    refine mem_filter.2 ⟨pb_mem_of_edist G h1' hu, ?_⟩
    calc (restr G T).edist x w ≤ (restr G T).edist x u + (restr G T).edist u w :=
          SimpleGraph.edist_triangle
      _ ≤ (a : ℕ∞) + (b : ℕ∞) := by
          gcongr
          rw [hp] at h1; exact h1.trans huz
      _ ≤ r := by exact_mod_cast hab
  let q := p.transfer (restr G (pbBall G T x r)) (fun e he => by
    induction e using Sym2.ind with
    | mk a' b' =>
      exact ⟨(p.adj_of_mem_edges he).1, hsupp _ (p.fst_mem_support_of_mem_edges he),
        hsupp _ (p.snd_mem_support_of_mem_edges he)⟩)
  calc (restr G (pbBall G T x r)).edist u z ≤ q.length := SimpleGraph.edist_le q
    _ = (restr G T).edist u z := by rw [Walk.length_transfer, hp]

/-- The canonical window: `pos i = L.x (i + s)`. -/
def pbPos (L : PresList V) (s : ℕ) : ℕ → V := fun i => L.x (i + s)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {ε : ℝ}
  {L : PresList V} {kt : ℕ → ℕ} {d R D : ℕ} {A : Finset V} {k s : ℕ}

theorem pb_inst_wdist (hB : IsBulk (presM G T b ε) L kt d R D A k (2 * R + 1 + s))
    (hD : 2 * R + 2 ≤ D) : ∀ t, t ≤ 2 * R + 2 →
      (restr G T).edist (L.x (2 * R + 1 + s)) (L.x (2 * R + 1 + s + t)) = t ∧
      (restr G T).edist (L.x (2 * R + 1 + s)) (L.x (2 * R + 1 + s - t)) = t := by
  obtain ⟨-, -, hn1, hn2, -, hseg, hdis, -, hbt, -, -⟩ := hB
  intro t ht
  constructor
  · refine pb_path_dist hbt (fun t => L.x (2 * R + 1 + s + t)) (2 * R + 2) hD (by simp)
      (fun t ht => ?_) (fun t ht t' ht' h => ?_) t ht
    · have := (hseg (2 * R + 1 + s + (t + 1)) (by omega) (by omega)).2.2
      simpa [show 2 * R + 1 + s + (t + 1) - 1 = 2 * R + 1 + s + t by omega] using this
    · have := hdis _ _ (by omega) (by omega) (by omega) (by omega) h; omega
  · refine pb_path_dist hbt (fun t => L.x (2 * R + 1 + s - t)) (2 * R + 2) hD (by simp)
      (fun t ht => ?_) (fun t ht t' ht' h => ?_) t ht
    · have := (hseg (2 * R + 1 + s - t) (by omega) (by omega)).2.2
      simpa [show 2 * R + 1 + s - t - 1 = 2 * R + 1 + s - (t + 1) by omega] using this.symm
    · have := hdis _ _ (by omega) (by omega) (by omega) (by omega) h; omega

theorem pb_inst_PBInst (hB : IsBulk (presM G T b ε) L kt d R D A k (2 * R + 1 + s))
    (hD : 2 * R + 2 ≤ D) :
    PBInst (restr G T) (L.x (2 * R + 1 + s)) d D (2 * R + 1) (pbPos L s) := by
  have hw := pb_inst_wdist hB hD
  obtain ⟨-, -, hn1, hn2, -, hseg, hdis, -, hbt, hreg, -⟩ := hB
  refine ⟨hbt, fun y hy => (hreg y hy).1, fun i hi => ?_, fun i hi1 hi2 => ?_,
    fun i hi i' hi' h => ?_⟩
  · simp only [pbPos]
    rcases le_total (2 * R + 1) i with h | h
    · have := (hw (i - (2 * R + 1)) (by omega)).1
      rw [show 2 * R + 1 + s + (i - (2 * R + 1)) = i + s by omega] at this
      rw [this]; congr 1; omega
    · have := (hw (2 * R + 1 - i) (by omega)).2
      rw [show 2 * R + 1 + s - (2 * R + 1 - i) = i + s by omega] at this
      rw [this]; congr 1; omega
  · simp only [pbPos]
    have := (hseg (i + s) (by omega) (by omega)).2.2
    rwa [show i + s - 1 = i - 1 + s by omega] at this
  · have := hdis (i + s) (i' + s) (by omega) (by omega) (by omega) (by omega) h; omega

theorem pb_inst_far (hB : IsBulk (presM G T b ε) L kt d R D A k (2 * R + 1 + s))
    (hD : 2 * R + 2 ≤ D) :
    ∀ i ∈ presAct L kt k, i ∉ (Icc 1 (4 * R + 1)).image (· + s) → ∀ z,
      (restr G T).edist (L.x (2 * R + 1 + s)) z ≤ (R : ℕ∞) →
      (R : ℕ∞) < (restr G T).edist (L.x i) z := by
  have hw := pb_inst_wdist hB hD
  obtain ⟨-, -, hn1, hn2, -, -, -, hfar, -, -, -⟩ := hB
  intro i hi hni z hz
  have hfar2 : ((2 * R : ℕ) : ℕ∞) < (restr G T).edist (L.x (2 * R + 1 + s)) (L.x i) := by
    have hnot : ¬ (s + 1 ≤ i ∧ i ≤ s + 4 * R + 1) := fun h =>
      hni (mem_image.2 ⟨i - s, mem_Icc.2 ⟨by omega, by omega⟩, show i - s + s = i by omega⟩)
    by_cases hwin : i + (2 * R + 2) < 2 * R + 1 + s ∨ 2 * R + 1 + s + (2 * R + 2) < i
    · exact lt_trans (by exact_mod_cast (by omega : 2 * R < 2 * R + 2)) (hfar i hi hwin)
    · rcases (by omega : (i = 2 * R + 1 + s + (2 * R + 1) ∨ i = 2 * R + 1 + s + (2 * R + 2)) ∨
          (i = 2 * R + 1 + s - (2 * R + 1) ∨ i = 2 * R + 1 + s - (2 * R + 2))) with
          (h | h) | (h | h)
      · rw [h, (hw (2 * R + 1) (by omega)).1]; exact_mod_cast (by omega : 2 * R < 2 * R + 1)
      · rw [h, (hw (2 * R + 2) le_rfl).1]; exact_mod_cast (by omega : 2 * R < 2 * R + 2)
      · rw [h, (hw (2 * R + 1) (by omega)).2]; exact_mod_cast (by omega : 2 * R < 2 * R + 1)
      · rw [h, (hw (2 * R + 2) le_rfl).2]; exact_mod_cast (by omega : 2 * R < 2 * R + 2)
  by_contra hle
  rw [not_lt] at hle
  have := (SimpleGraph.edist_triangle (G := restr G T) (u := L.x (2 * R + 1 + s)) (v := z)
    (w := L.x i)).trans (add_le_add hz
      (show (restr G T).edist z (L.x i) ≤ (R : ℕ∞) by rw [SimpleGraph.edist_comm]; exact hle))
  have h2 : (R : ℕ∞) + (R : ℕ∞) = ((2 * R : ℕ) : ℕ∞) := by push_cast; ring
  rw [h2] at this
  exact absurd (lt_of_lt_of_le hfar2 this) (lt_irrefl _)

/-- **Canonical form** of the assigned truncated sum at a bulk pivot. -/
theorem pb_inst_eq (hB : IsBulk (presM G T b ε) L kt d R D A k (2 * R + 1 + s))
    (hD : 2 * R + 2 ≤ D) (hR : 1 ≤ R) :
    presAssigned (presM G T b ε) L kt R A k (2 * R + 1 + s) =
      asg (restr G T) (Icc 1 (4 * R + 1)) (pbPos L s) (fun _ => 2) (presP (presM G T b ε) A k)
        (fun i => presPv (presM G T b ε) L (i + s) A k) (fun i => presU (presM G T b ε) L (i + s) A k)
        R (2 * R + 1) := by
  have hfar := pb_inst_far hB hD
  obtain ⟨hact, -, hn1, hn2, hwin, -, -, -, -, -, -⟩ := hB
  rw [presAssigned_eq_asg]
  change asg (restr G T) _ _ _ _ _ _ R _ = _
  have hsub : (Icc 1 (4 * R + 1)).image (· + s) ⊆ presAct L kt k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    rw [mem_Icc] at hj
    unfold presAct at hact ⊢
    rw [mem_filter, mem_range] at hact ⊢
    refine ⟨by omega, ?_⟩
    rw [(hwin (j + s) (by omega) (by omega)).1]; exact hact.2
  have hnm : 2 * R + 1 + s ∈ (Icc 1 (4 * R + 1)).image (· + s) :=
    mem_image.2 ⟨2 * R + 1, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  rw [asg_local hsub hnm hR hfar]
  rw [show 2 * R + 1 + s = (2 * R + 1) + s from rfl, asg_shift]
  refine asg_congr_ex _ _ _ (fun i hi => ?_) _ _ _ _ _
  rw [mem_Icc] at hi
  exact (hwin (i + s) (by omega) (by omega)).2

theorem pb_ball_sub_avail (hB : IsBulk (presM G T b ε) L kt d R D A k (2 * R + 1 + s))
    (hAT : A ⊆ T) {r : ℕ} (hr : r ≤ D) :
    pbBall G T (L.x (2 * R + 1 + s)) r ⊆ (presM G T b ε).avail A := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hann⟩ := hB
  intro v hv
  rw [pbBall, mem_filter] at hv
  rw [SCClock.ClockData.mem_avail]
  refine ⟨hv.1, fun hvA => ?_, fun a ha hav => ?_⟩
  · have := hann v hvA
    exact absurd (lt_of_lt_of_le this (hv.2.trans (by exact_mod_cast (by omega : r ≤ D + 1))))
      (lt_irrefl _)
  · have hadj : (restr G T).Adj v a := ⟨hav.symm, hv.1, hAT ha⟩
    have h1 := hann a ha
    have h2 := pb_adj_le (x := L.x (2 * R + 1 + s)) hadj
    have h3 : (restr G T).edist (L.x (2 * R + 1 + s)) a ≤ ((D + 1 : ℕ) : ℕ∞) :=
      h2.trans (by push_cast; gcongr; exact hv.2.trans (by exact_mod_cast hr))
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)

end CritFPTAS.SCClkSib.SM.PB
