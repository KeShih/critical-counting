import CritFPTAS.SCLevelsN1518Defs
import CritFPTAS.snprobFinal

/-!
# SC-LEVELS F3a/F3b node `n11_piece_tail` (`levels.md:189–192`)

Proves `N11PieceTailStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n11_piece_tail_proof`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCClock CritFPTAS.SCLevels

section Helpers

/-- Exponential degree-rate constant for the proximity graph (`levels.md:185`). -/
private def cDeg (d : ℕ) (P : LabGeom) : ℝ :=
  Real.log (4 * ((P.Mctr : ℝ) + 1)) + (P.K0 : ℝ) * Real.log ((d : ℝ) + 2)

/-- Slab-to-`l * mR` conversion constant (`levels.md:192`). -/
private def cRParam (P : LabGeom) : ℝ := min 1 (P.c0 / 2)

/-- Required exponential piece-tail rate in `l * mR` (`levels.md:185, 192`). -/
private def aTail (d : ℕ) (P : LabGeom) (B0 : ℝ) : ℝ :=
  4 * cDeg d P + 2 + B0 / cRParam P

/-- `x * exp(-c * l) ≤ b` for all sufficiently large `l` (`c > 0`, `b > 0`). -/
private theorem exists_exp_decay_le {x c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → x * Real.exp (-c * l) ≤ b := by
  by_cases hx : x ≤ 0
  · exact ⟨0, fun l _ => le_trans (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le) hb.le⟩
  · push Not at hx
    refine ⟨⌈Real.log (x / b) / c⌉₊, fun l hl => ?_⟩
    have hl' : Real.log (x / b) / c ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    have h1 : Real.log (x / b) ≤ c * (l : ℝ) := by rwa [div_le_iff₀ hc, mul_comm] at hl'
    have h2 : x / b ≤ Real.exp (c * l) := by
      calc x / b = Real.exp (Real.log (x / b)) := (Real.exp_log (div_pos hx hb)).symm
        _ ≤ Real.exp (c * l) := Real.exp_le_exp.2 h1
    have h3 : x ≤ b * Real.exp (c * l) := by
      have := (div_le_iff₀ hb).1 h2; linarith
    calc x * Real.exp (-c * l)
        ≤ (b * Real.exp (c * l)) * Real.exp (-c * l) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = b * (Real.exp (c * l) * Real.exp (-c * l)) := by ring
      _ = b * Real.exp (c * l + -c * l) := by rw [← Real.exp_add]
      _ = b := by simp

/-- `A * l + B ≤ k * exp(c * l)` for all sufficiently large `l` (`A, B ≥ 0`, `k, c > 0`). -/
private theorem exists_lin_add_le_const_exp {A B k c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : 0 < k) (hc : 0 < c) :
    ∃ r0 : ℕ, ∀ l : ℕ, r0 ≤ l → A * (l : ℝ) + B ≤ k * Real.exp (c * l) := by
  obtain ⟨r0, hr0⟩ := exists_exp_decay_le (x := (2 * A / c + B) / k) (c := c / 2) (b := 1)
    (by positivity) one_pos
  refine ⟨r0, fun l hl => ?_⟩
  have h0 := hr0 l hl
  have h1 : 2 * A / c + B ≤ k * Real.exp ((c / 2) * l) := by
    have hex : Real.exp (-(c / 2) * l) = (Real.exp ((c / 2) * l))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hex, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h0
    have h0' := (div_le_iff₀ hk).1 h0
    linarith
  have h2 : 1 + (c / 2) * (l : ℝ) ≤ Real.exp ((c / 2) * l) := by
    have := Real.add_one_le_exp ((c / 2) * l); linarith
  have hprod : (2 * A / c + B) * (1 + (c / 2) * (l : ℝ)) ≤
      (k * Real.exp ((c / 2) * l)) * Real.exp ((c / 2) * l) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hlhs : (2 * A / c + B) * (1 + (c / 2) * (l : ℝ)) =
      A * (l : ℝ) + B + 2 * A / c + B * (c / 2) * (l : ℝ) := by
    field_simp; ring
  have hrhs : (k * Real.exp ((c / 2) * l)) * Real.exp ((c / 2) * l) = k * Real.exp (c * l) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hlhs, hrhs] at hprod
  have hrem1 : 0 ≤ 2 * A / c := by positivity
  have hrem2 : 0 ≤ B * (c / 2) * (l : ℝ) := by positivity
  linarith

/-- Convexity estimate `exp(v) - 1 ≤ 2 * v` on `[0, 1]` (`levels.md:192`). -/
private theorem exp_sub_one_le_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp v - 1 ≤ 2 * v := by
  have hexp : Real.exp v ≤ 1 + (Real.exp 1 - 1) * v := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1)
      (by linarith : 0 ≤ 1 - v) hv0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    linarith
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private theorem ramp_nonneg (lo hi x : ℝ) : 0 ≤ ramp lo hi x :=
  le_min zero_le_one (le_max_left _ _)

private theorem ramp_le_one (lo hi x : ℝ) : ramp lo hi x ≤ 1 :=
  min_le_left _ _

private theorem ramp_pos_iff {lo hi x : ℝ} (hlh : lo < hi) : 0 < ramp lo hi x ↔ lo < x := by
  unfold ramp
  rw [lt_min_iff, lt_max_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact absurd h (lt_irrefl 0)
    · exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hlh)).1 h)
  · intro hx
    exact ⟨one_pos, Or.inr (div_pos (sub_pos.2 hx) (sub_pos.2 hlh))⟩

private theorem div_64_le_max_one_div_32 (m : ℕ) : (m : ℝ) / 64 ≤ ((max 1 (m / 32) : ℕ) : ℝ) := by
  have hnat : m ≤ 64 * max 1 (m / 32) := by omega
  have hr : (m : ℝ) ≤ 64 * ((max 1 (m / 32) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private theorem ind_mono {p q : Prop} (h : p → q) :
    Probe3LEVELS.ind p ≤ Probe3LEVELS.ind q := by
  unfold Probe3LEVELS.ind
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

/-- Cardinality bound on the graph ball `{w : edist u w ≤ h}` for degree `≤ d + 1`. -/
private theorem card_ball_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (u : V) :
    ∀ h : ℕ, ((univ : Finset V).filter (fun w => G.edist u w ≤ (h : ℕ∞))).card ≤ (d + 2) ^ h
  | 0 => by
    have hsub : (univ : Finset V).filter (fun w => G.edist u w ≤ (0 : ℕ∞)) ⊆ {u} := by
      intro w hw
      have hed : G.edist u w = 0 := le_antisymm (mem_filter.1 hw).2 bot_le
      rw [SimpleGraph.edist_eq_zero_iff] at hed
      exact mem_singleton.2 hed.symm
    exact (card_le_card hsub).trans (by simp)
  | h + 1 => by
    set B := (univ : Finset V).filter (fun w => G.edist u w ≤ (h : ℕ∞))
    have hwalk : ∀ (w : V) (q : G.Walk w u), q.length ≤ h + 1 →
        w ∈ B ∪ B.biUnion (fun x => G.neighborFinset x) := by
      intro w q hqlen
      cases q with
      | nil => exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simp⟩)
      | @cons _ x _ hwx q' =>
        have hq' : q'.length ≤ h := by rw [SimpleGraph.Walk.length_cons] at hqlen; omega
        have hxB : x ∈ B := by
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have hed := SimpleGraph.edist_le q'.reverse
          rw [SimpleGraph.Walk.length_reverse] at hed
          exact hed.trans (by exact_mod_cast hq')
        exact mem_union_right _
          (mem_biUnion.2 ⟨x, hxB, (SimpleGraph.mem_neighborFinset G x w).2 hwx.symm⟩)
    have hsub : (univ : Finset V).filter (fun w => G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞)) ⊆
        B ∪ B.biUnion (fun x => G.neighborFinset x) := by
      intro w hw
      have hed : G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞) := (mem_filter.1 hw).2
      have hne : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.reverse.length ≤ h + 1 := by
        rw [SimpleGraph.Walk.length_reverse]
        have : (p.length : ℕ∞) ≤ ((h + 1 : ℕ) : ℕ∞) := hp ▸ hed
        exact_mod_cast this
      exact hwalk w p.reverse hplen
    have hbiU : (B.biUnion (fun x => G.neighborFinset x)).card ≤ B.card * (d + 1) := by
      calc (B.biUnion (fun x => G.neighborFinset x)).card
          ≤ ∑ x ∈ B, (G.neighborFinset x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ B, (d + 1) := sum_le_sum fun x _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x
        _ = B.card * (d + 1) := by simp
    calc ((univ : Finset V).filter (fun w => G.edist u w ≤ ((h + 1 : ℕ) : ℕ∞))).card
        ≤ (B ∪ B.biUnion (fun x => G.neighborFinset x)).card := card_le_card hsub
      _ ≤ B.card + (B.biUnion (fun x => G.neighborFinset x)).card := card_union_le _ _
      _ ≤ B.card + B.card * (d + 1) := Nat.add_le_add_left hbiU _
      _ = B.card * (d + 2) := by ring
      _ ≤ (d + 2) ^ h * (d + 2) := Nat.mul_le_mul_right (d + 2) (card_ball_le G hdeg u h)
      _ = (d + 2) ^ (h + 1) := by rw [pow_succ]

/-- Degree bound on the proximity graph `L.prox G P.K0 l` (`levels.md:148, 185`). -/
private theorem prox_degree_le {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ] [DecidableEq Λ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (P : LabGeom) (C2t l : ℕ) (Zc : ℝ) (L : LabLevel V d Λ) (hLok : LabLevelOK G d P C2t l Zc L)
    [DecidableRel (L.prox G P.K0 l).Adj] (α : Λ) :
    (L.prox G P.K0 l).degree α ≤ P.Mctr * (d + 2) ^ (P.K0 * l) := by
  classical
  set B := (univ : Finset V).filter (fun u => G.edist (L.ctr α) u ≤ ((P.K0 * l : ℕ) : ℕ∞))
  have hsub : (L.prox G P.K0 l).neighborFinset α ⊆
      B.biUnion (fun u => (univ : Finset Λ).filter (fun β =>
        L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u)) := by
    intro β hβ
    have hadj : (L.prox G P.K0 l).Adj α β := (SimpleGraph.mem_neighborFinset _ _ _).1 hβ
    refine mem_biUnion.2 ⟨L.ctr β, mem_filter.2 ⟨mem_univ _, hadj.2.2.2.2⟩,
      mem_filter.2 ⟨mem_univ _, hadj.2.1.symm, hadj.2.2.1.symm, hadj.2.2.2.1.symm, rfl⟩⟩
  calc (L.prox G P.K0 l).degree α = ((L.prox G P.K0 l).neighborFinset α).card :=
        (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ (B.biUnion (fun u => (univ : Finset Λ).filter (fun β =>
          L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ B, ((univ : Finset Λ).filter (fun β =>
          L.lst β = L.lst α ∧ L.slab β = L.slab α ∧ L.sh β = L.sh α ∧ L.ctr β = u)).card :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ B, P.Mctr := sum_le_sum fun u _ => hLok.2.2.2.2.2.2.2.1 _ _ _ u
    _ = B.card * P.Mctr := by simp
    _ ≤ (d + 2) ^ (P.K0 * l) * P.Mctr := Nat.mul_le_mul_right _ (card_ball_le G hdeg (L.ctr α) _)
    _ = P.Mctr * (d + 2) ^ (P.K0 * l) := by ring

/-- Lower bound `cRParam P * slab α ≤ l * mR α` (`levels.md:192`). -/
private theorem slab_le_l_mul_mR {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ]
    [DecidableEq Λ] {G : SimpleGraph V} [DecidableRel G.Adj] {d C2t l : ℕ} {P : LabGeom}
    (hP : P.Ok C2t) (hl1 : 1 ≤ l) {Zc : ℝ} {L : LabLevel V d Λ}
    (hLok : LabLevelOK G d P C2t l Zc L) (α : Λ) :
    cRParam P * (L.slab α : ℝ) ≤ (l : ℝ) * (L.mR P.c0 l α : ℝ) := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc0 : 0 < P.c0 := hP.2.2.2.2.2.2.2.2.1
  have hc0Cstar : 2 ≤ P.c0 * (P.Cstar : ℝ) := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcR1 : cRParam P ≤ 1 := min_le_left _ _
  have hcR2 : cRParam P ≤ P.c0 / 2 := min_le_right _ _
  cases hsh : L.sh α
  · have hCsl : P.Cstar * l ≤ L.slab α := hLok.2.2.2.2.2.1 α hsh
    have hx2 : 2 ≤ P.c0 * (L.slab α : ℝ) / (l : ℝ) := by
      rw [le_div_iff₀ hlpos]
      have hCslr : (P.Cstar : ℝ) * (l : ℝ) ≤ (L.slab α : ℝ) := by exact_mod_cast hCsl
      nlinarith
    have hfloor : P.c0 * (L.slab α : ℝ) / (l : ℝ) / 2 ≤
        (⌊P.c0 * (L.slab α : ℝ) / (l : ℝ)⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (P.c0 * (L.slab α : ℝ) / (l : ℝ))
      linarith
    have hmR_eq : L.mR P.c0 l α = max 1 ⌊P.c0 * (L.slab α : ℝ) / (l : ℝ)⌋₊ := by
      unfold LabLevel.mR threshM; simp [hsh]
    have hfn : (⌊P.c0 * (L.slab α : ℝ) / (l : ℝ)⌋₊ : ℝ) ≤ (L.mR P.c0 l α : ℝ) := by
      rw [hmR_eq]; exact_mod_cast le_max_right 1 _
    have hprod : (P.c0 / 2) * (L.slab α : ℝ) ≤ (l : ℝ) * (L.mR P.c0 l α : ℝ) := by
      have h1 : (P.c0 / 2) * (L.slab α : ℝ) / (l : ℝ) ≤ (L.mR P.c0 l α : ℝ) := by
        have : (P.c0 / 2) * (L.slab α : ℝ) / (l : ℝ) =
            P.c0 * (L.slab α : ℝ) / (l : ℝ) / 2 := by ring
        rw [this]; exact hfloor.trans hfn
      have := (div_le_iff₀ hlpos).1 h1
      linarith
    exact (mul_le_mul_of_nonneg_right hcR2 (Nat.cast_nonneg _)).trans hprod
  · have hseq : L.slab α = l := hLok.2.2.2.2.1 α hsh
    rw [hseq]
    have hm1 : (1 : ℝ) ≤ (L.mR P.c0 l α : ℝ) := by exact_mod_cast L.one_le_mR P.c0 l α
    nlinarith

/-- Common piece-summing engine reducing `E[𝒟(u)]` to per-piece tail probabilities
(`levels.md:183–192`). -/
private theorem exp_dFunc_le_of_piece_tail {d : ℕ} (hd : 2 ≤ d)
    (hTour : N11PieceTourStmt)
    {P : LabGeom} {C2t : ℕ} (hP : P.Ok C2t) {B0 : ℝ} (hB0 : 0 < B0)
    {V Λ : Type} {Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype Λ] [DecidableEq Λ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {l : ℕ} (hl1 : 1 ≤ l) {Zc : ℝ} (L : LabLevel V d Λ) (hLok : LabLevelOK G d P C2t l Zc L)
    (pr : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (u : Ω → Λ → ℝ) (hu : ∀ ω α, 0 ≤ u ω α ∧ u ω α ≤ 1)
    (htail : ∀ I : Finset Λ, isConn (L.prox G P.K0 l) I →
      (∀ α ∈ I, I.card ≤ L.mR P.c0 l α + 1) →
      ∀ α ∈ I,
        ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (L.mR P.c0 l β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) ≤
        Real.exp (-(aTail d P B0 * (l : ℝ) * (L.mR P.c0 l α : ℝ)))) :
    ∑ ω, pr ω * dFunc (L.prox G P.K0 l) (L.mR P.c0 l) (u ω) ≤
      16 * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs, (L.slabCnt j R : ℝ) * Real.exp (-B0 * (R : ℝ)) := by
  classical
  set H := L.prox G P.K0 l with hHdef
  set mR := L.mR P.c0 l with hmRdef
  set Pset : Finset (Finset Λ) :=
    univ.filter (fun I => isConn H I ∧ ∀ α ∈ I, I.card ≤ mR α + 1) with hPdef
  set Δ : ℕ := P.Mctr * (d + 2) ^ (P.K0 * l) with hΔdef
  have hdegH : ∀ α : Λ, H.degree α ≤ Δ := prox_degree_le G hdeg P C2t l Zc L hLok
  have hMctr : 1 ≤ P.Mctr := hP.2.2.2.2.2.1
  have hMr : (1 : ℝ) ≤ (P.Mctr : ℝ) := by exact_mod_cast hMctr
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc0 : 0 < P.c0 := hP.2.2.2.2.2.2.2.2.1
  have hcR : 0 < cRParam P := lt_min one_pos (by positivity)
  have hCdeg0 : 0 ≤ cDeg d P := by
    unfold cDeg
    have h1 : 0 ≤ Real.log (4 * ((P.Mctr : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  have h4Δ : 4 * ((Δ : ℝ) + 1) ≤ Real.exp (cDeg d P * (l : ℝ)) := by
    have hpow1 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ (P.K0 * l) := one_le_pow₀ (by linarith)
    have hstep1 : 4 * ((Δ : ℝ) + 1) ≤ 4 * ((P.Mctr : ℝ) + 1) * ((d : ℝ) + 2) ^ (P.K0 * l) := by
      have hΔr : (Δ : ℝ) = (P.Mctr : ℝ) * ((d : ℝ) + 2) ^ (P.K0 * l) := by
        rw [hΔdef]; push_cast; ring
      rw [hΔr]; nlinarith
    have hM4 : 0 < 4 * ((P.Mctr : ℝ) + 1) := by positivity
    have hd2 : 0 < (d : ℝ) + 2 := by positivity
    have hexp_eq : 4 * ((P.Mctr : ℝ) + 1) * ((d : ℝ) + 2) ^ (P.K0 * l) =
        Real.exp (Real.log (4 * ((P.Mctr : ℝ) + 1)) +
          (P.K0 : ℝ) * Real.log ((d : ℝ) + 2) * (l : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hM4,
        show (P.K0 : ℝ) * Real.log ((d : ℝ) + 2) * (l : ℝ) =
          ((P.K0 * l : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hd2]
    rw [hexp_eq] at hstep1
    refine hstep1.trans (Real.exp_le_exp.2 ?_)
    have hlogM0 : 0 ≤ Real.log (4 * ((P.Mctr : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    unfold cDeg; nlinarith
  -- Step 1: apply `hTour.2` pointwise and swap expectations with the sum over `I ∈ Pset`
  have hstep1 : ∑ ω, pr ω * dFunc H mR (u ω) ≤
      16 * ∑ I ∈ Pset, (I.card : ℝ) *
        ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) := by
    have hpt : ∀ ω, dFunc H mR (u ω) ≤
        16 * ∑ I ∈ Pset, (I.card : ℝ) * Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) := by
      intro ω
      have h1 := hTour.2 H mR (fun _ _ hadj => L.mR_eq_of_prox G P.K0 l P.c0 hadj)
        (fun α => L.one_le_mR P.c0 l α) (u ω) (hu ω)
      refine h1.trans (le_of_eq ?_)
      congr 1
      have hfilt : ∑ I ∈ Pset.filter (fun I => ∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card),
          (I.card : ℝ) * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) =
        ∑ I ∈ Pset, (I.card : ℝ) * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) :=
        sum_filter_of_ne fun I _ hne => by
          by_contra hnot
          exact hne (by unfold Probe3LEVELS.ind; rw [if_neg hnot, mul_zero])
      rw [← hfilt]
      refine sum_congr ?_ fun I hI => ?_
      · ext I
        simp only [mem_filter, mem_univ, true_and, hPdef, IsGoodPiece]
        tauto
      · have hgood : ∀ β ∈ I, max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card :=
          (mem_filter.1 hI).2
        unfold Probe3LEVELS.ind; rw [if_pos hgood, mul_one]
    calc ∑ ω, pr ω * dFunc H mR (u ω)
        ≤ ∑ ω, pr ω * (16 * ∑ I ∈ Pset, (I.card : ℝ) * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card)) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hpr ω)
      _ = 16 * ∑ ω, ∑ I ∈ Pset, (I.card : ℝ) * (pr ω * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card)) := by
          rw [mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun I _ => by ring
      _ = 16 * ∑ I ∈ Pset, (I.card : ℝ) * ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) := by
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun I _ => (mul_sum _ _ _).symm
  -- Step 2: expand `|I| = ∑ α ∈ I, 1`, apply `htail`, and swap `(I, α)`
  have hstep2 : ∑ I ∈ Pset, (I.card : ℝ) *
        ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) ≤
      ∑ α : Λ, ((Pset.filter (fun I => α ∈ I)).card : ℝ) *
        Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) := by
    have h1 : ∑ I ∈ Pset, (I.card : ℝ) *
          ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) ≤
        ∑ I ∈ Pset, ∑ α ∈ I, Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) := by
      refine sum_le_sum fun I hI => ?_
      obtain ⟨hconn, hcard⟩ := (mem_filter.1 hI).2
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun α hα => htail I hconn hcard α hα
    refine h1.trans (le_of_eq ?_)
    have hswap : ∑ I ∈ Pset, ∑ α ∈ I, Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) =
        ∑ α : Λ, ∑ _I ∈ Pset.filter (fun I => α ∈ I),
          Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) := by
      have hrew : ∀ I : Finset Λ, ∑ α ∈ I, Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) =
          ∑ α : Λ, if α ∈ I then Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) else 0 :=
        fun I => by rw [← sum_filter]; congr 1; ext α; simp
      simp_rw [hrew]
      rw [sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [← sum_filter]
    rw [hswap]
    refine sum_congr rfl fun α _ => by rw [sum_const, nsmul_eq_mul]
  -- Step 3: count pieces through `α` via `hTour.1` and convert `l * mR α` to `B0 * slab α`
  have hstep3 : ∀ α : Λ,
      ((Pset.filter (fun I => α ∈ I)).card : ℝ) *
          Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) ≤
        Real.exp (-B0 * (L.slab α : ℝ)) := by
    intro α
    set m := mR α
    have hm1 : 1 ≤ m := L.one_le_mR P.c0 l α
    have hmaps : ∀ I ∈ Pset.filter (fun I => α ∈ I), I.card ∈ Icc 1 (m + 1) := by
      intro I hI
      obtain ⟨hIP, hαI⟩ := mem_filter.1 hI
      have hcard := (mem_filter.1 hIP).2.2 α hαI
      exact mem_Icc.2 ⟨Finset.card_pos.2 ⟨α, hαI⟩, hcard⟩
    have hcard_bd : ((Pset.filter (fun I => α ∈ I)).card : ℝ) ≤
        Real.exp ((4 * cDeg d P + 2) * (l : ℝ) * (m : ℝ)) := by
      have hfib : (Pset.filter (fun I => α ∈ I)).card =
          ∑ n ∈ Icc 1 (m + 1), ((Pset.filter (fun I => α ∈ I)).filter (fun I => I.card = n)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
        refine sum_congr rfl fun n _ => by rw [← Finset.card_eq_sum_ones]
      have hfib_le : ((Pset.filter (fun I => α ∈ I)).card : ℝ) ≤
          ∑ n ∈ Icc 1 (m + 1), Real.exp (4 * cDeg d P * (l : ℝ) * (m : ℝ)) := by
        rw [hfib, Nat.cast_sum]
        refine sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
        have hnm : n ≤ m + 1 := (mem_Icc.1 hn).2
        have hsub : (Pset.filter (fun I => α ∈ I)).filter (fun I => I.card = n) ⊆
            univ.filter (fun I : Finset Λ => isConn H I ∧ α ∈ I ∧ I.card = n) := by
          intro I hI
          obtain ⟨hI1, hIn⟩ := mem_filter.1 hI
          obtain ⟨hIP, hαI⟩ := mem_filter.1 hI1
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hIP).2.1, hαI, hIn⟩
        have hcnt := hTour.1 H Δ hdegH α n hn1
        have hle1 : (((Pset.filter (fun I => α ∈ I)).filter (fun I => I.card = n)).card : ℝ) ≤
            (4 * ((Δ : ℝ) + 1)) ^ (2 * n) :=
          le_trans (by exact_mod_cast card_le_card hsub) hcnt
        have hle2 : (4 * ((Δ : ℝ) + 1)) ^ (2 * n) ≤
            Real.exp (2 * cDeg d P * (l : ℝ) * (n : ℝ)) := by
          calc (4 * ((Δ : ℝ) + 1)) ^ (2 * n)
              ≤ (Real.exp (cDeg d P * (l : ℝ))) ^ (2 * n) :=
                pow_le_pow_left₀ (by positivity) h4Δ (2 * n)
            _ = Real.exp (2 * cDeg d P * (l : ℝ) * (n : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hle3 : Real.exp (2 * cDeg d P * (l : ℝ) * (n : ℝ)) ≤
            Real.exp (4 * cDeg d P * (l : ℝ) * (m : ℝ)) := by
          apply Real.exp_le_exp.2
          have hnm2 : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
          have hfac : 0 ≤ 2 * cDeg d P * (l : ℝ) := by positivity
          nlinarith
        exact hle1.trans (hle2.trans hle3)
      rw [sum_const, Nat.card_Icc, show m + 1 + 1 - 1 = m + 1 by omega, nsmul_eq_mul] at hfib_le
      have hm_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (l : ℝ) * (m : ℝ)) := by
        have hadd := Real.add_one_le_exp (2 * (l : ℝ) * (m : ℝ))
        have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        push_cast
        nlinarith
      calc ((Pset.filter (fun I => α ∈ I)).card : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (4 * cDeg d P * (l : ℝ) * (m : ℝ)) := hfib_le
        _ ≤ Real.exp (2 * (l : ℝ) * (m : ℝ)) * Real.exp (4 * cDeg d P * (l : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_exp (Real.exp_pos _).le
        _ = Real.exp ((4 * cDeg d P + 2) * (l : ℝ) * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hslab := slab_le_l_mul_mR hP hl1 hLok α
    have hB0_le : B0 * (L.slab α : ℝ) ≤ (B0 / cRParam P) * ((l : ℝ) * (m : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
      calc B0 * (L.slab α : ℝ) * cRParam P
          = B0 * (cRParam P * (L.slab α : ℝ)) := by ring
        _ ≤ B0 * ((l : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hslab hB0.le
    calc ((Pset.filter (fun I => α ∈ I)).card : ℝ) *
            Real.exp (-(aTail d P B0 * (l : ℝ) * (m : ℝ)))
        ≤ Real.exp ((4 * cDeg d P + 2) * (l : ℝ) * (m : ℝ)) *
            Real.exp (-(aTail d P B0 * (l : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_bd (Real.exp_pos _).le
      _ = Real.exp (-((B0 / cRParam P) * ((l : ℝ) * (m : ℝ)))) := by
          rw [← Real.exp_add]; congr 1; unfold aTail; ring
      _ ≤ Real.exp (-B0 * (L.slab α : ℝ)) := by
          apply Real.exp_le_exp.2; linarith
  -- Step 4: fiber `∑ α, exp(-B0 * slab α)` over `(lst, slab)`
  have hpart : ∑ α : Λ, Real.exp (-B0 * (L.slab α : ℝ)) =
      ∑ j ∈ range P.nList, ∑ R ∈ L.slabs, (L.slabCnt j R : ℝ) * Real.exp (-B0 * (R : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := L.lst)
      (fun α _ => mem_range.2 (hLok.2.1 α))]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := L.slab)
      (fun α _ => mem_image_of_mem _ (mem_univ α))]
    refine sum_congr rfl fun R _ => ?_
    have hfeq : ((univ : Finset Λ).filter (fun α => L.lst α = j)).filter
        (fun α => L.slab α = R) =
        (univ : Finset Λ).filter (fun α => L.lst α = j ∧ L.slab α = R) := by
      ext α; simp
    rw [sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2], sum_const, nsmul_eq_mul, hfeq]
    rfl
  calc ∑ ω, pr ω * dFunc H mR (u ω)
      ≤ 16 * ∑ I ∈ Pset, (I.card : ℝ) *
          ∑ ω, pr ω * Probe3LEVELS.ind (∀ β ∈ I,
            max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < u ω γ)).card) := hstep1
    _ ≤ 16 * ∑ α : Λ, ((Pset.filter (fun I => α ∈ I)).card : ℝ) *
          Real.exp (-(aTail d P B0 * (l : ℝ) * (mR α : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ 16 * ∑ α : Λ, Real.exp (-B0 * (L.slab α : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => hstep3 α) (by norm_num)
    _ = 16 * ∑ j ∈ range P.nList, ∑ R ∈ L.slabs,
          (L.slabCnt j R : ℝ) * Real.exp (-B0 * (R : ℝ)) := by rw [hpart]

/-! ### Part A: Bernoulli clipped exponential Markov bound (`levels.md:191–192`) -/

private theorem bernLaw_nonneg {V : Type} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (θ : V → Bool) : 0 ≤ bernLaw V p θ := by
  unfold bernLaw
  exact prod_nonneg fun z _ => by cases θ z <;> simp <;> linarith

/-- Exact exponential moment of a weighted sum under `bernLaw V p`. -/
private theorem bernLaw_mgf {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (w : V → ℝ) :
    ∑ θ : V → Bool, bernLaw V p θ * Real.exp (∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) =
      ∏ z : V, (1 + p * (Real.exp (w z) - 1)) := by
  let g : V → Bool → ℝ := fun z b =>
    (if b then p else 1 - p) * Real.exp (w z * Probe3LEVELS.ind (b = true))
  have hlhs : ∑ θ : V → Bool, bernLaw V p θ *
        Real.exp (∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) =
      ∑ θ : V → Bool, ∏ z : V, g z (θ z) := by
    refine sum_congr rfl fun θ _ => ?_
    unfold bernLaw
    rw [Real.exp_sum, ← prod_mul_distrib]
  rw [hlhs, ← Fintype.prod_sum g]
  refine prod_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool]
  dsimp [g]
  unfold Probe3LEVELS.ind
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, Real.exp_zero]
  ring

/-- Clipped Bernoulli exponential Markov bound for weights in `[0, 1]` (`levels.md:192`). -/
private theorem bern_markov_exp {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) (T : ℝ) :
    ∑ θ : V → Bool, bernLaw V p θ *
        Probe3LEVELS.ind (T ≤ ∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) ≤
      Real.exp (2 * p * (∑ z : V, w z) - T) := by
  have hind : ∀ θ : V → Bool,
      Probe3LEVELS.ind (T ≤ ∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) ≤
        Real.exp (-T) * Real.exp (∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) := by
    intro θ
    rw [← Real.exp_add]
    unfold Probe3LEVELS.ind
    split_ifs with h
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  have hprod : ∏ z : V, (1 + p * (Real.exp (w z) - 1)) ≤ Real.exp (2 * p * ∑ z : V, w z) := by
    calc ∏ z : V, (1 + p * (Real.exp (w z) - 1))
        ≤ ∏ z : V, Real.exp (2 * p * w z) := by
          refine prod_le_prod₀ (fun z _ => ?_) (fun z _ => ?_)
          · have h1 : 1 ≤ Real.exp (w z) := Real.one_le_exp (hw0 z)
            nlinarith
          · have h2 := exp_sub_one_le_two_mul (hw0 z) (hw1 z)
            have h3 : 1 + p * (Real.exp (w z) - 1) ≤ 1 + 2 * p * w z := by nlinarith
            exact h3.trans (by linarith [Real.add_one_le_exp (2 * p * w z)])
      _ = Real.exp (∑ z : V, 2 * p * w z) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * p * ∑ z : V, w z) := by rw [← mul_sum]
  calc ∑ θ : V → Bool, bernLaw V p θ *
          Probe3LEVELS.ind (T ≤ ∑ z : V, w z * Probe3LEVELS.ind (θ z = true))
      ≤ ∑ θ : V → Bool, bernLaw V p θ *
          (Real.exp (-T) * Real.exp (∑ z : V, w z * Probe3LEVELS.ind (θ z = true))) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hind θ) (bernLaw_nonneg hp0 hp1 θ)
    _ = Real.exp (-T) * ∑ θ : V → Bool, bernLaw V p θ *
          Real.exp (∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) := by
        rw [mul_sum]
        refine sum_congr rfl fun θ _ => by ring
    _ = Real.exp (-T) * ∏ z : V, (1 + p * (Real.exp (w z) - 1)) := by rw [bernLaw_mgf]
    _ ≤ Real.exp (-T) * Real.exp (2 * p * ∑ z : V, w z) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (2 * p * (∑ z : V, w z) - T) := by rw [← Real.exp_add]; congr 1; ring

/-- Piece tail bound for `D'` under `bernLaw V (2 * t)` (`levels.md:191–192`). -/
private theorem bern_piece_tail {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ]
    [DecidableEq Λ] {a t M Crow Cpc ε cT A : ℝ} {l : ℕ}
    (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ 1) (hM : M = Real.exp (-cT * l))
    (hCrow : 0 ≤ Crow) (hCpc : 0 ≤ Cpc)
    (Lm : Λ → V → ℝ) (hLm0 : ∀ α z, 0 ≤ Lm α z)
    (mR : Λ → ℕ) (I : Finset Λ) (α : Λ) (hαI : α ∈ I) (hm1 : 1 ≤ mR α)
    (hIcard : I.card ≤ mR α + 1)
    (hrow : ∀ β ∈ I, ∑ z, Lm β z ≤ Crow * Real.exp (2 * ε * l))
    (hL2 : ∑ z, (∑ β ∈ I, Lm β z) ^ 2 ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ))
    (hbig : 2 * Cpc ^ 2 * Real.exp (-cT * l) ≤ a / 1024)
    (hmean : 8 * Crow * t * Real.exp (2 * ε * l) ≤ a / 2048)
    (hexp : A * (l : ℝ) ≤ (1 / 2048) * (a / M)) :
    ∑ θ : V → Bool, bernLaw V (2 * t) θ *
        Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < uPrime a Lm θ γ)).card) ≤
      Real.exp (-(A * (l : ℝ) * (mR α : ℝ))) := by
  classical
  set m : ℕ := mR α
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hMpos : 0 < M := by rw [hM]; exact Real.exp_pos _
  have hI2m : (I.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : I.card ≤ 2 * m)
  set pv : V → ℝ := fun z => ∑ β ∈ I, Lm β z with hpvdef
  have hpv0 : ∀ z, 0 ≤ pv z := fun z => sum_nonneg fun β _ => hLm0 β z
  have hpv_sum : ∑ z : V, pv z ≤ 2 * Crow * Real.exp (2 * ε * l) * (m : ℝ) := by
    calc ∑ z : V, pv z = ∑ β ∈ I, ∑ z : V, Lm β z := sum_comm
      _ ≤ ∑ _β ∈ I, Crow * Real.exp (2 * ε * l) := sum_le_sum fun β hβ => hrow β hβ
      _ = (I.card : ℝ) * (Crow * Real.exp (2 * ε * l)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ)) * (Crow * Real.exp (2 * ε * l)) :=
          mul_le_mul_of_nonneg_right hI2m (by positivity)
      _ = 2 * Crow * Real.exp (2 * ε * l) * (m : ℝ) := by ring
  have hpv_sq : ∑ z : V, pv z ^ 2 ≤ 2 * Cpc ^ 2 * Real.exp (-2 * cT * l) * (m : ℝ) := by
    calc ∑ z : V, pv z ^ 2 ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ) := hL2
      _ ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hI2m (sq_nonneg _)
      _ = 2 * Cpc ^ 2 * (Real.exp (-cT * l) * Real.exp (-cT * l)) * (m : ℝ) := by ring
      _ = 2 * Cpc ^ 2 * Real.exp (-2 * cT * l) * (m : ℝ) := by
          rw [← Real.exp_add]; congr 3; ring
  -- Clip at threshold `M = exp(-cT * l)`
  set w : V → ℝ := fun z => if pv z ≤ M then pv z / M else 0 with hwdef
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    dsimp [w]; split_ifs
    · exact div_nonneg (hpv0 z) hMpos.le
    · exact le_rfl
  have hw1 : ∀ z, w z ≤ 1 := fun z => by
    dsimp [w]; split_ifs with h
    · exact (div_le_one hMpos).2 h
    · exact zero_le_one
  have hbig_sum : ∑ z ∈ univ.filter (fun z => ¬ pv z ≤ M), pv z ≤ a * (m : ℝ) / 1024 := by
    have hpt : ∀ z ∈ univ.filter (fun z => ¬ pv z ≤ M), pv z ≤ pv z ^ 2 / M := by
      intro z hz
      have hgt : M < pv z := lt_of_not_ge (mem_filter.1 hz).2
      rw [le_div_iff₀ hMpos]
      nlinarith
    calc ∑ z ∈ univ.filter (fun z => ¬ pv z ≤ M), pv z
        ≤ ∑ z ∈ univ.filter (fun z => ¬ pv z ≤ M), pv z ^ 2 / M := sum_le_sum hpt
      _ ≤ ∑ z : V, pv z ^ 2 / M :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
            div_nonneg (sq_nonneg _) hMpos.le
      _ = (∑ z : V, pv z ^ 2) / M := (sum_div _ _ _).symm
      _ ≤ (2 * Cpc ^ 2 * Real.exp (-2 * cT * l) * (m : ℝ)) / M :=
          div_le_div_of_nonneg_right hpv_sq hMpos.le
      _ = 2 * Cpc ^ 2 * Real.exp (-cT * l) * (m : ℝ) := by
          rw [hM, show Real.exp (-2 * cT * l) = Real.exp (-cT * l) * Real.exp (-cT * l) by
            rw [← Real.exp_add]; congr 1; ring]
          field_simp [Real.exp_ne_zero]
      _ ≤ (a / 1024) * (m : ℝ) := mul_le_mul_of_nonneg_right hbig hmpos.le
      _ = a * (m : ℝ) / 1024 := by ring
  -- Implication: good piece → clipped sum ≥ `T := (a * m / 1024) / M`
  set T : ℝ := (a * (m : ℝ) / 1024) / M with hTdef
  have hgood_imp : ∀ θ : V → Bool,
      (∀ β ∈ I, max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < uPrime a Lm θ γ)).card) →
      T ≤ ∑ z : V, w z * Probe3LEVELS.ind (θ z = true) := by
    intro θ hgood
    set K := I.filter (fun γ => 0 < uPrime a Lm θ γ)
    have hKcard : (m : ℝ) / 64 ≤ (K.card : ℝ) :=
      (div_64_le_max_one_div_32 m).trans (by exact_mod_cast hgood α hαI)
    have htot : a * (m : ℝ) / 512 ≤ ∑ z : V, pv z * Probe3LEVELS.ind (θ z = true) := by
      have hKsum : ∑ γ ∈ K, a / 8 ≤
          ∑ γ ∈ K, ∑ z : V, Lm γ z * Probe3LEVELS.ind (θ z = true) := by
        refine sum_le_sum fun γ hγ => ?_
        have hpos : 0 < uPrime a Lm θ γ := (mem_filter.1 hγ).2
        unfold uPrime at hpos
        have hlt := (ramp_pos_iff (by norm_num : (1 / 8 : ℝ) < 1 / 4)).1 hpos
        have := (lt_div_iff₀ ha).1 hlt
        linarith
      calc a * (m : ℝ) / 512 = (m : ℝ) / 64 * (a / 8) := by ring
        _ ≤ (K.card : ℝ) * (a / 8) := mul_le_mul_of_nonneg_right hKcard (by positivity)
        _ = ∑ _γ ∈ K, a / 8 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ γ ∈ K, ∑ z : V, Lm γ z * Probe3LEVELS.ind (θ z = true) := hKsum
        _ ≤ ∑ γ ∈ I, ∑ z : V, Lm γ z * Probe3LEVELS.ind (θ z = true) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun γ _ _ =>
              sum_nonneg fun z _ => mul_nonneg (hLm0 γ z) (by unfold Probe3LEVELS.ind; split_ifs <;> norm_num)
        _ = ∑ z : V, pv z * Probe3LEVELS.ind (θ z = true) := by
            rw [sum_comm]; refine sum_congr rfl fun z _ => (sum_mul _ _ _).symm
    have hsplit : ∑ z : V, pv z * Probe3LEVELS.ind (θ z = true) =
        ∑ z ∈ univ.filter (fun z => pv z ≤ M), pv z * Probe3LEVELS.ind (θ z = true) +
        ∑ z ∈ univ.filter (fun z => ¬ pv z ≤ M), pv z * Probe3LEVELS.ind (θ z = true) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hbig_θ : ∑ z ∈ univ.filter (fun z => ¬ pv z ≤ M),
          pv z * Probe3LEVELS.ind (θ z = true) ≤ a * (m : ℝ) / 1024 := by
      refine le_trans (sum_le_sum fun z _ => ?_) hbig_sum
      have hind1 : Probe3LEVELS.ind (θ z = true) ≤ 1 := by
        unfold Probe3LEVELS.ind; split_ifs <;> norm_num
      nlinarith [hpv0 z]
    have hsmall_θ : a * (m : ℝ) / 1024 ≤
        ∑ z ∈ univ.filter (fun z => pv z ≤ M), pv z * Probe3LEVELS.ind (θ z = true) := by
      linarith
    have hw_eq : ∑ z : V, w z * Probe3LEVELS.ind (θ z = true) =
        (∑ z ∈ univ.filter (fun z => pv z ≤ M), pv z * Probe3LEVELS.ind (θ z = true)) / M := by
      rw [sum_div, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      dsimp [w]; split_ifs <;> ring
    rw [hw_eq, hTdef]
    exact div_le_div_of_nonneg_right hsmall_θ hMpos.le
  have hw_sum : ∑ z : V, w z ≤ (2 * Crow * Real.exp (2 * ε * l) * (m : ℝ)) / M := by
    have hle : ∑ z : V, w z ≤ ∑ z : V, pv z / M := sum_le_sum fun z _ => by
      dsimp [w]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hpv0 z) hMpos.le
    rw [← sum_div] at hle
    exact hle.trans (div_le_div_of_nonneg_right hpv_sum hMpos.le)
  have hmarkov := bern_markov_exp (p := 2 * t) (by linarith) ht1 w hw0 hw1 T
  have hind_le : ∑ θ : V → Bool, bernLaw V (2 * t) θ *
        Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤ (I.filter (fun γ => 0 < uPrime a Lm θ γ)).card) ≤
      ∑ θ : V → Bool, bernLaw V (2 * t) θ *
        Probe3LEVELS.ind (T ≤ ∑ z : V, w z * Probe3LEVELS.ind (θ z = true)) := by
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (ind_mono (hgood_imp θ))
      (bernLaw_nonneg (by linarith) ht1 θ)
  refine hind_le.trans (hmarkov.trans (Real.exp_le_exp.2 ?_))
  have h1 : 2 * (2 * t) * ∑ z : V, w z ≤ (8 * Crow * t * Real.exp (2 * ε * l) * (m : ℝ)) / M := by
    calc 2 * (2 * t) * ∑ z : V, w z
        ≤ 2 * (2 * t) * ((2 * Crow * Real.exp (2 * ε * l) * (m : ℝ)) / M) :=
          mul_le_mul_of_nonneg_left hw_sum (by linarith)
      _ = (8 * Crow * t * Real.exp (2 * ε * l) * (m : ℝ)) / M := by ring
  have h2 : (8 * Crow * t * Real.exp (2 * ε * l) * (m : ℝ)) / M ≤ (a * (m : ℝ) / 2048) / M := by
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    calc 8 * Crow * t * Real.exp (2 * ε * l) * (m : ℝ)
        ≤ (a / 2048) * (m : ℝ) := mul_le_mul_of_nonneg_right hmean hmpos.le
      _ = a * (m : ℝ) / 2048 := by ring
  have h3 : (a * (m : ℝ) / 2048) / M - T = -((1 / 2048) * (a / M) * (m : ℝ)) := by
    rw [hTdef]; ring
  have h4 : A * (l : ℝ) * (m : ℝ) ≤ (1 / 2048) * (a / M) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hexp hmpos.le
  linarith

/-! ### Part B: Sub-Gaussian signed-sum tail via `(N10)` and `SCProb.n11_centered_check`
(`levels.md:189–191`) -/

private theorem occSet_bv {V : Type} [Fintype V] [DecidableEq V] (I : Finset V) :
    SCProb.occSet (bv I) = I := by
  ext x; simp [SCProb.occSet, bv]

private theorem muC_bv_pos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {I : Finset V} (hI : I ∈ indepSets G univ) :
    0 < SCCutsPre.muC G d (bv I) := by
  unfold SCCutsPre.muC
  rw [SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd), occSet_bv]
  exact (mem_indepSets.1 hI).2

private theorem bv_union_flipSet {V : Type} [Fintype V] [DecidableEq V] {A J : Finset V} {z : V}
    (hzA : z ∉ A) :
    bv (A ∪ SCN10.flipSet J z) = SCProb.flipAt (bv (A ∪ J)) z := by
  funext y
  unfold bv SCProb.flipAt SCN10.flipSet
  by_cases hy : y = z
  · subst hy; by_cases hzJ : y ∈ J <;> simp [hzA, hzJ]
  · by_cases hzJ : z ∈ J <;> simp [hy, hzJ]

/-- Pointwise `gradPlus` bound for a signed sum over `I` (`levels.md:189`). -/
private theorem gradPlus_signed_sum_le {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ]
    [DecidableEq Λ] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {A : Finset V} (hA : A ∈ indepSets G univ) (S : Λ → (V → Bool) → ℝ) (Bm : Λ → V → ℝ)
    (hBm0 : ∀ α z, 0 ≤ Bm α z)
    (hflip : ∀ α z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
      |S α σ - S α (SCProb.flipAt σ z)| ≤ Bm α z)
    (I : Finset Λ) (η : {β // β ∈ I} → Bool)
    {J : Finset V} (hJ : J ∈ indepSets G (SCN10.availS G univ A)) :
    SCN10.gradPlus G (SCN10.availS G univ A)
      (fun K => ∑ α : {β // β ∈ I}, (if η α then (1 : ℝ) else -1) * S α.1 (bv (A ∪ K))) J ≤
      ∑ z : V, (∑ α ∈ I, Bm α z) ^ 2 := by
  set U := SCN10.availS G univ A
  unfold SCN10.gradPlus
  refine le_trans (sum_le_sum fun z hz => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun z _ _ => sq_nonneg _)
  split_ifs with hJf
  · have hzA : z ∉ A := by
      simp only [U, SCN10.availS, mem_filter, mem_univ, true_and] at hz
      exact hz.1
    have hJpos : 0 < SCCutsPre.muC G d (bv (A ∪ J)) :=
      muC_bv_pos G hd (SCN10.L.union_mem_availS hA hJ)
    have hJfpos : 0 < SCCutsPre.muC G d (SCProb.flipAt (bv (A ∪ J)) z) := by
      rw [← bv_union_flipSet hzA]
      exact muC_bv_pos G hd (SCN10.L.union_mem_availS hA hJf)
    have hdiff :
        (∑ α : {β // β ∈ I}, (if η α then (1 : ℝ) else -1) * S α.1 (bv (A ∪ J))) -
        (∑ α : {β // β ∈ I}, (if η α then (1 : ℝ) else -1) *
          S α.1 (bv (A ∪ SCN10.flipSet J z))) ≤ ∑ α ∈ I, Bm α z := by
      rw [← sum_sub_distrib]
      calc ∑ α : {β // β ∈ I}, ((if η α then (1 : ℝ) else -1) * S α.1 (bv (A ∪ J)) -
              (if η α then (1 : ℝ) else -1) * S α.1 (bv (A ∪ SCN10.flipSet J z)))
          = ∑ α : {β // β ∈ I}, (if η α then (1 : ℝ) else -1) *
              (S α.1 (bv (A ∪ J)) - S α.1 (SCProb.flipAt (bv (A ∪ J)) z)) := by
            refine sum_congr rfl fun α _ => ?_
            rw [bv_union_flipSet hzA]; ring
        _ ≤ ∑ α : {β // β ∈ I}, |(if η α then (1 : ℝ) else -1) *
              (S α.1 (bv (A ∪ J)) - S α.1 (SCProb.flipAt (bv (A ∪ J)) z))| :=
            sum_le_sum fun α _ => le_abs_self _
        _ = ∑ α : {β // β ∈ I}, |S α.1 (bv (A ∪ J)) - S α.1 (SCProb.flipAt (bv (A ∪ J)) z)| := by
            refine sum_congr rfl fun α _ => ?_
            rw [abs_mul]; cases η α <;> simp
        _ ≤ ∑ α : {β // β ∈ I}, Bm α.1 z :=
            sum_le_sum fun α _ => hflip α.1 z (bv (A ∪ J)) hJpos hJfpos
        _ = ∑ α ∈ I, Bm α z := Finset.sum_coe_sort I (fun α => Bm α z)
    have h0 : 0 ≤ ∑ α ∈ I, Bm α z := sum_nonneg fun α _ => hBm0 α z
    have hmax : max _ 0 ≤ ∑ α ∈ I, Bm α z := max_le hdiff h0
    exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
  · exact sq_nonneg _

/-- Sub-Gaussian upper tail from constant `gradPlus` bound via `(N10)` and `n11_centered_check`
(`levels.md:190`). -/
private theorem subgauss_tail_of_gradPlus_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (U : Finset V) {t Gbd T : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hGbd : 0 < Gbd) (hT : 0 ≤ T)
    (F : Finset V → ℝ) (hgrad : ∀ J ∈ indepSets G U, SCN10.gradPlus G U F J ≤ Gbd) :
    let pr := SCN10.hcPr G (fun _ => lamc d * Real.exp (-t)) U
    let κ₀ := cN10 d * t ^ (-(bN10 d : ℤ)) * Gbd
    ∑ J : Finset V, pr J * Probe3LEVELS.ind (T ≤ F J - ∑ J', pr J' * F J') ≤
      Real.exp (-(T ^ 2 / (4 * κ₀))) := by
  intro pr κ₀
  set lamt := lamc d * Real.exp (-t) with hlamtdef
  have hlamt0 : ∀ _ : V, 0 ≤ lamt := fun _ => mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
  have hpr0 : ∀ J, 0 ≤ pr J := SCN10.hcPr_nonneg hlamt0 U
  have hpr1 : ∑ J : Finset V, pr J = 1 := SCN10.sum_hcPr hlamt0 U
  have hκ₀ : 0 < κ₀ := mul_pos (mul_pos (cN10_pos hd) (zpow_pos ht0 _)) hGbd
  set mF : ℝ := ∑ J' : Finset V, pr J' * F J' with hmFdef
  set s : ℝ := T / (2 * κ₀) with hsdef
  have hs0 : 0 ≤ s := div_nonneg hT (by linarith)
  set s₀ : ℝ := max 1 s
  have hs₀ : 0 < s₀ := lt_of_lt_of_le one_pos (le_max_left 1 s)
  -- Verify the Herbst entropy hypothesis from `n10_exp_canon`
  have hent : ∀ u, 0 < u → u ≤ s₀ →
      ∑ J : Finset V, pr J * (u * F J * Real.exp (u * F J)) -
          (∑ J : Finset V, pr J * Real.exp (u * F J)) *
            Real.log (∑ J : Finset V, pr J * Real.exp (u * F J)) ≤
        u ^ 2 * (κ₀ * ∑ J : Finset V, pr J * Real.exp (u * F J)) := by
    intro u hu _
    have hn10 := n10_exp_canon hd G hdeg U t ht0 ht1 F u hu.le
    have hgrad_e : SCClock.hcE G (fun _ => lamt) U
        (fun J => Real.exp (u * F J) * SCN10.gradPlus G U F J) ≤
        Gbd * SCClock.hcE G (fun _ => lamt) U (fun J => Real.exp (u * F J)) := by
      rw [← SCN10.hcE_const_mul]
      exact SCN10.hcE_mono hlamt0 fun J hJ => by
        have h1 := mul_le_mul_of_nonneg_left (hgrad J hJ) (Real.exp_pos (u * F J)).le
        linarith
    have hrhs_le : cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 *
        SCClock.hcE G (fun _ => lamt) U
          (fun J => Real.exp (u * F J) * SCN10.gradPlus G U F J) ≤
        u ^ 2 * (κ₀ * ∑ J : Finset V, pr J * Real.exp (u * F J)) := by
      have hfac : 0 ≤ cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 := by
        have := (cN10_pos hd).le
        have := (zpow_pos ht0 (-(bN10 d : ℤ))).le
        positivity
      calc cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 *
              SCClock.hcE G (fun _ => lamt) U
                (fun J => Real.exp (u * F J) * SCN10.gradPlus G U F J)
          ≤ cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 *
              (Gbd * SCClock.hcE G (fun _ => lamt) U (fun J => Real.exp (u * F J))) :=
            mul_le_mul_of_nonneg_left hgrad_e hfac
        _ = u ^ 2 * (κ₀ * SCClock.hcE G (fun _ => lamt) U (fun J => Real.exp (u * F J))) := by
            dsimp [κ₀]; ring
        _ = u ^ 2 * (κ₀ * ∑ J : Finset V, pr J * Real.exp (u * F J)) := by
            rw [SCN10.hcE_eq_sum_hcPr]
    have hlhs_eq : SCN10.hcEnt G (fun _ => lamt) U (fun J => Real.exp (u * F J)) =
        ∑ J : Finset V, pr J * (u * F J * Real.exp (u * F J)) -
          (∑ J : Finset V, pr J * Real.exp (u * F J)) *
            Real.log (∑ J : Finset V, pr J * Real.exp (u * F J)) := by
      unfold SCN10.hcEnt
      rw [SCN10.hcE_eq_sum_hcPr, SCN10.hcE_eq_sum_hcPr]
      congr 1
      refine sum_congr rfl fun J _ => ?_
      rw [Real.log_exp]; ring
    rw [← hlhs_eq]
    exact hn10.trans hrhs_le
  have hlog := SCProb.n11_centered_check pr F hpr0 hpr1 hκ₀.le hs₀ hent hs0 (le_max_right 1 s)
  have hZpos : 0 < ∑ J : Finset V, pr J * Real.exp (s * (F J - mF)) := by
    obtain ⟨J, hJ⟩ : ∃ J : Finset V, 0 < pr J := by
      by_contra hcon; push Not at hcon
      have : ∑ J : Finset V, pr J = 0 := sum_eq_zero fun J _ => le_antisymm (hcon J) (hpr0 J)
      linarith
    exact lt_of_lt_of_le (mul_pos hJ (Real.exp_pos _))
      (single_le_sum (fun J _ => mul_nonneg (hpr0 J) (Real.exp_pos _).le) (mem_univ J))
  have hmgf : ∑ J : Finset V, pr J * Real.exp (s * (F J - mF)) ≤ Real.exp (κ₀ * s ^ 2) := by
    calc ∑ J : Finset V, pr J * Real.exp (s * (F J - mF))
        = Real.exp (Real.log (∑ J : Finset V, pr J * Real.exp (s * (F J - mF)))) :=
          (Real.exp_log hZpos).symm
      _ ≤ Real.exp (κ₀ * s ^ 2) := Real.exp_le_exp.2 hlog
  have hind : ∀ J : Finset V,
      Probe3LEVELS.ind (T ≤ F J - mF) ≤ Real.exp (-s * T) * Real.exp (s * (F J - mF)) := by
    intro J
    rw [← Real.exp_add]
    unfold Probe3LEVELS.ind
    split_ifs with h
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  have hquad : -s * T + κ₀ * s ^ 2 = -(T ^ 2 / (4 * κ₀)) := by
    rw [hsdef]; field_simp [hκ₀.ne']; ring
  calc ∑ J : Finset V, pr J * Probe3LEVELS.ind (T ≤ F J - mF)
      ≤ ∑ J : Finset V, pr J * (Real.exp (-s * T) * Real.exp (s * (F J - mF))) :=
        sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hind J) (hpr0 J)
    _ = Real.exp (-s * T) * ∑ J : Finset V, pr J * Real.exp (s * (F J - mF)) := by
        rw [mul_sum]; refine sum_congr rfl fun J _ => by ring
    _ ≤ Real.exp (-s * T) * Real.exp (κ₀ * s ^ 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(T ^ 2 / (4 * κ₀))) := by rw [← Real.exp_add, hquad]

/-- Piece tail bound for `D''` under `piAnn G d t A` via union bound over signs
(`levels.md:189–191`). -/
private theorem piAnn_piece_tail {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ]
    [DecidableEq Λ] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {Aset : Finset V} (hAset : Aset ∈ indepSets G univ)
    {δ cT Cpc A : ℝ} {l : ℕ}
    (hδ : 0 < δ) (hl1 : 1 ≤ l) (hCpc : 0 ≤ Cpc)
    (S : Λ → (V → Bool) → ℝ) (Bm : Λ → V → ℝ)
    (hBm0 : ∀ α z, 0 ≤ Bm α z)
    (hflip : ∀ α z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
      |S α σ - S α (SCProb.flipAt σ z)| ≤ Bm α z)
    (mR : Λ → ℕ) (I : Finset Λ) (α : Λ) (hαI : α ∈ I) (hm1 : 1 ≤ mR α)
    (hIcard : I.card ≤ mR α + 1)
    (hB2 : ∑ z, (∑ β ∈ I, Bm β z) ^ 2 ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ))
    (hexp : A * (l : ℝ) + Real.log 4 ≤
      (1 / (524288 * cN10 d * (Cpc ^ 2 + 1))) *
        Real.exp ((2 * cT - 2 * δ - 8 * (bN10 d : ℝ) * δ) * l)) :
    let a := Real.exp (-δ * l)
    let t := Real.exp (-8 * δ * l)
    let pr := SCN10.hcPr G (fun _ => lamc d * Real.exp (-t)) (SCN10.availS G univ Aset)
    ∑ J : Finset V, pr J * Probe3LEVELS.ind (∀ β ∈ I,
        max 1 (mR β / 32) ≤
          (I.filter (fun γ => 0 < uDPrime a S (fun β => piAnn G d t Aset (S β)) γ
            (bv (Aset ∪ J)))).card) ≤
      Real.exp (-(A * (l : ℝ) * (mR α : ℝ))) := by
  classical
  intro a t pr
  set U := SCN10.availS G univ Aset
  set lamt := lamc d * Real.exp (-t)
  set mS : Λ → ℝ := fun β => piAnn G d t Aset (S β)
  set m : ℕ := mR α
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hI2m : (I.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : I.card ≤ 2 * m)
  have ha : 0 < a := Real.exp_pos _
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l; nlinarith)
  have hlamt0 : ∀ _ : V, 0 ≤ lamt := fun _ => mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
  have hpr0 : ∀ J, 0 ≤ pr J := SCN10.hcPr_nonneg hlamt0 U
  set T : ℝ := a * (m : ℝ) / 256 with hTdef
  have hT0 : 0 ≤ T := by positivity
  set Gbd : ℝ := 2 * (Cpc ^ 2 + 1) * Real.exp (-2 * cT * l) * (m : ℝ) with hGbddef
  have hGbd : 0 < Gbd := by positivity
  -- Signed sum `F η` for each sign vector `η : {β // β ∈ I} → Bool`
  let F : ({β // β ∈ I} → Bool) → Finset V → ℝ := fun η K =>
    ∑ β : {β // β ∈ I}, (if η β then (1 : ℝ) else -1) * S β.1 (bv (Aset ∪ K))
  have hmeanF : ∀ η, ∑ J' : Finset V, pr J' * F η J' =
      ∑ β : {β // β ∈ I}, (if η β then (1 : ℝ) else -1) * mS β.1 := by
    intro η
    calc ∑ J' : Finset V, pr J' * F η J'
        = ∑ J' : Finset V, ∑ β : {β // β ∈ I},
            pr J' * ((if η β then (1 : ℝ) else -1) * S β.1 (bv (Aset ∪ J'))) :=
          sum_congr rfl fun J' _ => mul_sum _ _ _
      _ = ∑ β : {β // β ∈ I}, (if η β then (1 : ℝ) else -1) *
            ∑ J' : Finset V, pr J' * S β.1 (bv (Aset ∪ J')) := by
          rw [sum_comm]
          refine sum_congr rfl fun β _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun J' _ => by ring
      _ = ∑ β : {β // β ∈ I}, (if η β then (1 : ℝ) else -1) * mS β.1 := by
          refine sum_congr rfl fun β _ => ?_
          congr 1
          exact (SCN10.hcE_eq_sum_hcPr (G := G) (fun _ => lamt) U
            (fun K => S β.1 (bv (Aset ∪ K)))).symm
  -- Pointwise union bound over signs `η`
  have hpt : ∀ J : Finset V,
      Probe3LEVELS.ind (∀ β ∈ I,
        max 1 (mR β / 32) ≤
          (I.filter (fun γ => 0 < uDPrime a S mS γ (bv (Aset ∪ J)))).card) ≤
      ∑ η : {β // β ∈ I} → Bool,
        Probe3LEVELS.ind (T ≤ F η J - ∑ J' : Finset V, pr J' * F η J') := by
    intro J
    unfold Probe3LEVELS.ind
    split_ifs with hgood
    · set K := I.filter (fun γ => 0 < uDPrime a S mS γ (bv (Aset ∪ J)))
      have hKcard : (m : ℝ) / 64 ≤ (K.card : ℝ) :=
        (div_64_le_max_one_div_32 m).trans (by exact_mod_cast hgood α hαI)
      let η₀ : {β // β ∈ I} → Bool := fun β => decide (0 ≤ S β.1 (bv (Aset ∪ J)) - mS β.1)
      have hη₀_ge : T ≤ F η₀ J - ∑ J' : Finset V, pr J' * F η₀ J' := by
        rw [hmeanF η₀]
        have hdiff : F η₀ J - ∑ β : {β // β ∈ I}, (if η₀ β then (1 : ℝ) else -1) * mS β.1 =
            ∑ β ∈ I, |S β (bv (Aset ∪ J)) - mS β| := by
          dsimp [F]
          rw [← sum_sub_distrib, ← Finset.sum_coe_sort I (fun β => |S β (bv (Aset ∪ J)) - mS β|)]
          refine sum_congr rfl fun β _ => ?_
          have hmul : (if η₀ β then (1 : ℝ) else -1) * S β.1 (bv (Aset ∪ J)) -
              (if η₀ β then (1 : ℝ) else -1) * mS β.1 =
              (if η₀ β then (1 : ℝ) else -1) * (S β.1 (bv (Aset ∪ J)) - mS β.1) := by ring
          rw [hmul]
          dsimp [η₀]
          by_cases hnn : 0 ≤ S β.1 (bv (Aset ∪ J)) - mS β.1
          · simp [hnn, abs_of_nonneg hnn]
          · simp [hnn, abs_of_neg (lt_of_not_ge hnn)]
        rw [hdiff]
        have hKsum : ∑ γ ∈ K, a / 4 ≤ ∑ γ ∈ K, |S γ (bv (Aset ∪ J)) - mS γ| := by
          refine sum_le_sum fun γ hγ => ?_
          have hpos : 0 < uDPrime a S mS γ (bv (Aset ∪ J)) := (mem_filter.1 hγ).2
          unfold uDPrime at hpos
          have hlt := (ramp_pos_iff (by norm_num : (1 / 4 : ℝ) < 1 / 2)).1 hpos
          have := (lt_div_iff₀ ha).1 hlt
          linarith
        calc T = (m : ℝ) / 64 * (a / 4) := by rw [hTdef]; ring
          _ ≤ (K.card : ℝ) * (a / 4) := mul_le_mul_of_nonneg_right hKcard (by positivity)
          _ = ∑ _γ ∈ K, a / 4 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ γ ∈ K, |S γ (bv (Aset ∪ J)) - mS γ| := hKsum
          _ ≤ ∑ γ ∈ I, |S γ (bv (Aset ∪ J)) - mS γ| :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      calc (1 : ℝ)
          = if T ≤ F η₀ J - ∑ J' : Finset V, pr J' * F η₀ J' then 1 else 0 := (if_pos hη₀_ge).symm
        _ ≤ ∑ η : {β // β ∈ I} → Bool,
              if T ≤ F η J - ∑ J' : Finset V, pr J' * F η J' then (1 : ℝ) else 0 :=
            single_le_sum
              (f := fun η => if T ≤ F η J - ∑ J' : Finset V, pr J' * F η J' then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (mem_univ η₀)
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- Bound `gradPlus ≤ Gbd` for each `η`
  have hgrad : ∀ η, ∀ J ∈ indepSets G U, SCN10.gradPlus G U (F η) J ≤ Gbd := by
    intro η J hJ
    refine (gradPlus_signed_sum_le G hd hAset S Bm hBm0 hflip I η hJ).trans ?_
    calc ∑ z : V, (∑ β ∈ I, Bm β z) ^ 2
        ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ) := hB2
      _ ≤ ((Cpc ^ 2 + 1) * Real.exp (-2 * cT * l)) * (2 * (m : ℝ)) := by
          have hsq : (Cpc * Real.exp (-cT * l)) ^ 2 ≤ (Cpc ^ 2 + 1) * Real.exp (-2 * cT * l) := by
            have hex : Real.exp (-cT * l) ^ 2 = Real.exp (-2 * cT * l) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [mul_pow, hex]
            nlinarith [Real.exp_pos (-2 * cT * l)]
          exact mul_le_mul hsq hI2m (Nat.cast_nonneg _) (by positivity)
      _ = Gbd := by rw [hGbddef]; ring
  set κ₀ : ℝ := cN10 d * t ^ (-(bN10 d : ℤ)) * Gbd with hκ₀def
  have hκ₀ : 0 < κ₀ := mul_pos (mul_pos (cN10_pos hd) (zpow_pos ht0 _)) hGbd
  -- Simplify `T ^ 2 / (4 * κ₀)`
  have hrate : T ^ 2 / (4 * κ₀) =
      (1 / (524288 * cN10 d * (Cpc ^ 2 + 1))) *
        Real.exp ((2 * cT - 2 * δ - 8 * (bN10 d : ℝ) * δ) * l) * (m : ℝ) := by
    have htz : t ^ (-(bN10 d : ℤ)) = Real.exp (8 * (bN10 d : ℝ) * δ * l) := by
      dsimp [t]
      rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    have ha2 : a ^ 2 = Real.exp (-2 * δ * l) := by
      dsimp [a]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hcomb : Real.exp (-2 * δ * l) /
        (Real.exp (8 * (bN10 d : ℝ) * δ * l) * Real.exp (-2 * cT * l)) =
        Real.exp ((2 * cT - 2 * δ - 8 * (bN10 d : ℝ) * δ) * l) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [hTdef, hκ₀def, hGbddef, htz]
    have hnum : (a * (m : ℝ) / 256) ^ 2 = a ^ 2 * (m : ℝ) ^ 2 / 65536 := by ring
    rw [hnum, ha2]
    have hcN : cN10 d ≠ 0 := (cN10_pos hd).ne'
    have hC1 : Cpc ^ 2 + 1 ≠ 0 := by positivity
    have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
    have he1 : Real.exp (8 * (bN10 d : ℝ) * δ * l) ≠ 0 := Real.exp_ne_zero _
    have he2 : Real.exp (-2 * cT * l) ≠ 0 := Real.exp_ne_zero _
    rw [← hcomb]
    field_simp [hcN, hC1, hmne, he1, he2]
    ring
  -- Cardinality of sign vectors: `2 ^ |I| ≤ exp(log 4 * m)`
  have hcard_η : (Fintype.card ({β // β ∈ I} → Bool) : ℝ) ≤ Real.exp (Real.log 4 * (m : ℝ)) := by
    have h1 : Fintype.card ({β // β ∈ I} → Bool) = 2 ^ I.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have h2 : 2 ^ I.card ≤ 4 ^ m := by
      calc 2 ^ I.card ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ 2) ^ m := by rw [pow_mul]
        _ = 4 ^ m := by norm_num
    have h3 : ((4 ^ m : ℕ) : ℝ) = Real.exp (Real.log 4 * (m : ℝ)) := by
      push_cast
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [h1, ← h3]
    exact_mod_cast h2
  calc ∑ J : Finset V, pr J * Probe3LEVELS.ind (∀ β ∈ I,
          max 1 (mR β / 32) ≤
            (I.filter (fun γ => 0 < uDPrime a S mS γ (bv (Aset ∪ J)))).card)
      ≤ ∑ J : Finset V, pr J * ∑ η : {β // β ∈ I} → Bool,
          Probe3LEVELS.ind (T ≤ F η J - ∑ J' : Finset V, pr J' * F η J') :=
        sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hpt J) (hpr0 J)
    _ = ∑ η : {β // β ∈ I} → Bool, ∑ J : Finset V, pr J *
          Probe3LEVELS.ind (T ≤ F η J - ∑ J' : Finset V, pr J' * F η J') := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _η : {β // β ∈ I} → Bool, Real.exp (-(T ^ 2 / (4 * κ₀))) :=
        sum_le_sum fun η _ =>
          subgauss_tail_of_gradPlus_le G hd hdeg U ht0 ht1 hGbd hT0 (F η) (hgrad η)
    _ = (Fintype.card ({β // β ∈ I} → Bool) : ℝ) * Real.exp (-(T ^ 2 / (4 * κ₀))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Real.exp (Real.log 4 * (m : ℝ)) * Real.exp (-(T ^ 2 / (4 * κ₀))) :=
        mul_le_mul_of_nonneg_right hcard_η (Real.exp_pos _).le
    _ = Real.exp (Real.log 4 * (m : ℝ) - T ^ 2 / (4 * κ₀)) := by
        rw [← Real.exp_add]; rfl
    _ ≤ Real.exp (-(A * (l : ℝ) * (m : ℝ))) := by
        rw [hrate]
        apply Real.exp_le_exp.2
        have hmul := mul_le_mul_of_nonneg_right hexp hmpos.le
        linarith

end Helpers

/-- **Node 6 (`n11_piece_tail`) proved** (`levels.md:189–192`): piece tail bounds for `E_{2t}[D']`
and `sup_A π_A[D'']`. -/
theorem n11_piece_tail_proof {d : ℕ} (hd : 2 ≤ d) : N11PieceTailStmt d := by
  intro hTour hNorm P C2t hP hTree B0 δ hB0 hδ hδmax ε Ce hCe hRep
  have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hct1 : 1 / 4 ≤ P.ct := hP.1
  have hct0 : 0 < P.ct := by linarith
  have hMctr : 1 ≤ P.Mctr := hP.2.2.2.2.2.1
  have hc0 : 0 < P.c0 := hP.2.2.2.2.2.2.2.2.1
  have hcR : 0 < cRParam P := lt_min one_pos (by positivity)
  have hCdeg0 : 0 ≤ cDeg d P := by
    unfold cDeg
    have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hMr : (1 : ℝ) ≤ (P.Mctr : ℝ) := by exact_mod_cast hMctr
    have h1 : 0 ≤ Real.log (4 * ((P.Mctr : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  have hA0 : 0 ≤ aTail d P B0 := by unfold aTail; positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ P.ct * Real.log d / 16 := min_le_left _ _
  have hε2 : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨Crow, Ccol, Cop, Cpc, hCrow, hCcol, hCop, hCpc, hnorm⟩ :=
    hNorm P C2t hP Ce ε hCe hε
  -- Exponent margins from `δ ≤ P.ct * log d / (64 * (bN10 d + 1))`
  set cT : ℝ := P.ct / 2 * Real.log d - 2 * ε with hcTdef
  have hδb : δ * ((bN10 d : ℝ) + 1) ≤ P.ct * Real.log d / 64 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * ((bN10 d : ℝ) + 1))).1 hδmax
    linarith
  have hδ64 : δ ≤ P.ct * Real.log d / 64 := by
    have : 0 ≤ δ * (bN10 d : ℝ) := by positivity
    linarith
  have hcTδ : 0 < cT - δ := by
    rw [hcTdef]; linarith
  have hcB : 0 < 2 * cT - 2 * δ - 8 * (bN10 d : ℝ) * δ := by
    rw [hcTdef]; linarith
  -- Thresholds for large `l`
  obtain ⟨r1, hr1⟩ := exists_exp_decay_le (x := 2) (c := 8 * δ) (b := 1) (by positivity) one_pos
  obtain ⟨r2, hr2⟩ := exists_exp_decay_le (x := 2 * Cpc ^ 2) (c := cT - δ) (b := 1 / 1024)
    hcTδ (by norm_num)
  obtain ⟨r3, hr3⟩ := exists_exp_decay_le (x := 8 * Crow) (c := (13 / 2) * δ) (b := 1 / 2048)
    (by positivity) (by norm_num)
  obtain ⟨r4, hr4⟩ := exists_lin_add_le_const_exp (A := aTail d P B0) (B := 0)
    (k := 1 / 2048) (c := cT - δ) hA0 le_rfl (by norm_num) hcTδ
  have hcN10 : 0 < cN10 d := cN10_pos hd
  obtain ⟨r5, hr5⟩ := exists_lin_add_le_const_exp (A := aTail d P B0) (B := Real.log 4)
    (k := 1 / (524288 * cN10 d * (Cpc ^ 2 + 1)))
    (c := 2 * cT - 2 * δ - 8 * (bN10 d : ℝ) * δ)
    hA0 (Real.log_nonneg (by norm_num)) (by positivity) hcB
  set r0 : ℕ := max 1 (max r1 (max r2 (max r3 (max r4 r5)))) with hr0def
  have hr01 : 1 ≤ r0 := le_max_left _ _
  refine ⟨r0, 16, hr01, by norm_num, ?_⟩
  intro V _ _ G _ hdeg l hl Zc hZc Λ _ _ L hLok
  have hl1 : 1 ≤ l := le_trans hr01 hl
  have hlr1 : r1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hlr2 : r2 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl
  have hlr3 : r3 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hl
  have hlr4 : r4 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hl
  have hlr5 : r5 ≤ l := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hl
  set a := Real.exp (-δ * l) with hadef
  set t := Real.exp (-8 * δ * l) with htdef
  set Lm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * lW G d (L.aPre α) (L.T₁ α) (L.T₂ α) (C2t * l) z with hLmdef
  set Bm : Λ → V → ℝ := fun α z =>
    Ce * Real.exp (ε * l) * qW d (L.aPre α) (L.T₁ α) (L.T₂ α) z with hBmdef
  obtain ⟨hrowL, _, _, _, hpiece, _⟩ := hnorm V G hdeg l hl1 Zc hZc L hLok
  have hLm0 : ∀ α z, 0 ≤ Lm α z := fun α z =>
    mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (lW_nonneg _ _ _ _ _ _ _)
  have hBm0 : ∀ α z, 0 ≤ Bm α z := fun α z =>
    mul_nonneg (mul_nonneg hCe (Real.exp_pos _).le) (qW_nonneg _ _ _ _ _)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : 2 * t ≤ 1 := by
    have := hr1 l hlr1
    rwa [show -(8 * δ) * (l : ℝ) = -8 * δ * l by ring] at this
  constructor
  · -- Part A: `E_{2t}[D']`
    refine exp_dFunc_le_of_piece_tail hd hTour hP hB0 G hdeg hl1 L hLok
      (bernLaw V (2 * t)) (fun θ => bernLaw_nonneg (by linarith) ht1 θ)
      (fun θ α => uPrime a Lm θ α) (fun θ α => ⟨ramp_nonneg _ _ _, ramp_le_one _ _ _⟩) ?_
    intro I hconn hcard α hαI
    have hL2 : ∑ z, (∑ β ∈ I, Lm β z) ^ 2 ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ) := by
      have h := (hpiece I hconn hcard).1 (fun _ => 1)
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h
    have hbig : 2 * Cpc ^ 2 * Real.exp (-cT * l) ≤ a / 1024 := by
      have h2 := hr2 l hlr2
      have hexp_eq : Real.exp (-cT * l) = Real.exp (-(cT - δ) * l) * a := by
        rw [hadef, ← Real.exp_add]; congr 1; ring
      calc 2 * Cpc ^ 2 * Real.exp (-cT * l)
          = (2 * Cpc ^ 2 * Real.exp (-(cT - δ) * l)) * a := by rw [hexp_eq]; ring
        _ ≤ (1 / 1024) * a := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = a / 1024 := by ring
    have hmean : 8 * Crow * t * Real.exp (2 * ε * l) ≤ a / 2048 := by
      have h3 := hr3 l hlr3
      have hex : t * Real.exp (2 * ε * l) ≤ Real.exp (-(13 / 2 * δ) * l) * a := by
        rw [htdef, hadef, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        nlinarith
      calc 8 * Crow * t * Real.exp (2 * ε * l)
          = 8 * Crow * (t * Real.exp (2 * ε * l)) := by ring
        _ ≤ 8 * Crow * (Real.exp (-(13 / 2 * δ) * l) * a) :=
            mul_le_mul_of_nonneg_left hex (by positivity)
        _ = (8 * Crow * Real.exp (-(13 / 2 * δ) * l)) * a := by ring
        _ ≤ (1 / 2048) * a := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = a / 2048 := by ring
    have hexp : aTail d P B0 * (l : ℝ) ≤ (1 / 2048) * (a / Real.exp (-cT * l)) := by
      have h4 := hr4 l hlr4
      have hdiv : a / Real.exp (-cT * l) = Real.exp ((cT - δ) * l) := by
        rw [hadef, ← Real.exp_sub]; congr 1; ring
      rw [hdiv]; linarith
    exact bern_piece_tail (Real.exp_pos _) ht0 ht1 rfl hCrow hCpc Lm hLm0
      (L.mR P.c0 l) I α hαI (L.one_le_mR P.c0 l α) (hcard α hαI)
      (fun β _ => hrowL β) hL2 hbig hmean hexp
  · -- Part B: `sup_A π_A[D'']`
    intro Aset hAset
    set U := SCN10.availS G univ Aset
    set lamt := lamc d * Real.exp (-t)
    set pr := SCN10.hcPr G (fun _ => lamt) U
    have hlamt0 : ∀ _ : V, 0 ≤ lamt := fun _ => mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
    -- Extract flip bound `|L.S G α σ - L.S G α (flipAt σ z)| ≤ Bm α z` from `hRep`
    have hflip : ∀ α z σ, 0 < SCCutsPre.muC G d σ →
        0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
        |L.S G α σ - L.S G α (SCProb.flipAt σ z)| ≤ Bm α z := by
      intro α z σ hσ hσf
      obtain ⟨_, _, _, _, _, _, hf⟩ := hRep V G hdeg (L.aPre α) (L.T₁ α) (L.T₂ α) l hl1
        (hLok.2.2.2.1 α)
      have hsgn : |L.sgn α| = 1 := by rcases hLok.1 α with h | h <;> simp [h]
      unfold LabLevel.S
      rw [← mul_sub, abs_mul, hsgn, one_mul]
      exact hf z σ hσ hσf
    -- Rewrite `piAnn` as `∑ J, pr J * ...` and apply the piece-summing engine
    unfold piAnn
    rw [SCN10.hcE_eq_sum_hcPr]
    refine exp_dFunc_le_of_piece_tail hd hTour hP hB0 G hdeg hl1 L hLok
      pr (SCN10.hcPr_nonneg hlamt0 U)
      (fun J α => uDPrime a (L.S G) (fun β => piAnn G d t Aset (L.S G β)) α (bv (Aset ∪ J)))
      (fun J α => ⟨ramp_nonneg _ _ _, ramp_le_one _ _ _⟩) ?_
    intro I hconn hcard α hαI
    have hB2 : ∑ z, (∑ β ∈ I, Bm β z) ^ 2 ≤ (Cpc * Real.exp (-cT * l)) ^ 2 * (I.card : ℝ) := by
      have h := (hpiece I hconn hcard).2 (fun _ => 1)
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h
    exact piAnn_piece_tail G hd hdeg hAset hδ hl1 hCpc (L.S G) Bm hBm0 hflip
      (L.mR P.c0 l) I α hαI (L.one_le_mR P.c0 l α) (hcard α hαI) hB2 (hr5 l hlr5)

end CritFPTAS.SCLevelsN1518.N
