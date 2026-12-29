import CritFPTAS.SCStaticDefs
import CritFPTAS.ScaleHYPM
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.ScaleTaylor
import CritFPTAS.AHULocal
import CritFPTAS.AHGibbs
import CritFPTAS.AHPivotData
import CritFPTAS.SCGenS1
import CritFPTAS.SCGenOrdPath
import CritFPTAS.SCAngSSM
import CritFPTAS.snprobFinal
import CritFPTAS.AngularMax

/-!
# SC-STATIC node [Y3]: proof (the frozen type `Y3Stmt`)

Source: `proof/static.md:56–153` (§2, with (Y4), (Y5), §2.1, §2.2), R-16 (`h₂ = 3/2`, `α = 1/2`),
R-14 (HYP-M `hypm` for moments of order `> 2`), Lemma S1 (`SCGen.lemmaS1`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace Y3

open Finset

/-! ## §1. Elementary bounds, report algebra, `A^B`, `A_ρ`, and Lemma S1 for `D₀` -/

section Elem

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem mass_nonneg (d t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity

theorem gibbsMarg_mem (hd : 2 ≤ d) (v : V) : 0 ≤ AH.gibbsMarg P v ∧ AH.gibbsMarg P v ≤ 1 := by
  classical
  unfold AH.gibbsMarg AH.hardcoreProb
  have hZ : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hl := (lamc_pos hd).le
  refine ⟨div_nonneg (Finset.sum_nonneg fun I _ => by split_ifs <;> positivity) hZ.le,
    (div_le_one hZ).2 ?_⟩
  unfold Z
  exact Finset.sum_le_sum fun I _ => by split_ifs <;> [exact le_rfl; exact pow_nonneg hl _]

theorem biasAt_sq_le_one (hd : 2 ≤ d) (v : V) : AH.biasAt P v ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := gibbsMarg_mem P hd v
  have hp0 := AH.p0_pos d
  have hp1 := AH.p0_lt_one (by omega : 1 ≤ d)
  unfold AH.biasAt
  have ha : -1 ≤ AH.gibbsMarg P v - AH.p0 d := by linarith
  have hb : AH.gibbsMarg P v - AH.p0 d ≤ 1 := by linarith
  nlinarith

theorem repRate_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (z : V) :
    0 ≤ repRate P ε z ∧ repRate P ε z ≤ ε := by
  unfold repRate
  have hsq := biasAt_sq_le_one P hd z
  exact ⟨mul_nonneg hε0 (sq_nonneg _), by nlinarith⟩

theorem oddsF_pos (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < oddsF d a := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  unfold oddsF
  exact div_pos (by linarith) (by have := div_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith)

theorem oddsF_le_one (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1) : oddsF d a ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hq : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha0 (by linarith)
  unfold oddsF
  rw [div_le_one (by linarith)]
  linarith

theorem ordFac_pos (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (z : V) : 0 < ordFac P Qd w ρ z := by
  classical
  unfold ordFac
  refine Finset.prod_pos fun k _ => ?_
  split_ifs
  · exact one_pos
  · refine Finset.prod_pos fun s _ => ?_
    split_ifs
    · exact oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2
    · exact one_pos

theorem ordFac_le_one (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (z : V) : ordFac P Qd w ρ z ≤ 1 := by
  classical
  unfold ordFac
  refine Finset.prod_le_one₀ (fun k _ => ?_) (fun k _ => ?_)
  · split_ifs
    · exact zero_le_one
    · refine Finset.prod_nonneg fun s _ => ?_
      split_ifs
      · exact (oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2).le
      · exact zero_le_one
  · split_ifs
    · exact le_rfl
    · refine Finset.prod_le_one₀ (fun s _ => ?_) (fun s _ => ?_)
      · split_ifs
        · exact (oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2).le
        · exact zero_le_one
      · split_ifs
        · exact oddsF_le_one hd (Qd.node_mem _).1.le (Qd.node_mem _).2
        · exact le_rfl

theorem actG_nonneg (hd : 2 ≤ d) (z : V) : 0 ≤ actG P z := by
  classical
  unfold actG; split_ifs; exact (lamc_pos hd).le; exact le_rfl

theorem actH_nonneg (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (z : V) : 0 ≤ actH P Qd w ρ z := by
  classical
  unfold actH; split_ifs
  · exact mul_nonneg (lamc_pos hd).le (ordFac_pos P hd Qd w ρ z).le
  · exact le_rfl

theorem actH_supp {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m)
    (z : V) (h : actG P z = 0) : actH P Qd w ρ z = 0 := by
  classical
  unfold actG at h; unfold actH
  by_cases hz : z ∈ P.S
  · rw [if_pos hz] at h; split_ifs <;> simp [h]
  · rw [if_neg (fun h' => hz h'.1)]

theorem D0_nonneg {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) :
    0 ≤ D0 P Qd w ρ := by
  classical
  unfold D0
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun s _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl

theorem biasCharge_eq_sum : ∀ (t : ℕ) (w : Word d t), P.live w →
    AH.biasCharge P t w = ∑ k : Fin t, AH.vertexCost P (AH.pivAt P w k)
  | 0, w, _ => by simp [AH.biasCharge, cumSum]
  | t + 1, w, hl => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hlt : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by rw [← hw]; exact hl)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    have ih := biasCharge_eq_sum t (Fin.tail w) hlt
    rw [Fin.sum_univ_castSucc]
    simp only [AH.pivAt_castSucc]
    rw [← ih]
    have e1 : AH.biasCharge P (t + 1) w = AH.biasCharge P t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => AH.vertexCost P st.cur
          | none => 0) else 0) := rfl
    rw [e1, if_pos (show P.liveP t (Fin.tail w) from hlt), hst]
    congr 1
    have hp : AH.pivAt P w (Fin.last t) = bs.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hbs]
    rw [hp, hcur]

theorem Y0_le_biasCharge {t : ℕ} (w : Word d t) (hl : P.live w) :
    Y0 P w ≤ AH.biasCharge P t w := by
  rw [biasCharge_eq_sum P t w hl]
  unfold Y0
  refine Finset.sum_le_sum fun k _ => ?_
  unfold AH.vertexCost
  exact Finset.single_le_sum (f := fun u => AH.biasAt P u ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_insert_self _ _)

theorem indepSets_GS_eq : indepSets P.GS P.S = indepSets P.G P.S := by
  ext I
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨hS, hI⟩ => ⟨hS, fun x hx y hy hadj => hI x hx y hy ⟨hadj, hS hx, hS hy⟩⟩,
    fun ⟨hS, hI⟩ => ⟨hS, fun x hx y hy hadj => hI x hx y hy hadj.1⟩⟩

theorem isIndep_GS_iff_G {I : Finset V} (hIS : I ⊆ P.S) : IsIndep P.GS I ↔ IsIndep P.G I :=
  ⟨fun h x hx y hy hadj => h x hx y hy ⟨hadj, hIS hx, hIS hy⟩,
   fun h x hx y hy hadj => h x hx y hy hadj.1⟩

end Elem

/-! ### Report kernel and report law algebra -/

section RepAlg

variable {V : Type*} [Fintype V] [DecidableEq V]

def kz (τ : V → ℝ) (σ : V → Bool) (z : V) (b : Bool) : ℝ :=
  if σ z then (if b then τ z else 1 - τ z) else (if b then 0 else 1)

theorem repK_eq (τ : V → ℝ) (σ B : V → Bool) : repK τ σ B = ∏ z, kz τ σ z (B z) := rfl

theorem kz_nonneg {τ : V → ℝ} (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (σ : V → Bool) (z : V) (b : Bool) :
    0 ≤ kz τ σ z b := by
  unfold kz; have := hτ z; split_ifs <;> linarith

theorem sum_kz (τ : V → ℝ) (σ : V → Bool) (z : V) : ∑ b, kz τ σ z b = 1 := by
  rw [Fintype.sum_bool]; unfold kz; by_cases h : σ z = true <;> simp [h]

theorem repK_nonneg {τ : V → ℝ} (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (σ B : V → Bool) :
    0 ≤ repK τ σ B :=
  Finset.prod_nonneg fun z _ => kz_nonneg hτ σ z (B z)

theorem sum_repK (τ : V → ℝ) (σ : V → Bool) : ∑ B, repK τ σ B = 1 := by
  simp_rw [repK_eq]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun z _ => sum_kz τ σ z

theorem sum_repK_ind (τ : V → ℝ) (σ : V → Bool) (z₀ : V) :
    ∑ B, repK τ σ B * (if B z₀ then 1 else 0) = τ z₀ * SCPositive.spinR σ z₀ := by
  have e : ∀ B : V → Bool, repK τ σ B * (if B z₀ then 1 else 0) =
      ∏ z, (kz τ σ z (B z) * (if z = z₀ then (if B z then 1 else 0) else 1)) := fun B => by
    rw [Finset.prod_mul_distrib, repK_eq, Finset.prod_ite_eq' univ z₀]; simp
  simp_rw [e]
  rw [← Fintype.prod_sum (fun z b => kz τ σ z b * if z = z₀ then (if b = true then 1 else 0) else 1)]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ z₀)]
  have h1 : ∏ z ∈ univ.erase z₀, ∑ b, kz τ σ z b * (if z = z₀ then (if b then 1 else 0) else 1) =
      1 := Finset.prod_eq_one fun z hz => by
    simp only [if_neg (Finset.ne_of_mem_erase hz), mul_one]; exact sum_kz τ σ z
  rw [h1, mul_one, Fintype.sum_bool]
  by_cases h : σ z₀ = true <;> simp [kz, SCPositive.spinR, h]

theorem repLaw_nonneg {μ : (V → Bool) → ℝ} {τ : V → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (B : V → Bool) : 0 ≤ repLaw μ τ B :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hμ σ) (repK_nonneg hτ σ B)

theorem sum_repLaw {μ : (V → Bool) → ℝ} (hμ1 : ∑ σ, μ σ = 1) (τ : V → ℝ) :
    ∑ B, repLaw μ τ B = 1 := by
  unfold repLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_repK, mul_one]
  exact hμ1

theorem repLaw_ac {G : SimpleGraph V} [DecidableRel G.Adj] {lamG lamH τ : V → ℝ}
    (hG : ∀ z, 0 ≤ lamG z) (hH : ∀ z, 0 ≤ lamH z) (hsupp : ∀ z, lamG z = 0 → lamH z = 0)
    (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (B : V → Bool)
    (hB : repLaw (SCProb.hcMu G lamG) τ B = 0) :
    repLaw (SCProb.hcMu G lamH) τ B = 0 := by
  have hμG0 := (SCProb.hcMu_prob G lamG hG).1
  have hμH0 := (SCProb.hcMu_prob G lamH hH).1
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
    mul_nonneg (hμG0 σ) (repK_nonneg hτ σ B)).1 hB
  refine Finset.sum_eq_zero fun σ _ => ?_
  rcases (hμH0 σ).lt_or_eq with hpos | hzero
  · have hGpos : 0 < SCProb.hcMu G lamG σ := by
      have hw : 0 < SCProb.hcWeight G lamH σ := by
        by_contra hc; push Not at hc
        have hnn : 0 ≤ SCProb.hcWeight G lamH σ := by
          unfold SCProb.hcWeight; split_ifs
          · exact Finset.prod_nonneg fun z _ => hH z
          · exact le_rfl
        have : SCProb.hcMu G lamH σ = 0 := by
          unfold SCProb.hcMu; rw [le_antisymm hc hnn, zero_div]
        linarith
      unfold SCProb.hcWeight at hw
      split_ifs at hw with hind
      · have hwG : 0 < SCProb.hcWeight G lamG σ := by
          unfold SCProb.hcWeight; rw [if_pos hind]
          refine Finset.prod_pos fun z hz => ?_
          rcases (hG z).lt_or_eq with h | h
          · exact h
          · exfalso; have := Finset.prod_eq_zero hz (hsupp z h.symm); linarith
        have hZ : 0 < ∑ τ', SCProb.hcWeight G lamG τ' := lt_of_lt_of_le hwG
          (Finset.single_le_sum (f := fun τ' => SCProb.hcWeight G lamG τ')
            (fun τ' _ => by unfold SCProb.hcWeight; split_ifs
                            · exact Finset.prod_nonneg fun z _ => hG z
                            · exact le_rfl) (Finset.mem_univ σ))
        exact div_pos hwG hZ
      · exact absurd hw (lt_irrefl 0)
    rcases mul_eq_zero.1 (h0 σ (Finset.mem_univ σ)) with h1 | h1
    · linarith
    · rw [h1, mul_zero]
  · rw [← hzero, zero_mul]

/-- Report hit indicator within graph distance `l` in `G` from `v`. -/
def hitBall (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) (v : V) (B : V → Bool) : Prop :=
  ∃ z ∈ SCClkRows.ballG G v l, B z = true

open Classical in
/-- Expected indicator of a report within radius `l` is at most the ball sum of report rates. -/
theorem repLaw_hitBall_le {G : SimpleGraph V} [DecidableRel G.Adj] {μ : (V → Bool) → ℝ}
    {τ : V → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1)
    (l : ℕ) (v : V) :
    ∑ B, repLaw μ τ B * (if hitBall G l v B then 1 else 0) ≤
      SCClkRows.ballSum G τ l v := by
  have hpt : ∀ B : V → Bool, (if hitBall G l v B then (1 : ℝ) else 0) ≤
      ∑ z ∈ SCClkRows.ballG G v l, (if B z then 1 else 0) := fun B => by
    split_ifs with h
    · obtain ⟨z, hz, hBz⟩ := h
      calc (1 : ℝ) = if B z then 1 else 0 := by simp [hBz]
        _ ≤ _ := Finset.single_le_sum (f := fun z => if B z then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hz
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ B, repLaw μ τ B * (if hitBall G l v B then 1 else 0)
      ≤ ∑ B, repLaw μ τ B * ∑ z ∈ SCClkRows.ballG G v l, (if B z then 1 else 0) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hpt B) (repLaw_nonneg hμ0 hτ B)
    _ = ∑ z ∈ SCClkRows.ballG G v l, ∑ B, repLaw μ τ B * (if B z then 1 else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ z ∈ SCClkRows.ballG G v l, τ z := by
        refine Finset.sum_le_sum fun z _ => ?_
        have e : ∑ B, repLaw μ τ B * (if B z then 1 else 0) =
            τ z * ∑ σ, μ σ * SCPositive.spinR σ z := by
          unfold repLaw
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc, ← Finset.mul_sum, sum_repK_ind]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
        rw [e]
        have hm1 : ∑ σ, μ σ * SCPositive.spinR σ z ≤ 1 := by
          calc ∑ σ, μ σ * SCPositive.spinR σ z ≤ ∑ σ, μ σ :=
                Finset.sum_le_sum fun σ _ => by
                  unfold SCPositive.spinR; split_ifs <;> nlinarith [hμ0 σ]
            _ = 1 := hμ1
        nlinarith [(hτ z).1]

end RepAlg

/-! ### Conditional report law `lamB`, `AwB`, and `AB` -/

section CondRep

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The set of reporting sites. -/
def repSet (B : V → Bool) : Finset V := univ.filter fun z => B z = true

open Classical in
/-- Modified activities (`static.md:81`): `0` on `N[B]` and off `S`, `λ_c(1 - t_z)` elsewhere. -/
def lamB (ε : ℝ) (B : V → Bool) (z : V) : ℝ :=
  if z ∈ P.S ∧ B z = false ∧ ∀ u, P.GS.Adj z u → B u = false then
    lamc d * (1 - repRate P ε z)
  else 0

theorem lamB_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) (z : V) :
    0 ≤ lamB P ε B z ∧ lamB P ε B z ≤ lamc d := by
  classical
  unfold lamB
  have ht := repRate_bounds P hd hε0 z
  have hl := lamc_pos hd
  split_ifs
  · exact ⟨mul_nonneg hl.le (by linarith), by nlinarith⟩
  · exact ⟨le_rfl, hl.le⟩

theorem lamB_eq_zero_of_notMem (ε : ℝ) (B : V → Bool) {z : V} (hz : z ∉ P.S) :
    lamB P ε B z = 0 := by
  classical
  unfold lamB; rw [if_neg (fun h => hz h.1)]

theorem lamB_eq_zero_of_rep (ε : ℝ) (B : V → Bool) {z : V} (hz : B z = true) :
    lamB P ε B z = 0 := by
  classical
  unfold lamB; rw [if_neg (fun h => by rw [hz] at h; exact Bool.noConfusion h.2.1)]

theorem lamB_eq_zero_of_adj_rep (ε : ℝ) (B : V → Bool) {z u : V} (hadj : P.GS.Adj z u)
    (hu : B u = true) : lamB P ε B z = 0 := by
  classical
  unfold lamB; rw [if_neg (fun h => by have := h.2.2 u hadj; rw [hu] at this; cases this)]

/-- Factorization of `λ_c^{|I|} · repK(I, B)` via `lamB`: vanishes unless `repSet B ⊆ I`. -/
theorem weight_mul_repK_eq (ε : ℝ) (B : V → Bool) {I : Finset V} (hI : I ∈ indepSets P.G P.S) :
    lamc d ^ I.card * repK (repRate P ε) (fun z => decide (z ∈ I)) B =
      if repSet B ⊆ I then
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * ∏ z ∈ I \ repSet B, lamB P ε B z
      else 0 := by
  classical
  have hIS : I ⊆ P.S := (Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1)
  have hind : IsIndep P.G I := (Finset.mem_filter.1 hI).2
  by_cases hsub : repSet B ⊆ I
  · rw [if_pos hsub]
    have hrepK : repK (repRate P ε) (fun z => decide (z ∈ I)) B =
        (∏ z ∈ repSet B, repRate P ε z) * ∏ z ∈ I \ repSet B, (1 - repRate P ε z) := by
      unfold repK
      have hsplit : (univ : Finset V) = (repSet B ∪ (I \ repSet B)) ∪ (univ \ I) := by
        ext z; simp only [mem_union, mem_sdiff, mem_univ, true_and]
        by_cases hz : z ∈ I
        · by_cases hB : z ∈ repSet B <;> simp [hz, hB]
        · have hB : z ∉ repSet B := fun h => hz (hsub h)
          simp [hz, hB]
      have hd1 : Disjoint (repSet B ∪ (I \ repSet B)) (univ \ I) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        have hzI : z ∈ I := by
          rcases mem_union.1 hz with h | h
          · exact hsub h
          · exact (mem_sdiff.1 h).1
        exact (mem_sdiff.1 hz').2 hzI
      have hd2 : Disjoint (repSet B) (I \ repSet B) := disjoint_sdiff
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hd1, Finset.prod_union hd2]
      have h1 : ∏ z ∈ repSet B, (if decide (z ∈ I) then
            (if B z then repRate P ε z else 1 - repRate P ε z) else (if B z then 0 else 1)) =
          ∏ z ∈ repSet B, repRate P ε z := Finset.prod_congr rfl fun z hz => by
        have hBz : B z = true := (mem_filter.1 hz).2
        simp [hsub hz, hBz]
      have h2 : ∏ z ∈ I \ repSet B, (if decide (z ∈ I) then
            (if B z then repRate P ε z else 1 - repRate P ε z) else (if B z then 0 else 1)) =
          ∏ z ∈ I \ repSet B, (1 - repRate P ε z) := Finset.prod_congr rfl fun z hz => by
        have hzI := (mem_sdiff.1 hz).1
        have hBz : B z = false := by
          have := (mem_sdiff.1 hz).2
          simp only [repSet, mem_filter, mem_univ, true_and, Bool.not_eq_true] at this
          exact this
        simp [hzI, hBz]
      have h3 : ∏ z ∈ univ \ I, (if decide (z ∈ I) then
            (if B z then repRate P ε z else 1 - repRate P ε z) else (if B z then 0 else 1)) = 1 :=
        Finset.prod_eq_one fun z hz => by
          have hzI := (mem_sdiff.1 hz).2
          have hBz : B z = false := by
            by_contra h
            have hBt : B z = true := Bool.eq_true_of_not_eq_false h
            exact hzI (hsub (mem_filter.2 ⟨mem_univ z, hBt⟩))
          simp only [hzI, decide_false, Bool.false_eq_true, ↓reduceIte, hBz]
      rw [h1, h2, h3, mul_one]
    rw [hrepK]
    have hcard : I.card = (repSet B).card + (I \ repSet B).card := by
      have h1 := Finset.card_union_of_disjoint (s := repSet B) (t := I \ repSet B) disjoint_sdiff
      rw [Finset.union_sdiff_of_subset hsub] at h1
      exact h1
    rw [hcard, pow_add]
    have hlam : ∀ z ∈ I \ repSet B, lamB P ε B z = lamc d * (1 - repRate P ε z) := by
      intro z hz
      have hzI := (mem_sdiff.1 hz).1
      have hBz : B z = false := by
        have := (mem_sdiff.1 hz).2
        simp only [repSet, mem_filter, mem_univ, true_and, Bool.not_eq_true] at this
        exact this
      unfold lamB
      rw [if_pos]
      refine ⟨hIS hzI, hBz, fun u hadj => ?_⟩
      by_contra h
      have hBu : B u = true := by cases hB : B u <;> simp_all
      exact hind z hzI u (hsub (mem_filter.2 ⟨mem_univ u, hBu⟩)) hadj.1
    rw [Finset.prod_congr rfl hlam, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const]
    ring
  · rw [if_neg hsub]
    obtain ⟨z, hzB, hzI⟩ := Finset.not_subset.1 hsub
    have hBz : B z = true := (mem_filter.1 hzB).2
    have h0 : repK (repRate P ε) (fun x => decide (x ∈ I)) B = 0 := by
      unfold repK
      exact Finset.prod_eq_zero (mem_univ z) (by simp [hzI, hBz])
    rw [h0, mul_zero]

/-- Sum of `λ_c^{|I|} repK(I, B)` over `I ⊆ R` factors through `SCGen.Zf P.G (lamB P ε B) R`. -/
theorem sum_indep_repK_eq (ε : ℝ) (B : V → Bool) {R : Finset V} (hRS : R ⊆ P.S) :
    ∑ I ∈ indepSets P.G P.S,
        (if Disjoint I (P.S \ R) then
          lamc d ^ I.card * repK (repRate P ε) (fun z => decide (z ∈ I)) B else 0) =
      if repSet B ∈ indepSets P.G P.S ∧ repSet B ⊆ R then
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * SCGen.Zf P.G (lamB P ε B) R
      else 0 := by
  classical
  have hdis_iff : ∀ I ∈ indepSets P.G P.S, Disjoint I (P.S \ R) ↔ I ⊆ R := fun I hI => by
    have hIS : I ⊆ P.S := (mem_powerset.1 (mem_filter.1 hI).1)
    constructor
    · intro h x hx; by_contra hxR; exact Finset.disjoint_left.1 h hx (mem_sdiff.2 ⟨hIS hx, hxR⟩)
    · intro h; exact Finset.disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (h hx)
  have hLHS : ∑ I ∈ indepSets P.G P.S,
      (if Disjoint I (P.S \ R) then
        lamc d ^ I.card * repK (repRate P ε) (fun z => decide (z ∈ I)) B else 0) =
      ∑ I ∈ indepSets P.G R,
        (if repSet B ⊆ I then
          (∏ z ∈ repSet B, lamc d * repRate P ε z) * ∏ z ∈ I \ repSet B, lamB P ε B z else 0) := by
    rw [← Finset.sum_filter]
    have hfeq : (indepSets P.G P.S).filter (fun I => Disjoint I (P.S \ R)) = indepSets P.G R := by
      ext I
      simp only [mem_filter, indepSets, mem_powerset]
      constructor
      · rintro ⟨⟨hIS, hind⟩, hdis⟩
        exact ⟨fun x hx => by by_contra hxR; exact Finset.disjoint_left.1 hdis hx (mem_sdiff.2 ⟨hIS hx, hxR⟩), hind⟩
      · rintro ⟨hIR, hind⟩
        exact ⟨⟨hIR.trans hRS, hind⟩, Finset.disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (hIR hx)⟩
    rw [hfeq]
    refine Finset.sum_congr rfl fun I hI => ?_
    exact weight_mul_repK_eq P ε B (by
      simp only [indepSets, mem_filter, mem_powerset] at hI ⊢
      exact ⟨hI.1.trans hRS, hI.2⟩)
  rw [hLHS]
  by_cases hB : repSet B ∈ indepSets P.G P.S ∧ repSet B ⊆ R
  · rw [if_pos hB]
    obtain ⟨hBind, hBR⟩ := hB
    have hBis : IsIndep P.G (repSet B) := (mem_filter.1 hBind).2
    have hBS : repSet B ⊆ P.S := mem_powerset.1 (mem_filter.1 hBind).1
    unfold SCGen.Zf
    rw [Finset.mul_sum]
    -- Restrict both sums to terms where `I \ repSet B` (resp. `J`) is disjoint from `N[repSet B]`
    have hsum1 : ∑ I ∈ indepSets P.G R,
        (if repSet B ⊆ I then (∏ z ∈ repSet B, lamc d * repRate P ε z) *
          ∏ z ∈ I \ repSet B, lamB P ε B z else 0) =
        ∑ I ∈ (indepSets P.G R).filter (fun I => repSet B ⊆ I),
          (∏ z ∈ repSet B, lamc d * repRate P ε z) * ∏ z ∈ I \ repSet B, lamB P ε B z := by
      rw [Finset.sum_filter]
    rw [hsum1]
    set goodJ := (indepSets P.G R).filter (fun J => ∀ z ∈ J, B z = false ∧ ∀ u, P.GS.Adj z u → B u = false)
    have hsum2 : ∑ J ∈ indepSets P.G R,
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * ∏ z ∈ J, lamB P ε B z =
        ∑ J ∈ goodJ, (∏ z ∈ repSet B, lamc d * repRate P ε z) * ∏ z ∈ J, lamB P ε B z := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hJg => ?_).symm
      have : ∃ z ∈ J, ¬ (B z = false ∧ ∀ u, P.GS.Adj z u → B u = false) := by
        by_contra hc; push Not at hc; exact hJg (mem_filter.2 ⟨hJ, hc⟩)
      obtain ⟨z, hzJ, hbad⟩ := this
      have h0 : lamB P ε B z = 0 := by
        unfold lamB; rw [if_neg (fun h => hbad ⟨h.2.1, h.2.2⟩)]
      rw [Finset.prod_eq_zero hzJ h0, mul_zero]
    rw [hsum2]
    refine Finset.sum_bij' (fun I _ => I \ repSet B) (fun J _ => repSet B ∪ J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨hIR', hsub⟩ := mem_filter.1 hI
      have hIR : I ⊆ R := mem_powerset.1 (mem_filter.1 hIR').1
      have hind : IsIndep P.G I := (mem_filter.1 hIR').2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hIR),
        fun x hx y hy => hind x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1⟩, fun z hz => ?_⟩
      have hzI := (mem_sdiff.1 hz).1
      have hzB := (mem_sdiff.1 hz).2
      refine ⟨?_, fun u hadj => ?_⟩
      · cases hBz : B z
        · rfl
        · exfalso; exact hzB (mem_filter.2 ⟨mem_univ z, hBz⟩)
      · cases hBu : B u
        · rfl
        · exfalso; exact hind z hzI u (hsub (mem_filter.2 ⟨mem_univ u, hBu⟩)) hadj.1
    · intro J hJ
      obtain ⟨hJR', hgood⟩ := mem_filter.1 hJ
      have hJR : J ⊆ R := mem_powerset.1 (mem_filter.1 hJR').1
      have hindJ : IsIndep P.G J := (mem_filter.1 hJR').2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (union_subset hBR hJR), ?_⟩, subset_union_left⟩
      intro x hx y hy hadj
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hBis x hx y hy hadj
      · have hBx : B x = true := (mem_filter.1 hx).2
        have := (hgood y hy).2 x ⟨hadj.symm, hRS (hJR hy), hBS hx⟩
        rw [hBx] at this; cases this
      · have hBy : B y = true := (mem_filter.1 hy).2
        have := (hgood x hx).2 y ⟨hadj, hRS (hJR hx), hBS hy⟩
        rw [hBy] at this; cases this
      · exact hindJ x hx y hy hadj
    · intro I hI; exact Finset.union_sdiff_of_subset (mem_filter.1 hI).2
    · intro J hJ
      have hdis : Disjoint (repSet B) J := by
        rw [Finset.disjoint_left]
        intro z hzB hzJ
        have hBt : B z = true := (mem_filter.1 hzB).2
        have hBf : B z = false := ((mem_filter.1 hJ).2 z hzJ).1
        rw [hBt] at hBf; cases hBf
      exact Finset.union_sdiff_cancel_left hdis
    · intro _ _; rfl
  · rw [if_neg hB]
    refine Finset.sum_eq_zero fun I hI => ?_
    split_ifs with hsub
    · exfalso; apply hB
      have hIR : I ⊆ R := mem_powerset.1 (mem_filter.1 hI).1
      have hindI : IsIndep P.G I := (mem_filter.1 hI).2
      exact ⟨mem_filter.2 ⟨mem_powerset.2 ((hsub.trans hIR).trans hRS),
        fun x hx y hy => hindI x (hsub hx) y (hsub hy)⟩, hsub.trans hIR⟩
    · rfl

/-- `muG` in terms of `indepSets P.G P.S` via `SCProb.hc_transfer`. -/
theorem sum_muG_eq (g : Finset V → ℝ) :
    ∑ σ, muG P σ * g (SCProb.occSet σ) =
      (∑ I ∈ indepSets P.G P.S, lamc d ^ I.card * g I) / Z P.G (lamc d) P.S := by
  classical
  have hS : ∀ z, z ∉ P.S → actG P z = 0 := fun z hz => by unfold actG; rw [if_neg hz]
  have hprod : ∀ I ∈ indepSets P.G P.S, (∏ v ∈ I, actG P v) = lamc d ^ I.card := fun I hI => by
    have hIS := mem_powerset.1 (mem_filter.1 hI).1
    rw [Finset.prod_congr rfl fun v hv => by unfold actG; rw [if_pos (hIS hv)], Finset.prod_const]
  have hZ : ∑ τ, SCProb.hcWeight P.GS (actG P) τ = Z P.G (lamc d) P.S := by
    have h := SCProb.hc_transfer P.GS (actG P) P.S hS (fun _ => 1)
    simp only [mul_one] at h
    rw [h, indepSets_GS_eq P]
    unfold Z
    exact Finset.sum_congr rfl hprod
  unfold muG SCProb.hcMu
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hZ]
  rw [SCProb.hc_transfer P.GS (actG P) P.S hS g, indepSets_GS_eq P]
  congr 1
  exact Finset.sum_congr rfl fun I hI => by rw [hprod I hI]

/-- Report law `repLaw (muG P) (repRate P ε) B` in closed form via `Zf P.G (lamB P ε B) P.S`. -/
theorem repLaw_muG_eq (ε : ℝ) (B : V → Bool) :
    repLaw (muG P) (repRate P ε) B =
      (if repSet B ∈ indepSets P.G P.S then
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * SCGen.Zf P.G (lamB P ε B) P.S else 0) /
        Z P.G (lamc d) P.S := by
  have h1 := sum_muG_eq P (fun I => repK (repRate P ε) (fun z => decide (z ∈ I)) B)
  have h2 : ∑ σ, muG P σ * repK (repRate P ε) (fun z => decide (z ∈ SCProb.occSet σ)) B =
      repLaw (muG P) (repRate P ε) B := by
    unfold repLaw
    refine Finset.sum_congr rfl fun σ _ => ?_
    have heq : (fun z => decide (z ∈ SCProb.occSet σ)) = σ := by funext z; simp [SCProb.occSet]
    rw [heq]
  rw [← h2, h1]
  congr 1
  have h3 := sum_indep_repK_eq P ε B (subset_refl P.S)
  have h3' : ∑ I ∈ indepSets P.G P.S, lamc d ^ I.card * repK (repRate P ε) (fun z => decide (z ∈ I)) B =
      if repSet B ∈ indepSets P.G P.S ∧ repSet B ⊆ P.S then
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * SCGen.Zf P.G (lamB P ε B) P.S else 0 := by
    rw [← h3]
    refine Finset.sum_congr rfl fun I _ => by simp
  rw [h3']
  by_cases hB : repSet B ∈ indepSets P.G P.S
  · have hsub : repSet B ⊆ P.S := mem_powerset.1 (mem_filter.1 hB).1
    rw [if_pos ⟨hB, hsub⟩, if_pos hB]
  · rw [if_neg (fun h => hB h.1), if_neg hB]

open Classical in
/-- `A^B(w)` (`static.md:75`): vacancy ratio of actual erasures in the law conditional on reports `B`. -/
def AB (ε : ℝ) (B : V → Bool) (t : ℕ) (w : Word d t) : ℝ :=
  match P.run w with
  | some st =>
    (qd d)⁻¹ ^ (t + AH.earlierCount w) *
      ((∑ σ, muG P σ * repK (repRate P ε) σ B *
          (if Disjoint (SCProb.occSet σ) (P.S \ st.R) then 1 else 0)) /
        repLaw (muG P) (repRate P ε) B)
  | none => 0

/-- Vacancy under `lamB` at a walk history (`1` on dead histories). -/
def zwB (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) : ℝ :=
  match P.run w with
  | some st => SCGen.vacf P.G (lamB P ε B) st.R st.cur
  | none => 1

open Classical in
/-- Ordered child vacancy under `lamB` (`1` on dead moves). -/
def zcB (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  if P.live (ext w (π, j)) then zwB P ε B (ext w (π, j)) else 1

/-- Inductive vacancy ratio product under `lamB` (`static.md:81`). -/
def AwB (ε : ℝ) (B : V → Bool) : (t : ℕ) → Word d t → ℝ
  | 0, _ => 1
  | t + 1, w =>
    AwB ε B t (Fin.tail w) * (zwB P ε B (Fin.tail w) / qd d) *
      ∏ j ∈ univ.filter (fun j : Fin d => j < (w 0).2), zcB P ε B (Fin.tail w) (w 0).1 j / qd d

theorem prod_zcB_succ (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st)
    (π : Equiv.Perm (Fin d)) (m : ℕ) (hm : m < d) :
    zcB P ε B w π ⟨m, hm⟩ =
      SCGen.Zf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π (m + 1)) /
        SCGen.Zf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π m) := by
  classical
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hrun : P.run (ext w (π, ⟨m, hm⟩)) = P.step st (π, ⟨m, hm⟩) := by
    rw [DirectedProblem.run_ext, h]; rfl
  rw [AH.earlierN_succ P st π m hm]
  set E := AH.earlierN P st π m with hE
  have hZpos : SCGen.Zf P.G (lamB P ε B) ((st.R.erase st.cur) \ E) ≠ 0 :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _)).ne'
  unfold zcB zwB DirectedProblem.live
  simp only [hrun]
  unfold DirectedProblem.step
  dsimp only
  cases hj : P.slots st.cur st.pred (π ⟨m, hm⟩) with
  | none => simp [hZpos]
  | some u =>
    have huE : u ∉ E := by
      intro huE; rw [hE] at huE; unfold AH.earlierN at huE
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, Option.mem_toFinset,
        Option.mem_def] at huE
      obtain ⟨j, hjm, hju⟩ := huE
      have := π.injective (P.slot_inj _ _ _ _ _ hju hj)
      rw [this] at hjm; simp at hjm
    have hset : (st.R.erase st.cur) \ (E ∪ ({u} : Finset V)) =
        ((st.R.erase st.cur) \ E).erase u := by
      ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_erase]; tauto
    have hE' : P.earlier st π ⟨m, hm⟩ = E := by rw [AH.earlier_eq_earlierN]
    by_cases huR : u ∈ st.R
    · simp only [huR, if_true, Option.isSome_some, Option.toFinset_some, hset, hE', SCGen.vacf]
    · have hset2 : (st.R.erase st.cur) \ insert u E = (st.R.erase st.cur) \ E := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, ?_⟩⟩
        rintro (rfl | h); exact huR h2; exact h3 h
      simp [huR, hset2, hZpos]

theorem prod_zcB_upto (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st)
    (π : Equiv.Perm (Fin d)) :
    ∀ m : ℕ, m ≤ d →
      ∏ j ∈ univ.filter (fun j : Fin d => (j : ℕ) < m), zcB P ε B w π j =
        SCGen.Zf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π m) /
          SCGen.Zf P.G (lamB P ε B) (st.R.erase st.cur)
  | 0, _ => by
    have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hZ := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.G) hlam (st.R.erase st.cur))).ne'
    have : AH.earlierN P st π 0 = ∅ := by simp [AH.earlierN]
    simp [this, hZ]
  | m + 1, hm => by
    have hm' : m < d := by omega
    have hfil : univ.filter (fun j : Fin d => (j : ℕ) < m + 1) =
        insert ⟨m, hm'⟩ (univ.filter (fun j : Fin d => (j : ℕ) < m)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hfil, Finset.prod_insert (by simp), prod_zcB_upto hd hε0 hε1 B w h π m hm'.le,
      prod_zcB_succ P hd hε0 hε1 B w h π m hm']
    have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hZ := (lt_of_lt_of_le one_pos
      (SCGen.one_le_Zf (G := P.G) hlam ((st.R.erase st.cur) \ AH.earlierN P st π m))).ne'
    field_simp

/-- Closed form of `AwB` on live histories. -/
theorem AwB_eq_Zratio (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) :
    ∀ {t : ℕ} (w : Word d t) {st : WalkState V}, P.run w = some st →
      AwB P ε B t w =
        (qd d)⁻¹ ^ (t + AH.earlierCount w) *
          (SCGen.Zf P.G (lamB P ε B) st.R / SCGen.Zf P.G (lamB P ε B) P.S)
  | 0, w, st, h => by
    simp only [DirectedProblem.run, Option.some.injEq] at h; subst h
    have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hZ := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.G) hlam P.S)).ne'
    simp [AwB, AH.earlierCount, hZ]
  | t + 1, w, st, h => by
    have hw : P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) := rfl
    rw [hw] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hq := (qd_pos hd).ne'
    rw [AwB, AwB_eq_Zratio hd hε0 hε1 B (Fin.tail w) h0]
    have hz : zwB P ε B (Fin.tail w) = SCGen.vacf P.G (lamB P ε B) st0.R st0.cur := by
      unfold zwB; rw [h0]
    rw [hz, Finset.prod_div_distrib, Finset.prod_const, AH.card_filter_lt_fin (w 0).2]
    have hp := prod_zcB_upto P hd hε0 hε1 B (Fin.tail w) h0 (w 0).1 (w 0).2 (w 0).2.isLt.le
    rw [← AH.earlier_eq_earlierN] at hp
    have hfil : univ.filter (fun j : Fin d => j < (w 0).2) =
        univ.filter (fun j : Fin d => (j : ℕ) < ((w 0).2 : ℕ)) := rfl
    rw [hfil, hp]
    simp only [AH.earlierCount, SCGen.vacf, inv_pow, pow_add, pow_succ]
    have hZR := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.G) hlam st0.R)).ne'
    have hZE := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.G) hlam (st0.R.erase st0.cur))).ne'
    have hZS := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.G) hlam P.S)).ne'
    field_simp

/-- `0 ≤ A^B(w) ≤ AwB(w)` on live histories when `π_G(B) > 0` (`static.md:81`). -/
theorem AB_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    (hBpos : 0 < repLaw (muG P) (repRate P ε) B) {t : ℕ} (w : Word d t) (hl : P.live w) :
    0 ≤ AB P ε B t w ∧ AB P ε B t w ≤ AwB P ε B t w := by
  classical
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
  have hsub := (P.run_inv w st hst).sub
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hZpos : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hZfS : 0 < SCGen.Zf P.G (lamB P ε B) P.S := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam P.S)
  have hZfR : 0 < SCGen.Zf P.G (lamB P ε B) st.R := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam st.R)
  have hpiG := repLaw_muG_eq P ε B
  have hBind : repSet B ∈ indepSets P.G P.S := by
    by_contra hc; rw [if_neg hc, zero_div] at hpiG; linarith
  rw [if_pos hBind] at hpiG
  have hBprod_pos : 0 < ∏ z ∈ repSet B, lamc d * repRate P ε z := by
    have : 0 < (∏ z ∈ repSet B, lamc d * repRate P ε z) * SCGen.Zf P.G (lamB P ε B) P.S := by
      have := mul_pos hBpos hZpos; rw [hpiG, div_mul_cancel₀ _ hZpos.ne'] at this; exact this
    exact pos_of_mul_pos_left this hZfS.le
  have hnum : ∑ σ, muG P σ * repK (repRate P ε) σ B *
        (if Disjoint (SCProb.occSet σ) (P.S \ st.R) then 1 else 0) =
      (if repSet B ⊆ st.R then
        (∏ z ∈ repSet B, lamc d * repRate P ε z) * SCGen.Zf P.G (lamB P ε B) st.R else 0) /
        Z P.G (lamc d) P.S := by
    have h1 := sum_muG_eq P (fun I => if Disjoint I (P.S \ st.R) then
      repK (repRate P ε) (fun z => decide (z ∈ I)) B else 0)
    have h2 : ∑ σ, muG P σ * repK (repRate P ε) σ B *
        (if Disjoint (SCProb.occSet σ) (P.S \ st.R) then 1 else 0) =
        ∑ σ, muG P σ * (if Disjoint (SCProb.occSet σ) (P.S \ st.R) then
          repK (repRate P ε) (fun z => decide (z ∈ SCProb.occSet σ)) B else 0) :=
      Finset.sum_congr rfl fun σ _ => by
        have e : (fun z => decide (z ∈ SCProb.occSet σ)) = σ := by funext z; simp [SCProb.occSet]
        rw [e]; split_ifs <;> ring
    rw [h2, h1]
    congr 1
    have h3 := sum_indep_repK_eq P ε B hsub
    have h4 : ∑ I ∈ indepSets P.G P.S, lamc d ^ I.card *
        (if Disjoint I (P.S \ st.R) then repK (repRate P ε) (fun z => decide (z ∈ I)) B else 0) =
        ∑ I ∈ indepSets P.G P.S, if Disjoint I (P.S \ st.R) then
          lamc d ^ I.card * repK (repRate P ε) (fun z => decide (z ∈ I)) B else 0 :=
      Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    rw [h4, h3]
    by_cases hBR : repSet B ⊆ st.R
    · rw [if_pos ⟨hBind, hBR⟩, if_pos hBR]
    · rw [if_neg (fun h => hBR h.2), if_neg hBR]
  have hAB : AB P ε B t w = (qd d)⁻¹ ^ (t + AH.earlierCount w) *
      (if repSet B ⊆ st.R then SCGen.Zf P.G (lamB P ε B) st.R / SCGen.Zf P.G (lamB P ε B) P.S
        else 0) := by
    unfold AB; rw [hst]; dsimp only; rw [hnum, hpiG]
    congr 1
    by_cases hBR : repSet B ⊆ st.R
    · rw [if_pos hBR, if_pos hBR]
      have h1 := hZpos.ne'; have h2 := hBprod_pos.ne'; have h3 := hZfS.ne'
      field_simp
    · rw [if_neg hBR, if_neg hBR, zero_div, zero_div]
  rw [hAB, AwB_eq_Zratio P hd hε0 hε1 B w hst]
  have hq : 0 ≤ (qd d)⁻¹ ^ (t + AH.earlierCount w) := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) _
  split_ifs
  · exact ⟨mul_nonneg hq (div_nonneg hZfR.le hZfS.le), le_rfl⟩
  · rw [mul_zero]; exact ⟨le_rfl, mul_nonneg hq (div_nonneg hZfR.le hZfS.le)⟩

end CondRep

/-! ### Ordinary slots, `A_ρ`, report identity `E_M A^B = A_ρ π_H / π_G`, and `D₀` via Lemma S1 -/

section OrdAndS1

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Label factor `ℓ_a(σ) = 1 + a((1 - σ)/q - 1)` for `σ : Bool`. -/
def ellA (d : ℕ) (a : ℝ) (σ : Bool) : ℝ :=
  1 + a * ((if σ then (0 : ℝ) else 1) / qd d - 1)

theorem ellA_false (hd : 2 ≤ d) (a : ℝ) : ellA d a false = 1 + a / ((d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  unfold ellA qd; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp; ring

theorem ellA_true (a : ℝ) : ellA d a true = 1 - a := by
  unfold ellA; simp only [↓reduceIte, zero_div]; ring

theorem ellA_ratio (hd : 2 ≤ d) (a : ℝ) :
    ellA d a true / ellA d a false = oddsF d a := by
  rw [ellA_true, ellA_false hd]; rfl

theorem ellA_zero (σ : Bool) : ellA d 0 σ = 1 := by unfold ellA; ring

theorem ellA_one (σ : Bool) : ellA d 1 σ = (if σ then (0 : ℝ) else 1) / qd d := by
  unfold ellA; ring

theorem ellA_nonneg (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (σ : Bool) :
    0 ≤ ellA d a σ := by
  cases σ
  · rw [ellA_false hd]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have := div_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith
  · rw [ellA_true]; linarith

theorem ellA_le_inv_q (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (σ : Bool) :
    ellA d a σ ≤ (qd d)⁻¹ := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have h1q : 1 ≤ (qd d)⁻¹ := one_le_inv₀ hq |>.2 hq1.le
  cases σ
  · unfold ellA; simp only [Bool.false_eq_true, ↓reduceIte, one_div]
    nlinarith
  · rw [ellA_true]; linarith

open Classical in
/-- The set of ordinary `(departure, side slot)` pairs of `w`. -/
def ordPairs {t : ℕ} (w : Word d t) : Finset (Fin t × Fin d) :=
  univ.filter fun p => ¬ excDep P w p.1 ∧ p.2 ∈ AH.sideSlots (AH.letterAt w p.1)

/-- The address vertex of an ordinary `(k, s)` pair (fallback `P.root` outside `ordPairs`). -/
def ordAddr {t : ℕ} (w : Word d t) (p : Fin t × Fin d) : V :=
  match AH.slotAt P w p.1 p.2 with
  | some r => r
  | none => P.root

theorem ordPairs_slot_some {t : ℕ} (w : Word d t) {p : Fin t × Fin d}
    (hp : p ∈ ordPairs P w) :
    AH.slotAt P w p.1 p.2 = some (ordAddr P w p) ∧
      ordAddr P w p ∈ P.S ∧ ordAddr P w p ∉ visitedB P w ∧
      ∀ j : Fin t, j ≠ p.1 → ¬ sideHit P w j (ordAddr P w p) := by
  classical
  obtain ⟨hne, hs⟩ := (mem_filter.1 hp).2
  unfold excDep at hne
  push Not at hne
  have h1 := hne.2.2 p.2 hs
  unfold ordAddr
  cases h : AH.slotAt P w p.1 p.2 with
  | none => rw [h] at h1; exact False.elim (h1 trivial)
  | some r =>
    rw [h] at h1
    push Not at h1
    exact ⟨rfl, h1.1, h1.2.1, h1.2.2⟩

theorem ordAddr_inj {t : ℕ} (w : Word d t) {p₁ p₂ : Fin t × Fin d}
    (hp₁ : p₁ ∈ ordPairs P w) (hp₂ : p₂ ∈ ordPairs P w)
    (heq : ordAddr P w p₁ = ordAddr P w p₂) : p₁ = p₂ := by
  classical
  obtain ⟨hs₁, -, -, hno₁⟩ := ordPairs_slot_some P w hp₁
  obtain ⟨hs₂, -, -, -⟩ := ordPairs_slot_some P w hp₂
  have hmem₁ := (mem_filter.1 hp₁).2.2
  have hmem₂ := (mem_filter.1 hp₂).2.2
  by_cases hk : p₁.1 = p₂.1
  · have hslot : AH.slotAt P w p₁.1 p₂.2 = some (ordAddr P w p₁) := by
      rw [hk, heq]; exact hs₂
    unfold AH.slotAt at hslot hs₁
    cases hb : AH.bareAt P w p₁.1 with
    | none => rw [hb] at hs₁; cases hs₁
    | some bs =>
      rw [hb] at hslot hs₁
      have h2 := P.slot_inj bs.cur bs.pred p₁.2 p₂.2 (ordAddr P w p₁) hs₁ hslot
      exact Prod.ext hk h2
  · exfalso
    exact hno₁ p₂.1 (Ne.symm hk) ⟨p₂.2, hmem₂, by rw [heq]; exact hs₂⟩

theorem pivSet_subset_visitedB {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome) :
    pivSet P w ⊆ visitedB P w := by
  classical
  have key : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      ∀ k : Fin t, AH.pivAt P w k ∈ bs.visited := by
    intro t
    induction t with
    | zero => intro w bs _ k; exact k.elim0
    | succ t ih =>
      intro w bs hbs k
      have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = some bs := hbs
      obtain ⟨bs0, h0, hstep⟩ := Option.bind_eq_some_iff.1 h'
      obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hp : AH.pivAt P w (Fin.last t) = bs0.cur := by
          unfold AH.pivAt; rw [AH.bareAt_last, h0]
        rw [hp]
        exact mem_insert_of_mem (P.bdc_inv (Fin.tail w) bs0 h0).1
      · rw [AH.pivAt_castSucc]
        exact mem_insert_of_mem (ih (Fin.tail w) bs0 h0 k')
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hb
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx
  unfold visitedB; rw [hbs]
  exact key w bs hbs k

theorem ordAddr_notMem_pivSet {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome)
    {p : Fin t × Fin d} (hp : p ∈ ordPairs P w) : ordAddr P w p ∉ pivSet P w :=
  fun h => (ordPairs_slot_some P w hp).2.2.1 (pivSet_subset_visitedB P w hb h)

/-- `ordFac z` evaluated at `z`: `oddsF d (priAt Qd ρ p.1)` if `z = ordAddr p`, else `1`. -/
theorem ordFac_eq_ite {m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (z : V) :
    ordFac P Qd w ρ z =
      ∏ p ∈ ordPairs P w, if ordAddr P w p = z then oddsF d (priAt Qd ρ p.1) else 1 := by
  classical
  unfold ordFac
  have e : (∏ k : Fin t, if excDep P w k then (1 : ℝ) else
      ∏ s ∈ AH.sideSlots (AH.letterAt w k),
        if AH.slotAt P w k s = some z then oddsF d (priAt Qd ρ k) else 1) =
      ∏ k : Fin t, ∏ s : Fin d,
        if ¬ excDep P w k ∧ s ∈ AH.sideSlots (AH.letterAt w k) then
          (if AH.slotAt P w k s = some z then oddsF d (priAt Qd ρ k) else 1) else 1 := by
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases he : excDep P w k
    · simp [he]
    · simp only [he, not_false_eq_true, true_and, if_false]
      symm
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext s; simp
  rw [e, ← Fintype.prod_prod_type', ← Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hs := (ordPairs_slot_some P w hp).1
  simp only [hs, Option.some.injEq]

/-- Product of `ellA (priAt ρ p.1) (σ (ordAddr p))` expressed via `ordFac`. -/
theorem prod_ellA_eq_ordFac (hd : 2 ≤ d) {m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) (σ : V → Bool) :
    ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) =
      (∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) false) *
        ∏ z ∈ SCProb.occSet σ, ordFac P Qd w ρ z := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : ∀ p ∈ ordPairs P w, 0 < ellA d (priAt Qd ρ p.1) false := fun p _ => by
    rw [ellA_false hd]
    have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have h2 : 0 ≤ priAt Qd ρ p.1 / ((d : ℝ) - 1) := div_nonneg (Qd.node_mem _).1.le (by linarith)
    linarith
  have h1 : ∀ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) =
      ellA d (priAt Qd ρ p.1) false *
        (if σ (ordAddr P w p) then oddsF d (priAt Qd ρ p.1) else 1) := fun p hp => by
    cases h : σ (ordAddr P w p)
    · simp
    · simp only [↓reduceIte]
      rw [← ellA_ratio hd (priAt Qd ρ p.1)]
      field_simp [(hpos p hp).ne']
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  congr 1
  simp_rw [ordFac_eq_ite P Qd w ρ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Finset.prod_ite_eq]
  simp [SCProb.occSet]

/-- `A_ρ` (`static.md:140`): `q^{-t} E_G[1_{σ_P = 0} ∏_{ord} ℓ_{ρ_k}(σ_r)]`. -/
def Arho {m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  (qd d)⁻¹ ^ t * ∑ σ, muG P σ *
    (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
    ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))

theorem Arho_pos (hd : 2 ≤ d) {m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) : 0 < Arho P Qd w ρ := by
  classical
  unfold Arho
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (qd d)⁻¹ ^ t := pow_pos (inv_pos.2 (qd_pos hd)) t
  refine mul_pos hq ?_
  have hnn : ∀ σ : V → Bool, 0 ≤ muG P σ *
      (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
      ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) := fun σ => by
    refine mul_nonneg (mul_nonneg ((SCProb.hcMu_prob P.GS (actG P) (actG_nonneg P hd)).1 σ)
      (by split_ifs <;> norm_num)) ?_
    exact Finset.prod_nonneg fun p _ =>
      ellA_nonneg hd (Qd.node_mem _).1.le (Qd.node_mem _).2.le _
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => hnn σ) (mem_univ (fun _ => false)))
  have h0occ : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
  have hE : IsIndep P.GS ∅ := fun x hx => absurd hx (notMem_empty x)
  have hμ0 : 0 < muG P (fun _ => false) := by
    have hZ := Z_pos (G := P.G) (lamc_pos hd).le P.S
    have hw : SCProb.hcWeight P.GS (actG P) (fun _ => false) = 1 := by
      unfold SCProb.hcWeight; rw [h0occ, if_pos hE]; simp
    have hZeq : ∑ τ, SCProb.hcWeight P.GS (actG P) τ = Z P.G (lamc d) P.S := by
      have hS : ∀ z, z ∉ P.S → actG P z = 0 := fun z hz => by unfold actG; rw [if_neg hz]
      have h := SCProb.hc_transfer P.GS (actG P) P.S hS (fun _ => 1)
      simp only [mul_one] at h; rw [h, indepSets_GS_eq P]; unfold Z
      exact Finset.sum_congr rfl fun I hI => by
        rw [Finset.prod_congr rfl fun v hv => by unfold actG; rw [if_pos ((mem_powerset.1 (mem_filter.1 hI).1) hv)],
          Finset.prod_const]
    unfold muG SCProb.hcMu; rw [hw, hZeq]; exact div_pos one_pos hZ
  rw [h0occ, if_pos (disjoint_empty_left _), mul_one]
  refine mul_pos hμ0 (Finset.prod_pos fun p _ => ?_)
  rw [ellA_false hd]
  have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h2 : 0 ≤ priAt Qd ρ p.1 / ((d : ℝ) - 1) := div_nonneg (Qd.node_mem _).1.le (by linarith)
  linarith

/-- Tilted spin weight equals `(q^t A_ρ) · muH(σ)` on every configuration `σ`. -/
theorem muG_ord_eq_muH (hd : 2 ≤ d) {m t : ℕ} (Qd : AH.Quadrature d m) (w : Word d t)
    (ρ : Fin t → Fin m) (σ : V → Bool) :
    muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) =
      (qd d ^ t * Arho P Qd w ρ) * muH P Qd w ρ σ := by
  classical
  set c0 := ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) false with hc0
  set ZG := ∑ τ, SCProb.hcWeight P.GS (actG P) τ with hZG
  set ZH := ∑ τ, SCProb.hcWeight P.GS (actH P Qd w ρ) τ with hZH
  have hwt : ∀ τ : V → Bool,
      SCProb.hcWeight P.GS (actG P) τ *
        (if Disjoint (SCProb.occSet τ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (τ (ordAddr P w p)) =
      c0 * SCProb.hcWeight P.GS (actH P Qd w ρ) τ := by
    intro τ
    rw [prod_ellA_eq_ordFac P hd Qd w ρ τ]
    unfold SCProb.hcWeight
    by_cases hind : IsIndep P.GS (SCProb.occSet τ)
    · rw [if_pos hind, if_pos hind]
      by_cases hsub : SCProb.occSet τ ⊆ P.S
      · by_cases hdis : Disjoint (SCProb.occSet τ) (pivSet P w)
        · rw [if_pos hdis, mul_one]
          have hact : ∏ z ∈ SCProb.occSet τ, actH P Qd w ρ z =
              (∏ z ∈ SCProb.occSet τ, actG P z) * ∏ z ∈ SCProb.occSet τ, ordFac P Qd w ρ z := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun z hz => ?_
            unfold actH actG
            have hzS := hsub hz
            have hzP := Finset.disjoint_left.1 hdis hz
            rw [if_pos ⟨hzS, hzP⟩, if_pos hzS]
          rw [hact, hc0]; ring
        · rw [if_neg hdis, mul_zero, zero_mul]
          obtain ⟨z, hzτ, hzP⟩ := Finset.not_disjoint_iff.1 hdis
          have h0 : actH P Qd w ρ z = 0 := by unfold actH; rw [if_neg (fun h => h.2 hzP)]
          rw [Finset.prod_eq_zero hzτ h0, mul_zero]
      · obtain ⟨z, hzτ, hzS⟩ := Finset.not_subset.1 hsub
        have hG0 : actG P z = 0 := by unfold actG; rw [if_neg hzS]
        have hH0 : actH P Qd w ρ z = 0 := by unfold actH; rw [if_neg (fun h => hzS h.1)]
        rw [Finset.prod_eq_zero hzτ hG0, Finset.prod_eq_zero hzτ hH0]; ring
    · rw [if_neg hind, if_neg hind]; ring
  have hArho : qd d ^ t * Arho P Qd w ρ = c0 * ZH / ZG := by
    unfold Arho
    have hq := (qd_pos hd).ne'
    have e1 : qd d ^ t * ((qd d)⁻¹ ^ t * ∑ τ, muG P τ *
        (if Disjoint (SCProb.occSet τ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (τ (ordAddr P w p))) =
        ∑ τ, muG P τ * (if Disjoint (SCProb.occSet τ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (τ (ordAddr P w p)) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
    rw [e1]
    have e2 : ∀ τ, muG P τ * (if Disjoint (SCProb.occSet τ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (τ (ordAddr P w p)) =
        (c0 * SCProb.hcWeight P.GS (actH P Qd w ρ) τ) / ZG := fun τ => by
      unfold muG SCProb.hcMu
      rw [← hwt τ, ← hZG]; ring
    simp_rw [e2, ← Finset.sum_div, ← Finset.mul_sum, ← hZH]
  rw [hArho]
  have hZHpos : 0 < ZH := by
    have h0occ : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
    have hE : IsIndep P.GS ∅ := fun x hx => absurd hx (notMem_empty x)
    refine lt_of_lt_of_le (b := SCProb.hcWeight P.GS (actH P Qd w ρ) (fun _ => false)) ?_
      (Finset.single_le_sum (fun τ _ => by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun z _ => actH_nonneg P hd Qd w ρ z
        · exact le_rfl) (mem_univ _))
    unfold SCProb.hcWeight; rw [h0occ, if_pos hE]; simp
  unfold muG muH SCProb.hcMu
  rw [← hZG, ← hZH]
  have e3 : SCProb.hcWeight P.GS (actG P) σ / ZG *
      (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
      ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) =
      (SCProb.hcWeight P.GS (actG P) σ *
        (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))) / ZG := by ring
  rw [e3, hwt σ]
  have hZne := hZHpos.ne'
  field_simp

/-- The hard-pin value `g_ord(x)` on the ordinary slots `ordPairs P w` indexed by `e`. -/
def gOrd {t n : ℕ} (w : Word d t) (e : Fin n ≃ ordPairs P w) (x : Fin n → Bool) : ℝ :=
  (qd d)⁻¹ ^ t * ∑ σ, muG P σ *
    (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
    ∏ i : Fin n, ellA d (if x i then 1 else 0) (σ (ordAddr P w (e i)))

theorem gOrd_nonneg (hd : 2 ≤ d) {t n : ℕ} (w : Word d t) (e : Fin n ≃ ordPairs P w)
    (x : Fin n → Bool) : 0 ≤ gOrd P w e x := by
  unfold gOrd
  refine mul_nonneg (pow_nonneg (inv_nonneg.2 (qd_pos hd).le) _) (Finset.sum_nonneg fun σ _ => ?_)
  refine mul_nonneg (mul_nonneg ((SCProb.hcMu_prob P.GS (actG P) (actG_nonneg P hd)).1 σ)
    (by split_ifs <;> norm_num)) (Finset.prod_nonneg fun i _ => ?_)
  exact ellA_nonneg hd (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) _

/-- `mlExt (gOrd P w e) u` is the multilinear label expectation. -/
theorem mlExt_gOrd_eq {t n : ℕ} (w : Word d t) (e : Fin n ≃ ordPairs P w) (u : Fin n → ℝ) :
    SCGen.mlExt (gOrd P w e) u =
      (qd d)⁻¹ ^ t * ∑ σ, muG P σ *
        (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, ellA d (u i) (σ (ordAddr P w (e i))) := by
  have h := SCGen.mlExt_eq_of_prodAffine
    (w := fun σ : V → Bool => (qd d)⁻¹ ^ t * (muG P σ *
      if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0))
    (α := fun _ _ => (1 : ℝ))
    (β := fun i σ => (if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1) u
  have heq : (fun x => ∑ σ, (qd d)⁻¹ ^ t * (muG P σ *
        if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, (1 + (if x i then (1 : ℝ) else 0) *
          ((if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1))) = gOrd P w e := by
    funext x; unfold gOrd ellA; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [heq] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by unfold ellA; ring

/-- `D₀` bound from Lemma S1 (`SCGen.lemmaS1`, `static.md:151`): for interior quadrature nodes
with margin `τ`, `A_ρ^h * exp((h - 1) τ² D₀ / 2) ≤ E_{M' ~ ⊗Bern(ρ)} [gOrd(M')^h]`. -/
theorem Arho_D0_le_bern_gOrd (hd : 2 ≤ d) {m t n : ℕ} (Qd : AH.Quadrature d m)
    (w : Word d t) (ρ : Fin t → Fin m) (e : Fin n ≃ ordPairs P w) {τ h : ℝ}
    (hτ : 0 < τ) (hlo : ∀ l : Fin m, τ ≤ Qd.node l) (hhi : ∀ l : Fin m, Qd.node l + τ ≤ 1)
    (hh : 1 ≤ h) :
    Arho P Qd w ρ ^ h * Real.exp ((h - 1) * τ ^ 2 * D0 P Qd w ρ / 2) ≤
      ∑ x : Fin n → Bool,
        SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * gOrd P w e x ^ h := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set u : Fin n → ℝ := fun i => priAt Qd ρ (e i).1.1 with hu
  have hu_node : ∀ i : Fin n, u i = Qd.node (ρ (Fin.rev (e i).1.1)) := fun _ => rfl
  have hmlU : SCGen.mlExt (gOrd P w e) u = Arho P Qd w ρ := by
    rw [mlExt_gOrd_eq]; unfold Arho
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
    exact (Fintype.prod_equiv e (fun j => ellA d (u j) (σ (ordAddr P w (e j))))
      (fun p => ellA d (priAt Qd ρ p.1.1) (σ (ordAddr P w p.1))) fun _ => rfl).trans
      (Finset.prod_coe_sort (ordPairs P w) (fun p => ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))))
  have hpos : ∀ ε : Fin n → Bool, 0 < SCGen.mlExt (gOrd P w e) (SCGen.sgnShift u τ ε) := by
    intro ε
    rw [mlExt_gOrd_eq]
    have hq : 0 < (qd d)⁻¹ ^ t := pow_pos (inv_pos.2 (qd_pos hd)) t
    have hshift : ∀ i, 0 ≤ SCGen.sgnShift u τ ε i ∧ SCGen.sgnShift u τ ε i ≤ 1 := fun i => by
      have h1 := hlo (ρ (Fin.rev (e i).1.1))
      have h2 := hhi (ρ (Fin.rev (e i).1.1))
      have h3 := hu_node i
      unfold SCGen.sgnShift SCProb.sgn
      split_ifs <;> constructor <;> linarith
    refine mul_pos hq ?_
    have hnn : ∀ σ : V → Bool, 0 ≤ muG P σ *
        (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, ellA d (SCGen.sgnShift u τ ε i) (σ (ordAddr P w (e i))) := fun σ =>
      mul_nonneg (mul_nonneg ((SCProb.hcMu_prob P.GS (actG P) (actG_nonneg P hd)).1 σ)
        (by split_ifs <;> norm_num))
        (Finset.prod_nonneg fun i _ => ellA_nonneg hd (hshift i).1 (hshift i).2 _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => hnn σ) (mem_univ (fun _ => false)))
    have h0occ : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
    have hE : IsIndep P.GS ∅ := fun x hx => absurd hx (notMem_empty x)
    have hμ0 : 0 < muG P (fun _ => false) := by
      have hZ := Z_pos (G := P.G) (lamc_pos hd).le P.S
      have hw : SCProb.hcWeight P.GS (actG P) (fun _ => false) = 1 := by
        unfold SCProb.hcWeight; rw [h0occ, if_pos hE]; simp
      have hZeq : ∑ τ', SCProb.hcWeight P.GS (actG P) τ' = Z P.G (lamc d) P.S := by
        have hS : ∀ z, z ∉ P.S → actG P z = 0 := fun z hz => by unfold actG; rw [if_neg hz]
        have h := SCProb.hc_transfer P.GS (actG P) P.S hS (fun _ => 1)
        simp only [mul_one] at h; rw [h, indepSets_GS_eq P]; unfold Z
        exact Finset.sum_congr rfl fun I hI => by
          rw [Finset.prod_congr rfl fun v hv => by unfold actG; rw [if_pos ((mem_powerset.1 (mem_filter.1 hI).1) hv)],
            Finset.prod_const]
      unfold muG SCProb.hcMu; rw [hw, hZeq]; exact div_pos one_pos hZ
    rw [h0occ, if_pos (disjoint_empty_left _), mul_one]
    refine mul_pos hμ0 (Finset.prod_pos fun i _ => ?_)
    rw [ellA_false hd]
    have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have h2 : 0 ≤ SCGen.sgnShift u τ ε i / ((d : ℝ) - 1) := div_nonneg (hshift i).1 (by linarith)
    linarith
  have hS1 := SCGen.lemmaS1 (gOrd P w e) (gOrd_nonneg P hd w e) u hτ
    (fun i => by have := hlo (ρ (Fin.rev (e i).1.1)); have := hu_node i; linarith)
    (fun i => by have := hhi (ρ (Fin.rev (e i).1.1)); have := hu_node i; linarith) hpos hh
  have hD0_le : D0 P Qd w ρ ≤ ∑ i : Fin n, SCGen.mlScore (gOrd P w e) u i ^ 2 := by
    have hD0_eq : D0 P Qd w ρ =
        ∑ i : Fin n, (occH P Qd w ρ (ordAddr P w (e i)) - (1 - u i) / (d : ℝ)) ^ 2 := by
      have e1 : D0 P Qd w ρ =
          ∑ p ∈ ordPairs P w,
            (occH P Qd w ρ (ordAddr P w p) - (1 - priAt Qd ρ p.1) / (d : ℝ)) ^ 2 := by
        unfold D0
        calc (∑ k : Fin t, if excDep P w k then (0 : ℝ) else
              ∑ s ∈ AH.sideSlots (AH.letterAt w k),
                match AH.slotAt P w k s with
                | some r => (occH P Qd w ρ r - (1 - priAt Qd ρ k) / (d : ℝ)) ^ 2
                | none => 0)
            = ∑ k : Fin t, ∑ s : Fin d,
                if ¬ excDep P w k ∧ s ∈ AH.sideSlots (AH.letterAt w k) then
                  (match AH.slotAt P w k s with
                  | some r => (occH P Qd w ρ r - (1 - priAt Qd ρ k) / (d : ℝ)) ^ 2
                  | none => 0)
                else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases he : excDep P w k
              · simp [he]
              · simp only [he, not_false_eq_true, true_and, if_false]
                symm
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext s; simp) fun _ _ => rfl
          _ = ∑ p ∈ ordPairs P w,
                (match AH.slotAt P w p.1 p.2 with
                | some r => (occH P Qd w ρ r - (1 - priAt Qd ρ p.1) / (d : ℝ)) ^ 2
                | none => 0) := by
              rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; rfl
          _ = _ := Finset.sum_congr rfl fun p hp => by rw [(ordPairs_slot_some P w hp).1]
      rw [e1, ← Finset.sum_coe_sort (ordPairs P w)]
      exact (Fintype.sum_equiv e (fun j => (occH P Qd w ρ (ordAddr P w (e j)) - (1 - u j) / (d : ℝ)) ^ 2)
        (fun p => (occH P Qd w ρ (ordAddr P w p.1) - (1 - priAt Qd ρ p.1.1) / (d : ℝ)) ^ 2)
        fun _ => rfl).symm
    rw [hD0_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    -- Compute `mlScore (gOrd P w e) u i`
    have hscore : SCGen.mlScore (gOrd P w e) u i =
        -((d : ℝ) / (((d : ℝ) - 1 + u i) * (1 - u i))) *
          (occH P Qd w ρ (ordAddr P w (e i)) - (1 - u i) / (d : ℝ)) := by
      unfold SCGen.mlScore
      rw [hmlU, mlExt_gOrd_eq, mlExt_gOrd_eq]
      set a := u i with ha
      have ha0 : 0 < a := (Qd.node_mem _).1
      have ha1 : a < 1 := (Qd.node_mem _).2
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hdm : (d : ℝ) - 1 + a ≠ 0 := by linarith
      have h1a : 1 - a ≠ 0 := by linarith
      have hArho0 : 0 < Arho P Qd w ρ := Arho_pos P hd Qd w ρ
      have hq : qd d ≠ 0 := (qd_pos hd).ne'
      have hterm : ∀ σ : V → Bool,
          (∏ j : Fin n, ellA d (Function.update u i 1 j) (σ (ordAddr P w (e j)))) -
            (∏ j : Fin n, ellA d (Function.update u i 0 j) (σ (ordAddr P w (e j)))) =
          (∏ j : Fin n, ellA d (u j) (σ (ordAddr P w (e j)))) *
            ((if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a))) := by
        intro σ
        rw [← Finset.mul_prod_erase univ _ (mem_univ i),
            ← Finset.mul_prod_erase univ _ (mem_univ i),
            ← Finset.mul_prod_erase univ _ (mem_univ i)]
        have hrest1 : ∏ j ∈ univ.erase i, ellA d (Function.update u i 1 j) (σ (ordAddr P w (e j))) =
            ∏ j ∈ univ.erase i, ellA d (u j) (σ (ordAddr P w (e j))) :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
        have hrest0 : ∏ j ∈ univ.erase i, ellA d (Function.update u i 0 j) (σ (ordAddr P w (e j))) =
            ∏ j ∈ univ.erase i, ellA d (u j) (σ (ordAddr P w (e j))) :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
        rw [hrest1, hrest0, Function.update_self, Function.update_self]
        cases σ (ordAddr P w (e i))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ellA_one, ellA_zero, ellA_false hd]
          simp only [Bool.false_eq_true, ↓reduceIte, qd]
          have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        · simp only [↓reduceIte]
          rw [ellA_one, ellA_zero, ellA_true]
          simp only [↓reduceIte, zero_div]
          field_simp; ring
      have hdiff : ((qd d)⁻¹ ^ t * ∑ σ, muG P σ *
            (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
            ∏ j : Fin n, ellA d (Function.update u i 1 j) (σ (ordAddr P w (e j)))) -
          ((qd d)⁻¹ ^ t * ∑ σ, muG P σ *
            (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
            ∏ j : Fin n, ellA d (Function.update u i 0 j) (σ (ordAddr P w (e j)))) =
          Arho P Qd w ρ * ∑ σ, muH P Qd w ρ σ *
            (if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have h1 : ∀ σ, muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
              (∏ j : Fin n, ellA d (Function.update u i 1 j) (σ (ordAddr P w (e j)))) -
            muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
              (∏ j : Fin n, ellA d (Function.update u i 0 j) (σ (ordAddr P w (e j)))) =
            (qd d ^ t * Arho P Qd w ρ) * muH P Qd w ρ σ *
              (if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a)) := by
          intro σ
          rw [← mul_sub, hterm σ, ← mul_assoc]
          have hprod : ∏ j : Fin n, ellA d (u j) (σ (ordAddr P w (e j))) =
              ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) :=
            (Fintype.prod_equiv e (fun j => ellA d (u j) (σ (ordAddr P w (e j))))
              (fun p => ellA d (priAt Qd ρ p.1.1) (σ (ordAddr P w p.1))) fun _ => rfl).trans
              (Finset.prod_coe_sort (ordPairs P w) (fun p => ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))))
          rw [hprod, muG_ord_eq_muH P hd Qd w ρ σ]
        simp_rw [h1]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hqp : (qd d)⁻¹ ^ t * qd d ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
        calc (qd d)⁻¹ ^ t * (qd d ^ t * Arho P Qd w ρ * muH P Qd w ρ σ *
              if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a))
            = ((qd d)⁻¹ ^ t * qd d ^ t) * (Arho P Qd w ρ * (muH P Qd w ρ σ *
              if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a))) := by ring
          _ = Arho P Qd w ρ * (muH P Qd w ρ σ *
              if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a)) := by
              rw [hqp, one_mul]
      rw [hdiff, mul_div_cancel_left₀ _ hArho0.ne']
      have hμH1 : ∑ σ, muH P Qd w ρ σ = 1 :=
        (SCProb.hcMu_prob P.GS (actH P Qd w ρ) (actH_nonneg P hd Qd w ρ)).2
      have hocc : ∑ σ, muH P Qd w ρ σ * (if σ (ordAddr P w (e i)) then (1 : ℝ) else 0) =
          occH P Qd w ρ (ordAddr P w (e i)) := rfl
      have hlin : ∀ σ, muH P Qd w ρ σ *
          (if σ (ordAddr P w (e i)) then -1 / (1 - a) else 1 / ((d : ℝ) - 1 + a)) =
          1 / ((d : ℝ) - 1 + a) * muH P Qd w ρ σ +
            (-1 / (1 - a) - 1 / ((d : ℝ) - 1 + a)) *
              (muH P Qd w ρ σ * (if σ (ordAddr P w (e i)) then (1 : ℝ) else 0)) := fun σ => by
        cases σ (ordAddr P w (e i)) <;> simp <;> ring
      simp_rw [hlin]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμH1, hocc]
      field_simp
      ring
    rw [hscore, mul_pow]
    have ha0 : 0 < u i := (Qd.node_mem _).1
    have ha1 : u i < 1 := (Qd.node_mem _).2
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hden_pos : 0 < ((d : ℝ) - 1 + u i) * (1 - u i) := mul_pos (by linarith) (by linarith)
    have hden_le : ((d : ℝ) - 1 + u i) * (1 - u i) ≤ d := by nlinarith
    have hge1 : 1 ≤ (d : ℝ) / (((d : ℝ) - 1 + u i) * (1 - u i)) :=
      (one_le_div hden_pos).2 hden_le
    have hsq1 : 1 ≤ (-((d : ℝ) / (((d : ℝ) - 1 + u i) * (1 - u i)))) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (occH P Qd w ρ (ordAddr P w (e i)) - (1 - u i) / (d : ℝ))]
  calc Arho P Qd w ρ ^ h * Real.exp ((h - 1) * τ ^ 2 * D0 P Qd w ρ / 2)
      ≤ Arho P Qd w ρ ^ h *
          Real.exp ((h - 1) * τ ^ 2 * (∑ i, SCGen.mlScore (gOrd P w e) u i ^ 2) / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Real.rpow_nonneg (Arho_pos P hd Qd w ρ).le _)
        have : 0 ≤ (h - 1) * τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg τ)
        nlinarith
    _ ≤ SCGen.avgSgn (fun ε => SCGen.mlExt (gOrd P w e) (SCGen.sgnShift u τ ε) ^ h) := by
        rw [← hmlU]; exact hS1.1
    _ ≤ _ := hS1.2

end OrdAndS1

/-! ## §2. Bare-walk geometry, `EXC-COUNT`, generative law, and bare-to-live bridges -/

section GenLaw

variable {d m : ℕ}

/-- Chosen slots of a word (most recent first). -/
def chosenSeq {t : ℕ} (w : Word d t) : Fin t → Fin d := fun j => (w j).1 (w j).2

/-- Marks of a word: `true` iff slot `s` precedes the chosen position. -/
def markSeq {t : ℕ} (w : Word d t) : Fin t → Fin d → Bool :=
  fun j s => decide ((w j).1.symm s < (w j).2)

/-- Mark probability given chosen slot `c` and quadrature node `l`. -/
def markW (Qd : AH.Quadrature d m) (c : Fin d) (l : Fin m) (M : Fin d → Bool) : ℝ :=
  (if M c then 0 else 1) * ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l)

/-- Generative weight of `(chosen slot, node, marks)` at one departure. -/
def genW (Qd : AH.Quadrature d m) (c : Fin d) (l : Fin m) (M : Fin d → Bool) : ℝ :=
  (d : ℝ)⁻¹ * Qd.mass l * markW Qd c l M

theorem markW_nonneg (Qd : AH.Quadrature d m) (c : Fin d) (l : Fin m) (M : Fin d → Bool) :
    0 ≤ markW Qd c l M := by
  unfold markW
  refine mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun s _ => ?_)
  split_ifs
  · exact (Qd.node_mem l).1.le
  · linarith [(Qd.node_mem l).2]

theorem sum_markW (Qd : AH.Quadrature d m) (c : Fin d) (l : Fin m) :
    ∑ M : Fin d → Bool, markW Qd c l M = 1 := by
  have e : ∀ M : Fin d → Bool, markW Qd c l M =
      ∏ s : Fin d, (if s = c then (if M s then 0 else 1)
        else (if M s then Qd.node l else 1 - Qd.node l)) := fun M => by
    unfold markW
    rw [← Finset.mul_prod_erase univ _ (mem_univ c)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by rw [if_neg (ne_of_mem_erase hs)]
  simp_rw [e]
  have hps := Fintype.prod_sum (fun (s : Fin d) (b : Bool) =>
    if s = c then (if b = true then (0 : ℝ) else 1)
    else (if b = true then Qd.node l else 1 - Qd.node l))
  rw [← hps]
  refine Finset.prod_eq_one fun s _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : s = c <;> simp [h]

/-- Canonical word with given chosen slots and all marks `false` (position `0`). -/
def canonWord (hd : 1 ≤ d) {t : ℕ} (c : Fin t → Fin d) : Word d t :=
  fun j => (Equiv.swap ⟨0, hd⟩ (c j), ⟨0, hd⟩)

theorem chosenSeq_canonWord (hd : 1 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    chosenSeq (canonWord hd c) = c := by
  funext j; simp [chosenSeq, canonWord]

/-- Fiber cardinality: permutations sending `i` to `c` and `{j < i}` onto `S` (size `i`). -/
theorem card_perm_fiber (c : Fin d) (S : Finset (Fin d)) (hcS : c ∉ S)
    (hi : S.card < d) :
    ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
        π ⟨S.card, hi⟩ = c ∧
        ∀ s : Fin d, π.symm s < ⟨S.card, hi⟩ ↔ s ∈ S)).card =
      S.card.factorial * (d - 1 - S.card).factorial := by
  classical
  set i0 : Fin d := ⟨S.card, hi⟩ with hi0
  set A : Finset (Fin d) := univ.filter (fun j : Fin d => j < i0) with hA
  set B : Finset (Fin d) := univ.filter (fun j : Fin d => i0 < j) with hB
  set T : Finset (Fin d) := (univ.erase c) \ S with hT
  have hAcard : A.card = S.card := by
    have : A = Finset.Iio i0 := by ext j; simp [hA]
    rw [this, Fin.card_Iio]
  have hBcard : B.card = d - 1 - S.card := by
    have hdis1 : Disjoint A (insert i0 B) := by
      rw [Finset.disjoint_left]; intro j hj hj'
      have h1 := (mem_filter.1 hj).2
      rcases mem_insert.1 hj' with rfl | hj'
      · exact lt_irrefl _ h1
      · exact lt_asymm h1 (mem_filter.1 hj').2
    have hdis2 : i0 ∉ B := by simp [hB]
    have hun : A ∪ insert i0 B = univ := by
      ext j; simp only [mem_union, mem_insert, mem_univ, iff_true, hA, hB, mem_filter, true_and]
      rcases lt_trichotomy j i0 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hcard := Finset.card_union_of_disjoint hdis1
    rw [hun, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hdis2, hAcard] at hcard
    omega
  have hTcard : T.card = d - 1 - S.card := by
    have hsub : S ⊆ univ.erase c := fun x hx => mem_erase.2 ⟨fun h => hcS (h ▸ hx), mem_univ x⟩
    rw [hT, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (mem_univ c),
      Finset.card_univ, Fintype.card_fin]
  have eA : (A : Type) ≃ (S : Type) := Fintype.equivOfCardEq (by simp [hAcard])
  have eB : (B : Type) ≃ (T : Type) := Fintype.equivOfCardEq (by simp [hBcard, hTcard])
  -- Bijection between `fiber` and `(A ≃ S) × (B ≃ T)`
  set fib := (univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
    π i0 = c ∧ ∀ s : Fin d, π.symm s < i0 ↔ s ∈ S) with hfib
  have hmem_fib : ∀ π : Equiv.Perm (Fin d), π ∈ fib ↔
      π i0 = c ∧ (∀ j : Fin d, j < i0 → π j ∈ S) ∧ (∀ j : Fin d, i0 < j → π j ∈ T) := by
    intro π
    simp only [hfib, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => (h2 (π j)).1 (by simpa using hj), fun j hj => ?_⟩
      rw [hT, mem_sdiff, mem_erase]
      refine ⟨⟨fun hc => ?_, mem_univ _⟩, fun hS => ?_⟩
      · have := π.injective (hc.trans h1.symm); rw [this] at hj; exact lt_irrefl _ hj
      · exact lt_asymm hj (by simpa using (h2 (π j)).2 hS)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun s => ⟨fun hlt => by simpa using h2 (π.symm s) hlt, fun hs => ?_⟩⟩
      rcases lt_trichotomy (π.symm s) i0 with h | h | h
      · exact h
      · exfalso
        have : s = c := by rw [← π.apply_symm_apply s, h, h1]
        exact hcS (this ▸ hs)
      · exfalso; have := h3 (π.symm s) h; simp only [Equiv.apply_symm_apply, hT, mem_sdiff] at this
        exact this.2 hs
  -- Construct bijection `bwd : (A ≃ S) × (B ≃ T) → fib` and prove `Function.Bijective bwd`
  let mkPerm : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) → Equiv.Perm (Fin d) :=
    fun ⟨fA, fB⟩ =>
      let toF : Fin d → Fin d := fun j =>
        if h1 : j < i0 then (fA ⟨j, mem_filter.2 ⟨mem_univ _, h1⟩⟩).1
        else if h2 : i0 < j then (fB ⟨j, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1
        else c
      let invF : Fin d → Fin d := fun s =>
        if h1 : s ∈ S then (fA.symm ⟨s, h1⟩).1
        else if h2 : s ∈ T then (fB.symm ⟨s, h2⟩).1
        else i0
      have hleft : Function.LeftInverse invF toF := fun j => by
        dsimp only [toF, invF]
        by_cases h1 : j < i0
        · rw [dif_pos h1]
          have hm : (fA ⟨j, mem_filter.2 ⟨mem_univ _, h1⟩⟩).1 ∈ S := (fA _).2
          rw [dif_pos hm]; simp
        · rw [dif_neg h1]
          by_cases h2 : i0 < j
          · rw [dif_pos h2]
            have hm : (fB ⟨j, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1 ∈ T := (fB _).2
            have hns : (fB ⟨j, mem_filter.2 ⟨mem_univ _, h2⟩⟩).1 ∉ S := (mem_sdiff.1 hm).2
            rw [dif_neg hns, dif_pos hm]; simp
          · rw [dif_neg h2]
            have hncT : c ∉ T := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
            rw [dif_neg hcS, dif_neg hncT]
            exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      have hright : Function.RightInverse invF toF := fun s => by
        dsimp only [toF, invF]
        by_cases h1 : s ∈ S
        · rw [dif_pos h1]
          have hm : (fA.symm ⟨s, h1⟩).1 < i0 := (mem_filter.1 (fA.symm _).2).2
          rw [dif_pos hm]; simp
        · rw [dif_neg h1]
          by_cases h2 : s ∈ T
          · rw [dif_pos h2]
            have hm : i0 < (fB.symm ⟨s, h2⟩).1 := (mem_filter.1 (fB.symm _).2).2
            rw [dif_neg (lt_asymm hm), dif_pos hm]; simp
          · rw [dif_neg h2, dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
            by_contra hsc
            exact h2 (mem_sdiff.2 ⟨mem_erase.2 ⟨Ne.symm hsc, mem_univ s⟩, h1⟩)
      ⟨toF, invF, hleft, hright⟩
  let bwd : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) → (fib : Type) :=
    fun p => ⟨mkPerm p, (hmem_fib (mkPerm p)).2 ⟨
      by show (if h1 : i0 < i0 then _ else if h2 : i0 < i0 then _ else c) = c
         rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)],
      fun j hj => by
        show (if h1 : j < i0 then _ else _) ∈ S
        rw [dif_pos hj]; exact (p.1 _).2,
      fun j hj => by
        show (if h1 : j < i0 then _ else if h2 : i0 < j then _ else c) ∈ T
        rw [dif_neg (lt_asymm hj), dif_pos hj]; exact (p.2 _).2⟩⟩
  have hbwd_bij : Function.Bijective bwd := by
    constructor
    · rintro ⟨fA₁, fB₁⟩ ⟨fA₂, fB₂⟩ heq
      have hperm : mkPerm (fA₁, fB₁) = mkPerm (fA₂, fB₂) := congrArg Subtype.val heq
      apply Prod.ext <;> apply Equiv.ext <;> rintro ⟨j, hj⟩ <;> apply Subtype.ext
      · have hval := congrFun (congrArg DFunLike.coe hperm) j
        have hlt : j < i0 := (mem_filter.1 hj).2
        change (if h1 : j < i0 then (fA₁ ⟨j, _⟩).1 else _) =
          (if h1 : j < i0 then (fA₂ ⟨j, _⟩).1 else _) at hval
        rwa [dif_pos hlt, dif_pos hlt] at hval
      · have hval := congrFun (congrArg DFunLike.coe hperm) j
        have hgt : i0 < j := (mem_filter.1 hj).2
        change (if h1 : j < i0 then _ else if h2 : i0 < j then (fB₁ ⟨j, _⟩).1 else c) =
          (if h1 : j < i0 then _ else if h2 : i0 < j then (fB₂ ⟨j, _⟩).1 else c) at hval
        rwa [dif_neg (lt_asymm hgt), dif_pos hgt, dif_neg (lt_asymm hgt), dif_pos hgt] at hval
    · rintro ⟨π, hπ⟩
      have h1 := ((hmem_fib π).1 hπ).1
      have h2 := ((hmem_fib π).1 hπ).2.1
      have h3 := ((hmem_fib π).1 hπ).2.2
      let fA : (A : Type) ≃ (S : Type) :=
        { toFun := fun ⟨j, hj⟩ => ⟨π j, h2 j (mem_filter.1 hj).2⟩
          invFun := fun ⟨s, hs⟩ => ⟨π.symm s, mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hπ).2.2 s).2 hs⟩⟩
          left_inv := fun ⟨j, _⟩ => by ext; simp
          right_inv := fun ⟨s, _⟩ => by ext; simp }
      let fB : (B : Type) ≃ (T : Type) :=
        { toFun := fun ⟨j, hj⟩ => ⟨π j, h3 j (mem_filter.1 hj).2⟩
          invFun := fun ⟨s, hs⟩ => ⟨π.symm s, mem_filter.2 ⟨mem_univ _, by
            rcases lt_trichotomy (π.symm s) i0 with h | h | h
            · exfalso; exact (mem_sdiff.1 hs).2 (((mem_filter.1 hπ).2.2 s).1 h)
            · exfalso; have : s = c := by rw [← π.apply_symm_apply s, h, h1]
              exact (mem_erase.1 (mem_sdiff.1 hs).1).1 this
            · exact h⟩⟩
          left_inv := fun ⟨j, _⟩ => by ext; simp
          right_inv := fun ⟨s, _⟩ => by ext; simp }
      refine ⟨(fA, fB), Subtype.ext (Equiv.ext fun j => ?_)⟩
      change (if h1 : j < i0 then (fA ⟨j, _⟩).1 else if h2 : i0 < j then (fB ⟨j, _⟩).1 else c) = π j
      by_cases ha : j < i0
      · rw [dif_pos ha]; rfl
      · rw [dif_neg ha]
        by_cases hb : i0 < j
        · rw [dif_pos hb]; rfl
        · rw [dif_neg hb]
          have : j = i0 := le_antisymm (not_lt.1 hb) (not_lt.1 ha); rw [this, h1]
  have eFib : ((A : Type) ≃ (S : Type)) × ((B : Type) ≃ (T : Type)) ≃ (fib : Type) :=
    Equiv.ofBijective bwd hbwd_bij
  have hc := (Fintype.card_congr eFib).symm
  rw [Fintype.card_coe, Fintype.card_prod] at hc
  have h1 : Fintype.card ((A : Type) ≃ (S : Type)) = S.card.factorial := by
    have e1 : ((A : Type) ≃ (S : Type)) ≃ Equiv.Perm (S : Type) :=
      Equiv.equivCongr eA (Equiv.refl _)
    rw [Fintype.card_congr e1, Fintype.card_perm, Fintype.card_coe]
  have h2 : Fintype.card ((B : Type) ≃ (T : Type)) = (d - 1 - S.card).factorial := by
    have e2 : ((B : Type) ≃ (T : Type)) ≃ Equiv.Perm (T : Type) :=
      Equiv.equivCongr eB (Equiv.refl _)
    rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_coe, hTcard]
  rw [hc, h1, h2]

/-- One-departure generative law identity (`interpolation.md:11`). -/
theorem sum_letter_genW (Qd : AH.Quadrature d m) (l : Fin m)
    (f : Fin d → (Fin d → Bool) → ℝ) :
    ∑ ℓ : Letter d, mass d 1 * Qd.post (ℓ.2 : ℕ) l *
        f (ℓ.1 ℓ.2) (fun s => decide (ℓ.1.symm s < ℓ.2)) =
      ∑ c : Fin d, ∑ M : Fin d → Bool, genW Qd c l M * f c M := by
  classical
  have hgen : ∀ ℓ : Letter d, mass d 1 * Qd.post (ℓ.2 : ℕ) l = AH.genLaw Qd ℓ l := fun ℓ =>
    (AH.genLaw_eq_post Qd ℓ l).symm
  simp_rw [hgen]
  -- Partition `Letter d` by `(c, M)`
  have hpart : ∑ ℓ : Letter d, AH.genLaw Qd ℓ l * f (ℓ.1 ℓ.2) (fun s => decide (ℓ.1.symm s < ℓ.2)) =
      ∑ c : Fin d, ∑ M : Fin d → Bool,
        ∑ ℓ ∈ (univ : Finset (Letter d)).filter (fun ℓ =>
            ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M),
          AH.genLaw Qd ℓ l * f c M := by
    have h1 : ∀ ℓ : Letter d, AH.genLaw Qd ℓ l * f (ℓ.1 ℓ.2) (fun s => decide (ℓ.1.symm s < ℓ.2)) =
        ∑ c : Fin d, ∑ M : Fin d → Bool,
          if ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M then
            AH.genLaw Qd ℓ l * f c M else 0 := fun ℓ => by
      rw [Finset.sum_eq_single (ℓ.1 ℓ.2)]
      · rw [Finset.sum_eq_single (fun s => decide (ℓ.1.symm s < ℓ.2))]
        · simp
        · intro M _ hM; rw [if_neg (fun h => hM h.2.symm)]
        · intro h; exact absurd (mem_univ _) h
      · intro c _ hc; exact Finset.sum_eq_zero fun M _ => if_neg (fun h => hc h.1.symm)
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_filter]
  rw [hpart]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun M _ => ?_
  by_cases hMc : M c = true
  · have hemp : (univ : Finset (Letter d)).filter (fun ℓ =>
        ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M) = ∅ := by
      ext ⟨π, i⟩
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hc hM
      have := congrFun hM c
      rw [hMc] at this
      have hlt : π.symm c < i := of_decide_eq_true this
      rw [← hc, Equiv.symm_apply_apply] at hlt
      exact lt_irrefl _ hlt
    rw [hemp, Finset.sum_empty]
    unfold genW markW; rw [if_pos hMc]; ring
  · have hMcf : M c = false := Bool.eq_false_iff.2 hMc
    set S : Finset (Fin d) := (univ.erase c).filter (fun s => M s = true) with hS
    have hcS : c ∉ S := fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have hS_lt : S.card < d := by
      have hle : S.card ≤ (univ.erase c).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at hle
      have hpos : 0 < d := Fin.pos c
      omega
    have hS_mem : ∀ s, s ∈ S ↔ M s = true := fun s => by
      simp only [hS, mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun hsc => by rw [hsc, hMcf] at h; exact Bool.false_ne_true h, h⟩⟩
    -- Every `ℓ = (π, i)` in the filter has `i = ⟨S.card, hS_lt⟩`
    have hfib_eq : (univ : Finset (Letter d)).filter (fun ℓ =>
          ℓ.1 ℓ.2 = c ∧ (fun s => decide (ℓ.1.symm s < ℓ.2)) = M) =
        ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
          π ⟨S.card, hS_lt⟩ = c ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hS_lt⟩ ↔ s ∈ S)).image
          (fun π => (π, ⟨S.card, hS_lt⟩)) := by
      ext ⟨π, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hc, hM⟩
        have hbi : (i : ℕ) = S.card := by
          have heq : S = (univ.filter (fun j : Fin d => j < i)).map π.toEmbedding := by
            ext s
            simp only [hS_mem, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
            constructor
            · intro hMs
              have := congrFun hM s; rw [hMs] at this
              exact ⟨π.symm s, of_decide_eq_true this, Equiv.apply_symm_apply _ _⟩
            · rintro ⟨j, hj, rfl⟩
              have := congrFun hM (π j)
              rw [Equiv.symm_apply_apply, decide_eq_true hj] at this
              exact this.symm
          rw [heq, Finset.card_map, AH.card_filter_lt_fin]
        have hi_eq : i = ⟨S.card, hS_lt⟩ := Fin.ext hbi
        refine ⟨π, ⟨hi_eq ▸ hc, fun s => ?_⟩, rfl, hi_eq.symm⟩
        rw [← hi_eq, hS_mem]
        have := congrFun hM s
        rw [← this, decide_eq_true_eq]
      · rintro ⟨π', ⟨hc, hiff⟩, rfl, rfl⟩
        refine ⟨hc, funext fun s => ?_⟩
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hiff, hS_mem]
    rw [hfib_eq, Finset.sum_image (fun π₁ _ π₂ _ h => (Prod.mk.inj h).1)]
    have hconst : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
        π ⟨S.card, hS_lt⟩ = c ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hS_lt⟩ ↔ s ∈ S),
        AH.genLaw Qd (π, ⟨S.card, hS_lt⟩) l * f c M =
          Qd.mass l * ((d : ℝ)⁻¹ * (Qd.node l ^ S.card * (1 - Qd.node l) ^ (d - 1 - S.card)) *
            ((S.card.factorial : ℝ) * ((d - 1 - S.card).factorial : ℝ))⁻¹) * f c M := fun _ _ => rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_perm_fiber c S hcS hS_lt, nsmul_eq_mul]
    have hprod : ∏ s ∈ univ.erase c, (if M s then Qd.node l else 1 - Qd.node l) =
        Qd.node l ^ S.card * (1 - Qd.node l) ^ (d - 1 - S.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      have h1 : ((univ.erase c).filter (fun s => ¬ M s = true)).card +
          ((univ.erase c).filter (fun s => M s = true)).card = (univ.erase c).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _s ∈ univ.erase c, 1
        · refine Finset.sum_congr rfl fun s _ => by by_cases h : M s = true <;> simp [h]
        · simp
      rw [Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin] at h1
      change ((univ.erase c).filter (fun s => ¬ M s = true)).card + S.card = d - 1 at h1
      omega
    unfold genW markW
    rw [if_neg hMc, one_mul, hprod]
    have hf1 : (S.card.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((d - 1 - S.card).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Multi-step generative law identity (`interpolation.md:11`). -/
theorem sum_word_genW (Qd : AH.Quadrature d m) : ∀ (t : ℕ)
    (G : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ),
    ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
        G (chosenSeq w) ρ (markSeq w) =
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
        (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M
  | 0, G => by
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
      Fintype.sum_unique]
    simp only [mass, pow_zero, one_mul, AH.postW, Finset.univ_eq_empty, Finset.prod_empty]
    congr 1 <;> exact Subsingleton.elim _ _
  | t + 1, G => by
    let eW : Word d (t + 1) ≃ Letter d × Word d t :=
      { toFun := fun w => (w 0, Fin.tail w)
        invFun := fun p => ext p.2 p.1
        left_inv := fun w => Fin.cons_self_tail w
        right_inv := fun ⟨ℓ, w⟩ => by ext <;> simp [ext] }
    let eR : (Fin (t + 1) → Fin m) ≃ Fin m × (Fin t → Fin m) :=
      { toFun := fun ρ => (ρ 0, Fin.tail ρ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ρ => Fin.cons_self_tail ρ
        right_inv := fun ⟨l, ρ⟩ => by ext <;> simp }
    let eC : (Fin (t + 1) → Fin d) ≃ Fin d × (Fin t → Fin d) :=
      { toFun := fun c => (c 0, Fin.tail c)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun c => Fin.cons_self_tail c
        right_inv := fun ⟨c0, c⟩ => by ext <;> simp }
    let eM : (Fin (t + 1) → Fin d → Bool) ≃ (Fin d → Bool) × (Fin t → Fin d → Bool) :=
      { toFun := fun M => (M 0, Fin.tail M)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun M => Fin.cons_self_tail M
        right_inv := fun ⟨M0, M⟩ => by ext <;> simp }
    have hLHS : ∑ w : Word d (t + 1), mass d (t + 1) * ∑ ρ : Fin (t + 1) → Fin m,
        AH.postW Qd w ρ * G (chosenSeq w) ρ (markSeq w) =
        ∑ ℓ : Letter d, ∑ w : Word d t, (mass d 1 * mass d t) *
          ∑ l : Fin m, ∑ ρ : Fin t → Fin m,
            (Qd.post (ℓ.2 : ℕ) l * AH.postW Qd w ρ) *
              G (Fin.cons (ℓ.1 ℓ.2) (chosenSeq w)) (Fin.cons l ρ)
                (Fin.cons (fun s => decide (ℓ.1.symm s < ℓ.2)) (markSeq w)) := by
      rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun w _ => ?_
      have hm : mass d (t + 1) = mass d 1 * mass d t := by
        unfold mass; rw [pow_succ', pow_one]
      rw [hm]; congr 1
      rw [← Fintype.sum_equiv eR.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ρ _ => ?_
      have hp : AH.postW Qd (ext w ℓ) (Fin.cons l ρ) = Qd.post (ℓ.2 : ℕ) l * AH.postW Qd w ρ := by
        unfold AH.postW; rw [Fin.prod_univ_succ]; simp [ext]
      have hc : chosenSeq (ext w ℓ) = Fin.cons (ℓ.1 ℓ.2) (chosenSeq w) := by
        funext j; refine Fin.cases ?_ (fun j' => ?_) j <;> simp [chosenSeq, ext]
      have hmk : markSeq (ext w ℓ) = Fin.cons (fun s => decide (ℓ.1.symm s < ℓ.2)) (markSeq w) := by
        funext j s; refine Fin.cases ?_ (fun j' => ?_) j <;> simp [markSeq, ext]
      change AH.postW Qd (ext w ℓ) (Fin.cons l ρ) *
        G (chosenSeq (ext w ℓ)) (Fin.cons l ρ) (markSeq (ext w ℓ)) = _
      rw [hp, hc, hmk]
    rw [hLHS]
    -- Rearrange sums and apply `sum_letter_genW` then IH
    calc _ = ∑ l : Fin m, ∑ ℓ : Letter d, mass d 1 * Qd.post (ℓ.2 : ℕ) l *
              (∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                G (Fin.cons (ℓ.1 ℓ.2) (chosenSeq w)) (Fin.cons l ρ)
                  (Fin.cons (fun s => decide (ℓ.1.symm s < ℓ.2)) (markSeq w))) := by
            rw [Finset.sum_comm]
            trans ∑ w : Word d t, ∑ ℓ : Letter d, ∑ l : Fin m,
                mass d 1 * Qd.post (ℓ.2 : ℕ) l * (mass d t * ∑ ρ : Fin t → Fin m,
                  AH.postW Qd w ρ * G (Fin.cons (ℓ.1 ℓ.2) (chosenSeq w)) (Fin.cons l ρ)
                    (Fin.cons (fun s => decide (ℓ.1.symm s < ℓ.2)) (markSeq w)))
            · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ρ _ => by ring
            · rw [Finset.sum_comm]
              trans ∑ ℓ : Letter d, ∑ l : Fin m, ∑ w : Word d t,
                  mass d 1 * Qd.post (ℓ.2 : ℕ) l * (mass d t * ∑ ρ : Fin t → Fin m,
                    AH.postW Qd w ρ * G (Fin.cons (ℓ.1 ℓ.2) (chosenSeq w)) (Fin.cons l ρ)
                      (Fin.cons (fun s => decide (ℓ.1.symm s < ℓ.2)) (markSeq w)))
              · refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ℓ _ => ?_
                rw [← Finset.mul_sum]
      _ = ∑ l : Fin m, ∑ c0 : Fin d, ∑ M0 : Fin d → Bool, genW Qd c0 l M0 *
            (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
              (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) *
                G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sum_letter_genW Qd l (fun c0 M0 => ∑ w : Word d t, mass d t *
              ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
                G (Fin.cons c0 (chosenSeq w)) (Fin.cons l ρ) (Fin.cons M0 (markSeq w)))]
            refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun M0 _ => ?_
            rw [sum_word_genW Qd t (fun c ρ M => G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M))]
      _ = ∑ c : Fin (t + 1) → Fin d, ∑ ρ : Fin (t + 1) → Fin m, ∑ M : Fin (t + 1) → Fin d → Bool,
            (∏ j : Fin (t + 1), genW Qd (c j) (ρ j) (M j)) * G c ρ M := by
            symm
            rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
            trans ∑ c0 : Fin d, ∑ l : Fin m, ∑ M0 : Fin d → Bool,
                ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
                  genW Qd c0 l M0 * ((∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) *
                    G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M))
            · refine Finset.sum_congr rfl fun c0 _ => ?_
              have hstep : ∀ c : Fin t → Fin d,
                  ∑ ρ : Fin (t + 1) → Fin m, ∑ M : Fin (t + 1) → Fin d → Bool,
                    (∏ j : Fin (t + 1), genW Qd ((Fin.cons c0 c : Fin (t + 1) → Fin d) j) (ρ j) (M j)) *
                      G (Fin.cons c0 c) ρ M =
                  ∑ l : Fin m, ∑ M0 : Fin d → Bool, ∑ ρ : Fin t → Fin m,
                    ∑ M : Fin t → Fin d → Bool,
                      genW Qd c0 l M0 * ((∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) *
                        G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M)) := fun c => by
                rw [← Fintype.sum_equiv eR.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun l _ => ?_
                trans ∑ ρ : Fin t → Fin m, ∑ M0 : Fin d → Bool, ∑ M : Fin t → Fin d → Bool,
                    genW Qd c0 l M0 * ((∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) *
                      G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M))
                · refine Finset.sum_congr rfl fun ρ _ => ?_
                  rw [← Fintype.sum_equiv eM.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun M0 _ => Finset.sum_congr rfl fun M _ => ?_
                  change (∏ j : Fin (t + 1), genW Qd ((Fin.cons c0 c : Fin (t + 1) → Fin d) j)
                    ((Fin.cons l ρ : Fin (t + 1) → Fin m) j)
                    ((Fin.cons M0 M : Fin (t + 1) → Fin d → Bool) j)) *
                    G (Fin.cons c0 c) (Fin.cons l ρ) (Fin.cons M0 M) = _
                  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
                · rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun c _ => hstep c).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c0 _ =>
                Finset.sum_congr rfl fun M0 _ => ?_
              simp_rw [Finset.mul_sum]

end GenLaw

/-! ### Bare-walk congruence, `bareR`/`bareU`, `EXC-COUNT`, and `excZero` bridges -/

section BareGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem chosenSeq_tail {t : ℕ} {w w' : Word d (t + 1)} (h : chosenSeq w = chosenSeq w') :
    chosenSeq (Fin.tail w) = chosenSeq (Fin.tail w') :=
  funext fun j => congrFun h j.succ

theorem bareRun_congr : ∀ {t : ℕ} {w w' : Word d t}, chosenSeq w = chosenSeq w' →
    P.bareRun w = P.bareRun w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    simp only [DirectedProblem.bareRun]
    rw [bareRun_congr (chosenSeq_tail h)]
    have h0 : (w 0).1 (w 0).2 = (w' 0).1 (w' 0).2 := congrFun h 0
    congr 1; funext bs; unfold DirectedProblem.bareStep; rw [h0]

theorem stepHist_bareRun_congr : ∀ {t : ℕ} {w w' : Word d t} (j : Fin t),
    chosenSeq w = chosenSeq w' →
    P.bareRun (stepHist t w j).2 = P.bareRun (stepHist t w' j).2
  | 0, _, _, j, _ => j.elim0
  | t + 1, w, w', j, h => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [stepHist_zero]; exact bareRun_congr P (chosenSeq_tail h)
    · simp only [stepHist_succ]; exact stepHist_bareRun_congr j' (chosenSeq_tail h)

theorem bareAt_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    AH.bareAt P w k = AH.bareAt P w' k := stepHist_bareRun_congr P (Fin.rev k) h

theorem pivAt_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    AH.pivAt P w k = AH.pivAt P w' k := by unfold AH.pivAt; rw [bareAt_congr P h k]

theorem slotAt_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t)
    (s : Fin d) : AH.slotAt P w k s = AH.slotAt P w' k s := by
  unfold AH.slotAt; rw [bareAt_congr P h k]

theorem sideSlots_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    AH.sideSlots (AH.letterAt w k) = AH.sideSlots (AH.letterAt w' k) := by
  unfold AH.sideSlots AH.letterAt
  have : (w (Fin.rev k)).1 (w (Fin.rev k)).2 = (w' (Fin.rev k)).1 (w' (Fin.rev k)).2 :=
    congrFun h (Fin.rev k)
  rw [this]

theorem visitedB_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    visitedB P w = visitedB P w' := by unfold visitedB; rw [bareRun_congr P h]

theorem pivSet_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    pivSet P w = pivSet P w' := by
  unfold pivSet; refine Finset.image_congr fun k _ => pivAt_congr P h k

theorem sideHit_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t)
    (r : V) : sideHit P w k r ↔ sideHit P w' k r := by
  unfold sideHit; simp_rw [sideSlots_congr h k, slotAt_congr P h k]

theorem excDep_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    excDep P w k ↔ excDep P w' k := by
  unfold excDep
  simp_rw [sideSlots_congr h k, slotAt_congr P h k, visitedB_congr P h, sideHit_congr P h]

theorem ordPairs_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    ordPairs P w = ordPairs P w' := by
  classical
  ext p; simp only [ordPairs, mem_filter, mem_univ, true_and, excDep_congr P h, sideSlots_congr h]

theorem ordAddr_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (p : Fin t × Fin d) :
    ordAddr P w p = ordAddr P w' p := by unfold ordAddr; rw [slotAt_congr P h]

theorem actH_congr {m t : ℕ} (Qd : AH.Quadrature d m) {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') (ρ : Fin t → Fin m) :
    actH P Qd w ρ = actH P Qd w' ρ := by
  classical
  funext z; unfold actH ordFac
  rw [pivSet_congr P h]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  simp_rw [excDep_congr P h k, sideSlots_congr h k, slotAt_congr P h k]

theorem D0_congr {m t : ℕ} (Qd : AH.Quadrature d m) {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') (ρ : Fin t → Fin m) :
    D0 P Qd w ρ = D0 P Qd w' ρ := by
  classical
  unfold D0 occH
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [excDep_congr P h k, sideSlots_congr h k, slotAt_congr P h k, actH_congr P Qd h ρ]

theorem Irep_congr {m t : ℕ} (Qd : AH.Quadrature d m) (ε : ℝ) {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') (ρ : Fin t → Fin m) :
    Irep P Qd ε w ρ = Irep P Qd ε w' ρ := by
  unfold Irep muH; rw [actH_congr P Qd h ρ]

theorem Arho_congr {m t : ℕ} (Qd : AH.Quadrature d m) {w w' : Word d t}
    (h : chosenSeq w = chosenSeq w') (ρ : Fin t → Fin m) :
    Arho P Qd w ρ = Arho P Qd w' ρ := by
  unfold Arho
  rw [pivSet_congr P h, ordPairs_congr P h]
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
  exact Finset.prod_congr rfl fun p _ => by rw [ordAddr_congr P h p]

theorem bareClose_congr {r t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    P.bareClose r w ↔ P.bareClose r w' := by
  have key : ∀ (k t : ℕ) (w w' : Word d t), chosenSeq w = chosenSeq w' →
      (AllLive P.bareLiveP k t w ↔ AllLive P.bareLiveP k t w') := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro t w w' h
      constructor
      · intro H ℓ
        have hch : chosenSeq (ext w ℓ) = chosenSeq (ext w' ℓ) := by
          funext j; refine Fin.cases rfl (fun j' => congrFun h j') j
        refine ⟨?_, (ih (t + 1) (ext w ℓ) (ext w' ℓ) hch).1 (H ℓ).2⟩
        show (P.bareRun (ext w' ℓ)).isSome = true
        rw [← bareRun_congr P hch]; exact (H ℓ).1
      · intro H ℓ
        have hch : chosenSeq (ext w ℓ) = chosenSeq (ext w' ℓ) := by
          funext j; refine Fin.cases rfl (fun j' => congrFun h j') j
        refine ⟨?_, (ih (t + 1) (ext w ℓ) (ext w' ℓ) hch).2 (H ℓ).2⟩
        show (P.bareRun (ext w ℓ)).isSome = true
        rw [bareRun_congr P hch]; exact (H ℓ).1
  unfold DirectedProblem.bareClose
  exact not_congr (key r t w w' h)

/-- Bare-path damping charge (`= dampCharge` on live words, depends only on `chosenSeq`). -/
def bareR (Dp : V → ℝ) (rb : ℕ) : Fn d :=
  cumSum P.bareLiveP (fun t w =>
    (match P.bareRun w with | some bs => Dp bs.cur | none => 0) + P.bareCloseInd (rb + 1) t w)

open Classical in
/-- Bare-path damping step factor. -/
def bareStepU (Dp : V → ℝ) (rb bexp : ℕ) : Factor d := fun _ w _ =>
  match P.bareRun w with
  | some bs => (1 - Dp bs.cur / 2) ^ bexp * (if P.bareClose (rb + 1) w then ((1 : ℝ) / 2) ^ bexp else 1)
  | none => 1

/-- Bare-path damping product (`= dampU` on live words, depends only on `chosenSeq`). -/
def bareU (Dp : V → ℝ) (rb bexp : ℕ) : Fn d := Dw (bareStepU P Dp rb bexp)

/-- Bare-path bias charge (`= biasCharge` on live words, depends only on `chosenSeq`). -/
def bareBiasCharge {t : ℕ} (w : Word d t) : ℝ :=
  ∑ k : Fin t, AH.vertexCost P (AH.pivAt P w k)

theorem bareBiasCharge_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    bareBiasCharge P w = bareBiasCharge P w' :=
  Finset.sum_congr rfl fun k _ => by rw [pivAt_congr P h k]

theorem bareR_congr (Dp : V → ℝ) (rb : ℕ) : ∀ {t : ℕ} {w w' : Word d t},
    chosenSeq w = chosenSeq w' → bareR P Dp rb t w = bareR P Dp rb t w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    have ht := chosenSeq_tail h
    have hb := bareRun_congr P ht
    have hbc := bareClose_congr P (r := rb + 1) ht
    show bareR P Dp rb t (Fin.tail w) + _ = bareR P Dp rb t (Fin.tail w') + _
    rw [bareR_congr Dp rb ht]
    congr 1
    have hlp : P.bareLiveP t (Fin.tail w) ↔ P.bareLiveP t (Fin.tail w') := by
      unfold DirectedProblem.bareLiveP; rw [hb]
    by_cases hl : P.bareLiveP t (Fin.tail w)
    · rw [if_pos hl, if_pos (hlp.1 hl)]; dsimp only; rw [hb]
      congr 1; unfold DirectedProblem.bareCloseInd
      by_cases hc : P.bareClose (rb + 1) (Fin.tail w)
      · rw [if_pos hc, if_pos (hbc.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hbc.2 h'))]
    · rw [if_neg hl, if_neg (fun h' => hl (hlp.2 h'))]

theorem bareU_congr (Dp : V → ℝ) (rb bexp : ℕ) : ∀ {t : ℕ} {w w' : Word d t},
    chosenSeq w = chosenSeq w' → bareU P Dp rb bexp t w = bareU P Dp rb bexp t w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    classical
    have ht := chosenSeq_tail h
    have hb := bareRun_congr P ht
    have hbc := bareClose_congr P (r := rb + 1) ht
    show bareU P Dp rb bexp t (Fin.tail w) * bareStepU P Dp rb bexp t (Fin.tail w) (w 0) =
      bareU P Dp rb bexp t (Fin.tail w') * bareStepU P Dp rb bexp t (Fin.tail w') (w' 0)
    rw [bareU_congr Dp rb bexp ht]
    congr 1
    unfold bareStepU; rw [hb]; cases P.bareRun (Fin.tail w') <;> simp [hbc]

theorem dampCharge_eq_bareR (Dp : V → ℝ) (rb : ℕ) : ∀ {t : ℕ} (w : Word d t), P.live w →
    P.dampCharge Dp rb t w = bareR P Dp rb t w
  | 0, _, _ => rfl
  | t + 1, w, hw => by
    have hlt : P.live (Fin.tail w) := P.sdl_live_tail w hw
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -⟩ := P.live_bare (Fin.tail w) st hst
    have hbl : P.bareLiveP t (Fin.tail w) := by unfold DirectedProblem.bareLiveP; rw [hbs]; rfl
    show P.dampCharge Dp rb t (Fin.tail w) + _ = bareR P Dp rb t (Fin.tail w) + _
    rw [dampCharge_eq_bareR Dp rb (Fin.tail w) hlt, if_pos (show P.liveP t (Fin.tail w) from hlt),
      if_pos hbl]
    unfold DirectedProblem.chargeD; dsimp only; rw [hst, hbs]; dsimp only; rw [hcur]

theorem dampU_eq_bareU (Dp : V → ℝ) (rb bexp : ℕ) : ∀ {t : ℕ} (w : Word d t), P.live w →
    P.dampU Dp rb bexp t w = bareU P Dp rb bexp t w
  | 0, _, _ => rfl
  | t + 1, w, hw => by
    have hlt : P.live (Fin.tail w) := P.sdl_live_tail w hw
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -⟩ := P.live_bare (Fin.tail w) st hst
    show P.dampU Dp rb bexp t (Fin.tail w) * P.dampStep Dp rb bexp t (Fin.tail w) (w 0) =
      bareU P Dp rb bexp t (Fin.tail w) * bareStepU P Dp rb bexp t (Fin.tail w) (w 0)
    rw [dampU_eq_bareU Dp rb bexp (Fin.tail w) hlt]
    congr 1; unfold DirectedProblem.dampStep bareStepU; rw [hst, hbs]; dsimp only; rw [hcur]

theorem bareU_nonneg (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) :
    ∀ {t : ℕ} (w : Word d t), 0 ≤ bareU P Dp rb bexp t w
  | 0, _ => zero_le_one
  | t + 1, w => by
    classical
    show 0 ≤ bareU P Dp rb bexp t (Fin.tail w) * bareStepU P Dp rb bexp t (Fin.tail w) (w 0)
    refine mul_nonneg (bareU_nonneg Dp hDp rb bexp (Fin.tail w)) ?_
    unfold bareStepU
    cases P.bareRun (Fin.tail w) with
    | none => exact zero_le_one
    | some bs =>
      refine mul_nonneg (pow_nonneg (by linarith [(hDp bs.cur).2]) _) ?_
      split_ifs <;> positivity

theorem bareU_le_one (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) :
    ∀ {t : ℕ} (w : Word d t), bareU P Dp rb bexp t w ≤ 1
  | 0, _ => le_rfl
  | t + 1, w => by
    classical
    show bareU P Dp rb bexp t (Fin.tail w) * bareStepU P Dp rb bexp t (Fin.tail w) (w 0) ≤ 1
    have h1 := bareU_le_one Dp hDp rb bexp (Fin.tail w)
    have h0 := bareU_nonneg P Dp hDp rb bexp (Fin.tail w)
    have h2 : bareStepU P Dp rb bexp t (Fin.tail w) (w 0) ≤ 1 := by
      unfold bareStepU
      cases P.bareRun (Fin.tail w) with
      | none => exact le_rfl
      | some bs =>
        have ha : (1 - Dp bs.cur / 2) ^ bexp ≤ 1 :=
          pow_le_one₀ (by linarith [(hDp bs.cur).2]) (by linarith [(hDp bs.cur).1])
        have hb : (if P.bareClose (rb + 1) (Fin.tail w) then ((1 : ℝ) / 2) ^ bexp else 1) ≤ 1 := by
          split_ifs
          · exact pow_le_one₀ (by norm_num) (by norm_num)
          · exact le_rfl
        exact mul_le_one₀ ha (by split_ifs <;> positivity) hb
    have h20 : 0 ≤ bareStepU P Dp rb bexp t (Fin.tail w) (w 0) := by
      unfold bareStepU; cases P.bareRun (Fin.tail w) with
      | none => exact zero_le_one
      | some bs => refine mul_nonneg (pow_nonneg (by linarith [(hDp bs.cur).2]) _) (by split_ifs <;> positivity)
    exact mul_le_one₀ h1 h20 h2

theorem bareU_add (Dp : V → ℝ) (rb b k : ℕ) : ∀ {t : ℕ} (w : Word d t),
    bareU P Dp rb (b + k) t w = bareU P Dp rb b t w * bareU P Dp rb k t w
  | 0, _ => by simp [bareU, Dw]
  | t + 1, w => by
    classical
    show bareU P Dp rb (b + k) t (Fin.tail w) * bareStepU P Dp rb (b + k) t (Fin.tail w) (w 0) = _
    rw [bareU_add Dp rb b k (Fin.tail w)]
    have hst : bareStepU P Dp rb (b + k) t (Fin.tail w) (w 0) =
        bareStepU P Dp rb b t (Fin.tail w) (w 0) * bareStepU P Dp rb k t (Fin.tail w) (w 0) := by
      unfold bareStepU
      cases P.bareRun (Fin.tail w) with
      | none => ring
      | some bs => split_ifs <;> simp only [pow_add] <;> ring
    rw [hst]
    show _ = (bareU P Dp rb b t (Fin.tail w) * bareStepU P Dp rb b t (Fin.tail w) (w 0)) *
      (bareU P Dp rb k t (Fin.tail w) * bareStepU P Dp rb k t (Fin.tail w) (w 0))
    ring

theorem bareU_le_exp_bareR (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb k : ℕ) :
    ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome →
      bareU P Dp rb k t w ≤ Real.exp (-(k : ℝ) * bareR P Dp rb t w / 2)
  | 0, _, _ => by simp [bareU, Dw, bareR, cumSum]
  | t + 1, w, hw => by
    classical
    have hlt : (P.bareRun (Fin.tail w)).isSome := by
      have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = P.bareRun w := rfl
      cases hb : P.bareRun (Fin.tail w) with
      | none => rw [hb] at h'; simp [← h'] at hw
      | some bs => rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlt
    have ih := bareU_le_exp_bareR Dp hDp rb k (Fin.tail w) hlt
    have hst := (DirectedProblem.damp_step_bounds (hDp bs.cur).1 (hDp bs.cur).2 k
      (P.bareClose (rb + 1) (Fin.tail w))).2
    have hU : bareU P Dp rb k (t + 1) w =
        bareU P Dp rb k t (Fin.tail w) *
          ((1 - Dp bs.cur / 2) ^ k * (if P.bareClose (rb + 1) (Fin.tail w) then ((1 : ℝ) / 2) ^ k else 1)) := by
      show bareU P Dp rb k t (Fin.tail w) * bareStepU P Dp rb k t (Fin.tail w) (w 0) = _
      unfold bareStepU; rw [hbs]
    have hR : bareR P Dp rb (t + 1) w = bareR P Dp rb t (Fin.tail w) +
        (Dp bs.cur + if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) := by
      show bareR P Dp rb t (Fin.tail w) + (if P.bareLiveP t (Fin.tail w) then _ else 0) = _
      rw [if_pos (show P.bareLiveP t (Fin.tail w) from hlt)]; dsimp only; rw [hbs]; rfl
    rw [hU, hR]
    have he : Real.exp (-(k : ℝ) * (bareR P Dp rb t (Fin.tail w) +
          (Dp bs.cur + if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0)) / 2) =
        Real.exp (-(k : ℝ) * bareR P Dp rb t (Fin.tail w) / 2) *
          Real.exp (-(k : ℝ) * (Dp bs.cur + if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    exact mul_le_mul ih hst (mul_nonneg (pow_nonneg (by linarith [(hDp bs.cur).2]) _)
      (by split_ifs <;> positivity)) (Real.exp_pos _).le

theorem bareU_add_le (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb b k : ℕ)
    {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome) :
    bareU P Dp rb (b + k) t w ≤ bareU P Dp rb b t w * Real.exp (-(k : ℝ) * bareR P Dp rb t w / 2) := by
  rw [bareU_add]
  exact mul_le_mul_of_nonneg_left (bareU_le_exp_bareR P Dp hDp rb k w hw)
    (bareU_nonneg P Dp hDp rb b w)

/-! ### `EXC-COUNT`: number of exceptional departures is `O(1 + bareR)` -/

open Classical in
/-- Number of exceptional departures of `w`. -/
def excCount {t : ℕ} (w : Word d t) : ℕ := (univ.filter fun k : Fin t => excDep P w k).card

theorem excCount_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    excCount P w = excCount P w' := by
  classical
  unfold excCount
  congr 1; ext k; simp [excDep_congr P h k]

/-- On a bare-live word, every prefix `bareAt w k` is `some bs`, and `pivAt` is injective. -/
theorem bareRun_stepHist_some : ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome →
    ∀ k : Fin t, (AH.bareAt P w k).isSome
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    have hlt : (P.bareRun (Fin.tail w)).isSome := by
      have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = P.bareRun w := rfl
      cases hb : P.bareRun (Fin.tail w) with
      | none => rw [hb] at h'; simp [← h'] at hw
      | some bs => rfl
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [AH.bareAt_last]; exact hlt
    · rw [AH.bareAt_castSucc]; exact bareRun_stepHist_some (Fin.tail w) hlt k'

/-- On a bare-live word, `bs_k.visited` equals the earlier pivots `{v_j : j ≤ k}` (and does not
contain any later pivot `v_j` with `j > k` or the terminal `bs_end.cur`). -/
theorem bare_visited_eq : ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
    bs.visited = insert bs.cur (pivSet P w) ∧ bs.cur ∉ pivSet P w ∧
      Function.Injective (AH.pivAt P w)
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h; subst h
    refine ⟨by simp [pivSet], by simp [pivSet], fun k => k.elim0⟩
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := h
    obtain ⟨bs0, h0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨u, hu, huS, huvis, rfl⟩ := P.bdc_step hstep
    obtain ⟨hvis0, hcur0, hinj0⟩ := bare_visited_eq (Fin.tail w) bs0 h0
    have hplast : AH.pivAt P w (Fin.last t) = bs0.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, h0]
    have hpiv : pivSet P w = insert bs0.cur (pivSet P (Fin.tail w)) := by
      ext x; simp only [pivSet, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · exact Or.inl hplast
        · rw [AH.pivAt_castSucc]; exact Or.inr ⟨k', rfl⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, hplast⟩
        · exact ⟨k'.castSucc, AH.pivAt_castSucc P w k'⟩
    have hunot : u ∉ pivSet P w := by rw [hpiv, ← hvis0]; exact huvis
    refine ⟨by rw [hpiv, ← hvis0], hunot, ?_⟩
    intro k₁ k₂
    refine Fin.lastCases ?_ (fun k₁' => ?_) k₁ <;> refine Fin.lastCases ?_ (fun k₂' => ?_) k₂ <;> intro heq
    · rfl
    · exfalso; rw [hplast, AH.pivAt_castSucc] at heq
      exact hcur0 (heq ▸ mem_image.2 ⟨k₂', mem_univ _, rfl⟩)
    · exfalso; rw [hplast, AH.pivAt_castSucc] at heq
      exact hcur0 (heq.symm ▸ mem_image.2 ⟨k₁', mem_univ _, rfl⟩)
    · rw [AH.pivAt_castSucc, AH.pivAt_castSucc] at heq
      exact congrArg Fin.castSucc (hinj0 heq)

/-- If `i < j` on a bare-live word, then `pivAt i ∈ (bareAt j).visited`. -/
theorem pivAt_mem_bareAt_visited : ∀ {t : ℕ} (w : Word d t) (i j : Fin t), i ≤ j →
    ∀ (bs : BareState V), AH.bareAt P w j = some bs → AH.pivAt P w i ∈ bs.visited
  | 0, _, i, _, _, _, _ => i.elim0
  | t + 1, w, i, j, hij, bs, hbs => by
    refine Fin.lastCases ?_ (fun j' => ?_) j hij hbs
    · intro _ hbs
      rw [AH.bareAt_last] at hbs
      obtain ⟨hvis, -, -⟩ := bare_visited_eq P (Fin.tail w) bs hbs
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · have : AH.pivAt P w (Fin.last t) = bs.cur := by unfold AH.pivAt; rw [AH.bareAt_last, hbs]
        rw [this, hvis]; exact mem_insert_self _ _
      · rw [AH.pivAt_castSucc, hvis]; exact mem_insert_of_mem (mem_image.2 ⟨i', mem_univ _, rfl⟩)
    · intro hij hbs
      rw [AH.bareAt_castSucc] at hbs
      have hilt : (i : ℕ) ≤ (j' : ℕ) := hij
      have hne : i ≠ Fin.last t := fun h => by rw [h] at hilt; have := j'.isLt; simp at hilt; omega
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hne
      rw [AH.pivAt_castSucc]
      exact pivAt_mem_bareAt_visited (Fin.tail w) i' j' hilt bs hbs

/-- On a bare-live word, for `k + 1 < t`, the arrival vertex of `bareAt (k + 1)` is `some (pivAt k)`,
and `pivAt (k + 1)` is the chosen slot of `k`. -/
theorem bareAt_succ_pred : ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome →
    ∀ (k : Fin t) (hk : (k : ℕ) + 1 < t) (bs : BareState V),
    AH.bareAt P w ⟨(k : ℕ) + 1, hk⟩ = some bs →
      bs.pred = some (AH.pivAt P w k) ∧
        AH.slotAt P w k ((AH.letterAt w k).1 (AH.letterAt w k).2) = some bs.cur
  | 0, _, _, k, _, _, _ => k.elim0
  | t + 1, w, hw, k, hk, bs, hbs => by
    have hlt : (P.bareRun (Fin.tail w)).isSome := by
      have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = P.bareRun w := rfl
      cases hb : P.bareRun (Fin.tail w) with
      | none => rw [hb] at h'; simp [← h'] at hw
      | some bs => rfl
    by_cases hkl : (k : ℕ) + 1 = t
    · have h1 : (⟨(k : ℕ) + 1, hk⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hkl
      rw [h1, AH.bareAt_last] at hbs
      have hk_ne : k ≠ Fin.last t := fun h => by rw [h] at hkl; simp at hkl
      obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk_ne
      cases t with
      | zero => omega
      | succ t' =>
        have hk' : k' = Fin.last t' := Fin.ext (by simp only [Fin.val_castSucc] at hkl; simp only [Fin.val_last]; omega)
        subst hk'
        have h' : (P.bareRun (Fin.tail (Fin.tail w))).bind
            (fun bs0 => P.bareStep bs0 ((Fin.tail w) 0)) = some bs := hbs
        obtain ⟨bs0, h0, hstep⟩ := Option.bind_eq_some_iff.1 h'
        obtain ⟨u, hu, -, -, rfl⟩ := P.bdc_step hstep
        have hp : AH.pivAt P w (Fin.last t').castSucc = bs0.cur := by
          rw [AH.pivAt_castSucc]; unfold AH.pivAt; rw [AH.bareAt_last, h0]
        have hsl : AH.slotAt P w (Fin.last t').castSucc = P.slots bs0.cur bs0.pred := by
          funext s; rw [AH.slotAt_castSucc]; unfold AH.slotAt; rw [AH.bareAt_last, h0]
        have hlet : AH.letterAt w (Fin.last t').castSucc = (Fin.tail w) 0 := by
          rw [AH.letterAt_castSucc, AH.letterAt_last]
        rw [hp, hsl, hlet]
        exact ⟨rfl, hu⟩
    · have hk' : (k : ℕ) + 1 < t := by omega
      have h1 : (⟨(k : ℕ) + 1, hk⟩ : Fin (t + 1)) = (⟨(k : ℕ) + 1, hk'⟩ : Fin t).castSucc := rfl
      rw [h1, AH.bareAt_castSucc] at hbs
      have hk_ne : k ≠ Fin.last t := fun h => by rw [h] at hk'; simp only [Fin.val_last] at hk'; omega
      obtain ⟨k0, rfl⟩ := Fin.exists_castSucc_eq.2 hk_ne
      rw [AH.pivAt_castSucc, AH.slotAt_castSucc, AH.letterAt_castSucc]
      exact bareAt_succ_pred (Fin.tail w) hlt k0 hk' bs hbs

open Classical in
/-- Number of chronological steps where `bareClose (rb + 1)` holds is at most `bareR`. -/
theorem card_bareClose_le_bareR (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ) :
    ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome →
      (((univ : Finset (Fin t)).filter (fun j => P.bareClose (rb + 1) (stepHist t w (Fin.rev j)).2)).card : ℝ) ≤
        bareR P Dp rb t w
  | 0, w, _ => by simp [bareR, cumSum]
  | t + 1, w, hw => by
    have hlt : (P.bareRun (Fin.tail w)).isSome := by
      have h' : (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) = P.bareRun w := rfl
      cases hb : P.bareRun (Fin.tail w) with
      | none => rw [hb] at h'; simp [← h'] at hw
      | some bs => rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlt
    have ih := card_bareClose_le_bareR Dp hDp rb (Fin.tail w) hlt
    have hcard : (((univ : Finset (Fin (t + 1))).filter
          (fun j => P.bareClose (rb + 1) (stepHist (t + 1) w (Fin.rev j)).2)).card : ℝ) =
        (((univ : Finset (Fin t)).filter
          (fun j => P.bareClose (rb + 1) (stepHist t (Fin.tail w) (Fin.rev j)).2)).card : ℝ) +
          (if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [Fin.rev_castSucc, stepHist_succ]
      · rw [Fin.rev_last, stepHist_zero]
    rw [hcard]
    have hR : bareR P Dp rb (t + 1) w = bareR P Dp rb t (Fin.tail w) +
        (Dp bs.cur + if P.bareClose (rb + 1) (Fin.tail w) then 1 else 0) := by
      show bareR P Dp rb t (Fin.tail w) + (if P.bareLiveP t (Fin.tail w) then _ else 0) = _
      rw [if_pos (show P.bareLiveP t (Fin.tail w) from hlt)]; dsimp only; rw [hbs]; rfl
    rw [hR]
    linarith [hDp bs.cur]

/-- Any step with a 1-step bare failure has `bareClose 1`. -/
theorem bareClose_one_of_fail {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (hfail : ¬ P.bareLiveP (t + 1) (ext w ℓ)) : P.bareClose 1 w := by
  intro hall
  exact hfail (hall ℓ).1

/-- Any step with a 2-step bare failure has `bareClose 2`. -/
theorem bareClose_two_of_fail {t : ℕ} (w : Word d t) (ℓ₁ ℓ₂ : Letter d)
    (hfail : ¬ P.bareLiveP (t + 2) (ext (ext w ℓ₁) ℓ₂)) : P.bareClose 2 w := by
  intro hall
  exact hfail ((hall ℓ₁).2 ℓ₂).1

/-- A letter with chosen slot `s`. -/
def slotLetter (hd : 1 ≤ d) (s : Fin d) : Letter d := (Equiv.swap ⟨0, hd⟩ s, ⟨0, hd⟩)

theorem slotLetter_chosen (hd : 1 ≤ d) (s : Fin d) :
    (slotLetter hd s).1 (slotLetter hd s).2 = s := by simp [slotLetter]

/-- **[EXC-COUNT]** (`interpolation.md:91`, `static.md:140`): for `rb ≥ 1`,
`excCount P w ≤ (d + 3) + (d² + d + 1) * bareR P Dp rb t w` on bare-live words. -/
theorem excCount_le_bareR (hd : 2 ≤ d) (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) {rb : ℕ}
    (hrb : 1 ≤ rb) {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome) :
    (excCount P w : ℝ) ≤
      ((d + 3 : ℕ) : ℝ) + ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t w := by
  classical
  obtain ⟨bsEnd, hbsEnd⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hvisEnd, hcurEnd, hinj⟩ := bare_visited_eq P w bsEnd hbsEnd
  have hd1 : 1 ≤ d := by omega
  set Sbc : Finset (Fin t) :=
    univ.filter (fun j => P.bareClose (rb + 1) (stepHist t w (Fin.rev j)).2) with hSbc
  have hSbc_le := card_bareClose_le_bareR P Dp hDp rb w hw
  -- Every `k` with `bareClose 1` or `bareClose 2` at `stepHist (rev k)` lies in `Sbc`
  have hbc1 : ∀ k : Fin t, P.bareClose 1 (stepHist t w (Fin.rev k)).2 → k ∈ Sbc := fun k h =>
    mem_filter.2 ⟨mem_univ _, AH.bareClose_mono P (by omega) h⟩
  have hbc2 : ∀ k : Fin t, P.bareClose 2 (stepHist t w (Fin.rev k)).2 → k ∈ Sbc := fun k h =>
    mem_filter.2 ⟨mem_univ _, AH.bareClose_mono P (by omega) h⟩
  -- Define the 5 covering sets
  set A0 : Finset (Fin t) := univ.filter (fun k : Fin t => (k : ℕ) = 0)
  set At : Finset (Fin t) := univ.filter (fun k : Fin t => (k : ℕ) + 1 = t)
  set Aterm : Finset (Fin t) := univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) bsEnd.cur)
  set Anear : Finset (Fin t) := Sbc.biUnion fun j =>
    univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w j) ∨
      ∃ s ∈ AH.sideSlots (AH.letterAt w j), ∃ r : V,
        AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k))
  -- Cardinality bounds on each piece
  have hA0 : A0.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => Fin.ext ?_
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  have hAt : At.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => Fin.ext ?_
    have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2; omega
  have hAterm : Aterm.card ≤ d + 1 := by
    have hsub : Aterm.image (AH.pivAt P w) ⊆ P.GS.neighborFinset bsEnd.cur := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2.symm
    calc Aterm.card = (Aterm.image (AH.pivAt P w)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (P.GS.neighborFinset bsEnd.cur).card := Finset.card_le_card hsub
      _ = P.GS.degree bsEnd.cur := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ d + 1 := P.GS_degree_le bsEnd.cur
  have hAnear : Anear.card ≤ (d * d + d) * Sbc.card := by
    calc Anear.card ≤ ∑ j ∈ Sbc, (univ.filter (fun k : Fin t =>
          P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w j) ∨
          ∃ s ∈ AH.sideSlots (AH.letterAt w j), ∃ r : V,
            AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k))).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Sbc, (d * d + d) := Finset.sum_le_sum fun j _ => ?_
      _ = Sbc.card * (d * d + d) := by simp
      _ = (d * d + d) * Sbc.card := Nat.mul_comm _ _
    set Bj1 : Finset (Fin t) := univ.filter (fun k => P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w j))
    set Bj2 : Finset (Fin t) := (AH.sideSlots (AH.letterAt w j)).biUnion fun s =>
      match AH.slotAt P w j s with
      | some r => univ.filter (fun k => P.GS.Adj r (AH.pivAt P w k))
      | none => ∅
    have hsub : univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w j) ∨
        ∃ s ∈ AH.sideSlots (AH.letterAt w j), ∃ r : V,
          AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k)) ⊆ Bj1 ∪ Bj2 := by
      intro k hk
      rcases (mem_filter.1 hk).2 with h1 | ⟨s, hs, r, hsr, hadj⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
      · refine mem_union_right _ (mem_biUnion.2 ⟨s, hs, ?_⟩)
        rw [hsr]; exact mem_filter.2 ⟨mem_univ _, hadj⟩
    have h1 : Bj1.card ≤ d + 1 := by
      have hs : Bj1.image (AH.pivAt P w) ⊆ P.GS.neighborFinset (AH.pivAt P w j) := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
        exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2.symm
      calc Bj1.card = (Bj1.image (AH.pivAt P w)).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (P.GS.neighborFinset (AH.pivAt P w j)).card := Finset.card_le_card hs
        _ = P.GS.degree (AH.pivAt P w j) := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ d + 1 := P.GS_degree_le _
    have hside_card : (AH.sideSlots (AH.letterAt w j)).card = d - 1 := by
      unfold AH.sideSlots
      have : univ.filter (fun s : Fin d => s ≠ (AH.letterAt w j).1 (AH.letterAt w j).2) =
          univ.erase ((AH.letterAt w j).1 (AH.letterAt w j).2) := by ext s; simp
      rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : Bj2.card ≤ (d - 1) * (d + 1) := by
      calc Bj2.card ≤ ∑ s ∈ AH.sideSlots (AH.letterAt w j),
            (match AH.slotAt P w j s with
             | some r => (univ.filter (fun k : Fin t => P.GS.Adj r (AH.pivAt P w k))).card
             | none => 0) := by
              refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
              cases AH.slotAt P w j s <;> simp
        _ ≤ ∑ _s ∈ AH.sideSlots (AH.letterAt w j), (d + 1) := Finset.sum_le_sum fun s _ => by
              cases hr : AH.slotAt P w j s with
              | none => dsimp only; omega
              | some r =>
                have hs : (univ.filter (fun k : Fin t => P.GS.Adj r (AH.pivAt P w k))).image
                    (AH.pivAt P w) ⊆ P.GS.neighborFinset r := by
                  intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
                  exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
                calc (univ.filter (fun k : Fin t => P.GS.Adj r (AH.pivAt P w k))).card
                    = ((univ.filter (fun k : Fin t => P.GS.Adj r (AH.pivAt P w k))).image
                        (AH.pivAt P w)).card := (Finset.card_image_of_injective _ hinj).symm
                  _ ≤ (P.GS.neighborFinset r).card := Finset.card_le_card hs
                  _ = P.GS.degree r := SimpleGraph.card_neighborFinset_eq_degree _ _
                  _ ≤ d + 1 := P.GS_degree_le r
        _ = (d - 1) * (d + 1) := by rw [Finset.sum_const, hside_card, smul_eq_mul]
    have hmul : (d + 1) + (d - 1) * (d + 1) = d * d + d := by
      have : 1 + (d - 1) = d := by omega
      nlinarith
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by nlinarith))
  -- Show `excDep` is covered by `A0 ∪ At ∪ Aterm ∪ Sbc ∪ Anear`
  have hcov : univ.filter (fun k : Fin t => excDep P w k) ⊆
      A0 ∪ At ∪ Aterm ∪ Sbc ∪ Anear := by
    intro k hk
    have hexc := (mem_filter.1 hk).2
    rcases hexc with hk0 | hkt | ⟨s, hs, hmatch⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.2 ⟨mem_univ _, hk0⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.2 ⟨mem_univ _, hkt⟩))))
    · -- Obtain `bsk` for `bareAt P w k`
      obtain ⟨bsk, hbsk⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw k)
      have hpk : AH.pivAt P w k = bsk.cur := by unfold AH.pivAt; rw [hbsk]
      have hpkS : AH.pivAt P w k ∈ P.S := hpk ▸ (P.bdc_inv _ bsk hbsk).2 (P.bdc_inv _ bsk hbsk).1
      have hsk_eq : AH.slotAt P w k s = P.slots bsk.cur bsk.pred s := by unfold AH.slotAt; rw [hbsk]
      cases hslot : AH.slotAt P w k s with
      | none =>
        -- 1-step failure via `slotLetter hd s`
        have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
            (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
          unfold DirectedProblem.bareLiveP
          have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
              (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
          rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
          simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hslot]
        exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
      | some r =>
        rw [hslot] at hmatch hsk_eq
        have hkr_adj : P.G.Adj bsk.cur r := (P.slot_adj bsk.cur bsk.pred s r hsk_eq.symm).1
        rcases hmatch with hrS | hrvis | ⟨j, hjk, s', hs', hsr'⟩
        · -- `r ∉ P.S`: 1-step failure
          have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
              (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
            unfold DirectedProblem.bareLiveP
            have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                  (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
            rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
            simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hrS]
          exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
        · -- `r ∈ visitedB P w` (and we may assume `r ∈ P.S`)
          by_cases hrS' : r ∈ P.S
          · have hrGS : P.GS.Adj (AH.pivAt P w k) r := ⟨hpk ▸ hkr_adj, hpkS, hrS'⟩
            unfold visitedB at hrvis; rw [hbsEnd] at hrvis; dsimp only at hrvis; rw [hvisEnd] at hrvis
            rcases mem_insert.1 hrvis with rfl | hrpiv
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                (mem_filter.2 ⟨mem_univ _, hrGS⟩)))
            · obtain ⟨j, -, rfl⟩ := mem_image.1 hrpiv
              rcases le_or_gt j k with hjk | hkj
              · -- `j ≤ k`: `pivAt j ∈ bsk.visited`, 1-step failure at `k`
                have hmem : AH.pivAt P w j ∈ bsk.visited :=
                  pivAt_mem_bareAt_visited P w j k hjk bsk hbsk
                have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
                    (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
                  unfold DirectedProblem.bareLiveP
                  have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                      (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                        (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
                  rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
                  simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hmem]
                exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
              · -- `k < j`: `pivAt k` is a non-reverse neighbor of `pivAt j`, 1-step failure at `j`
                obtain ⟨bsj, hbsj⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw j)
                have hpj : AH.pivAt P w j = bsj.cur := by unfold AH.pivAt; rw [hbsj]
                have hjpos : 0 < (j : ℕ) := by omega
                set jpred : Fin t := ⟨(j : ℕ) - 1, by omega⟩
                have hjpred_succ : (jpred : ℕ) + 1 < t := by simp [jpred]; omega
                have hj_eq : (⟨(jpred : ℕ) + 1, hjpred_succ⟩ : Fin t) = j := Fin.ext (by simp [jpred]; omega)
                obtain ⟨hpredj, hchosenj⟩ := bareAt_succ_pred P w hw jpred hjpred_succ bsj (hj_eq.symm ▸ hbsj)
                have hkj_ne : k ≠ jpred := by
                  intro h
                  have hs_side : s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2 :=
                    (mem_filter.1 hs).2
                  rw [← h] at hchosenj
                  have heq : AH.slotAt P w k s = AH.slotAt P w k ((AH.letterAt w k).1 (AH.letterAt w k).2) := by
                    rw [hslot, hpj, hchosenj]
                  unfold AH.slotAt at heq hslot; rw [hbsk] at heq hslot
                  exact hs_side (P.slot_inj bsk.cur bsk.pred s _ _ hslot (heq.symm.trans hslot))
                have hpred_ne : bsj.pred ≠ some (AH.pivAt P w k) := by
                  rw [hpredj]; intro heq
                  exact hkj_ne (hinj (Option.some.inj heq).symm)
                have hpred_adj : ∀ x, bsj.pred = some x → P.G.Adj bsj.cur x := by
                  intro x hx; rw [hpredj, Option.some.injEq] at hx; subst hx
                  obtain ⟨bsp, hbsp⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw jpred)
                  unfold AH.slotAt at hchosenj; rw [hbsp] at hchosenj
                  have hpp : AH.pivAt P w jpred = bsp.cur := by unfold AH.pivAt; rw [hbsp]
                  rw [hpp]
                  exact (P.slot_adj bsp.cur bsp.pred _ bsj.cur hchosenj).1.symm
                obtain ⟨sj, hsj⟩ := P.slot_cover bsj.cur bsj.pred (AH.pivAt P w k) hpkS
                  (hpj ▸ hrGS.1.symm) hpred_ne (by rw [hpredj]; simp) hpred_adj
                have hmem : AH.pivAt P w k ∈ bsj.visited :=
                  pivAt_mem_bareAt_visited P w k j (le_of_lt hkj) bsj hbsj
                have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev j)).1 + 1)
                    (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 sj)) := by
                  unfold DirectedProblem.bareLiveP
                  have hr : P.bareRun (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 sj)) =
                      (P.bareRun (stepHist t w (Fin.rev j)).2).bind
                        (fun bs => P.bareStep bs (slotLetter hd1 sj)) := rfl
                  rw [hr, show P.bareRun (stepHist t w (Fin.rev j)).2 = some bsj from hbsj]
                  simp [DirectedProblem.bareStep, slotLetter_chosen, hsj, hmem]
                have hjSbc : j ∈ Sbc := hbc1 j (bareClose_one_of_fail P _ _ hfail)
                exact mem_union_right _ (mem_biUnion.2 ⟨j, hjSbc,
                  mem_filter.2 ⟨mem_univ _, Or.inl hrGS⟩⟩)
          · have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
                (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
              unfold DirectedProblem.bareLiveP
              have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                  (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                    (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
              rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
              simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hrS']
            exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
        · -- `∃ j ≠ k, sideHit P w j r`
          by_cases hrS' : r ∈ P.S
          · by_cases hrvis' : r ∈ visitedB P w
            · -- Already handled by `r ∈ visitedB`: copy the same 1-step/terminal logic?
              -- Simpler: check if `r ∈ bsk.visited`, else if `r = bsEnd.cur`, else `r = pivAt m`
              have hrGS : P.GS.Adj (AH.pivAt P w k) r := ⟨hpk ▸ hkr_adj, hpkS, hrS'⟩
              unfold visitedB at hrvis'; rw [hbsEnd] at hrvis'; dsimp only at hrvis'; rw [hvisEnd] at hrvis'
              rcases mem_insert.1 hrvis' with rfl | hrpiv
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                  (mem_filter.2 ⟨mem_univ _, hrGS⟩)))
              · obtain ⟨m, -, rfl⟩ := mem_image.1 hrpiv
                rcases le_or_gt m k with hmk | hkm
                · have hmem : AH.pivAt P w m ∈ bsk.visited :=
                    pivAt_mem_bareAt_visited P w m k hmk bsk hbsk
                  have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
                      (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
                    unfold DirectedProblem.bareLiveP
                    have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                        (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                          (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
                    rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
                    simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hmem]
                  exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
                · obtain ⟨bsm, hbsm⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw m)
                  have hpm : AH.pivAt P w m = bsm.cur := by unfold AH.pivAt; rw [hbsm]
                  set mpred : Fin t := ⟨(m : ℕ) - 1, by omega⟩
                  have hmpred_succ : (mpred : ℕ) + 1 < t := by simp [mpred]; omega
                  have hm_eq : (⟨(mpred : ℕ) + 1, hmpred_succ⟩ : Fin t) = m := Fin.ext (by simp [mpred]; omega)
                  obtain ⟨hpredm, hchosenm⟩ := bareAt_succ_pred P w hw mpred hmpred_succ bsm (hm_eq.symm ▸ hbsm)
                  have hkm_ne : k ≠ mpred := by
                    intro h; have hs_side := (mem_filter.1 hs).2; rw [← h] at hchosenm
                    have heq : AH.slotAt P w k s = AH.slotAt P w k ((AH.letterAt w k).1 (AH.letterAt w k).2) := by
                      rw [hslot, hpm, hchosenm]
                    unfold AH.slotAt at heq hslot; rw [hbsk] at heq hslot
                    exact hs_side (P.slot_inj bsk.cur bsk.pred s _ _ hslot (heq.symm.trans hslot))
                  have hpred_ne : bsm.pred ≠ some (AH.pivAt P w k) := by
                    rw [hpredm]; intro heq; exact hkm_ne (hinj (Option.some.inj heq).symm)
                  have hpred_adj : ∀ x, bsm.pred = some x → P.G.Adj bsm.cur x := by
                    intro x hx; rw [hpredm, Option.some.injEq] at hx; subst hx
                    obtain ⟨bsp, hbsp⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw mpred)
                    unfold AH.slotAt at hchosenm; rw [hbsp] at hchosenm
                    have hpp : AH.pivAt P w mpred = bsp.cur := by unfold AH.pivAt; rw [hbsp]
                    rw [hpp]; exact (P.slot_adj bsp.cur bsp.pred _ bsm.cur hchosenm).1.symm
                  obtain ⟨sm, hsm⟩ := P.slot_cover bsm.cur bsm.pred (AH.pivAt P w k) hpkS
                    (hpm ▸ hrGS.1.symm) hpred_ne (by rw [hpredm]; simp) hpred_adj
                  have hmem : AH.pivAt P w k ∈ bsm.visited :=
                    pivAt_mem_bareAt_visited P w k m (le_of_lt hkm) bsm hbsm
                  have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev m)).1 + 1)
                      (ext (stepHist t w (Fin.rev m)).2 (slotLetter hd1 sm)) := by
                    unfold DirectedProblem.bareLiveP
                    have hr : P.bareRun (ext (stepHist t w (Fin.rev m)).2 (slotLetter hd1 sm)) =
                        (P.bareRun (stepHist t w (Fin.rev m)).2).bind
                          (fun bs => P.bareStep bs (slotLetter hd1 sm)) := rfl
                    rw [hr, show P.bareRun (stepHist t w (Fin.rev m)).2 = some bsm from hbsm]
                    simp [DirectedProblem.bareStep, slotLetter_chosen, hsm, hmem]
                  exact mem_union_right _ (mem_biUnion.2 ⟨m, hbc1 m (bareClose_one_of_fail P _ _ hfail),
                    mem_filter.2 ⟨mem_univ _, Or.inl hrGS⟩⟩)
            · -- `r ∈ P.S`, `r ∉ visitedB P w`, shared between `k` and `j`: 2-step failure at `max k j`
              obtain ⟨bsj, hbsj⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hw j)
              have hpj : AH.pivAt P w j = bsj.cur := by unfold AH.pivAt; rw [hbsj]
              have hpjS : AH.pivAt P w j ∈ P.S := hpj ▸ (P.bdc_inv _ bsj hbsj).2 (P.bdc_inv _ bsj hbsj).1
              have hsj_eq : P.slots bsj.cur bsj.pred s' = some r := by
                unfold AH.slotAt at hsr'; rw [hbsj] at hsr'; exact hsr'
              have hjr_adj : P.G.Adj bsj.cur r := (P.slot_adj bsj.cur bsj.pred s' r hsj_eq).1
              have hr_not_vis : ∀ {i : Fin t} {bsi : BareState V}, AH.bareAt P w i = some bsi →
                  r ∉ bsi.visited := fun {i bsi} hbsi hmem => by
                have hsub : bsi.visited ⊆ visitedB P w := by
                  obtain ⟨hvi, -, -⟩ := bare_visited_eq P (stepHist t w (Fin.rev i)).2 bsi hbsi
                  intro x hx
                  unfold visitedB; rw [hbsEnd]; dsimp only; rw [hvisEnd]
                  -- Every visited vertex of a prefix is in `visitedB`
                  have hmono : ∀ {a b : ℕ} (u : Word d b) (hba : a ≤ b) (bs1 bs2 : BareState V),
                      P.bareRun (SCGreen.wpre u a hba) = some bs1 → P.bareRun u = some bs2 →
                      bs1.visited ⊆ bs2.visited := by
                    intro a b u hba
                    induction b with
                    | zero =>
                      intro bs1 bs2 h1 h2
                      obtain rfl : a = 0 := by omega
                      have : SCGreen.wpre u 0 hba = u := Subsingleton.elim _ _
                      rw [this] at h1; rw [h1, Option.some.injEq] at h2; rw [h2]
                    | succ b ih =>
                      intro bs1 bs2 h1 h2
                      by_cases hab : a = b + 1
                      · subst hab
                        have : SCGreen.wpre u (b + 1) hba = u := by
                          funext z; unfold SCGreen.wpre; congr 1; apply Fin.ext; simp
                        rw [this] at h1; rw [h1, Option.some.injEq] at h2; rw [h2]
                      · have h' : (P.bareRun (Fin.tail u)).bind (fun bs => P.bareStep bs (u 0)) = some bs2 := h2
                        obtain ⟨bs', hbs', hst⟩ := Option.bind_eq_some_iff.1 h'
                        obtain ⟨v, -, -, -, rfl⟩ := P.bdc_step hst
                        have hwpre : SCGreen.wpre (Fin.tail u) a (by omega) = SCGreen.wpre u a hba := by
                          funext z; unfold SCGreen.wpre Fin.tail; congr 1; apply Fin.ext; dsimp; omega
                        rw [← hwpre] at h1
                        exact (ih (Fin.tail u) (by omega) bs1 bs' h1 hbs').trans (subset_insert _ _)
                  have hstep_wpre : ∀ {m : ℕ} (u : Word d m) (q : Fin m),
                      (stepHist m u q).1 ≤ m ∧
                      ∃ hle : (stepHist m u q).1 ≤ m,
                        (stepHist m u q).2 = SCGreen.wpre u (stepHist m u q).1 hle := by
                    intro m; induction m with
                    | zero => intro _ q; exact q.elim0
                    | succ m ihm =>
                      intro u q
                      refine Fin.cases ?_ (fun q' => ?_) q
                      · simp only [stepHist_zero]
                        refine ⟨Nat.le_succ m, Nat.le_succ m, ?_⟩
                        funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext
                        simp only [Fin.val_succ]; omega
                      · simp only [stepHist_succ]
                        obtain ⟨hle, _, heq⟩ := ihm (Fin.tail u) q'
                        refine ⟨Nat.le_succ_of_le hle, Nat.le_succ_of_le hle, ?_⟩
                        rw [heq]; funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext
                        simp only [Fin.val_succ]; omega
                  obtain ⟨_, hle, heq⟩ := hstep_wpre w (Fin.rev i)
                  unfold AH.bareAt at hbsi; rw [heq] at hbsi
                  have := hmono w hle bsi bsEnd hbsi hbsEnd hx
                  rwa [hvisEnd] at this
                exact hrvis' (hsub hmem)
              rcases lt_or_gt_of_ne hjk with hlt | hgt
              · -- `j < k`: 2-step failure at `k` (`v_k → r → v_j`)
                have hr_nvis : r ∉ bsk.visited := hr_not_vis hbsk
                have hne : bsk.cur ≠ AH.pivAt P w j := fun h => hjk (hinj (hpk.trans h)).symm
                obtain ⟨sr, hsr⟩ := P.slot_cover r (some bsk.cur) (AH.pivAt P w j) hpjS
                  (hpj ▸ hjr_adj.symm) (fun h => hne (Option.some.inj h)) (by simp)
                  (fun x hx => by cases hx; exact hkr_adj.symm)
                have hj_vis : AH.pivAt P w j ∈ bsk.visited :=
                  pivAt_mem_bareAt_visited P w j k (le_of_lt hlt) bsk hbsk
                have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 2)
                    (ext (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) (slotLetter hd1 sr)) := by
                  unfold DirectedProblem.bareLiveP
                  have h1 : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                      some ⟨insert r bsk.visited, r, some bsk.cur⟩ := by
                    show (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                      (fun bs => P.bareStep bs (slotLetter hd1 s)) = _
                    rw [show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
                    simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hrS', hr_nvis]
                  have h2 : P.bareRun (ext (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s))
                      (slotLetter hd1 sr)) =
                      (P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s))).bind
                        (fun bs => P.bareStep bs (slotLetter hd1 sr)) := rfl
                  rw [h2, h1]
                  simp [DirectedProblem.bareStep, slotLetter_chosen, hsr, mem_insert_of_mem hj_vis]
                exact mem_union_left _ (mem_union_right _ (hbc2 k (bareClose_two_of_fail P _ _ _ hfail)))
              · -- `k < j`: 2-step failure at `j` (`v_j → r → v_k`), so `j ∈ Sbc`, `k ∈ Anear`
                have hr_nvis : r ∉ bsj.visited := hr_not_vis hbsj
                have hne : bsj.cur ≠ AH.pivAt P w k := fun h => hjk (hinj (hpj.trans h))
                obtain ⟨sr, hsr⟩ := P.slot_cover r (some bsj.cur) (AH.pivAt P w k) hpkS
                  (hpk ▸ hkr_adj.symm) (fun h => hne (Option.some.inj h)) (by simp)
                  (fun x hx => by cases hx; exact hjr_adj.symm)
                have hk_vis : AH.pivAt P w k ∈ bsj.visited :=
                  pivAt_mem_bareAt_visited P w k j (le_of_lt hgt) bsj hbsj
                have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev j)).1 + 2)
                    (ext (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 s')) (slotLetter hd1 sr)) := by
                  unfold DirectedProblem.bareLiveP
                  have h1 : P.bareRun (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 s')) =
                      some ⟨insert r bsj.visited, r, some bsj.cur⟩ := by
                    show (P.bareRun (stepHist t w (Fin.rev j)).2).bind
                      (fun bs => P.bareStep bs (slotLetter hd1 s')) = _
                    rw [show P.bareRun (stepHist t w (Fin.rev j)).2 = some bsj from hbsj]
                    simp [DirectedProblem.bareStep, slotLetter_chosen, hsj_eq, hrS', hr_nvis]
                  have h2 : P.bareRun (ext (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 s'))
                      (slotLetter hd1 sr)) =
                      (P.bareRun (ext (stepHist t w (Fin.rev j)).2 (slotLetter hd1 s'))).bind
                        (fun bs => P.bareStep bs (slotLetter hd1 sr)) := rfl
                  rw [h2, h1]
                  simp [DirectedProblem.bareStep, slotLetter_chosen, hsr, mem_insert_of_mem hk_vis]
                have hjSbc : j ∈ Sbc := hbc2 j (bareClose_two_of_fail P _ _ _ hfail)
                exact mem_union_right _ (mem_biUnion.2 ⟨j, hjSbc,
                  mem_filter.2 ⟨mem_univ _, Or.inr ⟨s', hs', r, hsr', ⟨hpk ▸ hkr_adj.symm, hrS', hpkS⟩⟩⟩⟩)
          · have hfail : ¬ P.bareLiveP ((stepHist t w (Fin.rev k)).1 + 1)
                (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) := by
              unfold DirectedProblem.bareLiveP
              have hr : P.bareRun (ext (stepHist t w (Fin.rev k)).2 (slotLetter hd1 s)) =
                  (P.bareRun (stepHist t w (Fin.rev k)).2).bind
                    (fun bs => P.bareStep bs (slotLetter hd1 s)) := rfl
              rw [hr, show P.bareRun (stepHist t w (Fin.rev k)).2 = some bsk from hbsk]
              simp [DirectedProblem.bareStep, slotLetter_chosen, ← hsk_eq, hrS']
            exact mem_union_left _ (mem_union_right _ (hbc1 k (bareClose_one_of_fail P _ _ hfail)))
  -- Combine cardinalities
  have htot : excCount P w ≤ (d + 3) + (d * d + d + 1) * Sbc.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (A0 ∪ At ∪ Aterm ∪ Sbc) Anear
    have h3 := Finset.card_union_le (A0 ∪ At ∪ Aterm) Sbc
    have h4 := Finset.card_union_le (A0 ∪ At) Aterm
    have h5 := Finset.card_union_le A0 At
    unfold excCount
    nlinarith
  have hcast : (excCount P w : ℝ) ≤ ((d + 3 : ℕ) : ℝ) + ((d * d + d + 1 : ℕ) : ℝ) * (Sbc.card : ℝ) := by
    exact_mod_cast htot
  have hnn : (0 : ℝ) ≤ ((d * d + d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hSbc_le, hnn]

/-! ### `excZero` liveness, `gOrd` / `AB` bridges, and marginal over marks -/

/-- All exceptional departures of `w` have position `0` (all marks `false`). -/
def excZero {t : ℕ} (w : Word d t) : Prop :=
  ∀ k : Fin t, excDep P w k → ((AH.letterAt w k).2 : ℕ) = 0

/-- Equivalently, all exceptional side slots have mark `false`. -/
theorem excZero_iff_markSeq {t : ℕ} (w : Word d t) :
    excZero P w ↔ ∀ k : Fin t, excDep P w k → ∀ s ∈ AH.sideSlots (AH.letterAt w k),
      markSeq w (Fin.rev k) s = false := by
  constructor
  · intro h k hk s _
    unfold markSeq
    have h0 : ((w (Fin.rev k)).2 : ℕ) = 0 := h k hk
    simp only [decide_eq_false_iff_not, Fin.lt_def, h0]
    exact Nat.not_lt_zero _
  · intro h k hk
    by_contra hne
    have hpos : 0 < ((w (Fin.rev k)).2 : ℕ) := Nat.pos_of_ne_zero hne
    have hd0 : 0 < d := lt_trans hpos (w (Fin.rev k)).2.isLt
    set s0 := (w (Fin.rev k)).1 ⟨0, hd0⟩
    have hs0 : s0 ∈ AH.sideSlots (AH.letterAt w k) := by
      unfold AH.sideSlots AH.letterAt
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro heq
      have := (w (Fin.rev k)).1.injective heq
      exact hne (congrArg Fin.val this).symm
    have hm := h k hk s0 hs0
    unfold markSeq at hm
    simp only [s0, Equiv.symm_apply_apply, decide_eq_false_iff_not, Fin.lt_def] at hm
    exact hm hpos

/-- On a bare-live `excZero` word, `P.run w` succeeds (`P.live w`)! -/
theorem live_of_bareLive_excZero {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome)
    (hz : excZero P w) : P.live w := by
  classical
  -- Prove by induction on prefix length `j ≤ t` that the prefix `wpre w j` is live with
  -- `st.R ⊇ visitedB P w \ (earlier pivots)` — specifically every vertex of `visitedB P w` not
  -- yet departed remains in `st.R`!
  obtain ⟨bsEnd, hbsEnd⟩ := Option.isSome_iff_exists.1 hb
  have key : ∀ (j : ℕ) (hj : j ≤ t),
      ∃ st : WalkState V, P.run (SCGreen.wpre w j hj) = some st ∧
        (∀ bs : BareState V, P.bareRun (SCGreen.wpre w j hj) = some bs →
          st.cur = bs.cur ∧ st.pred = bs.pred ∧
          ∀ v ∈ visitedB P w, v ∉ bs.visited ∨ v = bs.cur → v ∈ st.R) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨⟨P.S, P.root, none⟩, rfl, fun bs hbs => ?_⟩
      simp only [DirectedProblem.bareRun, Option.some.injEq] at hbs; subst hbs
      refine ⟨rfl, rfl, fun v hv _ => ?_⟩
      unfold visitedB at hv; rw [hbsEnd] at hv
      exact (P.bdc_inv w bsEnd hbsEnd).2 hv
    | succ j ih =>
      intro hj
      obtain ⟨st0, hst0, hinv0⟩ := ih (by omega)
      have hwpre_tail : Fin.tail (SCGreen.wpre w (j + 1) hj) = SCGreen.wpre w j (by omega) := by
        funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
      have hlet0 : (SCGreen.wpre w (j + 1) hj) 0 = AH.letterAt w ⟨j, hj⟩ := by
        dsimp only [SCGreen.wpre, AH.letterAt]; congr 1; apply Fin.ext; simp
      have hbare_j : P.bareRun (SCGreen.wpre w j (by omega)) = AH.bareAt P w ⟨j, hj⟩ := by
        -- `stepHist t w (Fin.rev ⟨j, hj⟩)` has length `j` and word `wpre w j`
        have hsh : ∀ {m : ℕ} (u : Word d m) (q : Fin m),
            ∃ hq : (stepHist m u q).1 ≤ m, (stepHist m u q).1 = m - 1 - (q : ℕ) ∧
              (stepHist m u q).2 = SCGreen.wpre u (stepHist m u q).1 hq := by
          intro m; induction m with
          | zero => intro _ q; exact q.elim0
          | succ m ihm =>
            intro u q
            refine Fin.cases ?_ (fun q' => ?_) q
            · simp only [stepHist_zero]
              refine ⟨Nat.le_succ m, by simp, ?_⟩
              funext z; dsimp only [SCGreen.wpre, Fin.tail]
              congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
            · obtain ⟨hq, hlen, heq⟩ := ihm (Fin.tail u) q'
              simp only [stepHist_succ]
              refine ⟨Nat.le_succ_of_le hq, by simp [hlen]; omega, ?_⟩
              rw [heq]
              funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext
              simp only [Fin.val_succ]; omega
        obtain ⟨hq, hlen, heq⟩ := hsh w (Fin.rev ⟨j, hj⟩)
        have hlenj : (stepHist t w (Fin.rev ⟨j, hj⟩)).1 = j := by
          rw [hlen, Fin.val_rev]; dsimp; omega
        unfold AH.bareAt
        generalize hs : stepHist t w (Fin.rev ⟨j, hj⟩) = p at hq hlenj heq ⊢
        rcases p with ⟨len, wd⟩
        dsimp only at hlenj heq; subst hlenj; rw [heq]
      obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.1 (bareRun_stepHist_some P w hb ⟨j, hj⟩)
      obtain ⟨hcur0, hpred0, hmem0⟩ := hinv0 bs0 (hbare_j.trans hbs0)
      -- Also `bareRun (wpre (j+1))` is `some bs1`
      have hbare_j1 : (P.bareRun (SCGreen.wpre w (j + 1) hj)).isSome := by
        by_cases hjt : j + 1 = t
        · subst hjt
          have : SCGreen.wpre w (j + 1) hj = w := by funext z; dsimp only [SCGreen.wpre]; congr 1; apply Fin.ext; simp
          rw [this]; exact hb
        · have hlt : j + 1 < t := by omega
          have heq : P.bareRun (SCGreen.wpre w (j + 1) hj) = AH.bareAt P w ⟨j + 1, hlt⟩ := by
            have hsh : ∀ {m : ℕ} (u : Word d m) (q : Fin m),
                ∃ hq : (stepHist m u q).1 ≤ m, (stepHist m u q).1 = m - 1 - (q : ℕ) ∧
                  (stepHist m u q).2 = SCGreen.wpre u (stepHist m u q).1 hq := by
              intro m; induction m with
              | zero => intro _ q; exact q.elim0
              | succ m ihm =>
                intro u q
                refine Fin.cases ?_ (fun q' => ?_) q
                · simp only [stepHist_zero]
                  refine ⟨Nat.le_succ m, by simp, ?_⟩
                  funext z; dsimp only [SCGreen.wpre, Fin.tail]
                  congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
                · obtain ⟨hq, hlen, heq⟩ := ihm (Fin.tail u) q'
                  simp only [stepHist_succ]
                  refine ⟨Nat.le_succ_of_le hq, by simp [hlen]; omega, ?_⟩
                  rw [heq]
                  funext z; dsimp only [SCGreen.wpre, Fin.tail]; congr 1; apply Fin.ext
                  simp only [Fin.val_succ]; omega
            obtain ⟨hq, hlen, heq⟩ := hsh w (Fin.rev ⟨j + 1, hlt⟩)
            have hlenj : (stepHist t w (Fin.rev ⟨j + 1, hlt⟩)).1 = j + 1 := by
              rw [hlen, Fin.val_rev]; dsimp; omega
            unfold AH.bareAt
            generalize hs : stepHist t w (Fin.rev ⟨j + 1, hlt⟩) = p at hq hlenj heq ⊢
            rcases p with ⟨len, wd⟩
            dsimp only at hlenj heq; subst hlenj; rw [heq]
          rw [heq]; exact bareRun_stepHist_some P w hb ⟨j + 1, hlt⟩
      obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.1 hbare_j1
      have hstepb : P.bareStep bs0 (AH.letterAt w ⟨j, hj⟩) = some bs1 := by
        have h' : (P.bareRun (Fin.tail (SCGreen.wpre w (j + 1) hj))).bind
            (fun bs => P.bareStep bs ((SCGreen.wpre w (j + 1) hj) 0)) = some bs1 := hbs1
        rw [hwpre_tail, hbare_j, hbs0, hlet0] at h'; exact h'
      obtain ⟨u, hu, huS, huvis, rfl⟩ := P.bdc_step hstepb
      -- `u ∈ visitedB P w` (since `bs1.visited ⊆ visitedB P w`)
      have hu_visEnd : u ∈ visitedB P w := by
        have hmono : ∀ {a b : ℕ} (u : Word d b) (hba : a ≤ b) (bs1 bs2 : BareState V),
            P.bareRun (SCGreen.wpre u a hba) = some bs1 → P.bareRun u = some bs2 →
            bs1.visited ⊆ bs2.visited := by
          intro a b u hba; induction b with
          | zero =>
            intro bs1 bs2 h1 h2; obtain rfl : a = 0 := by omega
            have : SCGreen.wpre u 0 hba = u := Subsingleton.elim _ _
            rw [this] at h1; rw [h1, Option.some.injEq] at h2; rw [h2]
          | succ b ihb =>
            intro bs1 bs2 h1 h2
            by_cases hab : a = b + 1
            · subst hab
              have : SCGreen.wpre u (b + 1) hba = u := by funext z; unfold SCGreen.wpre; congr 1; ext; simp
              rw [this] at h1; rw [h1, Option.some.injEq] at h2; rw [h2]
            · have h' : (P.bareRun (Fin.tail u)).bind (fun bs => P.bareStep bs (u 0)) = some bs2 := h2
              obtain ⟨bs', hbs', hst⟩ := Option.bind_eq_some_iff.1 h'
              obtain ⟨v, -, -, -, rfl⟩ := P.bdc_step hst
              have hwpre : SCGreen.wpre (Fin.tail u) a (by omega) = SCGreen.wpre u a hba := by
                funext z; unfold SCGreen.wpre Fin.tail; congr 1; ext; dsimp; omega
              rw [← hwpre] at h1
              exact (ihb (Fin.tail u) (by omega) bs1 bs' h1 hbs').trans (subset_insert _ _)
        unfold visitedB; rw [hbsEnd]
        exact hmono w hj _ bsEnd hbs1 hbsEnd (mem_insert_self u bs0.visited)
      have huR : u ∈ st0.R := hmem0 u hu_visEnd (Or.inl huvis)
      -- Therefore `P.step st0 (AH.letterAt w ⟨j, hj⟩)` succeeds!
      have hrun1 : P.run (SCGreen.wpre w (j + 1) hj) =
          some ⟨(st0.R.erase st0.cur) \ P.earlier st0 (AH.letterAt w ⟨j, hj⟩).1
            (AH.letterAt w ⟨j, hj⟩).2, u, some st0.cur⟩ := by
        have h' : P.run (SCGreen.wpre w (j + 1) hj) =
            (P.run (Fin.tail (SCGreen.wpre w (j + 1) hj))).bind
              (fun st => P.step st ((SCGreen.wpre w (j + 1) hj) 0)) := rfl
        rw [h', hwpre_tail, hst0, hlet0]
        simp only [Option.bind_some, DirectedProblem.step, hcur0, hpred0, hu, huR, ↓reduceIte]
      refine ⟨_, hrun1, fun bs' hbs' => ?_⟩
      rw [hbs1, Option.some.injEq] at hbs'; subst hbs'
      refine ⟨rfl, by rw [hcur0], fun v hv hvcond => ?_⟩
      rw [mem_sdiff, mem_erase]
      have hne_cur : v ≠ st0.cur := by
        rw [hcur0]
        rcases hvcond with hnv | rfl
        · intro heq; exact hnv (mem_insert_of_mem (heq ▸ (P.bdc_inv _ bs0 (hbare_j.trans hbs0)).1))
        · intro heq; exact huvis (heq ▸ (P.bdc_inv _ bs0 (hbare_j.trans hbs0)).1)
      have hvR0 : v ∈ st0.R := by
        rcases hvcond with hnv | rfl
        · exact hmem0 v hv (Or.inl fun h => hnv (mem_insert_of_mem h))
        · exact huR
      refine ⟨⟨hne_cur, hvR0⟩, fun hvE => ?_⟩
      obtain ⟨pos, hpos, hslot_v⟩ := P.mem_earlier.1 hvE
      -- `v` was erased as an earlier slot of departure `j`!
      by_cases hexc : excDep P w ⟨j, hj⟩
      · have h0 := hz ⟨j, hj⟩ hexc
        have hlt_nat : (pos : ℕ) < ((AH.letterAt w ⟨j, hj⟩).2 : ℕ) := hpos
        omega
      · have hs_side : (AH.letterAt w ⟨j, hj⟩).1 pos ∈ AH.sideSlots (AH.letterAt w ⟨j, hj⟩) := by
          simp only [AH.sideSlots, mem_filter, mem_univ, true_and]
          intro h; have := (AH.letterAt w ⟨j, hj⟩).1.injective h; rw [this] at hpos; exact lt_irrefl _ hpos
        have hp_mem : (⟨j, hj⟩, (AH.letterAt w ⟨j, hj⟩).1 pos) ∈ ordPairs P w :=
          mem_filter.2 ⟨mem_univ _, hexc, hs_side⟩
        have haddr : AH.slotAt P w ⟨j, hj⟩ ((AH.letterAt w ⟨j, hj⟩).1 pos) = some v := by
          unfold AH.slotAt; rw [hbs0]; dsimp only; rw [← hcur0, ← hpred0]; exact hslot_v
        have hord := ordPairs_slot_some P w hp_mem
        rw [haddr, Option.some.injEq] at hord
        exact hord.2.2.1 (hord.1 ▸ hv)
  obtain ⟨st, hst, _⟩ := key t le_rfl
  have hself : SCGreen.wpre w t le_rfl = w := by funext z; unfold SCGreen.wpre; congr 1; ext; simp
  rw [hself] at hst
  unfold DirectedProblem.live; rw [hst]; rfl

/-- On ANY live word `w`, `Aw` is the `muG`-expectation of `1_{σ_P = 0}` times all side-slot
mark factors `ellA (mark) (σ)`. -/
theorem Aw_eq_muG_prod_all (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hl : P.live w) :
    (P.toTree hd).Aw t w = (qd d)⁻¹ ^ t * ∑ σ, muG P σ *
      (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) *
      ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
        ellA d (AH.markOf (AH.letterAt w k) s)
          (match AH.slotAt P w k s with | some r => σ r | none => false) := by
  classical
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
  rw [AH.Aw_eq_gibbs P hd w hst, ← AH.sum_gibbsW_indicator P, pow_add]
  have h1 : ∀ I ∈ indepSets P.G P.S,
      (qd d)⁻¹ ^ AH.earlierCount w * (if Disjoint I (P.S \ st.R) then (1 : ℝ) else 0) =
      (if Disjoint I (pivSet P w) then (1 : ℝ) else 0) *
        ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => decide (r ∈ I) | none => false) := by
    intro I hI
    have hIS : I ⊆ P.S := mem_powerset.1 (mem_filter.1 hI).1
    have hpf := AH.prod_factor_one P hd t w st hst I hIS
    rw [← hpf, Finset.prod_mul_distrib]
    congr 1
    · by_cases hdis : Disjoint I (pivSet P w)
      · rw [if_pos hdis]
        refine Finset.prod_eq_one fun k _ => ?_
        have hk : AH.pivAt P w k ∉ I := Finset.disjoint_right.1 hdis (mem_image.2 ⟨k, mem_univ _, rfl⟩)
        simp [AH.spinV, hk]
      · rw [if_neg hdis]
        obtain ⟨x, hxI, hxp⟩ := Finset.not_disjoint_iff.1 hdis
        obtain ⟨k, -, rfl⟩ := mem_image.1 hxp
        exact Finset.prod_eq_zero (mem_univ k) (by simp [AH.spinV, hxI])
    · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun s _ => ?_
      unfold ellA AH.Xsp AH.spinO AH.spinV
      cases AH.slotAt P w k s with
      | none => simp
      | some r => by_cases hr : r ∈ I <;> simp [hr]
  have h2 : ∑ σ, muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) *
      ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
        ellA d (AH.markOf (AH.letterAt w k) s)
          (match AH.slotAt P w k s with | some r => σ r | none => false) =
      (qd d)⁻¹ ^ AH.earlierCount w * ∑ I ∈ indepSets P.G P.S, AH.gibbsW P I *
        (if Disjoint I (P.S \ st.R) then (1 : ℝ) else 0) := by
    have htr := sum_muG_eq P (fun I =>
      (if Disjoint I (pivSet P w) then (1 : ℝ) else 0) *
        ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => decide (r ∈ I) | none => false))
    have hLHS : ∑ σ, muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) *
        ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => σ r | none => false) =
        ∑ σ, muG P σ * ((if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) *
          ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
            ellA d (AH.markOf (AH.letterAt w k) s)
              (match AH.slotAt P w k s with | some r => decide (r ∈ SCProb.occSet σ) | none => false)) :=
      Finset.sum_congr rfl fun σ _ => by
        rw [mul_assoc]; congr 2; refine Finset.prod_congr rfl fun k _ =>
          Finset.prod_congr rfl fun s _ => ?_
        cases AH.slotAt P w k s with
        | none => rfl
        | some r => simp [SCProb.occSet]
    rw [hLHS, htr, Finset.mul_sum]
    unfold AH.gibbsW
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← h1 I hI]; ring
  rw [h2]; ring

/-- On a bare-live `excZero` word, `Aw` equals `gOrd` at its ordinary marks. -/
theorem Aw_eq_gOrd_of_excZero (hd : 2 ≤ d) {t n : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome)
    (hz : excZero P w) (e : Fin n ≃ ordPairs P w) :
    (P.toTree hd).Aw t w = gOrd P w e (fun i => markSeq w (Fin.rev (e i).1.1) (e i).1.2) := by
  classical
  rw [Aw_eq_muG_prod_all P hd w (live_of_bareLive_excZero P w hb hz)]
  unfold gOrd
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
  have hsplit : ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
        ellA d (AH.markOf (AH.letterAt w k) s)
          (match AH.slotAt P w k s with | some r => σ r | none => false) =
      ∏ p ∈ ordPairs P w, ellA d (if markSeq w (Fin.rev p.1) p.2 then 1 else 0) (σ (ordAddr P w p)) := by
    have h1 : ∀ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => σ r | none => false) =
        ∏ s : Fin d, if ¬ excDep P w k ∧ s ∈ AH.sideSlots (AH.letterAt w k) then
          ellA d (if markSeq w (Fin.rev k) s then 1 else 0)
            (match AH.slotAt P w k s with | some r => σ r | none => false) else 1 := by
      intro k
      by_cases he : excDep P w k
      · simp only [he, not_true_eq_false, false_and, ↓reduceIte, Finset.prod_const_one]
        refine Finset.prod_eq_one fun s hs => ?_
        have hm0 : AH.markOf (AH.letterAt w k) s = 0 := by
          unfold AH.markOf
          have h0 : ((AH.letterAt w k).2 : ℕ) = 0 := hz k he
          have hnot : ¬ (AH.letterAt w k).1.symm s < (AH.letterAt w k).2 := by
            rw [Fin.lt_def, h0]; exact Nat.not_lt_zero _
          simp [hnot]
        rw [hm0, ellA_zero]
      · simp only [he, not_false_eq_true, true_and]
        symm; rw [← Finset.prod_filter]
        refine Finset.prod_congr (by ext s; simp) fun s _ => ?_
        have hmk : AH.markOf (AH.letterAt w k) s = if markSeq w (Fin.rev k) s then 1 else 0 := by
          unfold AH.markOf AH.letterAt markSeq; simp
        rw [hmk]
    simp_rw [h1]
    rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(ordPairs_slot_some P w hp).1]
  rw [hsplit, ← Finset.prod_coe_sort (ordPairs P w)]
  exact (Fintype.prod_equiv e
    (fun i => ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0) (σ (ordAddr P w (e i))))
    (fun p => ellA d (if markSeq w (Fin.rev p.1.1) p.1.2 then 1 else 0) (σ (ordAddr P w p.1)))
    fun _ => rfl).symm

/-- On EVERY live word `w`, `Aw ≤ q^{-(d-1) #exc} * gOrd(M_ord)` (`static.md:152`). -/
theorem Aw_le_gOrd_of_live (hd : 2 ≤ d) {t n : ℕ} (w : Word d t) (hl : P.live w)
    (e : Fin n ≃ ordPairs P w) :
    (P.toTree hd).Aw t w ≤
      (qd d)⁻¹ ^ ((d - 1) * excCount P w) *
        gOrd P w e (fun i => markSeq w (Fin.rev (e i).1.1) (e i).1.2) := by
  classical
  rw [Aw_eq_muG_prod_all P hd w hl]
  unfold gOrd
  have hq : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
  rw [← mul_assoc, mul_comm ((qd d)⁻¹ ^ ((d - 1) * excCount P w)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hcoeff : 0 ≤ muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) :=
    mul_nonneg ((SCProb.hcMu_prob P.GS (actG P) (actG_nonneg P hd)).1 σ) (by split_ifs <;> norm_num)
  set Pord : ℝ := ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
      (σ (ordAddr P w (e i))) with hPord
  rw [show (qd d)⁻¹ ^ ((d - 1) * excCount P w) *
        (muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) * Pord) =
      muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then (1 : ℝ) else 0) *
        ((qd d)⁻¹ ^ ((d - 1) * excCount P w) * Pord) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  -- Split the product over `k : Fin t` into `excDep` and `¬ excDep`
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin t => excDep P w k)]
  have hexc_le : ∏ k ∈ univ.filter (fun k : Fin t => excDep P w k),
        ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => σ r | none => false) ≤
      (qd d)⁻¹ ^ ((d - 1) * excCount P w) := by
    have hside : ∀ k : Fin t, (AH.sideSlots (AH.letterAt w k)).card = d - 1 := fun k => by
      unfold AH.sideSlots
      have : univ.filter (fun s : Fin d => s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2) =
          univ.erase ((AH.letterAt w k).1 (AH.letterAt w k).2) := by ext s; simp
      rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 : ∀ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => σ r | none => false) ≤
        (qd d)⁻¹ ^ (d - 1) := fun k => by
      calc _ ≤ ∏ _s ∈ AH.sideSlots (AH.letterAt w k), (qd d)⁻¹ :=
            Finset.prod_le_prod₀ (fun s _ => ellA_nonneg hd (by unfold AH.markOf; split_ifs <;> norm_num)
              (by unfold AH.markOf; split_ifs <;> norm_num) _)
              (fun s _ => ellA_le_inv_q hd (by unfold AH.markOf; split_ifs <;> norm_num)
                (by unfold AH.markOf; split_ifs <;> norm_num) _)
        _ = (qd d)⁻¹ ^ (d - 1) := by rw [Finset.prod_const, hside k]
    calc _ ≤ ∏ _k ∈ univ.filter (fun k : Fin t => excDep P w k), (qd d)⁻¹ ^ (d - 1) :=
          Finset.prod_le_prod₀ (fun k _ => Finset.prod_nonneg fun s _ =>
            ellA_nonneg hd (by unfold AH.markOf; split_ifs <;> norm_num)
              (by unfold AH.markOf; split_ifs <;> norm_num) _) (fun k _ => h1 k)
      _ = ((qd d)⁻¹ ^ (d - 1)) ^ excCount P w := by rw [Finset.prod_const]; rfl
      _ = (qd d)⁻¹ ^ ((d - 1) * excCount P w) := (pow_mul _ _ _).symm
  have hord_eq : ∏ k ∈ univ.filter (fun k : Fin t => ¬ excDep P w k),
        ∏ s ∈ AH.sideSlots (AH.letterAt w k),
          ellA d (AH.markOf (AH.letterAt w k) s)
            (match AH.slotAt P w k s with | some r => σ r | none => false) =
      ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
        (σ (ordAddr P w (e i))) := by
    have h1 : ∏ k ∈ univ.filter (fun k : Fin t => ¬ excDep P w k),
          ∏ s ∈ AH.sideSlots (AH.letterAt w k),
            ellA d (AH.markOf (AH.letterAt w k) s)
              (match AH.slotAt P w k s with | some r => σ r | none => false) =
        ∏ p ∈ ordPairs P w,
          ellA d (if markSeq w (Fin.rev p.1) p.2 then 1 else 0) (σ (ordAddr P w p)) := by
      rw [Finset.prod_filter]
      trans ∏ k : Fin t, ∏ s : Fin d,
          if ¬ excDep P w k ∧ s ∈ AH.sideSlots (AH.letterAt w k) then
            ellA d (if markSeq w (Fin.rev k) s then 1 else 0)
              (match AH.slotAt P w k s with | some r => σ r | none => false) else 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        by_cases he : excDep P w k
        · simp [he]
        · simp only [he, not_false_eq_true, true_and, if_true]
          symm; rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext s; simp) fun s _ => ?_
          have hmk : AH.markOf (AH.letterAt w k) s = if markSeq w (Fin.rev k) s then 1 else 0 := by
            unfold AH.markOf AH.letterAt markSeq; simp
          rw [hmk]
      · rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
        refine Finset.prod_congr rfl fun p hp => by rw [(ordPairs_slot_some P w hp).1]
    rw [h1, ← Finset.prod_coe_sort (ordPairs P w)]
    exact (Fintype.prod_equiv e
      (fun i => ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0) (σ (ordAddr P w (e i))))
      (fun p => ellA d (if markSeq w (Fin.rev p.1.1) p.1.2 then 1 else 0) (σ (ordAddr P w p.1)))
      fun _ => rfl).symm
  rw [hord_eq, hPord]
  exact mul_le_mul_of_nonneg_right hexc_le (Finset.prod_nonneg fun i _ =>
    ellA_nonneg hd (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) _)

/-- Hard-pin `A^B` on ordinary slots `ordPairs P w` indexed by `e`. -/
def gOrdB (ε : ℝ) (B : V → Bool) {t n : ℕ} (w : Word d t) (e : Fin n ≃ ordPairs P w)
    (x : Fin n → Bool) : ℝ :=
  (qd d)⁻¹ ^ t * ((∑ σ, muG P σ * repK (repRate P ε) σ B *
      (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
      ∏ i : Fin n, ellA d (if x i then 1 else 0) (σ (ordAddr P w (e i)))) /
    repLaw (muG P) (repRate P ε) B)

/-- On a bare-live `excZero` word, `AB` equals `gOrdB` at its ordinary marks. -/
theorem AB_eq_gOrdB_of_excZero (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) {t n : ℕ} (w : Word d t)
    (hb : (P.bareRun w).isSome) (hz : excZero P w) (e : Fin n ≃ ordPairs P w) :
    AB P ε B t w = gOrdB P ε B w e (fun i => markSeq w (Fin.rev (e i).1.1) (e i).1.2) := by
  classical
  have hl := live_of_bareLive_excZero P w hb hz
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
  unfold AB gOrdB; rw [hst]; dsimp only
  rw [pow_add, mul_assoc]; congr 1
  rw [mul_div_assoc', Finset.mul_sum]; congr 1
  -- Show both sums agree on `indepSets P.G P.S` via `sum_muG_eq`
  have hLHS := sum_muG_eq P (fun I =>
    (qd d)⁻¹ ^ AH.earlierCount w * (repK (repRate P ε) (fun z => decide (z ∈ I)) B *
      (if Disjoint I (P.S \ st.R) then 1 else 0)))
  have hRHS := sum_muG_eq P (fun I =>
    repK (repRate P ε) (fun z => decide (z ∈ I)) B *
      ((if Disjoint I (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
          (decide (ordAddr P w (e i) ∈ I))))
  have heqL : ∑ σ, (qd d)⁻¹ ^ AH.earlierCount w *
        (muG P σ * repK (repRate P ε) σ B *
          if Disjoint (SCProb.occSet σ) (P.S \ st.R) then 1 else 0) =
      ∑ σ, muG P σ * ((qd d)⁻¹ ^ AH.earlierCount w *
        (repK (repRate P ε) (fun z => decide (z ∈ SCProb.occSet σ)) B *
          if Disjoint (SCProb.occSet σ) (P.S \ st.R) then 1 else 0)) :=
    Finset.sum_congr rfl fun σ _ => by
      have eσ : (fun z => decide (z ∈ SCProb.occSet σ)) = σ := by funext z; simp [SCProb.occSet]
      rw [eσ]; ring
  have heqR : ∑ σ, muG P σ * repK (repRate P ε) σ B *
        (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
          (σ (ordAddr P w (e i))) =
      ∑ σ, muG P σ * (repK (repRate P ε) (fun z => decide (z ∈ SCProb.occSet σ)) B *
        ((if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
          ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
            (decide (ordAddr P w (e i) ∈ SCProb.occSet σ)))) :=
    Finset.sum_congr rfl fun σ _ => by
      have eσ : (fun z => decide (z ∈ SCProb.occSet σ)) = σ := by funext z; simp [SCProb.occSet]
      rw [eσ]
      have hdec : ∀ i : Fin n, decide (ordAddr P w (e i) ∈ SCProb.occSet σ) = σ (ordAddr P w (e i)) :=
        fun i => by simp [SCProb.occSet]
      simp_rw [hdec]; ring
  rw [heqL, heqR, hLHS, hRHS]; congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIS : I ⊆ P.S := mem_powerset.1 (mem_filter.1 hI).1
  have hpf := AH.prod_factor_one P hd t w st hst I hIS
  -- Match the `prod_factor_one` product with `1_{I ∩ piv = ∅} * ∏ ord` (since `excZero`)
  have hfac : (qd d)⁻¹ ^ AH.earlierCount w * (if Disjoint I (P.S \ st.R) then (1 : ℝ) else 0) =
      (if Disjoint I (pivSet P w) then 1 else 0) *
        ∏ i : Fin n, ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
          (decide (ordAddr P w (e i) ∈ I)) := by
    rw [← hpf, Finset.prod_mul_distrib]
    congr 1
    · by_cases hdis : Disjoint I (pivSet P w)
      · rw [if_pos hdis]
        refine Finset.prod_eq_one fun k _ => ?_
        have hk : AH.pivAt P w k ∉ I := Finset.disjoint_right.1 hdis (mem_image.2 ⟨k, mem_univ _, rfl⟩)
        simp [AH.spinV, hk]
      · rw [if_neg hdis]
        obtain ⟨x, hxI, hxp⟩ := Finset.not_disjoint_iff.1 hdis
        obtain ⟨k, -, rfl⟩ := mem_image.1 hxp
        exact Finset.prod_eq_zero (mem_univ k) (by simp [AH.spinV, hxI])
    · have h1 : ∏ k : Fin t, ∏ s ∈ AH.sideSlots (AH.letterAt w k),
            (1 + AH.markOf (AH.letterAt w k) s * AH.Xsp (d := d) I (AH.slotAt P w k s)) =
          ∏ p ∈ ordPairs P w,
            ellA d (if markSeq w (Fin.rev p.1) p.2 then 1 else 0) (decide (ordAddr P w p ∈ I)) := by
        trans ∏ k : Fin t, ∏ s : Fin d,
            if ¬ excDep P w k ∧ s ∈ AH.sideSlots (AH.letterAt w k) then
              (1 + AH.markOf (AH.letterAt w k) s * AH.Xsp (d := d) I (AH.slotAt P w k s)) else 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          by_cases he : excDep P w k
          · simp only [he, not_true_eq_false, false_and, ↓reduceIte, Finset.prod_const_one]
            refine Finset.prod_eq_one fun s _ => ?_
            have hm0 : AH.markOf (AH.letterAt w k) s = 0 := by
              unfold AH.markOf
              have h0 : ((AH.letterAt w k).2 : ℕ) = 0 := hz k he
              have hnot : ¬ (AH.letterAt w k).1.symm s < (AH.letterAt w k).2 := by
                rw [Fin.lt_def, h0]; exact Nat.not_lt_zero _
              simp [hnot]
            rw [hm0]; ring
          · simp only [he, not_false_eq_true, true_and]
            symm; rw [← Finset.prod_filter]
            exact Finset.prod_congr (by ext s; simp) fun _ _ => rfl
        · rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(ordPairs_slot_some P w hp).1]
          have hmk : AH.markOf (AH.letterAt w p.1) p.2 =
              if markSeq w (Fin.rev p.1) p.2 then 1 else 0 := by
            unfold AH.markOf AH.letterAt markSeq; simp
          rw [hmk]; unfold ellA AH.Xsp AH.spinO AH.spinV
          by_cases hr : ordAddr P w p ∈ I <;> simp [hr]
      rw [h1, ← Finset.prod_coe_sort (ordPairs P w)]
      exact (Fintype.prod_equiv e
        (fun i => ellA d (if markSeq w (Fin.rev (e i).1.1) (e i).1.2 then 1 else 0)
          (decide (ordAddr P w (e i) ∈ I)))
        (fun p => ellA d (if markSeq w (Fin.rev p.1.1) p.1.2 then 1 else 0)
          (decide (ordAddr P w p.1 ∈ I))) fun _ => rfl).symm
  calc lamc d ^ I.card * ((qd d)⁻¹ ^ AH.earlierCount w *
          (repK (repRate P ε) (fun z => decide (z ∈ I)) B *
            if Disjoint I (P.S \ st.R) then 1 else 0))
      = lamc d ^ I.card * (repK (repRate P ε) (fun z => decide (z ∈ I)) B *
          ((qd d)⁻¹ ^ AH.earlierCount w * if Disjoint I (P.S \ st.R) then 1 else 0)) := by ring
    _ = _ := by rw [hfac]

/-- **The exact report identity** (`static.md:142`):
`E_{M_ord ~ ⊗Bern(ρ)} [gOrdB(M_ord)] = A_ρ * π_H(B) / π_G(B)`. -/
theorem bern_gOrdB_eq (hd : 2 ≤ d) {m t n : ℕ} (Qd : AH.Quadrature d m) (ε : ℝ) (B : V → Bool)
    (w : Word d t) (ρ : Fin t → Fin m) (e : Fin n ≃ ordPairs P w) :
    ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * gOrdB P ε B w e x =
      Arho P Qd w ρ * (repLaw (muH P Qd w ρ) (repRate P ε) B / repLaw (muG P) (repRate P ε) B) := by
  have h1 := SCGen.mlExt_eq_of_prodAffine
    (w := fun σ : V → Bool => (qd d)⁻¹ ^ t * (muG P σ * repK (repRate P ε) σ B *
      (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0)) / repLaw (muG P) (repRate P ε) B)
    (α := fun _ _ => (1 : ℝ))
    (β := fun i σ => (if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1)
    (fun i => priAt Qd ρ (e i).1.1)
  have hLHS : ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * gOrdB P ε B w e x =
      SCGen.mlExt (fun x => ∑ σ, ((qd d)⁻¹ ^ t * (muG P σ * repK (repRate P ε) σ B *
        if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) / repLaw (muG P) (repRate P ε) B) *
        ∏ i : Fin n, (1 + (if x i then (1 : ℝ) else 0) *
          ((if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1)))
        (fun i => priAt Qd ρ (e i).1.1) := by
    unfold SCGen.mlExt gOrdB
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; congr 1
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold ellA; ring
  rw [hLHS, ← h1]
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have hqp : (qd d)⁻¹ ^ t * qd d ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
  have hterm : ∀ σ : V → Bool,
      ((qd d)⁻¹ ^ t * (muG P σ * repK (repRate P ε) σ B *
          if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) / repLaw (muG P) (repRate P ε) B) *
        ∏ i : Fin n, (1 + priAt Qd ρ (e i).1.1 *
          ((if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1)) =
      Arho P Qd w ρ * (muH P Qd w ρ σ * repK (repRate P ε) σ B) / repLaw (muG P) (repRate P ε) B := by
    intro σ
    have hprod : ∏ i : Fin n, (1 + priAt Qd ρ (e i).1.1 *
          ((if σ (ordAddr P w (e i)) then (0 : ℝ) else 1) / qd d - 1)) =
        ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p)) :=
      (Fintype.prod_equiv e
        (fun i => ellA d (priAt Qd ρ (e i).1.1) (σ (ordAddr P w (e i))))
        (fun p => ellA d (priAt Qd ρ p.1.1) (σ (ordAddr P w p.1))) fun _ => rfl).trans
        (Finset.prod_coe_sort (ordPairs P w) (fun p => ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))))
    rw [hprod]
    have hH := muG_ord_eq_muH P hd Qd w ρ σ
    calc ((qd d)⁻¹ ^ t * (muG P σ * repK (repRate P ε) σ B *
            if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) / repLaw (muG P) (repRate P ε) B) *
            ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))
        = (qd d)⁻¹ ^ t * (muG P σ * (if Disjoint (SCProb.occSet σ) (pivSet P w) then 1 else 0) *
            ∏ p ∈ ordPairs P w, ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))) *
            repK (repRate P ε) σ B / repLaw (muG P) (repRate P ε) B := by ring
      _ = ((qd d)⁻¹ ^ t * qd d ^ t) * (Arho P Qd w ρ * (muH P Qd w ρ σ * repK (repRate P ε) σ B)) /
            repLaw (muG P) (repRate P ε) B := by rw [hH]; ring
      _ = _ := by rw [hqp, one_mul]
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rfl

/-- Marginal of `∏_j markW (c j) (ρ j) (M j)` onto the ordinary slots `ordPairs`, either over all
`M` or restricted to `M_exc = 0`. -/
theorem sum_markW_ord_all {m t n : ℕ} (Qd : AH.Quadrature d m) (w₀ : Word d t) (ρ : Fin t → Fin m)
    (e : Fin n ≃ ordPairs P w₀) (F : (Fin n → Bool) → ℝ) :
    ∑ M : Fin t → Fin d → Bool,
        (∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
          F (fun i => M (Fin.rev (e i).1.1) (e i).1.2) =
      ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * F x := by
  classical
  -- Rewrite `∏_j markW` as a product over `(j, s) : Fin t × Fin d`, then split into `ord` vs rest!
  set Sord : Finset (Fin t × Fin d) :=
    (ordPairs P w₀).map ⟨fun p => (Fin.rev p.1, p.2), fun p₁ p₂ h =>
      Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩ with hSord
  let fSlot : Fin t × Fin d → Bool → ℝ := fun q b =>
    if q.2 = chosenSeq w₀ q.1 then (if b then 0 else 1)
    else (if b then Qd.node (ρ q.1) else 1 - Qd.node (ρ q.1))
  have hmark_eq : ∀ M : Fin t → Fin d → Bool,
      ∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j) =
        ∏ q : Fin t × Fin d, fSlot q (M q.1 q.2) := fun M => by
    rw [Fintype.prod_prod_type (fun q => fSlot q (M q.1 q.2))]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold markW
    rw [← Finset.mul_prod_erase univ _ (mem_univ (chosenSeq w₀ j))]
    simp only [fSlot, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by rw [if_neg (ne_of_mem_erase hs)]
  have hsum_one : ∀ q : Fin t × Fin d, ∑ b : Bool, fSlot q b = 1 := fun q => by
    rw [Fintype.sum_bool]
    by_cases h : q.2 = chosenSeq w₀ q.1 <;> simp [fSlot, h]
  -- Reindex `M : Fin t → Fin d → Bool` as `(x : Sord → Bool) × (y : Sordᶜ → Bool)`
  have hSord_mem : ∀ j s, (j, s) ∈ Sord → (Fin.rev j, s) ∈ ordPairs P w₀ := fun j s h => by
    obtain ⟨p, hp, hpe⟩ := mem_map.1 h
    have h1 := (Prod.mk.inj hpe).1; have h2 := (Prod.mk.inj hpe).2
    have : (Fin.rev j, s) = p := Prod.ext (by rw [← h1, Fin.rev_rev]) h2.symm
    rwa [this]
  let eAll : (Fin t → Fin d → Bool) ≃ (Fin n → Bool) × ((univ \ Sord : Finset (Fin t × Fin d)) → Bool) :=
    { toFun := fun M => (fun i => M (Fin.rev (e i).1.1) (e i).1.2, fun q => M q.1.1 q.1.2)
      invFun := fun ⟨x, y⟩ j s =>
        if h : (j, s) ∈ Sord then x (e.symm ⟨(Fin.rev j, s), hSord_mem j s h⟩)
        else y ⟨(j, s), mem_sdiff.2 ⟨mem_univ _, h⟩⟩
      left_inv := fun M => by
        funext j s; dsimp only
        split_ifs with h
        · have _h' := e.apply_symm_apply ⟨(Fin.rev j, s), hSord_mem j s h⟩
          simp
        · rfl
      right_inv := fun ⟨x, y⟩ => by
        ext i
        · dsimp only
          have hm : (Fin.rev (e i).1.1, (e i).1.2) ∈ Sord :=
            mem_map.2 ⟨(e i).1, (e i).2, rfl⟩
          rw [dif_pos hm]
          have : (⟨(Fin.rev (Fin.rev (e i).1.1), (e i).1.2), hSord_mem _ _ hm⟩ : ordPairs P w₀) = e i := by
            ext <;> simp
          rw [this, Equiv.symm_apply_apply]
        · dsimp only
          have hm : (i.1.1, i.1.2) ∉ Sord := (mem_sdiff.1 i.2).2
          rw [dif_neg hm] }
  rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hF : ∀ y, F (fun i => (eAll.symm (x, y)) (Fin.rev (e i).1.1) (e i).1.2) = F x := fun y => by
    have := congrArg Prod.fst (eAll.apply_symm_apply (x, y))
    exact congrArg F this
  simp_rw [hF, hmark_eq]
  have hfac : ∀ y : (univ \ Sord : Finset (Fin t × Fin d)) → Bool,
      ∏ q : Fin t × Fin d, fSlot q ((eAll.symm (x, y)) q.1 q.2) =
        SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x *
          ∏ q : (univ \ Sord : Finset (Fin t × Fin d)), fSlot q.1 (y q) := fun y => by
    rw [← Finset.prod_sdiff (Finset.subset_univ Sord), mul_comm]
    congr 1
    · have hmap : ∏ q ∈ Sord, fSlot q ((eAll.symm (x, y)) q.1 q.2) =
          ∏ p ∈ ordPairs P w₀, fSlot (Fin.rev p.1, p.2)
            ((eAll.symm (x, y)) (Fin.rev p.1) p.2) :=
        Finset.prod_map (ordPairs P w₀) _ (fun q => fSlot q ((eAll.symm (x, y)) q.1 q.2))
      rw [hmap, ← Finset.prod_coe_sort (ordPairs P w₀)]
      rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
      unfold SCGen.bernW
      refine Finset.prod_congr rfl fun i _ => ?_
      have hx_val : (eAll.symm (x, y)) (Fin.rev (e i).1.1) (e i).1.2 = x i :=
        congrFun (congrArg Prod.fst (eAll.apply_symm_apply (x, y))) i
      have hne : (e i).1.2 ≠ chosenSeq w₀ (Fin.rev (e i).1.1) :=
        (mem_filter.1 (mem_filter.1 (e i).2).2.2).2
      simp only [fSlot, hx_val, if_neg hne, priAt]
    · rw [← Finset.prod_coe_sort (univ \ Sord)]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hy_val : (eAll.symm (x, y)) q.1.1 q.1.2 = y q :=
        congrFun (congrArg Prod.snd (eAll.apply_symm_apply (x, y))) q
      rw [hy_val]
  simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_eq_one fun q _ => hsum_one q.1, one_mul]

open Classical in
/-- Same marginal, restricted to `M_exc = 0`: produces the factor `∏_{k exc} (1 - ρ_k)^{d-1}`. -/
theorem sum_markW_ord_excZero {m t n : ℕ} (Qd : AH.Quadrature d m) (w₀ : Word d t) (ρ : Fin t → Fin m)
    (e : Fin n ≃ ordPairs P w₀) (F : (Fin n → Bool) → ℝ) :
    ∑ M : Fin t → Fin d → Bool,
        (∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
          (if ∀ k : Fin t, excDep P w₀ k → ∀ s ∈ AH.sideSlots (AH.letterAt w₀ k),
              M (Fin.rev k) s = false then 1 else 0) *
          F (fun i => M (Fin.rev (e i).1.1) (e i).1.2) =
      (∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1)) *
        ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * F x := by
  set Sord : Finset (Fin t × Fin d) :=
    (ordPairs P w₀).map ⟨fun p => (Fin.rev p.1, p.2), fun p₁ p₂ h =>
      Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩ with hSord
  let gSlot : Fin t × Fin d → Bool → ℝ := fun q b =>
    if q.2 = chosenSeq w₀ q.1 then (if b then 0 else 1)
    else if excDep P w₀ (Fin.rev q.1) then (if b then 0 else 1 - Qd.node (ρ q.1))
    else (if b then Qd.node (ρ q.1) else 1 - Qd.node (ρ q.1))
  have hmark_eq : ∀ M : Fin t → Fin d → Bool,
      (∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
        (if ∀ k : Fin t, excDep P w₀ k → ∀ s ∈ AH.sideSlots (AH.letterAt w₀ k),
            M (Fin.rev k) s = false then 1 else 0) =
      ∏ q : Fin t × Fin d, gSlot q (M q.1 q.2) := fun M => by
    rw [Fintype.prod_prod_type (fun q => gSlot q (M q.1 q.2))]
    by_cases hzero : ∀ k : Fin t, excDep P w₀ k → ∀ s ∈ AH.sideSlots (AH.letterAt w₀ k),
        M (Fin.rev k) s = false
    · rw [if_pos hzero, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold markW
      rw [← Finset.mul_prod_erase univ _ (mem_univ (chosenSeq w₀ j))]
      simp only [gSlot, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun s hs => ?_
      have hne : s ≠ chosenSeq w₀ j := ne_of_mem_erase hs
      rw [if_neg hne]
      by_cases he : excDep P w₀ (Fin.rev j)
      · rw [if_pos he]
        have hs_side : s ∈ AH.sideSlots (AH.letterAt w₀ (Fin.rev j)) := by
          simp only [AH.sideSlots, AH.letterAt, Fin.rev_rev, mem_filter, mem_univ, true_and]
          exact hne
        have hm := hzero (Fin.rev j) he s hs_side
        rw [Fin.rev_rev] at hm; simp [hm]
      · rw [if_neg he]
    · rw [if_neg hzero, mul_zero]
      push Not at hzero
      obtain ⟨k, hk, s, hs, hMs⟩ := hzero
      have hMt : M (Fin.rev k) s = true := Bool.eq_true_of_not_eq_false hMs
      have hne : s ≠ chosenSeq w₀ (Fin.rev k) := (mem_filter.1 hs).2
      symm
      refine Finset.prod_eq_zero (mem_univ (Fin.rev k)) ?_
      refine Finset.prod_eq_zero (mem_univ s) ?_
      simp [gSlot, hne, hk, hMt]
  have hSord_mem : ∀ j s, (j, s) ∈ Sord → (Fin.rev j, s) ∈ ordPairs P w₀ := fun j s h => by
    obtain ⟨p, hp, hpe⟩ := mem_map.1 h
    have h1 := (Prod.mk.inj hpe).1; have h2 := (Prod.mk.inj hpe).2
    have : (Fin.rev j, s) = p := Prod.ext (by rw [← h1, Fin.rev_rev]) h2.symm
    rwa [this]
  let eAll : (Fin t → Fin d → Bool) ≃ (Fin n → Bool) × ((univ \ Sord : Finset (Fin t × Fin d)) → Bool) :=
    { toFun := fun M => (fun i => M (Fin.rev (e i).1.1) (e i).1.2, fun q => M q.1.1 q.1.2)
      invFun := fun ⟨x, y⟩ j s =>
        if h : (j, s) ∈ Sord then x (e.symm ⟨(Fin.rev j, s), hSord_mem j s h⟩)
        else y ⟨(j, s), mem_sdiff.2 ⟨mem_univ _, h⟩⟩
      left_inv := fun M => by
        funext j s; dsimp only
        split_ifs with h
        · have _h' := e.apply_symm_apply ⟨(Fin.rev j, s), hSord_mem j s h⟩
          simp
        · rfl
      right_inv := fun ⟨x, y⟩ => by
        ext i
        · dsimp only
          have hm : (Fin.rev (e i).1.1, (e i).1.2) ∈ Sord := mem_map.2 ⟨(e i).1, (e i).2, rfl⟩
          rw [dif_pos hm]
          have : (⟨(Fin.rev (Fin.rev (e i).1.1), (e i).1.2), hSord_mem _ _ hm⟩ : ordPairs P w₀) = e i := by
            ext <;> simp
          rw [this, Equiv.symm_apply_apply]
        · dsimp only
          have hm : (i.1.1, i.1.2) ∉ Sord := (mem_sdiff.1 i.2).2
          rw [dif_neg hm] }
  simp_rw [hmark_eq]
  rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hF : ∀ y, F (fun i => (eAll.symm (x, y)) (Fin.rev (e i).1.1) (e i).1.2) = F x := fun y =>
    congrArg F (congrArg Prod.fst (eAll.apply_symm_apply (x, y)))
  simp_rw [hF]
  have hfac : ∀ y : (univ \ Sord : Finset (Fin t × Fin d)) → Bool,
      ∏ q : Fin t × Fin d, gSlot q ((eAll.symm (x, y)) q.1 q.2) =
        SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x *
          ∏ q : (univ \ Sord : Finset (Fin t × Fin d)), gSlot q.1 (y q) := fun y => by
    rw [← Finset.prod_sdiff (Finset.subset_univ Sord), mul_comm]
    congr 1
    · have hmap : ∏ q ∈ Sord, gSlot q ((eAll.symm (x, y)) q.1 q.2) =
          ∏ p ∈ ordPairs P w₀, gSlot (Fin.rev p.1, p.2)
            ((eAll.symm (x, y)) (Fin.rev p.1) p.2) :=
        Finset.prod_map (ordPairs P w₀) _ (fun q => gSlot q ((eAll.symm (x, y)) q.1 q.2))
      rw [hmap, ← Finset.prod_coe_sort (ordPairs P w₀)]
      rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
      unfold SCGen.bernW
      refine Finset.prod_congr rfl fun i _ => ?_
      have hx_val : (eAll.symm (x, y)) (Fin.rev (e i).1.1) (e i).1.2 = x i :=
        congrFun (congrArg Prod.fst (eAll.apply_symm_apply (x, y))) i
      have hne : (e i).1.2 ≠ chosenSeq w₀ (Fin.rev (e i).1.1) :=
        (mem_filter.1 (mem_filter.1 (e i).2).2.2).2
      have hnotexc : ¬ excDep P w₀ (e i).1.1 := (mem_filter.1 (e i).2).2.1
      simp only [gSlot, hx_val, if_neg hne, Fin.rev_rev, if_neg hnotexc, priAt]
    · rw [← Finset.prod_coe_sort (univ \ Sord)]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hy_val : (eAll.symm (x, y)) q.1.1 q.1.2 = y q :=
        congrFun (congrArg Prod.snd (eAll.apply_symm_apply (x, y))) q
      rw [hy_val]
  simp_rw [hfac, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Fintype.prod_sum]
  -- Evaluate `∏ q ∈ univ \ Sord, ∑ b, gSlot q b`
  have hrest : (∏ q : (univ \ Sord : Finset (Fin t × Fin d)), ∑ b : Bool, gSlot q.1 b) =
      ∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1) := by
    rw [Finset.prod_coe_sort (univ \ Sord) (fun q => ∑ b : Bool, gSlot q b)]
    have hq_val : ∀ q ∈ univ \ Sord, ∑ b : Bool, gSlot q b =
        if excDep P w₀ (Fin.rev q.1) ∧ q.2 ≠ chosenSeq w₀ q.1 then 1 - Qd.node (ρ q.1) else 1 := by
      intro q hq
      rw [Fintype.sum_bool]
      by_cases hc : q.2 = chosenSeq w₀ q.1
      · simp [gSlot, hc]
      · have he : excDep P w₀ (Fin.rev q.1) := by
          by_contra hne
          apply (mem_sdiff.1 hq).2
          rw [hSord, mem_map]
          refine ⟨(Fin.rev q.1, q.2), mem_filter.2 ⟨mem_univ _, hne, ?_⟩, ?_⟩
          · simp only [AH.sideSlots, AH.letterAt, Fin.rev_rev, mem_filter, mem_univ, true_and]
            exact hc
          · show (Fin.rev (Fin.rev q.1), q.2) = q; simp
        simp [gSlot, hc, he]
    rw [Finset.prod_congr rfl hq_val]
    have hsplit : ∏ q ∈ univ \ Sord,
          (if excDep P w₀ (Fin.rev q.1) ∧ q.2 ≠ chosenSeq w₀ q.1 then 1 - Qd.node (ρ q.1) else 1) =
        ∏ q : Fin t × Fin d,
          (if excDep P w₀ (Fin.rev q.1) ∧ q.2 ≠ chosenSeq w₀ q.1 then 1 - Qd.node (ρ q.1) else 1) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq => ?_
      have hmem : q ∈ Sord := by by_contra h; exact hq (mem_sdiff.2 ⟨mem_univ _, h⟩)
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hmem
      have hne : ¬ excDep P w₀ p.1 := (mem_filter.1 hp).2.1
      change (if excDep P w₀ (Fin.rev (Fin.rev p.1)) ∧ p.2 ≠ chosenSeq w₀ (Fin.rev p.1) then _ else 1) = 1
      rw [Fin.rev_rev, if_neg (fun h => hne h.1)]
    rw [hsplit, Fintype.prod_prod_type (fun q : Fin t × Fin d =>
      if excDep P w₀ (Fin.rev q.1) ∧ q.2 ≠ chosenSeq w₀ q.1 then 1 - Qd.node (ρ q.1) else 1)]
    rw [← Fintype.prod_equiv (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Equiv.Perm (Fin t))
      (fun k => ∏ s : Fin d, if excDep P w₀ k ∧ s ≠ chosenSeq w₀ (Fin.rev k) then 1 - Qd.node (ρ (Fin.rev k)) else 1)
      (fun j => ∏ s : Fin d, if excDep P w₀ (Fin.rev j) ∧ s ≠ chosenSeq w₀ j then 1 - Qd.node (ρ j) else 1)
      (fun k => by simp)]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases he : excDep P w₀ k
    · simp only [he, true_and, if_true]
      rw [← Finset.prod_filter, Finset.prod_const]
      have hcard : (univ.filter (fun s : Fin d => s ≠ chosenSeq w₀ (Fin.rev k))).card = d - 1 := by
        have : univ.filter (fun s : Fin d => s ≠ chosenSeq w₀ (Fin.rev k)) =
            univ.erase (chosenSeq w₀ (Fin.rev k)) := by ext s; simp
        rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard]; rfl
    · simp [he]
  rw [hrest]; ring

end BareGeom

/-! ## Section 3 (`Y5-LOCAL`): modified-activity angular bounds and sibling sensitivity -/

section Y5Local

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- State-level invariant of live walk states (does not depend on word length). -/
structure StateInv (st : WalkState V) : Prop where
  cur_mem : st.cur ∈ st.R
  sub : st.R ⊆ P.S
  root : st.pred = none → st.cur = P.root
  pred : ∀ x, st.pred = some x → x ∉ st.R
  adj : ∀ x, st.pred = some x → P.G.Adj st.cur x

theorem stateInv_of_run {t : ℕ} {w : Word d t} {st : WalkState V} (h : P.run w = some st) :
    StateInv P st := by
  have I := P.run_inv w st h
  exact ⟨I.cur_mem, I.sub, I.root, I.pred, I.adj⟩

theorem stateInv_step {st st' : WalkState V} {ℓ : Letter d} (I : StateInv P st)
    (hs : P.step st ℓ = some st') : StateInv P st' := by
  obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
  have hne : st.cur ≠ u := P.G.ne_of_adj (P.slot_adj _ _ _ _ hu).1
  have hnE : u ∉ P.earlier st ℓ.1 ℓ.2 := by
    intro hE
    obtain ⟨j, hj, hju⟩ := P.mem_earlier.1 hE
    have := ℓ.1.injective (P.slot_inj _ _ _ _ _ hju hu)
    exact absurd hj (by rw [this]; exact lt_irrefl _)
  refine ⟨?_, (sdiff_subset.trans (erase_subset _ _)).trans I.sub,
    (fun h => by cases h), (fun x hx => by cases hx; simp),
    (fun x hx => by cases hx; exact (P.slot_adj _ _ _ _ hu).1.symm)⟩
  simp only [mem_sdiff, mem_erase]
  exact ⟨⟨hne.symm, huR⟩, hnE⟩

/-- `occf = 1 - vacf` on any subset `T` with nonnegative activities. -/
theorem occf_eq_one_sub_vacf {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (v : V) :
    SCGen.occf P.G b T v = 1 - SCGen.vacf P.G b T v := by
  have hZpos : 0 < SCGen.Zf P.G b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb T)
  unfold SCGen.vacf
  by_cases hv : v ∈ T
  · rw [SCGen.occf_self b hv, SCGen.Zf_delete (G := P.G) b hv]
    have hZ := hZpos.ne'
    rw [SCGen.Zf_delete (G := P.G) b hv] at hZ
    field_simp; ring
  · rw [SCGen.occf_of_notMem b hv, erase_eq_of_notMem hv, div_self hZpos.ne', sub_self]

theorem occf_bounds (hd : 2 ≤ d) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    (T : Finset V) (v : V) :
    0 ≤ SCGen.occf P.G b T v ∧ SCGen.occf P.G b T v ≤ lamc d / (1 + lamc d) := by
  rw [occf_eq_one_sub_vacf P hb0]
  obtain ⟨h1, h2⟩ := SCGen.vacf_bounds (G := P.G) hb0 hb1 T v
  have hl := lamc_pos hd
  have e : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
  exact ⟨by linarith, by linarith⟩

theorem zwB_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) :
    1 / (1 + lamc d) ≤ zwB P ε B w ∧ zwB P ε B w ≤ 1 := by
  have hl := lamc_pos hd
  unfold zwB
  cases P.run w with
  | none => exact ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩
  | some st =>
    exact SCGen.vacf_bounds (fun v => (lamB_bounds P hd hε0 hε1 B v).1)
      (fun v => (lamB_bounds P hd hε0 hε1 B v).2) st.R st.cur

theorem zcB_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    1 / (1 + lamc d) ≤ zcB P ε B w π j ∧ zcB P ε B w π j ≤ 1 := by
  have hl := lamc_pos hd
  unfold zcB
  split_ifs
  · exact zwB_bounds P hd hε0 hε1 B _
  · exact ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩

theorem zwB_pos (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) : 0 < zwB P ε B w :=
  lt_of_lt_of_le (by have := lamc_pos hd; positivity) (zwB_bounds P hd hε0 hε1 B w).1

theorem zcB_pos (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : 0 < zcB P ε B w π j :=
  lt_of_lt_of_le (by have := lamc_pos hd; positivity) (zcB_bounds P hd hε0 hε1 B w π j).1

/-- All `d` slots of a valid walk state remove exactly the closed neighborhood `delN`. -/
theorem sdiff_earlierN_d_eq_delN {st : WalkState V} (I : StateInv P st) (π : Equiv.Perm (Fin d)) :
    (st.R.erase st.cur) \ AH.earlierN P st π d = delN P.G st.R st.cur := by
  ext x
  simp only [mem_sdiff, mem_erase, delN, mem_filter, AH.earlierN, mem_biUnion, mem_univ, true_and,
    Option.mem_toFinset, Option.mem_def, not_exists, not_and]
  constructor
  · rintro ⟨⟨hne, hxR⟩, hnot⟩
    refine ⟨⟨hne, hxR⟩, fun hadj => ?_⟩
    have hpred_ne : st.pred ≠ some x := fun h => I.pred x h hxR
    obtain ⟨s, hs⟩ := P.slot_cover st.cur st.pred x (I.sub hxR) hadj hpred_ne I.root I.adj
    exact hnot (π.symm s) (π.symm s).isLt (by simpa using hs)
  · rintro ⟨⟨hne, hxR⟩, hnadj⟩
    refine ⟨⟨hne, hxR⟩, fun j _ hj => hnadj (P.slot_adj _ _ _ _ hj).1⟩

/-- Product of `zcB` over all `d` slots is order-independent: `Z(delN) / Z(R \ cur)`. -/
theorem prod_zcB_all (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st) (π : Equiv.Perm (Fin d)) :
    ∏ j : Fin d, zcB P ε B w π j =
      SCGen.Zf P.G (lamB P ε B) (delN P.G st.R st.cur) /
        SCGen.Zf P.G (lamB P ε B) (st.R.erase st.cur) := by
  have h1 := prod_zcB_upto P hd hε0 hε1 B w h π d le_rfl
  have hfilt : (univ : Finset (Fin d)).filter (fun j : Fin d => (j : ℕ) < d) = univ := by
    ext j; simp
  rw [hfilt, sdiff_earlierN_d_eq_delN P (stateInv_of_run P h) π] at h1
  exact h1

/-- Modified-activity exterior vacancy recursion at every live history `w`. -/
theorem zwB_recur (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st) (π : Equiv.Perm (Fin d)) :
    1 / zwB P ε B w = 1 + lamB P ε B st.cur * ∏ j : Fin d, zcB P ε B w π j := by
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hI := stateInv_of_run P h
  have hZ1 : SCGen.Zf P.G (lamB P ε B) (st.R.erase st.cur) ≠ 0 :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _)).ne'
  rw [prod_zcB_all P hd hε0 hε1 B w h π]
  unfold zwB; rw [h]; dsimp only
  unfold SCGen.vacf
  rw [one_div, inv_div, SCGen.Zf_delete (G := P.G) (lamB P ε B) hI.cur_mem]
  field_simp

/-- Occupancy under `lamB` (`0` on dead histories). -/
def occB (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) : ℝ := 1 - zwB P ε B w

open Classical in
/-- Modified-activity angular weight of a move `ℓ` from `w`. -/
def angWB (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (ℓ : Letter d) : ℝ :=
  if P.live (ext w ℓ) then (d : ℝ) * Real.sqrt (occB P ε B w * occB P ε B (ext w ℓ)) else 0

/-- A live row with at least one failed slot. -/
def FailRowP {t : ℕ} (w : Word d t) : Prop := ∃ ℓ : Letter d, ¬ P.live (ext w ℓ)

open Classical in
/-- Per-row modification cost `t_{v_i} + 1_{hitBall l v_i B}`. -/
def rowCostB (ε : ℝ) (B : V → Bool) (l : ℕ) : Fn d := fun _ w =>
  match P.run w with
  | some st => repRate P ε st.cur + if hitBall P.GS l st.cur B then 1 else 0
  | none => 0

theorem rowCostB_nonneg (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (B : V → Bool) (l : ℕ)
    {t : ℕ} (w : Word d t) : 0 ≤ rowCostB P ε B l t w := by
  classical
  unfold rowCostB
  cases P.run w with
  | none => exact le_rfl
  | some st =>
    refine add_nonneg (repRate_bounds P hd hε0 st.cur).1 (by split_ifs <;> norm_num)

theorem occB_nonneg (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) : 0 ≤ occB P ε B w := by
  unfold occB; linarith [(zwB_bounds P hd hε0 hε1 B w).2]

theorem occB_le_one (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) : occB P ε B w ≤ 1 := by
  unfold occB; linarith [zwB_pos P hd hε0 hε1 B w]

theorem angWB_nonneg (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    0 ≤ angWB P ε B w ℓ := by
  classical
  unfold angWB; split_ifs <;> positivity

theorem angWB_eq (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    angWB P ε B w (π, j) =
      (d : ℝ) * Real.sqrt (occB P ε B w) * Real.sqrt (1 - zcB P ε B w π j) := by
  classical
  unfold angWB
  split_ifs with hl
  · rw [Real.sqrt_mul (occB_nonneg P hd hε0 hε1 B w)]
    unfold zcB occB; rw [if_pos hl]; ring
  · unfold zcB; rw [if_neg hl]; simp

/-- `arsinh` is `1`-Lipschitz on `ℝ`. -/
theorem abs_arsinh_sub_le (a b : ℝ) : |Real.arsinh a - Real.arsinh b| ≤ |a - b| := by
  have hlt : ∀ {x y : ℝ}, x < y → |Real.arsinh y - Real.arsinh x| ≤ y - x := fun {x y} hxy => by
    have hd : ∀ r : ℝ, HasDerivAt Real.arsinh (Real.sqrt (1 + r ^ 2))⁻¹ r := fun r => by
      simpa using (hasDerivAt_id r).arsinh
    have hc : ContinuousOn Real.arsinh (Set.Icc x y) :=
      fun r _ => (hd r).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope Real.arsinh
      (fun r => (Real.sqrt (1 + r ^ 2))⁻¹) hxy hc (fun r _ => hd r)
    have hxy0 : 0 < y - x := by linarith
    have heq : Real.arsinh y - Real.arsinh x = (Real.sqrt (1 + c ^ 2))⁻¹ * (y - x) := by
      rw [hc']; field_simp
    have hs1 : 1 ≤ Real.sqrt (1 + c ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
    have hinv : (Real.sqrt (1 + c ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 (by positivity)), abs_of_pos hxy0]
    nlinarith
  rcases lt_trichotomy a b with h | rfl | h
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos (by linarith : 0 < b - a)]; exact hlt h
  · simp
  · rw [abs_of_pos (by linarith : 0 < a - b)]; exact hlt h

/-- **Row local inequalities for `angWB`**: compares `occB w` with `P_c = parentOcc (lamc d) p`. -/
theorem angWB_row_local {d : ℕ} (hd : 2 ≤ d) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {t : ℕ} (w : Word d t), P.live w →
        ∀ π : Equiv.Perm (Fin d),
          min (d : ℝ) (κ * ∑ j : Fin d, ((1 - zcB P ε B w π j) - 1 / (d : ℝ)) ^ 2) ≤
            ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) ∧
          0 ≤ ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) ∧
          ∑ j : Fin d, (angWB P ε B w (π, j) - 1) ^ 2 ≤
            max 2 (2 * K) * ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) := by
  obtain ⟨κ, K, hκ, hK, hloc⟩ := am_local hd
  refine ⟨κ, K, hκ, hK, fun V _ _ P {ε} hε0 hε1 B {t} w hw π => ?_⟩
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  have hl := lamc_pos hd
  have hQpos : 0 < ∏ j : Fin d, zcB P ε B w π j :=
    Finset.prod_pos fun j _ => zcB_pos P hd hε0 hε1 B w π j
  set p : Fin d → ℝ := fun j => 1 - zcB P ε B w π j with hp
  set tc : Fin d → ℝ := fun j => Real.sqrt (p j) with htc
  have hp0 : ∀ j, 0 ≤ p j := fun j => by linarith [(zcB_bounds P hd hε0 hε1 B w π j).2]
  have htc2 : ∀ j, tc j ^ 2 = p j := fun j => Real.sq_sqrt (hp0 j)
  have htb : ∀ j, tc j ^ 2 ≤ lamc d / (1 + lamc d) := fun j => by
    rw [htc2]; have h1 := (zcB_bounds P hd hε0 hε1 B w π j).1
    have e : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
    linarith
  set Pc : ℝ := parentOcc (lamc d) p with hPc
  have hPc_eq : Pc = lamc d * (∏ j, zcB P ε B w π j) / (1 + lamc d * ∏ j, zcB P ε B w π j) := by
    unfold parentOcc at hPc; rw [hPc]
    have e1 : ∀ j, 1 - p j = zcB P ε B w π j := fun j => by simp [hp]
    simp_rw [e1, Finset.prod_inv_distrib]
    have hQne := hQpos.ne'
    have hDne : (∏ j, zcB P ε B w π j)⁻¹ + lamc d ≠ 0 := by positivity
    field_simp
  have hPc_pos : 0 < Pc := by rw [hPc_eq]; positivity
  have hocc_eq : occB P ε B w =
      lamB P ε B st.cur * (∏ j, zcB P ε B w π j) / (1 + lamB P ε B st.cur * ∏ j, zcB P ε B w π j) := by
    have hrec := zwB_recur P hd hε0 hε1 B w hst π
    have hzw := zwB_pos P hd hε0 hε1 B w
    have hden : 0 < 1 + lamB P ε B st.cur * ∏ j, zcB P ε B w π j := by
      linarith [mul_nonneg (lamB_bounds P hd hε0 hε1 B st.cur).1 hQpos.le]
    have hzw_eq : zwB P ε B w = 1 / (1 + lamB P ε B st.cur * ∏ j, zcB P ε B w π j) := by
      rw [← hrec, one_div_one_div]
    unfold occB; rw [hzw_eq]; field_simp; ring
  have hocc_le_Pc : occB P ε B w ≤ Pc := by
    rw [hocc_eq, hPc_eq]
    have hlb := lamB_bounds P hd hε0 hε1 B st.cur
    rw [div_le_div_iff₀ (by linarith [mul_nonneg hlb.1 hQpos.le]) (by positivity)]
    nlinarith [mul_nonneg hlb.1 hQpos.le]
  set ρ : ℝ := Real.sqrt (occB P ε B w / Pc) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = occB P ε B w / Pc := Real.sq_sqrt (div_nonneg (occB_nonneg P hd hε0 hε1 B w) hPc_pos.le)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hPc_pos).2 hocc_le_Pc)
  have hsqrt_occ : Real.sqrt (occB P ε B w) = ρ * Real.sqrt Pc := by
    rw [hρ, ← Real.sqrt_mul (div_nonneg (occB_nonneg P hd hε0 hε1 B w) hPc_pos.le),
      div_mul_cancel₀ _ hPc_pos.ne']
  set τ : ℝ := Real.sqrt Pc with hτ
  obtain ⟨hloc1, hloc2⟩ := hloc τ tc (Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) htb
    (by simp_rw [htc2]; exact Real.sq_sqrt hPc_pos.le)
  simp_rw [htc2] at hloc1
  set g : Fin d → ℝ := fun j => (d : ℝ) * τ * tc j with hg
  have hw_eq : ∀ j, angWB P ε B w (π, j) = ρ * g j := fun j => by
    rw [angWB_eq P hd hε0 hε1 B w π j, hsqrt_occ]; simp only [hg, hτ, htc, hp]; ring
  set Dc : ℝ := ∑ j : Fin d, (1 - g j ^ 2) with hDc
  have hDc0 : 0 ≤ Dc := le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hloc1
  have hD_eq : ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) =
      (d : ℝ) * (1 - ρ ^ 2) + ρ ^ 2 * Dc := by
    have h1 : ∀ j : Fin d, 1 - angWB P ε B w (π, j) ^ 2 = (1 - ρ ^ 2) + ρ ^ 2 * (1 - g j ^ 2) :=
      fun j => by rw [hw_eq j]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hDc]
  have hρ2_le : ρ ^ 2 ≤ 1 := by nlinarith
  have hD_nn : 0 ≤ ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) := by
    rw [hD_eq]; exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith))
      (mul_nonneg (sq_nonneg ρ) hDc0)
  have hmin : min (d : ℝ) (κ * ∑ j : Fin d, (p j - 1 / (d : ℝ)) ^ 2) ≤
      ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) := by
    rw [hD_eq]
    set m := min (d : ℝ) (κ * ∑ j : Fin d, (p j - 1 / (d : ℝ)) ^ 2)
    have hm1 : m ≤ (d : ℝ) := min_le_left _ _
    have hm2 : m ≤ Dc := (min_le_right _ _).trans hloc1
    nlinarith [sq_nonneg ρ]
  have hsq_le : ∑ j : Fin d, (angWB P ε B w (π, j) - 1) ^ 2 ≤
      max 2 (2 * K) * ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) := by
    have hpt : ∀ j : Fin d, (angWB P ε B w (π, j) - 1) ^ 2 ≤
        2 * (1 - ρ) ^ 2 + 2 * ρ ^ 2 * (g j - 1) ^ 2 := fun j => by
      rw [hw_eq j]; nlinarith [sq_nonneg (ρ * (g j - 1) + (1 - ρ))]
    have h1r : (1 - ρ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
    calc ∑ j : Fin d, (angWB P ε B w (π, j) - 1) ^ 2
        ≤ ∑ j : Fin d, (2 * (1 - ρ) ^ 2 + 2 * ρ ^ 2 * (g j - 1) ^ 2) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = 2 * (d : ℝ) * (1 - ρ) ^ 2 + 2 * ρ ^ 2 * ∑ j : Fin d, (g j - 1) ^ 2 := by
          have hs2 : ∑ j : Fin d, 2 * ρ ^ 2 * (g j - 1) ^ 2 =
              2 * ρ ^ 2 * ∑ j : Fin d, (g j - 1) ^ 2 := (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hs2]; ring
      _ ≤ 2 * (d : ℝ) * (1 - ρ ^ 2) + 2 * ρ ^ 2 * (K * Dc) := by
          have hA : 2 * (d : ℝ) * (1 - ρ) ^ 2 ≤ 2 * (d : ℝ) * (1 - ρ ^ 2) :=
            mul_le_mul_of_nonneg_left h1r (by positivity)
          have hB : 2 * ρ ^ 2 * ∑ j : Fin d, (g j - 1) ^ 2 ≤ 2 * ρ ^ 2 * (K * Dc) :=
            mul_le_mul_of_nonneg_left hloc2 (by positivity)
          linarith
      _ ≤ max 2 (2 * K) * ((d : ℝ) * (1 - ρ ^ 2) + ρ ^ 2 * Dc) := by
          have hM1 : 2 ≤ max 2 (2 * K) := le_max_left _ _
          have hM2 : 2 * K ≤ max 2 (2 * K) := le_max_right _ _
          have hA : 0 ≤ (d : ℝ) * (1 - ρ ^ 2) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
          have hB : 0 ≤ ρ ^ 2 * Dc := mul_nonneg (sq_nonneg ρ) hDc0
          nlinarith
      _ = _ := by rw [hD_eq]
  exact ⟨hmin, hD_nn, hsq_le⟩

theorem angWB_sq_le_one (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) (hw : P.live w) :
    DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) ≤ 1 := by
  obtain ⟨_, _, _, _, hrow⟩ := angWB_row_local hd
  have h1 : 0 ≤ 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) := by
    have e : 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) =
        DeletionTree.avgL (fun ℓ => 1 - angWB P ε B w ℓ ^ 2) := by
      rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
    rw [e, DeletionTree.am_avgL_eq]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun π _ => (hrow V P hε0 hε1 B w hw π).2.1)
  linarith

theorem angWB_mean_deficit {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {t : ℕ} (w : Word d t),
      P.live w →
        1 - DeletionTree.avgL (angWB P ε B w) ≤
          C * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) := by
  obtain ⟨_, K, _, hK, hrow⟩ := angWB_row_local hd
  set M := max 2 (2 * K)
  refine ⟨(1 + M) / 2, by positivity, fun V _ _ P {ε} hε0 hε1 B {t} w hw => ?_⟩
  have hπ : ∀ π, ∑ j : Fin d, (1 - angWB P ε B w (π, j)) ≤
      (1 + M) / 2 * ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) := fun π => by
    have h2 := (hrow V P hε0 hε1 B w hw π).2.2
    have e : ∑ j : Fin d, (1 - angWB P ε B w (π, j)) =
        (∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) +
          ∑ j : Fin d, (angWB P ε B w (π, j) - 1) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; linarith
  have e1 : 1 - DeletionTree.avgL (angWB P ε B w) =
      DeletionTree.avgL (fun ℓ => 1 - angWB P ε B w ℓ) := by
    rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
  have e2 : 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) =
      DeletionTree.avgL (fun ℓ => 1 - angWB P ε B w ℓ ^ 2) := by
    rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
  rw [e1, e2, DeletionTree.am_avgL_eq, DeletionTree.am_avgL_eq]
  have hc := DeletionTree.am_card_pos hd
  calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ j, (1 - angWB P ε B w (π, j))
      ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ *
          ((1 + M) / 2 * ∑ π, ∑ j, (1 - angWB P ε B w (π, j) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by ring

theorem angWB_fail_deficit {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {t : ℕ} (w : Word d t),
      P.live w → FailRowP P w →
        c₁ ≤ 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) := by
  obtain ⟨κ, _, hκ, _, hrow⟩ := angWB_row_local hd
  have hc := DeletionTree.am_card_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmin_pos : 0 < min (d : ℝ) (κ * (1 / (d : ℝ)) ^ 2) := lt_min (by linarith) (by positivity)
  refine ⟨((d.factorial * d : ℕ) : ℝ)⁻¹ * min (d : ℝ) (κ * (1 / (d : ℝ)) ^ 2), by positivity, ?_⟩
  intro V _ _ P ε hε0 hε1 B t w hw ⟨⟨π₀, i₀⟩, hnl⟩
  have hzc : zcB P ε B w π₀ i₀ = 1 := by unfold zcB; rw [if_neg hnl]
  have hQ : (1 / (d : ℝ)) ^ 2 ≤ ∑ j : Fin d, ((1 - zcB P ε B w π₀ j) - 1 / (d : ℝ)) ^ 2 := by
    have := Finset.single_le_sum (f := fun j => ((1 - zcB P ε B w π₀ j) - 1 / (d : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i₀)
    rw [hzc] at this
    have e : ((1 : ℝ) - 1 - 1 / (d : ℝ)) ^ 2 = (1 / (d : ℝ)) ^ 2 := by ring
    linarith
  have h0 : min (d : ℝ) (κ * (1 / (d : ℝ)) ^ 2) ≤ ∑ j : Fin d, (1 - angWB P ε B w (π₀, j) ^ 2) :=
    le_trans (min_le_min_left _ (mul_le_mul_of_nonneg_left hQ hκ.le)) (hrow V P hε0 hε1 B w hw π₀).1
  have hsum : min (d : ℝ) (κ * (1 / (d : ℝ)) ^ 2) ≤
      ∑ π : Equiv.Perm (Fin d), ∑ j : Fin d, (1 - angWB P ε B w (π, j) ^ 2) :=
    le_trans h0 (Finset.single_le_sum (f := fun π => ∑ j, (1 - angWB P ε B w (π, j) ^ 2))
      (fun π _ => (hrow V P hε0 hε1 B w hw π).2.1) (mem_univ π₀))
  have e2 : 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) =
      DeletionTree.avgL (fun ℓ => 1 - angWB P ε B w ℓ ^ 2) := by
    rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
  rw [e2, DeletionTree.am_avgL_eq]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)

/-- **Per-row variance bound for `angWB`** (`static.md:84` + `angles.md` Lemma 1):
`Var_ℓ(angWB) ≤ K₂ * (E_ℓ Φ(zcB) - Φ(zwB) + CΦ * rowCostB l w)` for every `l ≥ 1`. -/
theorem angWB_row_var {d : ℕ} (hd : 2 ≤ d) :
    ∃ K₂ CΦ : ℝ, 0 ≤ K₂ ∧ 0 ≤ CΦ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {l : ℕ}, 1 ≤ l →
        ∀ {t : ℕ} (w : Word d t), P.live w →
          DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) -
              DeletionTree.avgL (angWB P ε B w) ^ 2 ≤
            K₂ * (DeletionTree.avgL (fun ℓ => am_Phi d (zcB P ε B w ℓ.1 ℓ.2)) -
              am_Phi d (zwB P ε B w) + CΦ * rowCostB P ε B l t w) := by
  classical
  obtain ⟨K', hK', hcore⟩ := am_core hd
  have hl := lamc_pos hd
  have hA0_nn : 0 ≤ am_A0 d := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)
  have hy0_nn := am_y0_nonneg d
  set CΦ : ℝ := max ((am_A0 d + am_y0 d) ^ 2) (2 * (am_A0 d + am_y0 d) * Real.sqrt (lamc d))
  refine ⟨(d : ℝ) ^ 2 * K', CΦ, by positivity, by positivity,
    fun V _ _ P {ε} hε0 hε1 B {l} hl1 {t} w hw => ?_⟩
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  have hI := stateInv_of_run P hst
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  set Q : ℝ := SCGen.Zf P.G (lamB P ε B) (delN P.G st.R st.cur) /
      SCGen.Zf P.G (lamB P ε B) (st.R.erase st.cur) with hQ
  have hQ_pos : 0 < Q := div_pos (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _))
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _))
  have hQ_le : Q ≤ 1 := by
    rw [hQ, div_le_one (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _))]
    unfold SCGen.Zf
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_)
      (fun J _ _ => Finset.prod_nonneg fun v _ => hlam v)
    rw [SCGen.op_mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans (fun x hx => (mem_filter.1 hx).1), hJ.2⟩
  set zc_par : ℝ := 1 / (1 + lamc d * Q) with hzc_par
  have hzc_par_pos : 0 < zc_par := by rw [hzc_par]; positivity
  have hzc_par_ge : 1 / (1 + lamc d) ≤ zc_par := by
    rw [hzc_par]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hzc_par_le : zc_par ≤ 1 := by rw [hzc_par, div_le_one (by positivity)]; nlinarith
  set y0 := am_y0 d
  set Xc := am_ang zc_par - y0
  set c := (d : ℝ) * Real.sqrt (occB P ε B w) * Real.tanh (y0 - Xc)
  have hP0 := occB_nonneg P hd hε0 hε1 B w
  have hP1 := occB_le_one P hd hε0 hε1 B w
  have hπ : ∀ π : Equiv.Perm (Fin d),
      ∑ j : Fin d, (angWB P ε B w (π, j) - c) ^ 2 ≤
        (d : ℝ) ^ 2 * K' * ∑ j : Fin d, (am_Phi d (zcB P ε B w π j) - am_Phi d zc_par) := fun π => by
    set y : Fin d → ℝ := fun j => am_ang (zcB P ε B w π j)
    have hF : am_F y = am_ang zc_par := by
      refine am_F_ang hd _ (fun j => zcB_pos P hd hε0 hε1 B w π j)
        (fun j => (zcB_bounds P hd hε0 hε1 B w π j).2) ?_
      rw [prod_zcB_all P hd hε0 hε1 B w hst π, ← hQ, hzc_par, one_div_one_div]
    have hcore_y := hcore y (fun _ => am_ang_nonneg _)
      (fun j => am_ang_le hd (zcB_bounds P hd hε0 hε1 B w π j).1)
    rw [hF] at hcore_y
    have hterm : ∀ j : Fin d, (angWB P ε B w (π, j) - c) ^ 2 ≤
        (d : ℝ) ^ 2 * ((y j - y0) + Xc) ^ 2 := fun j => by
      rw [angWB_eq P hd hε0 hε1 B w π j]
      have htanh : Real.sqrt (1 - zcB P ε B w π j) = Real.tanh (y j) :=
        (am_tanh_ang (zcB_pos P hd hε0 hε1 B w π j) (zcB_bounds P hd hε0 hε1 B w π j).2).symm
      rw [htanh]
      have hlip := am_tanh_lip (y j) (y0 - Xc)
      have e : (d : ℝ) * Real.sqrt (occB P ε B w) * Real.tanh (y j) - c =
          (d : ℝ) * Real.sqrt (occB P ε B w) * (Real.tanh (y j) - Real.tanh (y0 - Xc)) := by
        simp only [c]; ring
      rw [e, mul_pow, mul_pow, Real.sq_sqrt hP0]
      have h1 : (Real.tanh (y j) - Real.tanh (y0 - Xc)) ^ 2 ≤ ((y j - y0) + Xc) ^ 2 := by
        have e2 : y j - (y0 - Xc) = (y j - y0) + Xc := by ring
        rw [← e2, ← sq_abs, ← sq_abs (y j - (y0 - Xc))]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      calc (d : ℝ) ^ 2 * occB P ε B w * (Real.tanh (y j) - Real.tanh (y0 - Xc)) ^ 2
          ≤ (d : ℝ) ^ 2 * 1 * ((y j - y0) + Xc) ^ 2 := by gcongr
        _ = _ := by ring
    calc ∑ j : Fin d, (angWB P ε B w (π, j) - c) ^ 2
        ≤ ∑ j : Fin d, (d : ℝ) ^ 2 * ((y j - y0) + Xc) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℝ) ^ 2 * ∑ j : Fin d, ((y j - y0) + Xc) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) ^ 2 * (K' * ∑ j : Fin d, ((y j - y0) ^ 2 - Xc ^ 2)) :=
          mul_le_mul_of_nonneg_left hcore_y (by positivity)
      _ = (d : ℝ) ^ 2 * K' * ∑ j : Fin d, (am_Phi d (zcB P ε B w π j) - am_Phi d zc_par) := by
          simp only [am_Phi, y, Xc, y0]; ring
  -- Bound `am_Phi d (zwB w) - am_Phi d zc_par ≤ CΦ * rowCostB l w`
  have hPhi_diff : am_Phi d (zwB P ε B w) - am_Phi d zc_par ≤ CΦ * rowCostB P ε B l t w := by
    have hrc : rowCostB P ε B l t w =
        repRate P ε st.cur + if hitBall P.GS l st.cur B then 1 else 0 := by
      unfold rowCostB; rw [hst]
    rw [hrc]
    have ht := repRate_bounds P hd hε0 st.cur
    by_cases hhit : hitBall P.GS l st.cur B
    · rw [if_pos hhit]
      have h1 := DeletionTree.am_Phi_le hd (zwB_bounds P hd hε0 hε1 B w).1
      have h2 : 0 ≤ am_Phi d zc_par := sq_nonneg _
      have hC1 : (am_A0 d + am_y0 d) ^ 2 ≤ CΦ := le_max_left _ _
      nlinarith [ht.1]
    · rw [if_neg hhit, add_zero]
      -- Since `¬ hitBall P.GS l st.cur B` with `l ≥ 1`, `lamB st.cur = lamc d * (1 - repRate st.cur)`
      have hB0 : B st.cur = false := by
        by_contra hc
        have hBt : B st.cur = true := Bool.eq_true_of_not_eq_false hc
        have hself : st.cur ∈ SCClkRows.ballG P.GS st.cur l :=
          mem_filter.2 ⟨mem_univ _, ⟨SimpleGraph.Walk.nil, by simp⟩⟩
        exact hhit ⟨st.cur, hself, hBt⟩
      have hBadj : ∀ u, P.GS.Adj st.cur u → B u = false := fun u hadj => by
        by_contra hc
        have hBu : B u = true := Bool.eq_true_of_not_eq_false hc
        have hmem : u ∈ SCClkRows.ballG P.GS st.cur l := by
          unfold SCClkRows.ballG
          rw [mem_filter]
          exact ⟨mem_univ u, ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp; omega⟩⟩
        exact hhit ⟨u, hmem, hBu⟩
      have hlamB_eq : lamB P ε B st.cur = lamc d * (1 - repRate P ε st.cur) := by
        unfold lamB; rw [if_pos ⟨hI.sub hI.cur_mem, hB0, hBadj⟩]
      have hrec := zwB_recur P hd hε0 hε1 B w hst (Equiv.refl (Fin d))
      rw [prod_zcB_all P hd hε0 hε1 B w hst _, ← hQ, hlamB_eq] at hrec
      have h1zw : 1 / zwB P ε B w - 1 = lamc d * (1 - repRate P ε st.cur) * Q := by linarith
      have h1zc : 1 / zc_par - 1 = lamc d * Q := by rw [hzc_par, one_div_one_div]; ring
      have hang_diff : |am_ang (zwB P ε B w) - am_ang zc_par| ≤
          Real.sqrt (lamc d) * repRate P ε st.cur := by
        unfold am_ang; rw [h1zw, h1zc]
        have h1 := abs_arsinh_sub_le (Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q))
          (Real.sqrt (lamc d * Q))
        have ht1 : repRate P ε st.cur ≤ 1 := by linarith [ht.2]
        have hsq_le : Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q) ≤ Real.sqrt (lamc d * Q) :=
          Real.sqrt_le_sqrt (by have := mul_nonneg (mul_nonneg hl.le ht.1) hQ_pos.le; linarith)
        have hsub : Real.sqrt (lamc d * Q) - Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q) ≤
            Real.sqrt (lamc d) * repRate P ε st.cur := by
          have hfac : Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q) =
              Real.sqrt (lamc d * Q) * Real.sqrt (1 - repRate P ε st.cur) := by
            rw [show lamc d * (1 - repRate P ε st.cur) * Q = (lamc d * Q) * (1 - repRate P ε st.cur) by ring,
              Real.sqrt_mul (by positivity)]
          rw [hfac]
          have h1ms : 1 - repRate P ε st.cur ≤ Real.sqrt (1 - repRate P ε st.cur) := by
            have h0 : 0 ≤ 1 - repRate P ε st.cur := by linarith
            have hsq : (1 - repRate P ε st.cur) ^ 2 ≤ 1 - repRate P ε st.cur := by nlinarith
            calc 1 - repRate P ε st.cur = Real.sqrt ((1 - repRate P ε st.cur) ^ 2) := (Real.sqrt_sq h0).symm
              _ ≤ Real.sqrt (1 - repRate P ε st.cur) := Real.sqrt_le_sqrt hsq
          have hqle : Real.sqrt (lamc d * Q) ≤ Real.sqrt (lamc d) :=
            Real.sqrt_le_sqrt (by nlinarith)
          nlinarith [Real.sqrt_nonneg (lamc d * Q), ht.1]
        have habs_eq : |Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q) - Real.sqrt (lamc d * Q)| =
            Real.sqrt (lamc d * Q) - Real.sqrt (lamc d * (1 - repRate P ε st.cur) * Q) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [habs_eq] at h1
        exact h1.trans hsub
      have hbd1 := am_ang_le hd (zwB_bounds P hd hε0 hε1 B w).1
      have hbd2 := am_ang_le hd hzc_par_ge
      have hsum_bd : |am_ang (zwB P ε B w) + am_ang zc_par - 2 * am_y0 d| ≤ 2 * (am_A0 d + am_y0 d) := by
        rw [abs_le]; constructor <;> linarith [am_ang_nonneg (zwB P ε B w), am_ang_nonneg zc_par]
      have hC2 : 2 * (am_A0 d + am_y0 d) * Real.sqrt (lamc d) ≤ CΦ := le_max_right _ _
      have hfac : am_Phi d (zwB P ε B w) - am_Phi d zc_par =
          (am_ang (zwB P ε B w) - am_ang zc_par) * (am_ang (zwB P ε B w) + am_ang zc_par - 2 * am_y0 d) := by
        unfold am_Phi; ring
      calc am_Phi d (zwB P ε B w) - am_Phi d zc_par
          ≤ |am_Phi d (zwB P ε B w) - am_Phi d zc_par| := le_abs_self _
        _ = |am_ang (zwB P ε B w) - am_ang zc_par| *
              |am_ang (zwB P ε B w) + am_ang zc_par - 2 * am_y0 d| := by rw [hfac, abs_mul]
        _ ≤ (Real.sqrt (lamc d) * repRate P ε st.cur) * (2 * (am_A0 d + am_y0 d)) :=
            mul_le_mul hang_diff hsum_bd (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht.1)
        _ = 2 * (am_A0 d + am_y0 d) * Real.sqrt (lamc d) * repRate P ε st.cur := by ring
        _ ≤ CΦ * repRate P ε st.cur := mul_le_mul_of_nonneg_right hC2 ht.1
  -- Average `hπ` over `π` and apply `am_var_le`
  have hvar := DeletionTree.am_var_le hd (angWB P ε B w) c
  have e3 : DeletionTree.avgL (fun ℓ => am_Phi d (zcB P ε B w ℓ.1 ℓ.2)) - am_Phi d zc_par =
      DeletionTree.avgL (fun ℓ => am_Phi d (zcB P ε B w ℓ.1 ℓ.2) - am_Phi d zc_par) := by
    rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd]
  have havg : DeletionTree.avgL (fun ℓ => (angWB P ε B w ℓ - c) ^ 2) ≤
      (d : ℝ) ^ 2 * K' * (DeletionTree.avgL (fun ℓ => am_Phi d (zcB P ε B w ℓ.1 ℓ.2)) -
        am_Phi d zc_par) := by
    rw [e3, DeletionTree.am_avgL_eq, DeletionTree.am_avgL_eq]
    have hc0 := DeletionTree.am_card_pos hd
    calc ((d.factorial * d : ℕ) : ℝ)⁻¹ * ∑ π, ∑ j, (angWB P ε B w (π, j) - c) ^ 2
        ≤ ((d.factorial * d : ℕ) : ℝ)⁻¹ *
            ((d : ℝ) ^ 2 * K' * ∑ π, ∑ j, (am_Phi d (zcB P ε B w π j) - am_Phi d zc_par)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc0.le)
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun π _ => hπ π
      _ = _ := by ring
  have hK2 : 0 ≤ (d : ℝ) ^ 2 * K' := by positivity
  nlinarith

/-! ### Sibling sensitivity `sibB` (`B_i^*`), covariance walk, and first-return cycle bound -/

/-- `|log x - log y| ≤ |x - y| / c` for `c ≤ x, y` with `0 < c`. -/
theorem abs_log_sub_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hle : ∀ {a b : ℝ}, c ≤ a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / c := fun {a b} ha hab => by
    have ha0 : 0 < a := lt_of_lt_of_le hc ha
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    rw [← Real.log_div hb0.ne' ha0.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = (b - a) / a := by field_simp
      _ ≤ (b - a) / c := div_le_div_of_nonneg_left (by linarith) hc ha
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) h)),
      abs_of_nonneg (by linarith)]
    exact hle hx h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) h)),
      abs_of_nonneg (by linarith)]
    exact hle hy h

open Classical in
/-- Single sibling deletion sensitivity at state `st`, prior slot subset `S`, slots `a ≠ b`. -/
def sibPair (ε : ℝ) (B : V → Bool) (st : WalkState V) (S : Finset (Fin d)) (a b : Fin d) : ℝ :=
  match P.slots st.cur st.pred a, P.slots st.cur st.pred b with
  | some u, some z =>
    if u ∈ st.R ∧ z ∈ st.R ∧ a ≠ b ∧ a ∉ S ∧ b ∉ S then
      let TS := (st.R.erase st.cur) \ S.biUnion (fun s => (P.slots st.cur st.pred s).toFinset)
      |Real.log (SCGen.vacf P.G (lamB P ε B) (TS.erase u) z) -
        Real.log (SCGen.vacf P.G (lamB P ε B) TS z)|
    else 0
  | _, _ => 0

theorem sibPair_nonneg (ε : ℝ) (B : V → Bool) (st : WalkState V) (S : Finset (Fin d)) (a b : Fin d) :
    0 ≤ sibPair P ε B st S a b := by
  classical
  unfold sibPair
  cases P.slots st.cur st.pred a <;> cases P.slots st.cur st.pred b <;> dsimp only
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs
    · exact abs_nonneg _
    · exact le_rfl

/-- Row sibling sensitivity `B_i^*` (`static.md:83`): max over `S, a ≠ b` of `sibPair`. -/
def sibB (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) : ℝ :=
  match P.run w with
  | some st =>
    (univ : Finset (Finset (Fin d) × Fin d × Fin d)).sup'
      ⟨(∅, ⟨0, by omega⟩, ⟨0, by omega⟩), mem_univ _⟩
      (fun p => sibPair P ε B st p.1 p.2.1 p.2.2)
  | none => 0

theorem sibB_nonneg (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) :
    0 ≤ sibB P hd ε B w := by
  unfold sibB
  cases P.run w with
  | none => exact le_rfl
  | some st =>
    dsimp only
    refine le_trans (sibPair_nonneg P ε B st ∅ ⟨0, by omega⟩ ⟨0, by omega⟩) ?_
    exact Finset.le_sup' (fun p : Finset (Fin d) × Fin d × Fin d => sibPair P ε B st p.1 p.2.1 p.2.2)
      (mem_univ (∅, ⟨0, by omega⟩, ⟨0, by omega⟩))

theorem sibPair_le_sibB (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t)
    {st : WalkState V} (h : P.run w = some st) (S : Finset (Fin d)) (a b : Fin d) :
    sibPair P ε B st S a b ≤ sibB P hd ε B w := by
  unfold sibB; rw [h]
  exact Finset.le_sup' (fun p : Finset (Fin d) × Fin d × Fin d => sibPair P ε B st p.1 p.2.1 p.2.2)
    (mem_univ (S, a, b))

/-- Given `S ⊆ Fin d` and `a ∉ S`, there is a permutation `π` putting `S` before `|S|` and `a` at `|S|`. -/
theorem exists_perm_prior (S : Finset (Fin d)) (a : Fin d) (haS : a ∉ S) :
    ∃ (hi : S.card < d) (π : Equiv.Perm (Fin d)),
      π ⟨S.card, hi⟩ = a ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hi⟩ ↔ s ∈ S := by
  classical
  have hi : S.card < d := by
    have hle : S.card ≤ (univ.erase a).card :=
      Finset.card_le_card (fun x hx => mem_erase.2 ⟨fun h => haS (h ▸ hx), mem_univ x⟩)
    rw [Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < d := Fin.pos a
    omega
  have hpos := card_perm_fiber a S haS hi
  have hne : ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π =>
      π ⟨S.card, hi⟩ = a ∧ ∀ s : Fin d, π.symm s < ⟨S.card, hi⟩ ↔ s ∈ S)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.card_empty] at hpos
    have : 0 < S.card.factorial * (d - 1 - S.card).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    omega
  obtain ⟨π, hπ⟩ := hne
  exact ⟨hi, π, (mem_filter.1 hπ).2.1, (mem_filter.1 hπ).2.2⟩

/-- Walk-recursive upper bound on `√(occf st.R st.cur) * |opDelta st.R st.cur z|`. -/
def angHitWalk (ε : ℝ) (B : V → Bool) (z : V) : ℕ → WalkState V → ℝ
  | 0, _ => 0
  | k + 1, st =>
    if st.cur = z then Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur)
    else DeletionTree.avgL fun ℓ =>
      match P.step st ℓ with
      | some st' =>
        (d : ℝ) * Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur *
          SCGen.occf P.G (lamB P ε B) st'.R st'.cur) * angHitWalk ε B z k st'
      | none => 0

theorem angHitWalk_nonneg (ε : ℝ) (B : V → Bool) (z : V) :
    ∀ (k : ℕ) (st : WalkState V), 0 ≤ angHitWalk P ε B z k st
  | 0, _ => le_rfl
  | k + 1, st => by
    unfold angHitWalk
    split_ifs
    · exact Real.sqrt_nonneg _
    · refine DeletionTree.am_avgL_nonneg fun ℓ => ?_
      cases hst' : P.step st ℓ with
      | none => exact le_rfl
      | some st' => exact mul_nonneg (by positivity) (angHitWalk_nonneg ε B z k st')

/-- Telescoping `opDelta` along the `d` slots of `st` in order `π`. -/
theorem opDelta_slot_sum (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {st : WalkState V} (I : StateInv P st) {z : V} (hne : st.cur ≠ z) (π : Equiv.Perm (Fin d)) :
    SCGen.opDelta P.G (lamB P ε B) st.R st.cur z =
      - ∑ j : Fin d,
          match P.step st (π, j) with
          | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
              SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
          | none => 0 := by
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hZ : ∀ R ⊆ st.R, SCGen.Zf P.G (lamB P ε B) R ≠ 0 :=
    fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam R)).ne'
  -- Step telescoping along `j = 0, ..., d` on `R_m := (st.R.erase st.cur) \ earlierN m`
  have htele : ∀ m : ℕ, m ≤ d →
      SCGen.occf P.G (lamB P ε B) (st.R.erase st.cur) z -
        SCGen.occf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π m) z =
      ∑ j ∈ univ.filter (fun j : Fin d => (j : ℕ) < m),
        match P.step st (π, j) with
        | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
            SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
        | none => 0 := by
    intro m; induction m with
    | zero =>
      intro _
      have : AH.earlierN P st π 0 = ∅ := by simp [AH.earlierN]
      simp [this]
    | succ m ih =>
      intro hm
      have hfilt : univ.filter (fun j : Fin d => (j : ℕ) < m + 1) =
          insert ⟨m, hm⟩ (univ.filter (fun j : Fin d => (j : ℕ) < m)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨m, hm⟩ : Fin d) ∉ univ.filter (fun j : Fin d => (j : ℕ) < m) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega)]
      set Rm := (st.R.erase st.cur) \ AH.earlierN P st π m with hRm
      have hRm_sub : Rm ⊆ st.R := sdiff_subset.trans (erase_subset _ _)
      rw [AH.earlierN_succ P st π m hm]
      have hstep_diff : SCGen.occf P.G (lamB P ε B) Rm z -
          SCGen.occf P.G (lamB P ε B) ((st.R.erase st.cur) \
            (AH.earlierN P st π m ∪ (P.slots st.cur st.pred (π ⟨m, hm⟩)).toFinset)) z =
          match P.step st (π, ⟨m, hm⟩) with
          | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
              SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
          | none => 0 := by
        unfold DirectedProblem.step; dsimp only
        cases hj : P.slots st.cur st.pred (π ⟨m, hm⟩) with
        | none => simp [hRm]
        | some u =>
          have hset : (st.R.erase st.cur) \ (AH.earlierN P st π m ∪ {u}) = Rm.erase u := by
            ext x; simp only [hRm, mem_sdiff, mem_union, mem_singleton, mem_erase]; tauto
          simp only [Option.toFinset_some, hset]
          rw [SCGen.occf_sub_erase' (lamB P ε B) hRm_sub u z hZ]
          by_cases huR : u ∈ st.R
          · simp only [huR, if_true]
            have hE : P.earlier st π ⟨m, hm⟩ = AH.earlierN P st π m := AH.earlier_eq_earlierN P st π _
            rw [hE]
          · simp only [huR, if_false]
            have huRm : u ∉ Rm := fun h => huR (hRm_sub h)
            rw [SCGen.occf_of_notMem _ huRm, zero_mul]
      linarith [hstep_diff]
  have hd_eq := htele d le_rfl
  have hfilt : univ.filter (fun j : Fin d => (j : ℕ) < d) = univ := by ext j; simp
  rw [hfilt, sdiff_earlierN_d_eq_delN P I π] at hd_eq
  change (if st.cur = z then 1 else 0) + SCGen.occf P.G (lamB P ε B) (delN P.G st.R st.cur) z -
      SCGen.occf P.G (lamB P ε B) (st.R.erase st.cur) z = _
  rw [if_neg hne, zero_add]
  linarith [hd_eq]

/-- **Walk covariance bound**: `√(occf st.R st.cur) * |opDelta st.R st.cur z| ≤ angHitWalk k st`. -/
theorem sqrt_occf_opDelta_le_angHitWalk (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (B : V → Bool) (z : V) :
    ∀ (k : ℕ) (st : WalkState V), StateInv P st → st.R.card < k →
      Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
        |SCGen.opDelta P.G (lamB P ε B) st.R st.cur z| ≤ angHitWalk P ε B z k st
  | 0, _, _, hcard => by omega
  | k + 1, st, I, hcard => by
    have hlam0 : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hlam1 : ∀ v, lamB P ε B v ≤ lamc d := fun v => (lamB_bounds P hd hε0 hε1 B v).2
    unfold angHitWalk
    by_cases hcz : st.cur = z
    · rw [if_pos hcz]
      have hd1 : SCGen.opDelta P.G (lamB P ε B) st.R st.cur z = 1 := by
        subst hcz; unfold SCGen.opDelta
        rw [if_pos rfl, SCGen.occf_of_notMem _ SCGen.notMem_delN_self,
          SCGen.occf_of_notMem _ (notMem_erase _ _)]
        simp
      rw [hd1, abs_one, mul_one]
    · rw [if_neg hcz]
      have hπ : ∀ π : Equiv.Perm (Fin d),
          (d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
            |SCGen.opDelta P.G (lamB P ε B) st.R st.cur z|) ≤
          ∑ j : Fin d, match P.step st (π, j) with
            | some st' =>
              (d : ℝ) * Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur *
                SCGen.occf P.G (lamB P ε B) st'.R st'.cur) * angHitWalk P ε B z k st'
            | none => 0 := fun π => by
        rw [opDelta_slot_sum P hd hε0 hε1 B I hcz π, abs_neg]
        have hp0 := (occf_bounds P hd hlam0 hlam1 st.R st.cur).1
        calc (d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
              |∑ j : Fin d, (match P.step st (π, j) with
                | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
                    SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
                | none => 0)|)
            ≤ (d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
              ∑ j : Fin d, |(match P.step st (π, j) with
                | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
                    SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
                | none => 0)|) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg d)
          _ = ∑ j : Fin d, (d : ℝ) * Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
                |(match P.step st (π, j) with
                  | some st' => SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
                      SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z
                  | none => 0)| := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
        cases hs : P.step st (π, j) with
        | none => simp
        | some st' =>
          dsimp only
          have I' := stateInv_step P I hs
          have hp' := (occf_bounds P hd hlam0 hlam1 st'.R st'.cur).1
          have hcard' : st'.R.card < k := by
            obtain ⟨_, _, _, rfl⟩ := P.step_eq_some hs
            dsimp only
            have h1 := Finset.card_le_card
              (sdiff_subset : (st.R.erase st.cur) \ P.earlier st π j ⊆ st.R.erase st.cur)
            rw [Finset.card_erase_of_mem I.cur_mem] at h1
            have hpos := Finset.card_pos.2 ⟨_, I.cur_mem⟩
            omega
          have ih := sqrt_occf_opDelta_le_angHitWalk hd hε0 hε1 B z k st' I' hcard'
          rw [abs_mul, abs_of_nonneg hp', Real.sqrt_mul hp0]
          have hsq : Real.sqrt (SCGen.occf P.G (lamB P ε B) st'.R st'.cur) *
              Real.sqrt (SCGen.occf P.G (lamB P ε B) st'.R st'.cur) =
              SCGen.occf P.G (lamB P ε B) st'.R st'.cur := Real.mul_self_sqrt hp'
          calc (d : ℝ) * Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
                (SCGen.occf P.G (lamB P ε B) st'.R st'.cur *
                  |SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z|)
              = (d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
                  Real.sqrt (SCGen.occf P.G (lamB P ε B) st'.R st'.cur)) *
                  (Real.sqrt (SCGen.occf P.G (lamB P ε B) st'.R st'.cur) *
                    |SCGen.opDelta P.G (lamB P ε B) st'.R st'.cur z|) := by
                  conv_lhs => rw [← hsq]
                  ring
            _ ≤ (d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
                  Real.sqrt (SCGen.occf P.G (lamB P ε B) st'.R st'.cur)) *
                  angHitWalk P ε B z k st' :=
                mul_le_mul_of_nonneg_left ih (by positivity)
      -- Average `hπ` over `π : Equiv.Perm (Fin d)`
      rw [DeletionTree.am_avgL_eq]
      have hcard_pos := DeletionTree.am_card_pos hd
      have hsum := Finset.sum_le_sum fun π (_ : π ∈ univ) => hπ π
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hLHS : ((d.factorial * d : ℕ) : ℝ)⁻¹ *
          ((d.factorial : ℝ) * ((d : ℝ) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
            |SCGen.opDelta P.G (lamB P ε B) st.R st.cur z|))) =
          Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) *
            |SCGen.opDelta P.G (lamB P ε B) st.R st.cur z| := by
        push_cast; field_simp
      rw [← hLHS]
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)

/-- One-step failure onto a specific target vertex `target`. -/
def failTarget {t : ℕ} (w : Word d t) (ℓ : Letter d) (target : V) : Prop :=
  match P.run w with
  | some st => P.slots st.cur st.pred (ℓ.1 ℓ.2) = some target ∧ target ∉ st.R
  | none => False

theorem failTarget_not_live {t : ℕ} {w : Word d t} {ℓ : Letter d} {target : V}
    (hf : failTarget P w ℓ target) : ¬ P.live (ext w ℓ) := by
  unfold failTarget at hf
  cases hw : P.run w with
  | none => rw [hw] at hf; exact False.elim hf
  | some st =>
    rw [hw] at hf
    unfold DirectedProblem.live
    rw [DirectedProblem.run_ext, hw]; simp [DirectedProblem.step, hf.1, hf.2]

theorem failTarget_unique {t : ℕ} {w : Word d t} {ℓ : Letter d} {u v : V}
    (hu : failTarget P w ℓ u) (hv : failTarget P w ℓ v) : u = v := by
  unfold failTarget at hu hv
  cases hw : P.run w with
  | none => rw [hw] at hu; exact False.elim hu
  | some st =>
    rw [hw] at hu hv
    exact Option.some.inj (hu.1.symm.trans hv.1)

open Classical in
/-- `p`-th moment of the angular product up to first failure onto `target` within `k` steps. -/
def retVal (ε : ℝ) (B : V → Bool) (target : V) (p : ℕ) :
    ℕ → ∀ {t : ℕ}, Word d t → ℝ → ℝ
  | 0, _, _, _ => 0
  | k + 1, _, w, r =>
    if P.live w then
      DeletionTree.avgL fun ℓ =>
        if P.live (ext w ℓ) then
          retVal ε B target p k (ext w ℓ) (r * angWB P ε B w ℓ)
        else if failTarget P w ℓ target then r ^ p
        else 0
    else 0

theorem retVal_nonneg (ε : ℝ) (B : V → Bool) (target : V) (p : ℕ) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t) {r : ℝ}, 0 ≤ r → 0 ≤ retVal P ε B target p k w r
  | 0, _, _, _, _ => le_rfl
  | k + 1, _, w, r, hr => by
    unfold retVal
    split_ifs
    · refine DeletionTree.am_avgL_nonneg fun ℓ => ?_
      split_ifs
      · exact retVal_nonneg ε B target p k (ext w ℓ) (mul_nonneg hr (angWB_nonneg P ε B w ℓ))
      · exact pow_nonneg hr p
      · exact le_rfl
    · exact le_rfl

theorem retVal_mul_r (ε : ℝ) (B : V → Bool) (target : V) (p : ℕ) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t) (r : ℝ),
      retVal P ε B target p k w r = r ^ p * retVal P ε B target p k w 1
  | 0, _, _, _ => by simp [retVal]
  | k + 1, _, w, r => by
    unfold retVal
    split_ifs
    · rw [← DeletionTree.am_avgL_smul]
      congr 1; funext ℓ
      split_ifs
      · rw [retVal_mul_r ε B target p k (ext w ℓ) (r * angWB P ε B w ℓ),
          retVal_mul_r ε B target p k (ext w ℓ) (1 * angWB P ε B w ℓ),
          mul_pow, one_mul]; ring
      · simp
      · simp
    · simp

theorem retVal_mono (ε : ℝ) (B : V → Bool) (target : V) (p : ℕ) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t) {r : ℝ}, 0 ≤ r →
      retVal P ε B target p k w r ≤ retVal P ε B target p (k + 1) w r
  | 0, _, w, r, hr => retVal_nonneg P ε B target p 1 w hr
  | k + 1, _, w, r, hr => by
    unfold retVal
    split_ifs
    · refine DeletionTree.am_avgL_mono fun ℓ => ?_
      split_ifs
      · exact retVal_mono ε B target p k (ext w ℓ) (mul_nonneg hr (angWB_nonneg P ε B w ℓ))
      · exact le_rfl
      · exact le_rfl
    · exact le_rfl

/-- Cauchy-Schwarz for `retVal`: `(retVal 1)^2 ≤ retVal 0 * retVal 2`. -/
theorem retVal_sq_le (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) (target : V) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t),
      retVal P ε B target 1 k w 1 ^ 2 ≤
        retVal P ε B target 0 k w 1 * retVal P ε B target 2 k w 1
  | 0, _, _ => by simp [retVal]
  | k + 1, _, w => by
    classical
    unfold retVal
    by_cases hw : P.live w
    · rw [if_pos hw, if_pos hw, if_pos hw]
      set a : Letter d → ℝ := fun ℓ =>
        if P.live (ext w ℓ) then Real.sqrt (retVal P ε B target 0 k (ext w ℓ) 1)
        else if failTarget P w ℓ target then 1 else 0
      set b : Letter d → ℝ := fun ℓ =>
        if P.live (ext w ℓ) then angWB P ε B w ℓ * Real.sqrt (retVal P ε B target 2 k (ext w ℓ) 1)
        else if failTarget P w ℓ target then 1 else 0
      have h1 : ∀ ℓ : Letter d,
          (if P.live (ext w ℓ) then retVal P ε B target 1 k (ext w ℓ) (1 * angWB P ε B w ℓ)
           else if failTarget P w ℓ target then (1 : ℝ) ^ 1 else 0) ≤ a ℓ * b ℓ := fun ℓ => by
        simp only [a, b]
        split_ifs
        · rw [one_mul, retVal_mul_r P ε B target 1 k (ext w ℓ) (angWB P ε B w ℓ), pow_one]
          have hih := retVal_sq_le hd ε B target k (ext w ℓ)
          have h0 := retVal_nonneg P ε B target 0 k (ext w ℓ) zero_le_one
          have h1' := retVal_nonneg P ε B target 1 k (ext w ℓ) zero_le_one
          have h2 := retVal_nonneg P ε B target 2 k (ext w ℓ) zero_le_one
          have hsq : retVal P ε B target 1 k (ext w ℓ) 1 ≤
              Real.sqrt (retVal P ε B target 0 k (ext w ℓ) 1) *
                Real.sqrt (retVal P ε B target 2 k (ext w ℓ) 1) := by
            rw [← Real.sqrt_mul h0, ← Real.sqrt_sq h1']
            exact Real.sqrt_le_sqrt hih
          have hw0 := angWB_nonneg P ε B w ℓ
          nlinarith
        · norm_num
        · norm_num
      have ha2 : ∀ ℓ : Letter d, a ℓ ^ 2 =
          if P.live (ext w ℓ) then retVal P ε B target 0 k (ext w ℓ) (1 * angWB P ε B w ℓ)
          else if failTarget P w ℓ target then (1 : ℝ) ^ 0 else 0 := fun ℓ => by
        simp only [a]; split_ifs
        · rw [Real.sq_sqrt (retVal_nonneg P ε B target 0 k (ext w ℓ) zero_le_one)]
          symm; rw [retVal_mul_r P ε B target 0 k (ext w ℓ), pow_zero, one_mul]
        · norm_num
        · norm_num
      have hb2 : ∀ ℓ : Letter d, b ℓ ^ 2 =
          if P.live (ext w ℓ) then retVal P ε B target 2 k (ext w ℓ) (1 * angWB P ε B w ℓ)
          else if failTarget P w ℓ target then (1 : ℝ) ^ 2 else 0 := fun ℓ => by
        simp only [b]; split_ifs
        · rw [one_mul, retVal_mul_r P ε B target 2 k (ext w ℓ) (angWB P ε B w ℓ), mul_pow,
            Real.sq_sqrt (retVal_nonneg P ε B target 2 k (ext w ℓ) zero_le_one)]
        · norm_num
        · norm_num
      have hLHS_nn : 0 ≤ DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) then retVal P ε B target 1 k (ext w ℓ) (1 * angWB P ε B w ℓ)
          else if failTarget P w ℓ target then (1 : ℝ) ^ 1 else 0) :=
        DeletionTree.am_avgL_nonneg fun ℓ => by
          split_ifs
          · exact retVal_nonneg P ε B target 1 k (ext w ℓ) (mul_nonneg zero_le_one (angWB_nonneg P ε B w ℓ))
          · norm_num
          · exact le_rfl
      have hCS : DeletionTree.avgL (fun ℓ => a ℓ * b ℓ) ^ 2 ≤
          DeletionTree.avgL (fun ℓ => a ℓ ^ 2) * DeletionTree.avgL (fun ℓ => b ℓ ^ 2) := by
        unfold DeletionTree.avgL
        rw [mul_pow]
        have hsum := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Letter d)) a b
        have hc : 0 ≤ (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ 2 := sq_nonneg _
        calc (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ 2 * (∑ ℓ, a ℓ * b ℓ) ^ 2
            ≤ (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ 2 * ((∑ ℓ, a ℓ ^ 2) * ∑ ℓ, b ℓ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum hc
          _ = _ := by ring
      calc _ ≤ DeletionTree.avgL (fun ℓ => a ℓ * b ℓ) ^ 2 :=
            pow_le_pow_left₀ hLHS_nn (DeletionTree.am_avgL_mono h1) 2
        _ ≤ DeletionTree.avgL (fun ℓ => a ℓ ^ 2) * DeletionTree.avgL (fun ℓ => b ℓ ^ 2) := hCS
        _ = _ := by simp_rw [ha2, hb2]
    · simp [hw]

/-- Number of letters with a given chosen slot `s` is `d!`. -/
theorem card_letter_chosen (s : Fin d) :
    ((univ : Finset (Letter d)).filter (fun ℓ => ℓ.1 ℓ.2 = s)).card = d.factorial := by
  classical
  have hbij : ((univ : Finset (Letter d)).filter (fun ℓ => ℓ.1 ℓ.2 = s)).card =
      ∑ i : Fin d, ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π => π i = s)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
  rw [hbij]
  have heach : ∀ i : Fin d,
      ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π => π i = s)).card = (d - 1).factorial := fun i => by
    -- Bijection with permutations fixing `i` (via `π ↦ Equiv.swap s (π' i)`? Even simpler:
    -- `π ↦ Equiv.swap s i * π` maps `{π | π i = s}` onto `{π | π i = i}`!)
    have hsw : ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π => π i = s)).card =
        ((univ : Finset (Equiv.Perm (Fin d))).filter (fun π => π i = i)).card := by
      refine Finset.card_bij (fun π _ => Equiv.swap s i * π) ?_ ?_ ?_
      · intro π hπ
        rw [mem_filter] at hπ ⊢
        exact ⟨mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
      · intro π₁ _ π₂ _ h; exact mul_left_cancel h
      · intro σ hσ
        refine ⟨Equiv.swap s i * σ, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp [← mul_assoc]⟩
        simp [Equiv.Perm.mul_apply, (mem_filter.1 hσ).2, Equiv.swap_apply_right]
    rw [hsw]
    -- Bijection `Perm (univ.erase i) ≃ {π | π i = i}` via `Equiv.ofBijective`
    let mkP : Equiv.Perm ((univ.erase i : Finset (Fin d)) : Type) → Equiv.Perm (Fin d) := fun σ =>
      { toFun := fun x => if h : x = i then i else (σ ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩).1
        invFun := fun x => if h : x = i then i else (σ.symm ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩).1
        left_inv := fun x => by
          dsimp only; by_cases h : x = i
          · rw [dif_pos h, dif_pos rfl, h]
          · rw [dif_neg h]
            have hne : (σ ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩).1 ≠ i := (mem_erase.1 (σ _).2).1
            rw [dif_neg hne]; simp
        right_inv := fun x => by
          dsimp only; by_cases h : x = i
          · rw [dif_pos h, dif_pos rfl, h]
          · rw [dif_neg h]
            have hne : (σ.symm ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩).1 ≠ i := (mem_erase.1 (σ.symm _).2).1
            rw [dif_neg hne]; simp }
    let fwd : Equiv.Perm ((univ.erase i : Finset (Fin d)) : Type) →
        ({π : Equiv.Perm (Fin d) | π i = i} : Finset _) :=
      fun σ => ⟨mkP σ, mem_filter.2 ⟨mem_univ _, by show (if h : i = i then i else _) = i; simp⟩⟩
    have hbij_f : Function.Bijective fwd := by
      constructor
      · intro σ₁ σ₂ heq
        have hperm : mkP σ₁ = mkP σ₂ := congrArg Subtype.val heq
        apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hne : x ≠ i := (mem_erase.1 hx).1
        have hv := congrFun (congrArg DFunLike.coe hperm) x
        change (if h : x = i then i else (σ₁ ⟨x, _⟩).1) = (if h : x = i then i else (σ₂ ⟨x, _⟩).1) at hv
        rwa [dif_neg hne, dif_neg hne] at hv
      · rintro ⟨π, hπ⟩
        have hfix : π i = i := (mem_filter.1 hπ).2
        let σ : Equiv.Perm ((univ.erase i : Finset (Fin d)) : Type) :=
          { toFun := fun ⟨x, hx⟩ => ⟨π x, mem_erase.2 ⟨fun h => (mem_erase.1 hx).1
              (π.injective (h.trans hfix.symm)), mem_univ _⟩⟩
            invFun := fun ⟨x, hx⟩ => ⟨π.symm x, mem_erase.2 ⟨fun h => (mem_erase.1 hx).1
              (by rw [← π.apply_symm_apply x, h, hfix]), mem_univ _⟩⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨x, _⟩ => by ext; simp }
        refine ⟨σ, Subtype.ext (Equiv.ext fun x => ?_)⟩
        change (if h : x = i then i else (σ ⟨x, _⟩).1) = π x
        by_cases h : x = i
        · rw [dif_pos h, h, hfix]
        · rw [dif_neg h]; rfl
    have hc := (Fintype.card_congr (Equiv.ofBijective fwd hbij_f)).symm
    rw [Fintype.card_coe, Fintype.card_perm, Fintype.card_coe,
      Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  cases d with
  | zero => exact s.elim0
  | succ d' => simp [Nat.factorial_succ]

/-- **`angHitWalk` bounded by `d * retVal`** along any live extension avoiding `target`. -/
theorem angHitWalk_le_retVal (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    (target z : V) (htS : target ∈ P.S) (hz_adj : P.G.Adj z target) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V),
      P.run w = some st → target ∉ st.R → (st.cur = z → st.pred ≠ some target) →
      angHitWalk P ε B z k st ≤ (d : ℝ) * retVal P ε B target 1 (k + 1) w 1
  | 0, _, _, _, _, _, _ => by
    simp only [angHitWalk]
    exact mul_nonneg (Nat.cast_nonneg d) (retVal_nonneg P ε B target 1 1 _ zero_le_one)
  | k + 1, _, w, st, hst, htnR, hpred_ne => by
    classical
    have hlam0 : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
    have hlam1 : ∀ v, lamB P ε B v ≤ lamc d := fun v => (lamB_bounds P hd hε0 hε1 B v).2
    have hlive : P.live w := by unfold DirectedProblem.live; rw [hst]; rfl
    have I := stateInv_of_run P hst
    unfold angHitWalk
    by_cases hcz : st.cur = z
    · rw [if_pos hcz]
      have hocc_le : Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) ≤ 1 := by
        rw [← Real.sqrt_one]
        refine Real.sqrt_le_sqrt ((occf_bounds P hd hlam0 hlam1 st.R st.cur).2.trans ?_)
        rw [div_le_one (by have := lamc_pos hd; linarith)]; linarith
      obtain ⟨s_ret, hs_ret⟩ := P.slot_cover st.cur st.pred target htS (hcz ▸ hz_adj)
        (hpred_ne hcz) I.root I.adj
      have hret_ge : (d : ℝ)⁻¹ ≤ retVal P ε B target 1 (k + 2) w 1 := by
        unfold retVal; rw [if_pos hlive]
        unfold DeletionTree.avgL
        have hsum_ge : (d.factorial : ℝ) ≤ ∑ ℓ : Letter d,
            (if P.live (ext w ℓ) then retVal P ε B target 1 (k + 1) (ext w ℓ) (1 * angWB P ε B w ℓ)
             else if failTarget P w ℓ target then (1 : ℝ) ^ 1 else 0) := by
          calc (d.factorial : ℝ) = ∑ _ℓ ∈ (univ : Finset (Letter d)).filter (fun ℓ => ℓ.1 ℓ.2 = s_ret), (1 : ℝ) := by
                rw [Finset.sum_const, card_letter_chosen s_ret, nsmul_eq_mul, mul_one]
            _ ≤ ∑ ℓ ∈ (univ : Finset (Letter d)).filter (fun ℓ => ℓ.1 ℓ.2 = s_ret),
                  (if P.live (ext w ℓ) then retVal P ε B target 1 (k + 1) (ext w ℓ) (1 * angWB P ε B w ℓ)
                   else if failTarget P w ℓ target then (1 : ℝ) ^ 1 else 0) := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                have hf : failTarget P w ℓ target := by
                  unfold failTarget; rw [hst]; exact ⟨(mem_filter.1 hℓ).2 ▸ hs_ret, htnR⟩
                rw [if_neg (failTarget_not_live P hf), if_pos hf, pow_one]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun ℓ _ _ => by
                  split_ifs
                  · exact retVal_nonneg P ε B target 1 (k + 1) (ext w ℓ)
                      (mul_nonneg zero_le_one (angWB_nonneg P ε B w ℓ))
                  · norm_num
                  · exact le_rfl
        have hc := DeletionTree.am_card_pos hd
        calc (d : ℝ)⁻¹ = ((d.factorial * d : ℕ) : ℝ)⁻¹ * (d.factorial : ℝ) := by
              push_cast; have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
              have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hc.le)
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      calc Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur) ≤ 1 := hocc_le
        _ = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd0.ne').symm
        _ ≤ (d : ℝ) * retVal P ε B target 1 (k + 2) w 1 := mul_le_mul_of_nonneg_left hret_ge hd0.le
    · rw [if_neg hcz]
      unfold retVal; rw [if_pos hlive, ← DeletionTree.am_avgL_smul]
      refine DeletionTree.am_avgL_mono fun ℓ => ?_
      have hrun_ext : P.run (ext w ℓ) = P.step st ℓ := by rw [DirectedProblem.run_ext, hst]; rfl
      cases hs : P.step st ℓ with
      | none =>
        have hnl : ¬ P.live (ext w ℓ) := by unfold DirectedProblem.live; rw [hrun_ext, hs]; simp
        rw [if_neg hnl]
        split_ifs <;> positivity
      | some st' =>
        have hl' : P.live (ext w ℓ) := by unfold DirectedProblem.live; rw [hrun_ext, hs]; rfl
        rw [if_pos hl']
        have htnR' : target ∉ st'.R := fun h => by
          obtain ⟨_, _, _, rfl⟩ := P.step_eq_some hs
          exact htnR ((erase_subset _ _) (sdiff_subset h))
        have hpred' : st'.pred ≠ some target := by
          obtain ⟨_, _, _, rfl⟩ := P.step_eq_some hs
          intro heq; exact htnR (Option.some.inj heq ▸ I.cur_mem)
        have ih := angHitWalk_le_retVal hd hε0 hε1 B target z htS hz_adj k (ext w ℓ) st'
          (hrun_ext.trans hs) htnR' (fun _ => hpred')
        have hang_eq : (d : ℝ) * Real.sqrt (SCGen.occf P.G (lamB P ε B) st.R st.cur *
            SCGen.occf P.G (lamB P ε B) st'.R st'.cur) = angWB P ε B w ℓ := by
          unfold angWB occB zwB
          rw [if_pos hl', hst, hrun_ext.trans hs]
          dsimp only
          rw [occf_eq_one_sub_vacf P hlam0, occf_eq_one_sub_vacf P hlam0]
        dsimp only
        rw [hang_eq, one_mul, retVal_mul_r P ε B target 1 (k + 1) (ext w ℓ) (angWB P ε B w ℓ), pow_one]
        have h1 := mul_le_mul_of_nonneg_left ih (angWB_nonneg P ε B w ℓ)
        linarith

/-- Row-averaged first-return probability (from `w` back to `st.cur` within `k` steps after step 1). -/
def retProb (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (k : ℕ) : ℝ :=
  match P.run w with
  | some st => DeletionTree.avgL fun ℓ => retVal P ε B st.cur 0 k (ext w ℓ) 1
  | none => 0

/-- Row-averaged first-return second moment `N_i` (`static.md:94`). -/
def retN (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (k : ℕ) : ℝ :=
  match P.run w with
  | some st => DeletionTree.avgL fun ℓ => retVal P ε B st.cur 2 k (ext w ℓ) 1
  | none => 0

theorem retN_nonneg (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (k : ℕ) :
    0 ≤ retN P ε B w k := by
  unfold retN
  cases P.run w with
  | none => exact le_rfl
  | some st => exact DeletionTree.am_avgL_nonneg fun ℓ => retVal_nonneg P ε B st.cur 2 k _ zero_le_one

theorem retProb_nonneg (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (k : ℕ) :
    0 ≤ retProb P ε B w k := by
  unfold retProb
  cases P.run w with
  | none => exact le_rfl
  | some st => exact DeletionTree.am_avgL_nonneg fun ℓ => retVal_nonneg P ε B st.cur 0 k _ zero_le_one

open Classical in
/-- Tail second moment of angular products up to any failure within `k` steps. -/
def failTail (ε : ℝ) (B : V → Bool) : ℕ → ∀ {t : ℕ}, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, _, w =>
    if P.live w then
      DeletionTree.avgL fun ℓ =>
        if P.live (ext w ℓ) then angWB P ε B w ℓ ^ 2 * failTail ε B k (ext w ℓ) else 1
    else 0

theorem failTail_nonneg (ε : ℝ) (B : V → Bool) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t), 0 ≤ failTail P ε B k w
  | 0, _, _ => le_rfl
  | k + 1, _, w => by
    unfold failTail; split_ifs
    · refine DeletionTree.am_avgL_nonneg fun ℓ => ?_
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (failTail_nonneg ε B k (ext w ℓ))
      · exact zero_le_one
    · exact le_rfl

/-- **Uniform tail second moment bound**: `failTail k w ≤ 1 / c₁` for all `k, w`. -/
theorem failTail_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool)
      (k : ℕ) {t : ℕ} (w : Word d t), failTail P ε B k w ≤ C_tail := by
  classical
  obtain ⟨c₁, hc₁, hfail⟩ := angWB_fail_deficit hd
  refine ⟨1 / c₁, by positivity, fun V _ _ P {ε} hε0 hε1 B k => ?_⟩
  induction k with
  | zero => intro t w; unfold failTail; positivity
  | succ k ih =>
    intro t w
    unfold failTail
    by_cases hw : P.live w
    · rw [if_pos hw]
      by_cases hf : FailRowP P w
      · have hdef := hfail V P hε0 hε1 B w hw hf
        have h1 : DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) then angWB P ε B w ℓ ^ 2 * failTail P ε B k (ext w ℓ) else 1) ≤
            DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2 * (1 / c₁) + 1) := by
          refine DeletionTree.am_avgL_mono fun ℓ => ?_
          split_ifs
          · have := mul_le_mul_of_nonneg_left (ih (ext w ℓ)) (sq_nonneg (angWB P ε B w ℓ))
            linarith
          · have : 0 ≤ angWB P ε B w ℓ ^ 2 * (1 / c₁) := by positivity
            linarith
        have h2 : DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2 * (1 / c₁) + 1) =
            (1 / c₁) * DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) + 1 := by
          rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd]
          have : (fun ℓ => angWB P ε B w ℓ ^ 2 * (1 / c₁)) = fun ℓ => (1 / c₁) * angWB P ε B w ℓ ^ 2 := by
            funext ℓ; ring
          rw [this, DeletionTree.am_avgL_smul]
        rw [h2] at h1
        have h3 : (1 / c₁) * DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) ≤ (1 / c₁) * (1 - c₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h4 : (1 / c₁) * (1 - c₁) + 1 = 1 / c₁ := by field_simp; ring
        linarith
      · have hall : ∀ ℓ : Letter d, P.live (ext w ℓ) := fun ℓ => by
          by_contra hnl; exact hf ⟨ℓ, hnl⟩
        have h1 : DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) then angWB P ε B w ℓ ^ 2 * failTail P ε B k (ext w ℓ) else 1) ≤
            (1 / c₁) * DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) := by
          rw [← DeletionTree.am_avgL_smul]
          refine DeletionTree.am_avgL_mono fun ℓ => ?_
          rw [if_pos (hall ℓ)]
          have := mul_le_mul_of_nonneg_left (ih (ext w ℓ)) (sq_nonneg (angWB P ε B w ℓ))
          linarith
        have hsq := angWB_sq_le_one P hd hε0 hε1 B w hw
        nlinarith [div_pos one_pos hc₁]
    · rw [if_neg hw]; positivity

/-- Summing `retVal` over any set of distinct targets `U` is at most `failTail`. -/
theorem sum_retVal_le_failTail (ε : ℝ) (B : V → Bool) (U : Finset V) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t),
      ∑ v ∈ U, retVal P ε B v 2 k w 1 ≤ failTail P ε B k w
  | 0, _, _ => by simp [retVal, failTail]
  | k + 1, _, w => by
    classical
    unfold retVal failTail
    by_cases hw : P.live w
    · rw [if_pos hw]
      simp_rw [if_pos hw]
      unfold DeletionTree.avgL
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
      by_cases hl : P.live (ext w ℓ)
      · rw [if_pos hl]
        simp_rw [if_pos hl, one_mul, retVal_mul_r P ε B _ 2 k (ext w ℓ) (angWB P ε B w ℓ)]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_retVal_le_failTail ε B U k (ext w ℓ)) (sq_nonneg _)
      · rw [if_neg hl]
        simp_rw [if_neg hl, one_pow]
        -- At most one `v ∈ U` satisfies `failTarget P w ℓ v`
        by_cases hex : ∃ v ∈ U, failTarget P w ℓ v
        · obtain ⟨v₀, hv₀, hf₀⟩ := hex
          rw [Finset.sum_eq_single v₀]
          · rw [if_pos hf₀]
          · intro v _ hne; rw [if_neg (fun hf => hne (failTarget_unique P hf hf₀))]
          · intro h; exact absurd hv₀ h
        · push Not at hex
          rw [Finset.sum_eq_zero fun v hv => if_neg (hex v hv)]
          exact zero_le_one
    · rw [if_neg hw]; simp [hw]

/-- Simple paths in `P.GS` from `u` to `target` of length `≥ lmin` staying inside `R ∪ {target}`. -/
def pathSumIn (R : Finset V) (u target : V) (lmin : ℕ) : ℝ :=
  ∑ p ∈ (univ : Finset (P.GS.Path u target)).filter
      (fun p => lmin ≤ p.1.length ∧ ∀ x ∈ p.1.support, x = target ∨ x ∈ R),
    ((d : ℝ)⁻¹) ^ p.1.length

theorem pathSumIn_nonneg (R : Finset V) (u target : V) (lmin : ℕ) :
    0 ≤ pathSumIn P R u target lmin :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _

theorem pathSumIn_mono {R₁ R₂ : Finset V} (hsub : R₁ ⊆ R₂) (u target : V) (lmin : ℕ) :
    pathSumIn P R₁ u target lmin ≤ pathSumIn P R₂ u target lmin := by
  unfold pathSumIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
  obtain ⟨-, hlen, hsup⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_univ _, hlen, fun x hx => (hsup x hx).imp_right (fun h => hsub h)⟩

theorem pathSumIn_le_greenTail (R : Finset V) (u target : V) (lmin : ℕ) :
    pathSumIn P R u target lmin ≤ Walks.greenTail P.GS d lmin u target := by
  unfold pathSumIn Walks.greenTail
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩

/-- First-return probability bounded by `pathSumIn` (length `≥ 2` when `pred = some target`,
length `≥ 1` in general). -/
theorem retVal_zero_le_pathSum (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) (target : V) (htS : target ∈ P.S) :
    ∀ (k : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V),
      P.run w = some st → target ∉ st.R →
      retVal P ε B target 0 k w 1 ≤
        pathSumIn P st.R st.cur target (if st.pred = some target then 2 else 1)
  | 0, _, _, st, _, _ => pathSumIn_nonneg P st.R st.cur target _
  | k + 1, _, w, st, hst, htnR => by
    classical
    have I := stateInv_of_run P hst
    have hlive : P.live w := by unfold DirectedProblem.live; rw [hst]; rfl
    unfold retVal; rw [if_pos hlive]
    -- Group letters `ℓ` by chosen slot `s = ℓ.1 ℓ.2`
    have havg_slot : DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) then retVal P ε B target 0 k (ext w ℓ) (1 * angWB P ε B w ℓ)
          else if failTarget P w ℓ target then (1 : ℝ) ^ 0 else 0) ≤
        (d : ℝ)⁻¹ * ∑ s : Fin d,
          match P.slots st.cur st.pred s with
          | none => 0
          | some u =>
            if u = target then (1 : ℝ)
            else if u ∈ st.R then pathSumIn P (st.R.erase st.cur) u target 1
            else 0 := by
      have hpt : ∀ ℓ : Letter d,
          (if P.live (ext w ℓ) then retVal P ε B target 0 k (ext w ℓ) (1 * angWB P ε B w ℓ)
           else if failTarget P w ℓ target then (1 : ℝ) ^ 0 else 0) ≤
          match P.slots st.cur st.pred (ℓ.1 ℓ.2) with
          | none => 0
          | some u =>
            if u = target then (1 : ℝ)
            else if u ∈ st.R then pathSumIn P (st.R.erase st.cur) u target 1
            else 0 := fun ℓ => by
        have hrun_ext : P.run (ext w ℓ) = P.step st ℓ := by rw [DirectedProblem.run_ext, hst]; rfl
        cases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with
        | none =>
          dsimp only
          have hnl : ¬ P.live (ext w ℓ) := by
            unfold DirectedProblem.live; rw [hrun_ext]; simp [DirectedProblem.step, hs]
          have hnf : ¬ failTarget P w ℓ target := by unfold failTarget; rw [hst]; dsimp only; rw [hs]; simp
          rw [if_neg hnl, if_neg hnf]
        | some u =>
          dsimp only
          by_cases hut : u = target
          · subst hut
            have hnl : ¬ P.live (ext w ℓ) := by
              unfold DirectedProblem.live; rw [hrun_ext]; simp [DirectedProblem.step, hs, htnR]
            rw [if_neg hnl, if_pos rfl]
            split_ifs <;> norm_num
          · rw [if_neg hut]
            by_cases huR : u ∈ st.R
            · rw [if_pos huR]
              have hstep : P.step st ℓ =
                  some ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, u, some st.cur⟩ := by
                simp [DirectedProblem.step, hs, huR]
              have hl' : P.live (ext w ℓ) := by unfold DirectedProblem.live; rw [hrun_ext, hstep]; rfl
              rw [if_pos hl', retVal_mul_r P ε B target 0 k (ext w ℓ), pow_zero, one_mul]
              have htnR' : target ∉ (st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2 :=
                fun h => htnR (erase_subset _ _ (sdiff_subset h))
              have ih := retVal_zero_le_pathSum hd ε B target htS k (ext w ℓ) _
                (hrun_ext.trans hstep) htnR'
              have hpred_ne : some st.cur ≠ some target := fun h => htnR (Option.some.inj h ▸ I.cur_mem)
              rw [if_neg hpred_ne] at ih
              exact ih.trans (pathSumIn_mono P sdiff_subset u target 1)
            · rw [if_neg huR]
              have hnl : ¬ P.live (ext w ℓ) := by
                unfold DirectedProblem.live; rw [hrun_ext]; simp [DirectedProblem.step, hs, huR]
              have hnf : ¬ failTarget P w ℓ target := by
                unfold failTarget; rw [hst]; dsimp only; rw [hs]; intro h; exact hut (Option.some.inj h.1)
              rw [if_neg hnl, if_neg hnf]
      refine le_trans (DeletionTree.am_avgL_mono hpt) ?_
      unfold DeletionTree.avgL
      set g : Fin d → ℝ := fun s =>
        match P.slots st.cur st.pred s with
        | none => 0
        | some u => if u = target then (1 : ℝ) else if u ∈ st.R then pathSumIn P (st.R.erase st.cur) u target 1 else 0
      have hpart : ∑ ℓ : Letter d, g (ℓ.1 ℓ.2) = (d.factorial : ℝ) * ∑ s : Fin d, g s := by
        have h1 : ∀ ℓ : Letter d, g (ℓ.1 ℓ.2) = ∑ s : Fin d, if ℓ.1 ℓ.2 = s then g s else 0 := fun ℓ => by
          rw [Finset.sum_eq_single (ℓ.1 ℓ.2)]
          · simp
          · intro s _ hs; rw [if_neg hs.symm]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, card_letter_chosen s, nsmul_eq_mul]
      rw [hpart]
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
      apply le_of_eq; push_cast; field_simp
    refine havg_slot.trans ?_
    -- Now inject each slot `s`'s paths into `pathSumIn P st.R st.cur target lmin`
    set lmin := if st.pred = some target then 2 else 1
    set allP := (univ : Finset (P.GS.Path st.cur target)).filter
        (fun p => lmin ≤ p.1.length ∧ ∀ x ∈ p.1.support, x = target ∨ x ∈ st.R)
    -- For each slot `s`, define the subset `slotP s ⊆ allP` of paths whose first step is `slots s`
    set slotP : Fin d → Finset (P.GS.Path st.cur target) := fun s =>
      match P.slots st.cur st.pred s with
      | none => ∅
      | some u => allP.filter (fun p => p.1.support[1]? = some u)
    have hdisj : Pairwise (Function.onFun Disjoint slotP) := by
      intro s₁ s₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [slotP] at hp1 hp2
      cases hs1 : P.slots st.cur st.pred s₁ <;> cases hs2 : P.slots st.cur st.pred s₂
      · simp [hs1] at hp1
      · simp [hs1] at hp1
      · simp [hs2] at hp2
      · rw [hs1] at hp1; rw [hs2] at hp2
        have e1 := (mem_filter.1 hp1).2; have e2 := (mem_filter.1 hp2).2
        have hu : _ = _ := Option.some.inj (e1.symm.trans e2)
        exact hne (P.slot_inj _ _ _ _ _ hs1 (hu ▸ hs2))
    have hsub_all : (univ : Finset (Fin d)).biUnion slotP ⊆ allP := by
      intro p hp
      obtain ⟨s, -, hps⟩ := mem_biUnion.1 hp
      simp only [slotP] at hps
      cases hs : P.slots st.cur st.pred s with
      | none => simp [hs] at hps
      | some u => rw [hs] at hps; exact (mem_filter.1 hps).1
    have hslot_le : ∀ s : Fin d,
        (d : ℝ)⁻¹ * (match P.slots st.cur st.pred s with
          | none => 0
          | some u => if u = target then (1 : ℝ)
              else if u ∈ st.R then pathSumIn P (st.R.erase st.cur) u target 1 else 0) ≤
        ∑ p ∈ slotP s, ((d : ℝ)⁻¹) ^ p.1.length := fun s => by
      cases hs : P.slots st.cur st.pred s with
      | none => simp [slotP, hs]
      | some u =>
        dsimp only
        have hadjG : P.G.Adj st.cur u := (P.slot_adj _ _ _ _ hs).1
        have hpred_u : st.pred ≠ some u := (P.slot_adj _ _ _ _ hs).2
        by_cases hut : u = target
        · subst hut
          rw [if_pos rfl, mul_one]
          have hGS : P.GS.Adj st.cur u := ⟨hadjG, I.sub I.cur_mem, htS⟩
          have hlmin : lmin = 1 := by simp [lmin, hpred_u]
          let p0 : P.GS.Path st.cur u := SimpleGraph.Path.singleton hGS
          have hp0_mem : p0 ∈ slotP s := by
            simp only [slotP, hs, allP, mem_filter, mem_univ, true_and, hlmin, p0]
            refine ⟨⟨le_rfl, fun x hx => ?_⟩, ?_⟩
            · simp only [SimpleGraph.Path.singleton, SimpleGraph.Walk.support_cons,
                SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact Or.inr I.cur_mem
              · exact Or.inl rfl
            · simp [SimpleGraph.Path.singleton]
          calc (d : ℝ)⁻¹ = ((d : ℝ)⁻¹) ^ p0.1.length := by simp [p0, SimpleGraph.Path.singleton]
            _ ≤ ∑ p ∈ slotP s, ((d : ℝ)⁻¹) ^ p.1.length :=
                Finset.single_le_sum (f := fun p : P.GS.Path st.cur u => ((d : ℝ)⁻¹) ^ p.1.length)
                  (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _) hp0_mem
        · rw [if_neg hut]
          by_cases huR : u ∈ st.R
          · rw [if_pos huR]
            have hGS : P.GS.Adj st.cur u := ⟨hadjG, I.sub I.cur_mem, I.sub huR⟩
            unfold pathSumIn
            rw [Finset.mul_sum]
            set src := (univ : Finset (P.GS.Path u target)).filter
              (fun q => 1 ≤ q.1.length ∧ ∀ x ∈ q.1.support, x = target ∨ x ∈ st.R.erase st.cur)
            have hcur_not : ∀ q ∈ src, st.cur ∉ q.1.support := fun q hq hmem => by
              rcases (mem_filter.1 hq).2.2 st.cur hmem with h | h
              · exact htnR (h ▸ I.cur_mem)
              · exact (mem_erase.1 h).1 rfl
            let fCons : ∀ q : P.GS.Path u target, st.cur ∉ q.1.support → P.GS.Path st.cur target :=
              fun q hnm => ⟨SimpleGraph.Walk.cons hGS q.1,
                SimpleGraph.Walk.IsPath.cons q.2 hnm⟩
            -- Sum over `src` via `Finset.sum_le_sum_of_ne_zero` or `Finset.sum_bij` onto `src.image`
            have hsum_eq : ∑ q ∈ src, (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ q.1.length =
                ∑ p ∈ src.attach.image (fun q => fCons q.1 (hcur_not q.1 q.2)),
                  ((d : ℝ)⁻¹) ^ p.1.length := by
              rw [Finset.sum_image]
              · rw [← Finset.sum_attach src]
                refine Finset.sum_congr rfl fun q _ => by
                  simp [fCons, pow_succ']
              · rintro ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq
                apply Subtype.ext
                have hwalk : SimpleGraph.Walk.cons hGS q₁.1 = SimpleGraph.Walk.cons hGS q₂.1 :=
                  congrArg Subtype.val heq
                exact Subtype.ext (by injection hwalk)
            rw [hsum_eq]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
              (fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
            obtain ⟨⟨q, hq⟩, -, rfl⟩ := mem_image.1 hp
            obtain ⟨-, hqlen, hqsup⟩ := mem_filter.1 hq
            simp only [slotP, hs, allP, mem_filter, mem_univ, true_and, fCons]
            refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
            · simp only [SimpleGraph.Walk.length_cons]
              have : lmin ≤ 2 := by simp [lmin]; split_ifs <;> omega
              omega
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Or.inr I.cur_mem
              · exact (hqsup x hx).imp_right (fun h => mem_of_mem_erase h)
            · simp [SimpleGraph.Walk.support_cons]
          · rw [if_neg huR, mul_zero]
            exact Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _
    rw [Finset.mul_sum]
    calc ∑ s : Fin d, (d : ℝ)⁻¹ * _
        ≤ ∑ s : Fin d, ∑ p ∈ slotP s, ((d : ℝ)⁻¹) ^ p.1.length :=
          Finset.sum_le_sum fun s _ => hslot_le s
      _ = ∑ p ∈ (univ : Finset (Fin d)).biUnion slotP, ((d : ℝ)⁻¹) ^ p.1.length :=
          (Finset.sum_biUnion (fun s₁ _ s₂ _ hne => hdisj hne)).symm
      _ ≤ ∑ p ∈ allP, ((d : ℝ)⁻¹) ^ p.1.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_all
            (fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)

/-- **First-return probability cycle bound**: `retProb w k ≤ 2 * cycleSum P.GS d st.cur`. -/
theorem retProb_le_two_cycleSum (hd : 2 ≤ d) (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t)
    {st : WalkState V} (hst : P.run w = some st) (k : ℕ) :
    retProb P ε B w k ≤ 2 * cycleSum P.GS d st.cur := by
  classical
  have I := stateInv_of_run P hst
  unfold retProb; rw [hst]
  have hpt : ∀ ℓ : Letter d, retVal P ε B st.cur 0 k (ext w ℓ) 1 ≤
      match P.slots st.cur st.pred (ℓ.1 ℓ.2) with
      | none => 0
      | some u => if u ∈ st.R then Walks.greenTail P.GS d 2 u st.cur else 0 := fun ℓ => by
    have hrun_ext : P.run (ext w ℓ) = P.step st ℓ := by rw [DirectedProblem.run_ext, hst]; rfl
    cases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with
    | none =>
      have hnl : ¬ P.live (ext w ℓ) := by
        unfold DirectedProblem.live; rw [hrun_ext]; simp [DirectedProblem.step, hs]
      cases k with
      | zero => exact le_rfl
      | succ k' => unfold retVal; rw [if_neg hnl]
    | some u =>
      dsimp only
      by_cases huR : u ∈ st.R
      · rw [if_pos huR]
        have hstep : P.step st ℓ =
            some ⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, u, some st.cur⟩ := by
          simp [DirectedProblem.step, hs, huR]
        have htnR : st.cur ∉ (st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2 := by simp
        have h1 := retVal_zero_le_pathSum P hd ε B st.cur (I.sub I.cur_mem) k (ext w ℓ) _
          (hrun_ext.trans hstep) htnR
        rw [if_pos rfl] at h1
        exact h1.trans (pathSumIn_le_greenTail P _ u st.cur 2)
      · rw [if_neg huR]
        have hnl : ¬ P.live (ext w ℓ) := by
          unfold DirectedProblem.live; rw [hrun_ext]; simp [DirectedProblem.step, hs, huR]
        cases k with
        | zero => exact le_rfl
        | succ k' => unfold retVal; rw [if_neg hnl]
  refine le_trans (DeletionTree.am_avgL_mono hpt) ?_
  unfold DeletionTree.avgL
  set g : Fin d → ℝ := fun s =>
    match P.slots st.cur st.pred s with
    | none => 0
    | some u => if u ∈ st.R then Walks.greenTail P.GS d 2 u st.cur else 0
  have hpart : ∑ ℓ : Letter d, g (ℓ.1 ℓ.2) = (d.factorial : ℝ) * ∑ s : Fin d, g s := by
    have h1 : ∀ ℓ : Letter d, g (ℓ.1 ℓ.2) = ∑ s : Fin d, if ℓ.1 ℓ.2 = s then g s else 0 := fun ℓ => by
      rw [Finset.sum_eq_single (ℓ.1 ℓ.2)]
      · simp
      · intro s _ hs; rw [if_neg hs.symm]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_letter_chosen s, nsmul_eq_mul]
  rw [hpart]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hfac : ((d.factorial * d : ℕ) : ℝ)⁻¹ * ((d.factorial : ℝ) * ∑ s : Fin d, g s) =
      ∑ s : Fin d, (d : ℝ)⁻¹ * g s := by
    rw [← Finset.mul_sum]; push_cast; field_simp
  rw [hfac]
  unfold cycleSum
  rw [show 2 * (1 / 2 * ∑ u ∈ univ.filter (P.GS.Adj st.cur), (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 u st.cur) =
      ∑ u ∈ univ.filter (P.GS.Adj st.cur), (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 u st.cur by ring]
  -- Map present slots injectively into `univ.filter (P.GS.Adj st.cur)`
  set liveSlots := (univ : Finset (Fin d)).filter
    (fun s => ∃ u ∈ st.R, P.slots st.cur st.pred s = some u)
  have hsum_live : ∑ s : Fin d, (d : ℝ)⁻¹ * g s =
      ∑ s ∈ liveSlots, (d : ℝ)⁻¹ * g s := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_).symm
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and] at hs
    simp only [g]
    cases h : P.slots st.cur st.pred s with
    | none => simp
    | some u => dsimp only; rw [if_neg (fun huR => hs u huR h), mul_zero]
  rw [hsum_live]
  -- Inject `liveSlots` into `univ.filter (P.GS.Adj st.cur)`
  let toU : Fin d → V := fun s => (P.slots st.cur st.pred s).getD st.cur
  have hinj : Set.InjOn toU (liveSlots : Set (Fin d)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨u₁, -, h1⟩ := (mem_filter.1 hs₁).2
    obtain ⟨u₂, -, h2⟩ := (mem_filter.1 hs₂).2
    simp only [toU, h1, h2, Option.getD_some] at heq
    exact P.slot_inj _ _ _ _ _ h1 (heq ▸ h2)
  have hmap : ∑ s ∈ liveSlots, (d : ℝ)⁻¹ * g s =
      ∑ u ∈ liveSlots.image toU, (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 u st.cur := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨u, huR, hsu⟩ := (mem_filter.1 hs).2
    simp [g, toU, hsu, huR]
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
    (fun _ _ _ => mul_nonneg (inv_nonneg.2 hd0.le) (Walks.greenTail_nonneg P.GS d 2 _ _))
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
  obtain ⟨v, hvR, hsv⟩ := (mem_filter.1 hs).2
  simp only [toU, hsv, Option.getD_some, mem_filter, mem_univ, true_and]
  exact ⟨(P.slot_adj _ _ _ _ hsv).1, I.sub I.cur_mem, I.sub hvR⟩

/-- **Section 3 capstone (`Y5-LOCAL`, `static.md:94`)**:
`sibB P hd ε B w ≤ C_B * √(cycleSum P.GS d st.cur * retN P ε B w (P.S.card + 2))`. -/
theorem sibB_le_sqrt_cycle_retN {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool)
      {t : ℕ} (w : Word d t) {st : WalkState V}, P.run w = some st →
        sibB P hd ε B w ≤
          C_B * Real.sqrt (cycleSum P.GS d st.cur * retN P ε B w (P.S.card + 2)) := by
  classical
  have hl := lamc_pos hd
  have hc := DeletionTree.am_card_pos hd
  set C_B : ℝ := (1 + lamc d) * (d : ℝ) * ((d.factorial * d : ℕ) : ℝ) * Real.sqrt 2
  refine ⟨C_B, by positivity, fun V _ _ P {ε} hε0 hε1 B {t} w {st} hst => ?_⟩
  have hlam0 : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hlam1 : ∀ v, lamB P ε B v ≤ lamc d := fun v => (lamB_bounds P hd hε0 hε1 B v).2
  have I := stateInv_of_run P hst
  unfold sibB; rw [hst]
  refine Finset.sup'_le _ _ fun ⟨S, a, b⟩ _ => ?_
  unfold sibPair
  cases ha : P.slots st.cur st.pred a with
  | none => exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  | some u =>
    cases hb : P.slots st.cur st.pred b with
    | none => exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    | some z =>
      dsimp only
      split_ifs with hcond
      · obtain ⟨huR, hzR, hab, haS, hbS⟩ := hcond
        set TS := (st.R.erase st.cur) \ S.biUnion (fun s => (P.slots st.cur st.pred s).toFinset) with hTS
        have hZ : ∀ R ⊆ TS, SCGen.Zf P.G (lamB P ε B) R ≠ 0 :=
          fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam0 R)).ne'
        have hu_ne : u ≠ st.cur := (P.G.ne_of_adj (P.slot_adj _ _ _ _ ha).1).symm
        have hu_nS : u ∉ S.biUnion (fun s => (P.slots st.cur st.pred s).toFinset) := by
          intro h; obtain ⟨s, hsS, hsu⟩ := mem_biUnion.1 h
          simp only [Option.mem_toFinset, Option.mem_def] at hsu
          exact haS (P.slot_inj _ _ _ _ _ hsu ha ▸ hsS)
        have huTS : u ∈ TS := mem_sdiff.2 ⟨mem_erase.2 ⟨hu_ne, huR⟩, hu_nS⟩
        have hz_ne : z ≠ st.cur := (P.G.ne_of_adj (P.slot_adj _ _ _ _ hb).1).symm
        have hz_ne_u : z ≠ u := fun h => hab (P.slot_inj _ _ _ _ _ ha (h ▸ hb))
        -- Step 1: `|log vacf(TS-u, z) - log vacf(TS, z)| ≤ (1 + λ_c) * √(occf TS u) * |opDelta TS u z|`
        have hvac1 := (SCGen.vacf_bounds (G := P.G) hlam0 hlam1 (TS.erase u) z).1
        have hvac2 := (SCGen.vacf_bounds (G := P.G) hlam0 hlam1 TS z).1
        have hlog := abs_log_sub_le (c := 1 / (1 + lamc d)) (by positivity) hvac1 hvac2
        have hdiff : SCGen.vacf P.G (lamB P ε B) (TS.erase u) z - SCGen.vacf P.G (lamB P ε B) TS z =
            SCGen.occf P.G (lamB P ε B) TS u * SCGen.opDelta P.G (lamB P ε B) TS u z := by
          have e1 := occf_eq_one_sub_vacf P hlam0 (TS.erase u) z
          have e2 := occf_eq_one_sub_vacf P hlam0 TS z
          have e3 := SCGen.occf_sub_erase (G := P.G) (lamB P ε B) huTS z hZ
          linarith
        have hocc_bd := occf_bounds P hd hlam0 hlam1 TS u
        have hocc_le1 : SCGen.occf P.G (lamB P ε B) TS u ≤ 1 :=
          hocc_bd.2.trans ((div_le_one (by linarith)).2 (by linarith))
        have hocc_le_sqrt : SCGen.occf P.G (lamB P ε B) TS u ≤
            Real.sqrt (SCGen.occf P.G (lamB P ε B) TS u) := by
          calc SCGen.occf P.G (lamB P ε B) TS u
              = Real.sqrt (SCGen.occf P.G (lamB P ε B) TS u ^ 2) := (Real.sqrt_sq hocc_bd.1).symm
            _ ≤ Real.sqrt (SCGen.occf P.G (lamB P ε B) TS u) :=
                Real.sqrt_le_sqrt (by nlinarith [hocc_bd.1])
        have hstep1 : |Real.log (SCGen.vacf P.G (lamB P ε B) (TS.erase u) z) -
            Real.log (SCGen.vacf P.G (lamB P ε B) TS z)| ≤
            (1 + lamc d) * (Real.sqrt (SCGen.occf P.G (lamB P ε B) TS u) *
              |SCGen.opDelta P.G (lamB P ε B) TS u z|) := by
          rw [hdiff, abs_mul, abs_of_nonneg hocc_bd.1, one_div, div_inv_eq_mul] at hlog
          calc _ ≤ (SCGen.occf P.G (lamB P ε B) TS u *
                |SCGen.opDelta P.G (lamB P ε B) TS u z|) * (1 + lamc d) := hlog
            _ ≤ (Real.sqrt (SCGen.occf P.G (lamB P ε B) TS u) *
                |SCGen.opDelta P.G (lamB P ε B) TS u z|) * (1 + lamc d) := by
                gcongr
            _ = _ := by ring
        -- Step 2: construct the letter `ℓ₀ = (π, ⟨S.card, hi⟩)` moving `st → st₀ = ⟨TS, u, some st.cur⟩`
        obtain ⟨hi, π, hπa, hπS⟩ := exists_perm_prior S a haS
        let ℓ₀ : Letter d := (π, ⟨S.card, hi⟩)
        have hearl_eq : P.earlier st π ⟨S.card, hi⟩ =
            S.biUnion (fun s => (P.slots st.cur st.pred s).toFinset) := by
          ext x
          simp only [P.mem_earlier, mem_biUnion, Option.mem_toFinset, Option.mem_def]
          constructor
          · rintro ⟨j, hj, hjx⟩
            exact ⟨π j, (hπS (π j)).1 (by simpa using hj), hjx⟩
          · rintro ⟨s, hsS, hsx⟩
            exact ⟨π.symm s, (hπS s).2 hsS, by simpa using hsx⟩
        have hstep0 : P.step st ℓ₀ = some ⟨TS, u, some st.cur⟩ := by
          unfold DirectedProblem.step; dsimp only [ℓ₀]
          rw [hπa, ha]; dsimp only; rw [if_pos huR, hearl_eq, ← hTS]
        have hrun0 : P.run (ext w ℓ₀) = some ⟨TS, u, some st.cur⟩ := by
          rw [DirectedProblem.run_ext, hst]; exact hstep0
        have I0 : StateInv P ⟨TS, u, some st.cur⟩ := stateInv_step P I hstep0
        have hcard0 : TS.card < P.S.card + 1 :=
          Nat.lt_succ_of_le (Finset.card_le_card I0.sub)
        have hstep2 := sqrt_occf_opDelta_le_angHitWalk P hd hε0 hε1 B z (P.S.card + 1)
          ⟨TS, u, some st.cur⟩ I0 hcard0
        have hstep3 := angHitWalk_le_retVal P hd hε0 hε1 B st.cur z (I.sub I.cur_mem)
          (P.slot_adj _ _ _ _ hb).1.symm (P.S.card + 1) (ext w ℓ₀) ⟨TS, u, some st.cur⟩
          hrun0 (by simp [hTS]) (fun h => absurd h hz_ne_u.symm)
        -- Step 3: relate `retVal ... (ext w ℓ₀) 1` to `avgL` and apply Cauchy-Schwarz
        have havg_ge : retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ₀) 1 ≤
            ((d.factorial * d : ℕ) : ℝ) *
              DeletionTree.avgL (fun ℓ => retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) 1) := by
          unfold DeletionTree.avgL
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          exact Finset.single_le_sum (fun ℓ _ => retVal_nonneg P ε B st.cur 1 _ _ zero_le_one)
            (mem_univ ℓ₀)
        have hCS_avg : DeletionTree.avgL (fun ℓ => retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) 1) ≤
            Real.sqrt (retProb P ε B w (P.S.card + 2) * retN P ε B w (P.S.card + 2)) := by
          have hnn : 0 ≤ DeletionTree.avgL (fun ℓ => retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) 1) :=
            DeletionTree.am_avgL_nonneg fun ℓ => retVal_nonneg P ε B st.cur 1 _ _ zero_le_one
          rw [← Real.sqrt_sq hnn]
          refine Real.sqrt_le_sqrt ?_
          unfold retProb retN; rw [hst]
          set f0 : Letter d → ℝ := fun ℓ => Real.sqrt (retVal P ε B st.cur 0 (P.S.card + 2) (ext w ℓ) 1)
          set f2 : Letter d → ℝ := fun ℓ => Real.sqrt (retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1)
          have hpt : ∀ ℓ : Letter d,
              retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) 1 ≤ f0 ℓ * f2 ℓ := fun ℓ => by
            have h0 := retVal_nonneg P ε B st.cur 0 (P.S.card + 2) (ext w ℓ) zero_le_one
            have h1 := retVal_nonneg P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) zero_le_one
            rw [← Real.sqrt_mul h0, ← Real.sqrt_sq h1]
            exact Real.sqrt_le_sqrt (retVal_sq_le P hd ε B st.cur (P.S.card + 2) (ext w ℓ))
          have hsq0 : ∀ ℓ, f0 ℓ ^ 2 = retVal P ε B st.cur 0 (P.S.card + 2) (ext w ℓ) 1 :=
            fun ℓ => Real.sq_sqrt (retVal_nonneg P ε B st.cur 0 _ _ zero_le_one)
          have hsq2 : ∀ ℓ, f2 ℓ ^ 2 = retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1 :=
            fun ℓ => Real.sq_sqrt (retVal_nonneg P ε B st.cur 2 _ _ zero_le_one)
          calc DeletionTree.avgL (fun ℓ => retVal P ε B st.cur 1 (P.S.card + 2) (ext w ℓ) 1) ^ 2
              ≤ DeletionTree.avgL (fun ℓ => f0 ℓ * f2 ℓ) ^ 2 :=
                pow_le_pow_left₀ hnn (DeletionTree.am_avgL_mono hpt) 2
            _ ≤ DeletionTree.avgL (fun ℓ => f0 ℓ ^ 2) * DeletionTree.avgL (fun ℓ => f2 ℓ ^ 2) := by
                unfold DeletionTree.avgL; rw [mul_pow]
                have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Letter d)) f0 f2
                calc (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ 2 * (∑ ℓ, f0 ℓ * f2 ℓ) ^ 2
                    ≤ (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ 2 * ((∑ ℓ, f0 ℓ ^ 2) * ∑ ℓ, f2 ℓ ^ 2) :=
                      mul_le_mul_of_nonneg_left this (sq_nonneg _)
                  _ = _ := by ring
            _ = _ := by simp_rw [hsq0, hsq2]
        have hcyc := retProb_le_two_cycleSum P hd ε B w hst (P.S.card + 2)
        have hsqrt_cyc : Real.sqrt (retProb P ε B w (P.S.card + 2) * retN P ε B w (P.S.card + 2)) ≤
            Real.sqrt 2 * Real.sqrt (cycleSum P.GS d st.cur * retN P ε B w (P.S.card + 2)) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          refine Real.sqrt_le_sqrt ?_
          have hN0 := retN_nonneg P ε B w (P.S.card + 2)
          nlinarith
        have h123 : |Real.log (SCGen.vacf P.G (lamB P ε B) (TS.erase u) z) -
            Real.log (SCGen.vacf P.G (lamB P ε B) TS z)| ≤
            (1 + lamc d) * ((d : ℝ) * (((d.factorial * d : ℕ) : ℝ) *
              (Real.sqrt 2 * Real.sqrt (cycleSum P.GS d st.cur * retN P ε B w (P.S.card + 2))))) := by
          refine hstep1.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (hstep2.trans hstep3).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          exact havg_ge.trans (mul_le_mul_of_nonneg_left (hCS_avg.trans hsqrt_cyc) hc.le)
        calc _ ≤ _ := h123
          _ = C_B * Real.sqrt (cycleSum P.GS d st.cur * retN P ε B w (P.S.card + 2)) := by
              simp only [C_B]; ring
      · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

end Y5Local

/-! ## Section 4 (`Y5-MAIN`): block decomposition, Khas'minskii restart, and `(Y5)` -/

section Y5Main

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- Block accumulator `(acc, blk)`: advances block whenever accumulated `rowCostB` reaches `1`. -/
def accBlk (ε : ℝ) (B : V → Bool) (l : ℕ) : ∀ {t : ℕ}, Word d t → ℝ × ℕ
  | 0, _ => (0, 0)
  | t + 1, w =>
    let ab := accBlk ε B l (Fin.tail w)
    if P.live (Fin.tail w) then
      if 1 ≤ ab.1 + rowCostB P ε B l t (Fin.tail w) then (0, ab.2 + 1)
      else (ab.1 + rowCostB P ε B l t (Fin.tail w), ab.2)
    else ab

def accB (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} (w : Word d t) : ℝ := (accBlk P ε B l w).1
def blkB (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} (w : Word d t) : ℕ := (accBlk P ε B l w).2

open Classical in
theorem accBlk_ext (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    accBlk P ε B l (ext w ℓ) =
      if P.live w then
        if 1 ≤ accB P ε B l w + rowCostB P ε B l t w then (0, blkB P ε B l w + 1)
        else (accB P ε B l w + rowCostB P ε B l t w, blkB P ε B l w)
      else accBlk P ε B l w := by
  change (if P.live (Fin.tail (ext w ℓ)) then
      if 1 ≤ (accBlk P ε B l (Fin.tail (ext w ℓ))).1 + rowCostB P ε B l t (Fin.tail (ext w ℓ)) then
        (0, (accBlk P ε B l (Fin.tail (ext w ℓ))).2 + 1)
      else ((accBlk P ε B l (Fin.tail (ext w ℓ))).1 + rowCostB P ε B l t (Fin.tail (ext w ℓ)),
        (accBlk P ε B l (Fin.tail (ext w ℓ))).2)
    else accBlk P ε B l (Fin.tail (ext w ℓ))) = _
  simp only [s1_ext_tail, accB, blkB]
  by_cases h1 : P.live w
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 1 ≤ (accBlk P ε B l w).1 + rowCostB P ε B l t w <;> simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

theorem rowCostB_le_two (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) (l : ℕ)
    {t : ℕ} (w : Word d t) : rowCostB P ε B l t w ≤ 2 := by
  classical
  unfold rowCostB
  cases P.run w with
  | none => norm_num
  | some st =>
    dsimp only
    have ht := repRate_bounds P hd hε0 st.cur
    split_ifs <;> linarith

theorem accB_bounds (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (B : V → Bool) (l : ℕ) :
    ∀ {t : ℕ} (w : Word d t), 0 ≤ accB P ε B l w ∧ accB P ε B l w < 1
  | 0, _ => by simp [accB, accBlk]
  | t + 1, w => by
    classical
    have ih := accB_bounds hd hε0 B l (Fin.tail w)
    have hc := rowCostB_nonneg P hd hε0 B l (Fin.tail w)
    unfold accB; simp only [accBlk]
    by_cases hl : P.live (Fin.tail w)
    · rw [if_pos hl]
      by_cases h1 : 1 ≤ (accBlk P ε B l (Fin.tail w)).1 + rowCostB P ε B l t (Fin.tail w)
      · rw [if_pos h1]; exact ⟨le_rfl, zero_lt_one⟩
      · rw [if_neg h1]; exact ⟨add_nonneg ih.1 hc, lt_of_not_ge h1⟩
    · rw [if_neg hl]; exact ih

theorem blkB_ext_bounds (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    blkB P ε B l w ≤ blkB P ε B l (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) ≤ blkB P ε B l w + 1 := by
  classical
  unfold blkB; rw [accBlk_ext]
  by_cases hl : P.live w
  · rw [if_pos hl]; split_ifs <;> simp [blkB]
  · rw [if_neg hl]; exact ⟨le_rfl, Nat.le_succ _⟩

theorem blkB_le_cumSum_rowCostB (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (B : V → Bool) (l : ℕ) :
    ∀ {t : ℕ} (w : Word d t),
      (blkB P ε B l w : ℝ) + accB P ε B l w ≤ cumSum P.liveP (rowCostB P ε B l) t w
  | 0, _ => by simp [blkB, accB, accBlk, cumSum]
  | t + 1, w => by
    classical
    have ih := blkB_le_cumSum_rowCostB hd hε0 B l (Fin.tail w)
    have ha := accB_bounds P hd hε0 B l (Fin.tail w)
    have hstep : cumSum P.liveP (rowCostB P ε B l) (t + 1) w =
        cumSum P.liveP (rowCostB P ε B l) t (Fin.tail w) +
          if P.live (Fin.tail w) then rowCostB P ε B l t (Fin.tail w) else 0 := rfl
    rw [hstep]
    unfold blkB accB at ih ha ⊢
    simp only [accBlk]
    by_cases hl : P.live (Fin.tail w)
    · rw [if_pos hl, if_pos hl]
      by_cases h1 : 1 ≤ (accBlk P ε B l (Fin.tail w)).1 + rowCostB P ε B l t (Fin.tail w)
      · rw [if_pos h1]; push_cast; linarith
      · rw [if_neg h1]; linarith
    · rw [if_neg hl, if_neg hl, add_zero]; exact ih

/-- Prefix-closed liveness predicate for staying in blocks `≤ b`. -/
def liveBlk (ε : ℝ) (B : V → Bool) (l b : ℕ) : LiveP d := fun _ w => P.live w ∧ blkB P ε B l w ≤ b

theorem liveBlk_closed (ε : ℝ) (B : V → Bool) (l b : ℕ) (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    liveBlk P ε B l b (t + 1) (ext w ℓ) → liveBlk P ε B l b t w := fun ⟨hl, hb⟩ =>
  ⟨P.live_of_ext w ℓ hl, (blkB_ext_bounds P ε B l w ℓ).1.trans hb⟩

open Classical in
/-- Row `retN` restricted to block `b`. -/
def aBlk (ε : ℝ) (B : V → Bool) (l b : ℕ) : Fn d := fun _ w =>
  if blkB P ε B l w = b then retN P ε B w (P.S.card + 2) else 0

theorem aBlk_nonneg (ε : ℝ) (B : V → Bool) (l b : ℕ) (t : ℕ) (w : Word d t) :
    0 ≤ aBlk P ε B l b t w := by
  classical
  unfold aBlk; split_ifs
  · exact retN_nonneg P ε B w _
  · exact le_rfl

/-- **Uniform inside-block bound on `remSum (liveBlk b) (aBlk b)`**: depends ONLY on `d`! -/
theorem unifRem_aBlk {d : ℕ} (hd : 2 ≤ d) :
    ∃ K_N : ℝ, 0 < K_N ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {l : ℕ}, 1 ≤ l →
      ∀ (b k t : ℕ) (w : Word d t), remSum (liveBlk P ε B l b) (aBlk P ε B l b) k t w ≤ K_N := by
  classical
  obtain ⟨C_mean, hCm, hmean⟩ := angWB_mean_deficit hd
  obtain ⟨c₁, hc₁, hfail⟩ := angWB_fail_deficit hd
  obtain ⟨K₂, CΦ, hK₂, hCΦ, hvar⟩ := angWB_row_var hd
  obtain ⟨C_tail, hCt, htail⟩ := failTail_le hd
  set Ct : ℝ := max (1 / c₁) C_tail
  have hCt_pos : 0 < Ct := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCt1 : 1 / c₁ ≤ Ct := le_max_left _ _
  have hCt2 : C_tail ≤ Ct := le_max_right _ _
  set r₀ : ℝ := max 1 (4 * C_mean)
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_ge : 4 * C_mean ≤ r₀ := le_max_right _ _
  set BΦ : ℝ := (am_A0 d + am_y0 d) ^ 2
  have hBΦ_nn : 0 ≤ BΦ := sq_nonneg _
  set M₁ : ℝ := r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 2 * Ct
  have hM₁_nn : 0 ≤ M₁ := by positivity
  set cA : ℝ := 2 * Ct
  set cB : ℝ := 2 * Ct * r₀ ^ 2 * K₂
  set cC : ℝ := 2 * Ct * r₀ ^ 2 * K₂ * CΦ
  have hcA_nn : 0 ≤ cA := by positivity
  have hcB_nn : 0 ≤ cB := by positivity
  have hcC_nn : 0 ≤ cC := by positivity
  set K_N : ℝ := cB * BΦ + cC * 3 + M₁
  have hKN_pos : 0 < K_N := by positivity
  refine ⟨K_N, hKN_pos, fun V _ _ P {ε} hε0 hε1 B {l} hl1 b => ?_⟩
  let Pot : ∀ {t : ℕ}, Word d t → ℝ → ℝ := fun w R =>
    cA * (R - 1) ^ 2
      + cB * (BΦ - am_Phi d (zwB P ε B w))
      + cC * (3 - accB P ε B l w)
      + M₁
  have hPot_ge_tail : ∀ {t : ℕ} (w : Word d t) (R : ℝ), Ct * R ^ 2 ≤ Pot w R := fun w R => by
    have h1 : 0 ≤ BΦ - am_Phi d (zwB P ε B w) := by
      linarith [DeletionTree.am_Phi_le hd (zwB_bounds P hd hε0 hε1 B w).1]
    have h2 : 0 ≤ 3 - accB P ε B l w := by linarith [(accB_bounds P hd hε0 B l w).2]
    have hR2 : R ^ 2 ≤ 2 * (R - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (R - 2)]
    have hM : 2 * Ct ≤ M₁ := by
      have : 0 ≤ r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by positivity
      linarith
    have hT1 : 0 ≤ cB * (BΦ - am_Phi d (zwB P ε B w)) := mul_nonneg hcB_nn h1
    have hT2 : 0 ≤ cC * (3 - accB P ε B l w) := mul_nonneg hcC_nn h2
    show Ct * R ^ 2 ≤ cA * (R - 1) ^ 2 + cB * (BΦ - am_Phi d (zwB P ε B w)) +
      cC * (3 - accB P ε B l w) + M₁
    have : cA = 2 * Ct := rfl
    nlinarith
  have hPot_one_le : ∀ {t : ℕ} (w : Word d t), Pot w 1 ≤ K_N := fun w => by
    have hPhi0 : 0 ≤ am_Phi d (zwB P ε B w) := sq_nonneg _
    have hacc0 : 0 ≤ accB P ε B l w := (accB_bounds P hd hε0 B l w).1
    have hA : BΦ - am_Phi d (zwB P ε B w) ≤ BΦ := by linarith
    have hB : 3 - accB P ε B l w ≤ 3 := by linarith
    show cA * (1 - 1) ^ 2 + cB * (BΦ - am_Phi d (zwB P ε B w)) +
      cC * (3 - accB P ε B l w) + M₁ ≤ cB * BΦ + cC * 3 + M₁
    nlinarith
  -- Step 1: One-step potential inequality at any live `w` with `blkB w = b` and `R ≥ 1`
  have hstep_pot : ∀ {t : ℕ} (w : Word d t) (R : ℝ), P.live w → blkB P ε B l w = b → 1 ≤ R →
      (if FailRowP P w then R ^ 2 else 0) +
        DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then
            Pot (ext w ℓ) (max 1 (R * angWB P ε B w ℓ))
          else if P.live (ext w ℓ) then
            Ct * (max 1 (R * angWB P ε B w ℓ)) ^ 2
          else 0) ≤ Pot w R := fun w R hw hblk hR => by
    set R' : Letter d → ℝ := fun ℓ => max 1 (R * angWB P ε B w ℓ)
    -- (1) `rowCostB` potential `3 - accB`
    have h1 : rowCostB P ε B l _ w +
        DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0) ≤
        3 - accB P ε B l w := by
      have hpt : ∀ ℓ : Letter d,
          rowCostB P ε B l _ w +
            (if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0) ≤
          3 - accB P ε B l w := fun ℓ => by
        have hab := accB_bounds P hd hε0 B l w
        have hrc := rowCostB_le_two P hd hε0 hε1 B l w
        have he := accBlk_ext P ε B l w ℓ
        rw [if_pos hw] at he
        by_cases h1c : 1 ≤ accB P ε B l w + rowCostB P ε B l _ w
        · rw [if_pos h1c] at he
          have hb1 : blkB P ε B l (ext w ℓ) = b + 1 := by unfold blkB; rw [he, hblk]
          rw [if_neg (fun h => by omega)]
          linarith
        · rw [if_neg h1c] at he
          have ha1 : accB P ε B l (ext w ℓ) = accB P ε B l w + rowCostB P ε B l _ w := by
            unfold accB at *; rw [he]
          split_ifs
          · rw [ha1]; linarith only [hab.1, hab.2, hrc]
          · linarith only [hab.1, hab.2, hrc]
      have := DeletionTree.am_avgL_mono hpt
      rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd, DeletionTree.am_avgL_const hd] at this
      exact this
    -- (2) `angWB` variance + angular potential `BΦ - am_Phi`
    have h2 : DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) - DeletionTree.avgL (angWB P ε B w) ^ 2 +
        K₂ * DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0) ≤
        K₂ * (BΦ - am_Phi d (zwB P ε B w)) + K₂ * CΦ * rowCostB P ε B l _ w := by
      have hv := hvar V P hε0 hε1 B hl1 w hw
      have hmono : DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0) ≤
          DeletionTree.avgL (fun ℓ => BΦ - am_Phi d (zcB P ε B w ℓ.1 ℓ.2)) := by
        refine DeletionTree.am_avgL_mono fun ℓ => ?_
        have hzc : zcB P ε B w ℓ.1 ℓ.2 = if P.live (ext w ℓ) then zwB P ε B (ext w ℓ) else 1 := rfl
        have hbd : 0 ≤ BΦ - am_Phi d (zcB P ε B w ℓ.1 ℓ.2) := by
          linarith [DeletionTree.am_Phi_le hd (zcB_bounds P hd hε0 hε1 B w ℓ.1 ℓ.2).1]
        split_ifs with h
        · rw [hzc, if_pos h.1]
        · exact hbd
      rw [DeletionTree.am_avgL_sub, DeletionTree.am_avgL_const hd] at hmono
      nlinarith
    -- (3) `am_drift` for `R`
    have h3 := DeletionTree.am_drift hd (angWB P ε B w) (angWB_nonneg P ε B w) C_mean r₀ R
      hr₀_ge hR (hmean V P hε0 hε1 B w hw) (angWB_sq_le_one P hd hε0 hε1 B w hw)
    -- (4) failure mass `1`
    have h4 : DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then (1 : ℝ) else 0) +
        (if FailRowP P w then ((d.factorial * d : ℕ) : ℝ)⁻¹ else 0) ≤ 1 := by
      have hc := DeletionTree.am_card_pos hd
      by_cases hf : FailRowP P w
      · obtain ⟨ℓ₀, hℓ₀⟩ := hf
        rw [if_pos ⟨ℓ₀, hℓ₀⟩]
        have hs : ∑ ℓ : Letter d, (if P.live (ext w ℓ) then (1 : ℝ) else 0) ≤
            ((d.factorial * d : ℕ) : ℝ) - 1 := by
          have hsub : 1 ≤ ∑ ℓ : Letter d, (1 - if P.live (ext w ℓ) then (1 : ℝ) else 0) := by
            have := Finset.single_le_sum (f := fun ℓ => 1 - if P.live (ext w ℓ) then (1 : ℝ) else 0)
              (fun ℓ _ => by split_ifs <;> norm_num) (mem_univ ℓ₀)
            simp only [if_neg hℓ₀, sub_zero] at this; exact this
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            DeletionTree.am_card_letter] at hsub
          linarith
        unfold DeletionTree.avgL
        have := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
        have e : ((d.factorial * d : ℕ) : ℝ)⁻¹ * (((d.factorial * d : ℕ) : ℝ) - 1) +
            ((d.factorial * d : ℕ) : ℝ)⁻¹ = 1 := by field_simp; ring
        linarith
      · rw [if_neg hf, add_zero]
        exact (DeletionTree.am_avgL_mono fun ℓ => by split_ifs <;> norm_num).trans
          (le_of_eq (DeletionTree.am_avgL_const hd 1))
    -- (5) Failure row `R^2` paid by `cA * gain + M₁ / (d! d)`
    have hfail_pay : (if FailRowP P w then R ^ 2 else 0) ≤
        cA * (if r₀ ≤ R then R ^ 2 * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) / 2 else 0) +
          M₁ * (if FailRowP P w then ((d.factorial * d : ℕ) : ℝ)⁻¹ else 0) := by
      have hc := DeletionTree.am_card_pos hd
      have hD0 : 0 ≤ 1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) := by
        linarith [angWB_sq_le_one P hd hε0 hε1 B w hw]
      by_cases hf : FailRowP P w
      · rw [if_pos hf, if_pos hf]
        have hM1_ge : r₀ ^ 2 ≤ M₁ * ((d.factorial * d : ℕ) : ℝ)⁻¹ := by
          have : M₁ * ((d.factorial * d : ℕ) : ℝ)⁻¹ = r₀ ^ 2 + 2 * Ct * ((d.factorial * d : ℕ) : ℝ)⁻¹ := by
            simp only [M₁]; field_simp
          rw [this]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Ct) (inv_nonneg.2 hc.le)]
        by_cases hRr : r₀ ≤ R
        · rw [if_pos hRr]
          have hdef := hfail V P hε0 hε1 B w hw hf
          have h1c : 1 ≤ Ct * c₁ := by
            have := mul_le_mul_of_nonneg_right hCt1 hc₁.le
            rwa [one_div_mul_cancel hc₁.ne'] at this
          have hR_pay : R ^ 2 ≤ cA * (R ^ 2 * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) / 2) := by
            have : cA * (R ^ 2 * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) / 2) =
                R ^ 2 * (Ct * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2))) := by
              simp only [cA]; ring
            rw [this]
            have hge1 : 1 ≤ Ct * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) :=
              h1c.trans (mul_le_mul_of_nonneg_left hdef hCt_pos.le)
            have hmul := mul_le_mul_of_nonneg_left hge1 (sq_nonneg R)
            linarith only [hmul]
          exact hR_pay.trans (le_add_of_nonneg_right (mul_nonneg hM₁_nn (inv_nonneg.2 hc.le)))
        · rw [if_neg hRr, mul_zero, zero_add]
          have hlt : R < r₀ := lt_of_not_ge hRr
          exact (by nlinarith only [hR, hlt] : R ^ 2 ≤ r₀ ^ 2).trans hM1_ge
      · rw [if_neg hf, if_neg hf, mul_zero, add_zero]
        by_cases hRr : r₀ ≤ R
        · rw [if_pos hRr]; positivity
        · rw [if_neg hRr, mul_zero]
    -- (6) Pointwise bound on `Exit(ℓ)` in terms of the 4 averaged terms
    have hexit_le : DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then Pot (ext w ℓ) (R' ℓ)
          else if P.live (ext w ℓ) then Ct * R' ℓ ^ 2
          else 0) ≤
        cA * DeletionTree.avgL (fun ℓ => (R' ℓ - 1) ^ 2)
        + cB * DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0)
        + cC * DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0)
        + M₁ * DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then (1 : ℝ) else 0) := by
      have hlin : cA * DeletionTree.avgL (fun ℓ => (R' ℓ - 1) ^ 2)
          + cB * DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0)
          + cC * DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0)
          + M₁ * DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then (1 : ℝ) else 0) =
          DeletionTree.avgL (fun ℓ =>
            cA * (R' ℓ - 1) ^ 2
            + cB * (if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0)
            + cC * (if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0)
            + M₁ * (if P.live (ext w ℓ) then (1 : ℝ) else 0)) := by
        simp only [DeletionTree.am_avgL_add, DeletionTree.am_avgL_smul]
      rw [hlin]
      refine DeletionTree.am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w ℓ)
      · by_cases hb' : blkB P ε B l (ext w ℓ) = b
        · rw [if_pos ⟨hl, hb'⟩, if_pos ⟨hl, hb'⟩, if_pos ⟨hl, hb'⟩, if_pos hl, mul_one]
        · rw [if_neg (fun h => hb' h.2), if_pos hl, if_neg (fun h => hb' h.2),
            if_neg (fun h => hb' h.2), if_pos hl, mul_zero, add_zero, mul_zero, add_zero, mul_one]
          have hR2 : R' ℓ ^ 2 ≤ 2 * (R' ℓ - 1) ^ 2 + 2 := by nlinarith only [sq_nonneg (R' ℓ - 2)]
          have hM : 2 * Ct ≤ M₁ := by
            have : 0 ≤ r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ) := by positivity
            linarith only [this, show M₁ = r₀ ^ 2 * ((d.factorial * d : ℕ) : ℝ) + 2 * Ct from rfl]
          have hcA_eq : cA = 2 * Ct := rfl
          rw [hcA_eq]; nlinarith only [hR2, hM, hCt_pos]
      · rw [if_neg (fun h => hl h.1), if_neg hl, if_neg (fun h => hl h.1),
          if_neg (fun h => hl h.1), if_neg hl, mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero]
        exact mul_nonneg hcA_nn (sq_nonneg _)
    -- Combine (1), (2), (3), (4), (5), (6) with short linear algebra!
    have hc1 := mul_le_mul_of_nonneg_left h1 hcC_nn
    have hc2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hcA_nn (sq_nonneg r₀))
    have hc3 := mul_le_mul_of_nonneg_left h3 hcA_nn
    have hc4 := mul_le_mul_of_nonneg_left h4 hM₁_nn
    have heB : cA * r₀ ^ 2 * K₂ = cB := by simp only [cA, cB]
    have heC : cA * r₀ ^ 2 * (K₂ * CΦ) = cC := by simp only [cA, cC]; ring
    have hc2' : cA * r₀ ^ 2 * (DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) -
          DeletionTree.avgL (angWB P ε B w) ^ 2) +
        cB * DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0) ≤
        cB * (BΦ - am_Phi d (zwB P ε B w)) + cC * rowCostB P ε B l _ w := by
      have : cA * r₀ ^ 2 * (DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) -
            DeletionTree.avgL (angWB P ε B w) ^ 2 +
          K₂ * DeletionTree.avgL (fun ℓ =>
            if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then BΦ - am_Phi d (zwB P ε B (ext w ℓ)) else 0)) ≤
          cA * r₀ ^ 2 * (K₂ * (BΦ - am_Phi d (zwB P ε B w)) + K₂ * CΦ * rowCostB P ε B l _ w) := hc2
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, heB, ← mul_assoc, heC] at this
      exact this
    have hc1' : cC * rowCostB P ε B l _ w +
        cC * DeletionTree.avgL (fun ℓ =>
          if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then 3 - accB P ε B l (ext w ℓ) else 0) ≤
        cC * (3 - accB P ε B l w) := by rwa [mul_add] at hc1
    have hc3' : cA * DeletionTree.avgL (fun ℓ => (R' ℓ - 1) ^ 2) +
        cA * (if r₀ ≤ R then R ^ 2 * (1 - DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2)) / 2 else 0) ≤
        cA * (R - 1) ^ 2 +
        cA * r₀ ^ 2 * (DeletionTree.avgL (fun ℓ => angWB P ε B w ℓ ^ 2) -
          DeletionTree.avgL (angWB P ε B w) ^ 2) := by
      rw [mul_add, mul_add, ← mul_assoc] at hc3; exact hc3
    have hc4' : M₁ * DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then (1 : ℝ) else 0) +
        M₁ * (if FailRowP P w then ((d.factorial * d : ℕ) : ℝ)⁻¹ else 0) ≤ M₁ := by
      rwa [mul_add, mul_one] at hc4
    show (if FailRowP P w then R ^ 2 else 0) + _ ≤
      cA * (R - 1) ^ 2 + cB * (BΦ - am_Phi d (zwB P ε B w)) + cC * (3 - accB P ε B l w) + M₁
    linarith only [hfail_pay, hexit_le, hc1', hc2', hc3', hc4']
  -- Step 2: Induction on `k` for `remSum + R^2 * ∑ v ∈ U, retVal ≤ Pot w R` inside block `b`
  have hinBlk : ∀ (k t : ℕ) (w : Word d t) (U : Finset V) (R : ℝ),
      P.live w → blkB P ε B l w = b → 1 ≤ R →
      (∀ st, P.run w = some st → Disjoint U st.R) →
      remSum (liveBlk P ε B l b) (aBlk P ε B l b) k t w +
        R ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 ≤ Pot w R := by
    intro k
    induction k with
    | zero =>
      intro t w U R _ _ _ _
      simp only [remSum, zero_add]
      have h1 := sum_retVal_le_failTail P ε B U (P.S.card + 2) w
      have h2 := (htail V P hε0 hε1 B (P.S.card + 2) w).trans hCt2
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg R)
      exact (h3.trans (by rw [mul_comm])).trans (hPot_ge_tail w R)
    | succ k ih =>
      intro t w U R hw hblk hR hdis
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
      have hdis_st := hdis st hst
      have I := stateInv_of_run P hst
      have hcur_notU : st.cur ∉ U := fun h => Finset.disjoint_left.1 hdis_st h I.cur_mem
      have hlb : liveBlk P ε B l b t w := ⟨hw, le_of_eq hblk⟩
      -- Expand `remSum (k+1)` and `retN + R^2 * ∑ v ∈ U, retVal`
      have hrem : remSum (liveBlk P ε B l b) (aBlk P ε B l b) (k + 1) t w =
          retN P ε B w (P.S.card + 2) +
            DeletionTree.avgL (fun ℓ => remSum (liveBlk P ε B l b) (aBlk P ε B l b) k (t + 1) (ext w ℓ)) := by
        simp only [remSum, if_pos hlb, aBlk, if_pos hblk]
      have hret_step : retN P ε B w (P.S.card + 2) +
          R ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 ≤
          (if FailRowP P w then R ^ 2 else 0) +
            DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) then
                (max 1 (R * angWB P ε B w ℓ)) ^ 2 *
                  ∑ v ∈ insert st.cur U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1
              else 0) := by
        unfold retN; rw [hst]
        -- Expand `retVal P ε B v 2 (P.S.card + 2) w 1` one step for each `v ∈ U`
        have hexpU : R ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 =
            DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) then
                (R * angWB P ε B w ℓ) ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 1) (ext w ℓ) 1
              else R ^ 2 * ∑ v ∈ U, if failTarget P w ℓ v then (1 : ℝ) else 0) := by
          have h1 : ∀ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 =
              DeletionTree.avgL (fun ℓ =>
                if P.live (ext w ℓ) then
                  angWB P ε B w ℓ ^ 2 * retVal P ε B v 2 (P.S.card + 1) (ext w ℓ) 1
                else if failTarget P w ℓ v then (1 : ℝ) else 0) := fun v _ => by
            show (if P.live w then DeletionTree.avgL _ else 0) = _
            rw [if_pos hw]; congr 1; funext ℓ
            split_ifs
            · rw [one_mul, retVal_mul_r P ε B v 2 (P.S.card + 1) (ext w ℓ) (angWB P ε B w ℓ)]
            · norm_num
            · rfl
          rw [Finset.sum_congr rfl h1]
          unfold DeletionTree.avgL
          rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum]
          by_cases hl : P.live (ext w ℓ)
          · simp only [hl, ↓reduceIte, ← Finset.mul_sum]; ring
          · simp only [hl, ↓reduceIte, ← Finset.mul_sum]
        rw [hexpU, ← DeletionTree.am_avgL_add]
        have hfail_pt : ∀ ℓ : Letter d,
            retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1 +
              (if P.live (ext w ℓ) then
                (R * angWB P ε B w ℓ) ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 1) (ext w ℓ) 1
              else R ^ 2 * ∑ v ∈ U, if failTarget P w ℓ v then (1 : ℝ) else 0) ≤
            (if FailRowP P w then R ^ 2 else 0) +
              (if P.live (ext w ℓ) then
                (max 1 (R * angWB P ε B w ℓ)) ^ 2 *
                  ∑ v ∈ insert st.cur U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1
              else 0) := fun ℓ => by
          by_cases hl : P.live (ext w ℓ)
          · rw [if_pos hl, if_pos hl, Finset.sum_insert hcur_notU, mul_add]
            have h1_le : 1 ≤ (max 1 (R * angWB P ε B w ℓ)) ^ 2 := by
              have := le_max_left (1 : ℝ) (R * angWB P ε B w ℓ); nlinarith
            have h2_le : (R * angWB P ε B w ℓ) ^ 2 ≤ (max 1 (R * angWB P ε B w ℓ)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (by linarith) (angWB_nonneg P ε B w ℓ))
                (le_max_right _ _) 2
            have hmono_U : ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 1) (ext w ℓ) 1 ≤
                ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1 :=
              Finset.sum_le_sum fun v _ => retVal_mono P ε B v 2 (P.S.card + 1) (ext w ℓ) zero_le_one
            have hnn_c := retVal_nonneg P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) zero_le_one
            have hnn_U : 0 ≤ ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1 :=
              Finset.sum_nonneg fun v _ => retVal_nonneg P ε B v 2 _ _ zero_le_one
            have hfr_nn : 0 ≤ if FailRowP P w then R ^ 2 else 0 := by split_ifs <;> positivity
            have hA : retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1 ≤
                (max 1 (R * angWB P ε B w ℓ)) ^ 2 * retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1 := by
              nlinarith
            have hB : (R * angWB P ε B w ℓ) ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 1) (ext w ℓ) 1 ≤
                (max 1 (R * angWB P ε B w ℓ)) ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1 :=
              mul_le_mul h2_le hmono_U (Finset.sum_nonneg fun v _ => retVal_nonneg P ε B v 2 _ _ zero_le_one)
                (sq_nonneg _)
            linarith
          · rw [if_neg hl, if_neg hl, add_zero]
            have hzero : retVal P ε B st.cur 2 (P.S.card + 2) (ext w ℓ) 1 = 0 := by
              unfold retVal; rw [if_neg hl]
            rw [hzero, zero_add, if_pos ⟨ℓ, hl⟩]
            have hsum_le1 : ∑ v ∈ U, (if failTarget P w ℓ v then (1 : ℝ) else 0) ≤ 1 := by
              by_cases hex : ∃ v ∈ U, failTarget P w ℓ v
              · obtain ⟨v₀, hv₀, hf₀⟩ := hex
                rw [Finset.sum_eq_single v₀]
                · rw [if_pos hf₀]
                · intro v _ hne; rw [if_neg (fun hf => hne (failTarget_unique P hf hf₀))]
                · intro h; exact absurd hv₀ h
              · push Not at hex
                rw [Finset.sum_eq_zero fun v hv => if_neg (hex v hv)]; exact zero_le_one
            nlinarith [sq_nonneg R]
        have hmono_avg := DeletionTree.am_avgL_mono hfail_pt
        rw [DeletionTree.am_avgL_add (fun _ => if FailRowP P w then R ^ 2 else 0),
          DeletionTree.am_avgL_const hd] at hmono_avg
        exact hmono_avg
      -- Now combine `hrem`, `hret_step`, IH on `ext w ℓ`, and `hstep_pot`!
      have hcomb : remSum (liveBlk P ε B l b) (aBlk P ε B l b) (k + 1) t w +
          R ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 ≤
          (if FailRowP P w then R ^ 2 else 0) +
            DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) ∧ blkB P ε B l (ext w ℓ) = b then
                Pot (ext w ℓ) (max 1 (R * angWB P ε B w ℓ))
              else if P.live (ext w ℓ) then
                Ct * (max 1 (R * angWB P ε B w ℓ)) ^ 2
              else 0) := by
        have hadd : (if FailRowP P w then R ^ 2 else 0) +
            DeletionTree.avgL (fun ℓ =>
              if P.live (ext w ℓ) then
                (max 1 (R * angWB P ε B w ℓ)) ^ 2 *
                  ∑ v ∈ insert st.cur U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1
              else 0) +
            DeletionTree.avgL (fun ℓ => remSum (liveBlk P ε B l b) (aBlk P ε B l b) k (t + 1) (ext w ℓ)) =
            (if FailRowP P w then R ^ 2 else 0) +
              DeletionTree.avgL (fun ℓ =>
                remSum (liveBlk P ε B l b) (aBlk P ε B l b) k (t + 1) (ext w ℓ) +
                if P.live (ext w ℓ) then
                  (max 1 (R * angWB P ε B w ℓ)) ^ 2 *
                    ∑ v ∈ insert st.cur U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1
                else 0) := by
          rw [add_assoc, ← DeletionTree.am_avgL_add]
          congr 2; funext ℓ; ring
        have hstep1 : remSum (liveBlk P ε B l b) (aBlk P ε B l b) (k + 1) t w +
            R ^ 2 * ∑ v ∈ U, retVal P ε B v 2 (P.S.card + 2) w 1 ≤
            (if FailRowP P w then R ^ 2 else 0) +
              DeletionTree.avgL (fun ℓ =>
                remSum (liveBlk P ε B l b) (aBlk P ε B l b) k (t + 1) (ext w ℓ) +
                if P.live (ext w ℓ) then
                  (max 1 (R * angWB P ε B w ℓ)) ^ 2 *
                    ∑ v ∈ insert st.cur U, retVal P ε B v 2 (P.S.card + 2) (ext w ℓ) 1
                else 0) := by
          rw [hrem]; linarith only [hret_step, hadd]
        refine hstep1.trans ?_
        refine add_le_add le_rfl (DeletionTree.am_avgL_mono fun ℓ => ?_)
        by_cases hl : P.live (ext w ℓ)
        · by_cases hb' : blkB P ε B l (ext w ℓ) = b
          · rw [if_pos hl, if_pos ⟨hl, hb'⟩]
            refine ih (t + 1) (ext w ℓ) (insert st.cur U) (max 1 (R * angWB P ε B w ℓ))
              hl hb' (le_max_left _ _) fun st' hst' => ?_
            have hst_step : P.step st ℓ = some st' := by
              have h' : (P.run w).bind (fun st0 => P.step st0 ℓ) = some st' := hst'
              rw [hst] at h'; exact h'
            obtain ⟨_, _, _, rfl⟩ := P.step_eq_some hst_step
            rw [Finset.disjoint_insert_left]
            refine ⟨by simp, Finset.disjoint_of_subset_right
              (sdiff_subset.trans (erase_subset _ _)) hdis_st⟩
          · rw [if_pos hl, if_neg (fun h => hb' h.2), if_pos hl]
            have hgt : b < blkB P ε B l (ext w ℓ) := by
              have hge := (blkB_ext_bounds P ε B l w ℓ).1; rw [hblk] at hge; omega
            have hnlb : ¬ liveBlk P ε B l b (t + 1) (ext w ℓ) := fun h => by have := h.2; omega
            rw [om_remSum_dead _ _ k (t + 1) (ext w ℓ) hnlb, zero_add]
            have h1 := sum_retVal_le_failTail P ε B (insert st.cur U) (P.S.card + 2) (ext w ℓ)
            have h2 := (htail V P hε0 hε1 B (P.S.card + 2) (ext w ℓ)).trans hCt2
            have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (max 1 (R * angWB P ε B w ℓ)))
            linarith
        · rw [if_neg hl, if_neg (fun h => hl h.1), if_neg hl, add_zero]
          rw [om_remSum_dead _ _ k (t + 1) (ext w ℓ) (fun h => hl h.1)]
      exact hcomb.trans (hstep_pot w R hw hblk hR)
  -- Step 3: Lift from `blkB w = b` to ALL `(k, t, w)` by induction on `k`!
  intro k
  induction k with
  | zero => intro t w; simp [remSum]; linarith
  | succ k ih =>
    intro t w
    by_cases hlb : liveBlk P ε B l b t w
    · by_cases heq : blkB P ε B l w = b
      · have h0 := hinBlk (k + 1) t w ∅ 1 hlb.1 heq le_rfl (fun _ _ => Finset.disjoint_empty_left _)
        simp only [Finset.sum_empty, mul_zero, add_zero] at h0
        exact h0.trans (hPot_one_le w)
      · simp only [remSum, if_pos hlb, aBlk, if_neg heq, zero_add]
        exact (DeletionTree.am_avgL_mono fun ℓ => ih (t + 1) (ext w ℓ)).trans
          (le_of_eq (DeletionTree.am_avgL_const hd K_N))
    · rw [om_remSum_dead _ _ (k + 1) t w hlb]; linarith

open Classical in
/-- **Multi-block Khas'minskii restart (`static.md:94`, `Y5-MAIN`)**:
exponential moment of `θ * ∑ retN - (log 2) * blkB` is at most `2` from the root! -/
theorem exp_cumSum_retN_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {l : ℕ}, 1 ≤ l →
      ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then
            mass d t * Real.exp (θ * cumSum P.liveP (fun _ w => retN P ε B w (P.S.card + 2)) t w -
              Real.log 2 * (blkB P ε B l w : ℝ))
          else 0) ≤ 2 := by
  obtain ⟨K_N, hKN_pos, hrem⟩ := unifRem_aBlk hd
  set θ : ℝ := 1 / (2 * K_N) with hθ_def
  have hθ_pos : 0 < θ := by positivity
  have hθK : θ * K_N = 1 / 2 := by rw [hθ_def]; field_simp
  refine ⟨θ, hθ_pos, fun V _ _ P {ε} hε0 hε1 B {l} hl1 t => ?_⟩
  let S : Fn d := cumSum P.liveP (fun _ w => retN P ε B w (P.S.card + 2))
  let G : Fn d := fun t w =>
    if P.live w then Real.exp (θ * S t w - Real.log 2 * (blkB P ε B l w : ℝ)) else 0
  have hG_dead : ∀ (k t : ℕ) (w : Word d t), ¬ P.live w → condE G k t w = 0 := by
    intro k; induction k with
    | zero => intro t w hnl; simp [condE, G, hnl]
    | succ k ih =>
      intro t w hnl
      simp only [condE]
      have h0 : ∀ ℓ : Letter d, condE G k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => ih (t + 1) (ext w ℓ) (fun h => hnl (P.live_of_ext w ℓ h))
      simp_rw [h0]
      exact DeletionTree.am_avgL_const hd 0
  have hSb_frozen : ∀ (b k t : ℕ) (w : Word d t), ¬ liveBlk P ε B l b t w →
      condE (fun t' u => Real.exp (θ * cumSum (liveBlk P ε B l b) (aBlk P ε B l b) t' u)) k t w =
        Real.exp (θ * cumSum (liveBlk P ε B l b) (aBlk P ε B l b) t w) := by
    intro b k; induction k with
    | zero => intro t w _; rfl
    | succ k ih =>
      intro t w hnlb
      simp only [condE]
      have h1 : ∀ ℓ : Letter d,
          condE (fun t' u => Real.exp (θ * cumSum (liveBlk P ε B l b) (aBlk P ε B l b) t' u)) k (t + 1) (ext w ℓ) =
            Real.exp (θ * cumSum (liveBlk P ε B l b) (aBlk P ε B l b) t w) := fun ℓ => by
        have hnlb' : ¬ liveBlk P ε B l b (t + 1) (ext w ℓ) :=
          fun h => hnlb (liveBlk_closed P ε B l b t w ℓ h)
        rw [ih (t + 1) (ext w ℓ) hnlb', cumSum_ext, if_neg hnlb, add_zero]
      simp_rw [h1]
      exact DeletionTree.am_avgL_const hd _
  -- Strong induction on remaining horizon `r`
  have hmain : ∀ (r : ℕ), ∀ (t : ℕ) (w : Word d t), P.live w →
      condE G r t w ≤ 2 * Real.exp (θ * S t w - Real.log 2 * (blkB P ε B l w : ℝ)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih_outer =>
      intro t0 w0 hw0
      set b := blkB P ε B l w0
      let Sb : Fn d := cumSum (liveBlk P ε B l b) (aBlk P ε B l b)
      have hinner : ∀ (k : ℕ), k ≤ r → ∀ (t : ℕ) (w : Word d t), P.live w → blkB P ε B l w = b →
          condE G k t w ≤
            Real.exp (θ * (S t w - Sb t w) - Real.log 2 * (b : ℝ)) *
              condE (fun t' u => Real.exp (θ * Sb t' u)) k t w := by
        intro k
        induction k with
        | zero =>
          intro _ t w hw hb
          simp only [condE, G, if_pos hw, hb, ← Real.exp_add]
          apply le_of_eq; congr 1; ring
        | succ k ih_in =>
          intro hkr t w hw hb
          simp only [condE]
          rw [← DeletionTree.am_avgL_smul]
          refine DeletionTree.am_avgL_mono fun ℓ => ?_
          by_cases hl : P.live (ext w ℓ)
          · have hS_ext : S (t + 1) (ext w ℓ) = S t w + retN P ε B w (P.S.card + 2) := by
              simp only [S, cumSum_ext, if_pos (show P.liveP t w from hw)]
            have hSb_ext : Sb (t + 1) (ext w ℓ) = Sb t w + retN P ε B w (P.S.card + 2) := by
              have hlb : liveBlk P ε B l b t w := ⟨hw, le_of_eq hb⟩
              simp only [Sb, cumSum_ext, if_pos hlb, aBlk, if_pos hb]
            have hdiff : S (t + 1) (ext w ℓ) - Sb (t + 1) (ext w ℓ) = S t w - Sb t w := by
              rw [hS_ext, hSb_ext]; ring
            have hbb := blkB_ext_bounds P ε B l w ℓ
            rw [hb] at hbb
            rcases hbb.1.eq_or_lt with hb_eq | hb_lt
            · have := ih_in (by omega) (t + 1) (ext w ℓ) hl hb_eq.symm
              rwa [hdiff] at this
            · have hb1 : blkB P ε B l (ext w ℓ) = b + 1 := by omega
              have hout := ih_outer k (by omega) (t + 1) (ext w ℓ) hl
              rw [hb1] at hout
              have hnlb' : ¬ liveBlk P ε B l b (t + 1) (ext w ℓ) := fun h => by have := h.2; omega
              rw [hSb_frozen b k (t + 1) (ext w ℓ) hnlb']
              refine hout.trans (le_of_eq ?_)
              have hlog2 : (2 : ℝ) * Real.exp (θ * S (t + 1) (ext w ℓ) - Real.log 2 * ((b + 1 : ℕ) : ℝ)) =
                  Real.exp (θ * S (t + 1) (ext w ℓ) - Real.log 2 * (b : ℝ)) := by
                push_cast
                rw [show θ * S (t + 1) (ext w ℓ) - Real.log 2 * ((b : ℝ) + 1) =
                    (θ * S (t + 1) (ext w ℓ) - Real.log 2 * (b : ℝ)) + (-Real.log 2) by ring,
                  Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
                ring
              rw [hlog2, ← Real.exp_add]
              congr 1
              change θ * S (t + 1) (ext w ℓ) - Real.log 2 * (b : ℝ) =
                θ * (S t w - Sb t w) - Real.log 2 * (b : ℝ) + θ * Sb (t + 1) (ext w ℓ)
              rw [hS_ext, hSb_ext]; ring
          · rw [hG_dead k (t + 1) (ext w ℓ) hl]
            have hpos : 0 ≤ condE (fun t' u => Real.exp (θ * Sb t' u)) k (t + 1) (ext w ℓ) := by
              have hnn : ∀ (m s : ℕ) (u : Word d s),
                  0 ≤ condE (fun t' v => Real.exp (θ * Sb t' v)) m s u := by
                intro m; induction m with
                | zero => intro s u; exact (Real.exp_pos _).le
                | succ m ihm =>
                  intro s u; exact DeletionTree.am_avgL_nonneg fun ℓ' => ihm (s + 1) (ext u ℓ')
              exact hnn k (t + 1) (ext w ℓ)
            exact mul_nonneg (Real.exp_pos _).le hpos
      have h1 := hinner r le_rfl t0 w0 hw0 rfl
      have hom := om_bound (liveBlk P ε B l b) (liveBlk_closed P ε B l b) (aBlk P ε B l b)
        (aBlk_nonneg P ε B l b) (fun k t w => hrem V P hε0 hε1 B hl1 b k t w) hθ_pos.le
        (by rw [hθK]; norm_num) r t0 w0
      have hrem_le := hrem V P hε0 hε1 B hl1 b r t0 w0
      have hfac : 1 + θ * remSum (liveBlk P ε B l b) (aBlk P ε B l b) r t0 w0 / (1 - θ * K_N) ≤ 2 := by
        rw [hθK, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        have : θ * remSum (liveBlk P ε B l b) (aBlk P ε B l b) r t0 w0 ≤ 1 / 2 := by
          calc θ * remSum (liveBlk P ε B l b) (aBlk P ε B l b) r t0 w0 ≤ θ * K_N :=
                mul_le_mul_of_nonneg_left hrem_le hθ_pos.le
            _ = 1 / 2 := hθK
        linarith
      have h2 : condE (fun t' u => Real.exp (θ * Sb t' u)) r t0 w0 ≤
          Real.exp (θ * Sb t0 w0) * 2 :=
        hom.trans (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le)
      calc condE G r t0 w0
          ≤ Real.exp (θ * (S t0 w0 - Sb t0 w0) - Real.log 2 * (b : ℝ)) * (Real.exp (θ * Sb t0 w0) * 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        _ = 2 * Real.exp (θ * S t0 w0 - Real.log 2 * (b : ℝ)) := by
            rw [mul_comm (Real.exp (θ * Sb t0 w0)) 2, ← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]
            congr 2; ring
  have hroot0 := hmain t 0 (hroot d) P.live_root
  rw [← nomE_eq_condE] at hroot0
  have hS0 : S 0 (hroot d) = 0 := rfl
  have hb0 : blkB P ε B l (hroot d) = 0 := rfl
  rw [hS0, hb0] at hroot0
  simp only [mul_zero, Nat.cast_zero, sub_self, Real.exp_zero, mul_one] at hroot0
  have hLHS : ∑ w : Word d t, (if P.live w then
        mass d t * Real.exp (θ * S t w - Real.log 2 * (blkB P ε B l w : ℝ)) else 0) = nomE G t := by
    unfold nomE G
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [hLHS]; exact hroot0

open Classical in
/-- **Section 4 capstone (`(Y5)`, `static.md:92`)**: for every `b_coef ≥ 0`, there is `C₅ ≥ 0`
(depending only on `d` and `b_coef`) such that the damped exponential moment of `b_coef * ∑ B_i^*`
is at most `2` uniformly in `V, P, ε, B, l ≥ 1, t`! -/
theorem sibB_exp_moment {d : ℕ} (hd : 2 ≤ d) (b_coef : ℝ) (hb : 0 ≤ b_coef) :
    ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (B : V → Bool) {l : ℕ}, 1 ≤ l →
      ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then
            mass d t * Real.exp (b_coef * cumSum P.liveP (fun _ w => sibB P hd ε B w) t w -
              C₅ * (cumSum P.liveP (fun _ w => match P.run w with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w))
          else 0) ≤ 2 := by
  obtain ⟨C_B, hCB, hsib⟩ := sibB_le_sqrt_cycle_retN hd
  obtain ⟨θ, hθ, hexp⟩ := exp_cumSum_retN_le hd
  set C₅ : ℝ := max (Real.log 2) (b_coef ^ 2 * C_B ^ 2 / (4 * θ))
  have hC5_nn : 0 ≤ C₅ := le_trans (Real.log_nonneg (by norm_num)) (le_max_left _ _)
  refine ⟨C₅, hC5_nn, fun V _ _ P {ε} hε0 hε1 B {l} hl1 t => ?_⟩
  -- Pointwise Young's inequality on each live prefix
  have hstep : ∀ {s : ℕ} (u : Word d s), P.live u →
      b_coef * sibB P hd ε B u ≤
        C₅ * (match P.run u with | some st => cycleSum P.GS d st.cur | none => 0) +
          θ * retN P ε B u (P.S.card + 2) := fun u hu => by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hu
    rw [hst]; dsimp only
    have h1 := hsib V P hε0 hε1 B u hst
    have hD0 : 0 ≤ cycleSum P.GS d st.cur := by
      unfold cycleSum
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Walks.greenTail_nonneg P.GS d 2 v st.cur))
    have hN0 := retN_nonneg P ε B u (P.S.card + 2)
    have hY : b_coef * C_B * Real.sqrt (cycleSum P.GS d st.cur * retN P ε B u (P.S.card + 2)) ≤
        (b_coef ^ 2 * C_B ^ 2 / (4 * θ)) * cycleSum P.GS d st.cur + θ * retN P ε B u (P.S.card + 2) := by
      rw [Real.sqrt_mul hD0]
      set x := Real.sqrt (cycleSum P.GS d st.cur)
      set y := Real.sqrt (retN P ε B u (P.S.card + 2))
      have hx2 : x ^ 2 = cycleSum P.GS d st.cur := Real.sq_sqrt hD0
      have hy2 : y ^ 2 = retN P ε B u (P.S.card + 2) := Real.sq_sqrt hN0
      have hsq : 0 ≤ (b_coef * C_B * x / (2 * Real.sqrt θ) - Real.sqrt θ * y) ^ 2 := sq_nonneg _
      have hθs : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
      have hθs0 : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
      have hexp' : (b_coef * C_B * x / (2 * Real.sqrt θ) - Real.sqrt θ * y) ^ 2 =
          (b_coef ^ 2 * C_B ^ 2 / (4 * θ)) * x ^ 2 + θ * y ^ 2 - b_coef * C_B * (x * y) := by
        field_simp; rw [hθs]; ring
      rw [hx2, hy2] at hexp'
      linarith
    have hC_ge : b_coef ^ 2 * C_B ^ 2 / (4 * θ) ≤ C₅ := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left h1 hb
    have hDC := mul_le_mul_of_nonneg_right hC_ge hD0
    linarith
  have hcum : ∀ {s : ℕ} (w : Word d s),
      b_coef * cumSum P.liveP (fun _ u => sibB P hd ε B u) s w ≤
        C₅ * cumSum P.liveP (fun _ u => match P.run u with
                | some st => cycleSum P.GS d st.cur | none => 0) s w +
          θ * cumSum P.liveP (fun _ u => retN P ε B u (P.S.card + 2)) s w := by
    intro s; induction s with
    | zero => intro w; simp [cumSum]
    | succ s ih =>
      intro w
      show b_coef * (cumSum P.liveP _ s (Fin.tail w) + if P.live (Fin.tail w) then sibB P hd ε B (Fin.tail w) else 0) ≤
        C₅ * (cumSum P.liveP _ s (Fin.tail w) + if P.live (Fin.tail w) then _ else 0) +
        θ * (cumSum P.liveP _ s (Fin.tail w) + if P.live (Fin.tail w) then _ else 0)
      have hih := ih (Fin.tail w)
      by_cases hl : P.live (Fin.tail w)
      · rw [if_pos hl, if_pos hl, if_pos hl]
        have hs := hstep (Fin.tail w) hl
        linarith
      · rw [if_neg hl, if_neg hl, if_neg hl]; linarith
  refine (Finset.sum_le_sum fun w _ => ?_).trans (hexp V P hε0 hε1 B hl1 t)
  by_cases hw : P.live w
  · rw [if_pos hw, if_pos hw]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mass_nonneg d t)
    have h1 := hcum w
    have h2 := blkB_le_cumSum_rowCostB P hd hε0 B l w
    have ha0 := (accB_bounds P hd hε0 B l w).1
    have hlog2 : Real.log 2 ≤ C₅ := le_max_left _ _
    have hrc_nn : 0 ≤ cumSum P.liveP (rowCostB P ε B l) t w := by
      have : ∀ (m : ℕ) (u : Word d m), 0 ≤ cumSum P.liveP (rowCostB P ε B l) m u := by
        intro m; induction m with
        | zero => intro u; exact le_rfl
        | succ m ihm =>
          intro u; show 0 ≤ cumSum P.liveP _ m (Fin.tail u) + _
          refine add_nonneg (ihm (Fin.tail u)) ?_
          split_ifs
          · exact rowCostB_nonneg P hd hε0 B l (Fin.tail u)
          · exact le_rfl
      exact this t w
    have h3 : Real.log 2 * (blkB P ε B l w : ℝ) ≤ C₅ * cumSum P.liveP (rowCostB P ε B l) t w := by
      have hblk_le : (blkB P ε B l w : ℝ) ≤ cumSum P.liveP (rowCostB P ε B l) t w := by linarith
      calc Real.log 2 * (blkB P ε B l w : ℝ)
          ≤ Real.log 2 * cumSum P.liveP (rowCostB P ε B l) t w :=
            mul_le_mul_of_nonneg_left hblk_le (Real.log_nonneg (by norm_num))
        _ ≤ C₅ * cumSum P.liveP (rowCostB P ε B l) t w :=
            mul_le_mul_of_nonneg_right hlog2 hrc_nn
    linarith
  · rw [if_neg hw, if_neg hw]

end Y5Main

/-! ## Section 5 (`Y4-MAIN`): unflagged small-box, Taylor martingale at `3/2`, and `(Y4)` at `5/4` -/

section Y4Main

/-! ### 5.1. Angle-to-log Lipschitz and unflagged small-box estimate -/

/-- `|log(cosh a) - log(cosh b)| ≤ |a - b|` (since `(log cosh)' = tanh`, `|tanh| ≤ 1`). -/
theorem abs_log_cosh_sub_le (a b : ℝ) :
    |Real.log (Real.cosh a) - Real.log (Real.cosh b)| ≤ |a - b| := by
  have hu : ∀ r : ℝ, HasDerivAt (fun r => b + r * (a - b)) (a - b) r := fun r => by
    simpa using ((hasDerivAt_id r).mul_const (a - b)).const_add b
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.log (Real.cosh (b + r * (a - b))))
      (Real.sinh (b + r * (a - b)) * (a - b) / Real.cosh (b + r * (a - b))) r := fun r =>
    ((Real.hasDerivAt_cosh _).comp r (hu r)).log (Real.cosh_pos _).ne'
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * |a - b|) |a - b| r := fun r => by
    simpa using (hasDerivAt_id r).mul_const |a - b|
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set u := b + r * (a - b)
    have ht : Real.sinh u * (a - b) / Real.cosh u = Real.tanh u * (a - b) := by
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    rw [ht, abs_mul]
    have hlt := (Real.abs_tanh_lt_one u).le
    nlinarith [abs_nonneg (a - b)])
  simpa using hcmp

/-- `|log(z / q)| ≤ 2 |am_ang z - am_y0 d|` for `0 < z ≤ 1`. -/
theorem abs_log_div_qd_le_two_ang {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    |Real.log (z / qd d)| ≤ 2 * |am_ang z - am_y0 d| := by
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d ≤ 1 := (qd_lt_one hd).le
  have hz_eq : Real.log (1 / z) = 2 * Real.log (Real.cosh (am_ang z)) := by
    rw [← am_cosh_ang_sq hz0 hz1, Real.log_pow]; norm_num
  have hq_eq : Real.log (1 / qd d) = 2 * Real.log (Real.cosh (am_y0 d)) := by
    rw [← s1_ang_q hd, ← am_cosh_ang_sq hq0 hq1, Real.log_pow]; norm_num
  have hlog : Real.log (z / qd d) = 2 * (Real.log (Real.cosh (am_y0 d)) - Real.log (Real.cosh (am_ang z))) := by
    rw [Real.log_div hz0.ne' hq0.ne']
    have h1 : Real.log (1 / z) = -Real.log z := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 / qd d) = -Real.log (qd d) := by rw [one_div, Real.log_inv]
    linarith
  rw [hlog, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_log_cosh_sub_le (am_ang z) (am_y0 d)) (by norm_num)

/-- Walk extension along a path of slot indices using the identity permutation `1 : Perm (Fin d)`. -/
def pathWord {d : ℕ} : ∀ {s : ℕ}, Word d s → List (Fin d) → Σ k : ℕ, Word d k
  | s, w, [] => ⟨s, w⟩
  | _, w, i :: γ => pathWord (ext w (1, i)) γ

theorem pathWord_append_singleton {d : ℕ} :
    ∀ (γ : List (Fin d)) {s : ℕ} (w : Word d s) (i : Fin d),
      pathWord w (γ ++ [i]) = ⟨(pathWord w γ).1 + 1, ext (pathWord w γ).2 (1, i)⟩
  | [], _, _, _ => rfl
  | a :: γ, _, w, i => pathWord_append_singleton γ (ext w (1, a)) i

theorem fullR_pathWord {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (hd : 2 ≤ d) :
    ∀ (γ : List (Fin d)) {R s : ℕ} (w : Word d s),
      P.live w → (P.toTree hd).FullR R w → γ.length ≤ R →
        P.live (pathWord w γ).2 ∧ (P.toTree hd).FullR (R - γ.length) (pathWord w γ).2
  | [], _, _, w, hw, hF, _ => ⟨hw, hF⟩
  | a :: γ, R, _, w, _, hF, hlen => by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by simp only [List.length_cons] at hlen; omega⟩
    have hstep := hF (1, a)
    have hlen' : γ.length ≤ R' := by simp only [List.length_cons] at hlen; omega
    have hsub : R' + 1 - (a :: γ).length = R' - γ.length := by simp only [List.length_cons]; omega
    rw [hsub]
    exact fullR_pathWord P hd γ (ext w (1, a)) hstep.1 hstep.2 hlen'

theorem pathWord_walk {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ (γ : List (Fin d)) {s : ℕ} (w : Word d s) {st st' : WalkState V},
      P.run w = some st → P.run (pathWord w γ).2 = some st' →
        ∃ p : P.GS.Walk st.cur st'.cur, p.length ≤ γ.length
  | [], _, _, st, st', h1, h2 => by
    have : st = st' := Option.some.inj (h1.symm.trans h2)
    subst this
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | a :: γ, _, w, st, st', h1, h2 => by
    have hlive1 : P.live (ext w (1, a)) := by
      have hlive_all : ∀ (δ : List (Fin d)) {k : ℕ} (u : Word d k),
          P.live (pathWord u δ).2 → P.live u := by
        intro δ; induction δ with
        | nil => intro _ _ h; exact h
        | cons b δ ih => intro _ u h; exact P.live_of_ext u (1, b) (ih (ext u (1, b)) h)
      refine hlive_all γ (ext w (1, a)) ?_
      change (P.run (pathWord w (a :: γ)).2).isSome = true
      rw [h2]; rfl
    obtain ⟨st1, hst1⟩ := Option.isSome_iff_exists.1 hlive1
    have hstep : P.step st (1, a) = some st1 := by
      have : (P.run w).bind (fun s0 => P.step s0 (1, a)) = some st1 := hst1
      rwa [h1] at this
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
    have I := stateInv_of_run P h1
    have hadj_GS : P.GS.Adj st.cur u := by
      exact ⟨(P.slot_adj st.cur st.pred _ u hu).1, I.sub I.cur_mem, I.sub huR⟩
    obtain ⟨p, hp⟩ := pathWord_walk P γ (ext w (1, a)) hst1 h2
    exact ⟨SimpleGraph.Walk.cons hadj_GS p, by simp; omega⟩

theorem lamB_eq_of_not_hitBall {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (ε : ℝ) (B : V → Bool) {v : V} (hvS : v ∈ P.S)
    (hnh : ¬ hitBall P.GS 1 v B) :
    lamB P ε B v = lamc d * (1 - repRate P ε v) := by
  classical
  have hBv : B v = false := by
    by_contra h
    have hBt : B v = true := Bool.eq_true_of_not_eq_false h
    exact hnh ⟨v, mem_filter.2 ⟨mem_univ _, ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩⟩, hBt⟩
  have hN : ∀ u, P.GS.Adj v u → B u = false := fun u hadj => by
    by_contra h
    have hBt : B u = true := Bool.eq_true_of_not_eq_false h
    exact hnh ⟨u, mem_filter.2 ⟨mem_univ _, ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, le_rfl⟩⟩, hBt⟩
  unfold lamB
  rw [if_pos ⟨hvS, hBv, hN⟩]

/-- Auxiliary critical recursion tree built downward from arbitrary leaf angles `yLeaf` at depth `k`. -/
def treeCrit (d : ℕ) (yLeaf : List (Fin d) → ℝ) : ℕ → List (Fin d) → ℝ
  | 0, γ => yLeaf γ
  | k + 1, γ => CriticalCounting.angF (lamc d) (fun i => treeCrit d yLeaf k (γ ++ [i]))

/-- Angle distance to `am_y0 d` for any live word with `FullR R₀` and no report in `B_{R₀+2}`. -/
theorem ang_near_of_fullR {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (hd : 2 ≤ d) {C_ssm : ℝ}
    (hssm : ∀ (R : ℕ) (act y : List (Fin d) → ℝ), SCAng.IsAngTree d R act y →
      (∀ γ : List (Fin d), γ.length < R → act γ = lamc d) →
        |y [] - am_y0 d| ≤ C_ssm / Real.sqrt (R + 1))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) (R₀ : ℕ)
    {s : ℕ} (w₁ : Word d s) {st₁ : WalkState V} (hst₁ : P.run w₁ = some st₁)
    (hF : (P.toTree hd).FullR R₀ w₁) (hnh : ¬ hitBall P.GS (R₀ + 2) st₁.cur B) :
    |am_ang (zwB P ε B w₁) - am_y0 d| ≤ C_ssm / Real.sqrt (R₀ + 1) + (R₀ : ℝ) * Real.sqrt (lamc d) * ε := by
  classical
  have hw₁ : P.live w₁ := by simp [DirectedProblem.live, hst₁]
  let yB : List (Fin d) → ℝ := fun γ => am_ang (zwB P ε B (pathWord w₁ γ).2)
  let yCrit : List (Fin d) → ℝ := fun γ => treeCrit d yB (R₀ - γ.length) γ
  have hyCrit_tree : SCAng.IsAngTree d R₀ (fun _ => lamc d) yCrit := {
    act_nonneg := fun _ _ => (lamc_pos hd).le
    act_le := fun _ _ => le_rfl
    recur := fun γ hγ => by
      have hsub : R₀ - γ.length = (R₀ - (γ.length + 1)) + 1 := by omega
      change treeCrit d yB (R₀ - γ.length) γ = _
      rw [hsub]
      simp only [treeCrit, yCrit, List.length_append, List.length_singleton]
    leaf_nonneg := fun γ hγ => by
      change 0 ≤ treeCrit d yB (R₀ - γ.length) γ
      rw [hγ, Nat.sub_self]; exact am_ang_nonneg _
    leaf_le := fun γ hγ => by
      change treeCrit d yB (R₀ - γ.length) γ ≤ am_A0 d
      rw [hγ, Nat.sub_self]
      exact am_ang_le hd (zwB_bounds P hd hε0 hε1 B (pathWord w₁ γ).2).1
  }
  have h1 : |yCrit [] - am_y0 d| ≤ C_ssm / Real.sqrt (R₀ + 1) :=
    hssm R₀ (fun _ => lamc d) yCrit hyCrit_tree (fun _ _ => rfl)
  -- Compare `yB` and `yCrit` by induction on remaining depth `k = R₀ - γ.length`
  have hdiff : ∀ (k : ℕ) (γ : List (Fin d)), γ.length + k = R₀ →
      |yB γ - yCrit γ| ≤ (k : ℝ) * Real.sqrt (lamc d) * ε := by
    intro k
    induction k with
    | zero =>
      intro γ hγ
      have hlen : R₀ - γ.length = 0 := by omega
      have : yCrit γ = yB γ := by simp [yCrit, hlen, treeCrit]
      rw [this, sub_self, abs_zero]; simp
    | succ k ih =>
      intro γ hγ
      have hlen_lt : γ.length < R₀ := by omega
      have hfp := fullR_pathWord P hd γ w₁ hw₁ hF hlen_lt.le
      obtain ⟨stγ, hstγ⟩ := Option.isSome_iff_exists.1 hfp.1
      have hIγ := stateInv_of_run P hstγ
      -- Every child `ext (pathWord w₁ γ).2 (1, i)` is live
      have hFull1 : (P.toTree hd).FullR 1 (pathWord w₁ γ).2 := by
        have hpos : 0 < R₀ - γ.length := by omega
        obtain ⟨m, hm⟩ : ∃ m, R₀ - γ.length = m + 1 := ⟨R₀ - γ.length - 1, by omega⟩
        have hF' := hfp.2; rw [hm] at hF'
        intro ℓ; exact ⟨(hF' ℓ).1, trivial⟩
      -- No report within radius `1` of `stγ.cur`
      have hnhγ : ¬ hitBall P.GS 1 stγ.cur B := by
        intro ⟨u, hu_mem, hBu⟩
        obtain ⟨p₂, hp₂⟩ := (mem_filter.1 hu_mem).2
        obtain ⟨p₁, hp₁⟩ := pathWord_walk P γ w₁ hst₁ hstγ
        exact hnh ⟨u, mem_filter.2 ⟨mem_univ _, ⟨p₁.append p₂, by rw [SimpleGraph.Walk.length_append]; omega⟩⟩, hBu⟩
      have hlam_eq : lamB P ε B stγ.cur = lamc d * (1 - repRate P ε stγ.cur) :=
        lamB_eq_of_not_hitBall P ε B (hIγ.sub hIγ.cur_mem) hnhγ
      have hrec_vac := zwB_recur P hd hε0 hε1 B (pathWord w₁ γ).2 hstγ 1
      have hzc_eq : ∀ i : Fin d, zcB P ε B (pathWord w₁ γ).2 1 i = zwB P ε B (pathWord w₁ (γ ++ [i])).2 := fun i => by
        rw [pathWord_append_singleton]
        unfold zcB
        rw [if_pos (show P.live (ext (pathWord w₁ γ).2 (1, i)) from (hFull1 (1, i)).1)]
      have hrec_yB : yB γ = CriticalCounting.angF (lamB P ε B stγ.cur) (fun i => yB (γ ++ [i])) := by
        have h1 := SCAng.angF_ang (lamB_bounds P hd hε0 hε1 B stγ.cur).1
          (fun i => zwB P ε B (pathWord w₁ (γ ++ [i])).2)
          (fun i => zwB_pos P hd hε0 hε1 B _)
          (fun i => (zwB_bounds P hd hε0 hε1 B _).2)
          (by simpa only [hzc_eq] using hrec_vac)
        exact h1.symm
      have hrec_yC : yCrit γ = CriticalCounting.angF (lamc d) (fun i => yCrit (γ ++ [i])) :=
        hyCrit_tree.recur γ hlen_lt
      -- Split `|angF(lamB, yB) - angF(lamc, yC)| ≤ |angF(lamB, yB) - angF(lamc, yB)| + |angF(lamc, yB) - angF(lamc, yC)|`
      have hact_err : |CriticalCounting.angF (lamB P ε B stγ.cur) (fun i => yB (γ ++ [i])) -
            CriticalCounting.angF (lamc d) (fun i => yB (γ ++ [i]))| ≤ Real.sqrt (lamc d) * ε := by
        unfold CriticalCounting.angF
        refine (abs_arsinh_sub_le _ _).trans ?_
        set Pprod := ∏ i : Fin d, (Real.cosh (yB (γ ++ [i])))⁻¹
        have hP0 : 0 ≤ Pprod := Finset.prod_nonneg fun i _ => inv_nonneg.2 (Real.cosh_pos _).le
        have hP1 : Pprod ≤ 1 := Finset.prod_le_one₀ (fun i _ => inv_nonneg.2 (Real.cosh_pos _).le)
          (fun i _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))
        rw [← sub_mul, abs_mul, abs_of_nonneg hP0]
        have htr := repRate_bounds P hd hε0 stγ.cur
        have hsq_le : |Real.sqrt (lamB P ε B stγ.cur) - Real.sqrt (lamc d)| ≤ Real.sqrt (lamc d) * ε := by
          rw [hlam_eq, Real.sqrt_mul (lamc_pos hd).le]
          have h1m : 1 - ε ≤ Real.sqrt (1 - repRate P ε stγ.cur) := by
            have hge : (1 - ε) ^ 2 ≤ 1 - repRate P ε stγ.cur := by nlinarith
            calc 1 - ε = Real.sqrt ((1 - ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
              _ ≤ Real.sqrt (1 - repRate P ε stγ.cur) := Real.sqrt_le_sqrt hge
          have hle1 : Real.sqrt (1 - repRate P ε stγ.cur) ≤ 1 := by
            calc Real.sqrt (1 - repRate P ε stγ.cur) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          rw [show Real.sqrt (lamc d) * Real.sqrt (1 - repRate P ε stγ.cur) - Real.sqrt (lamc d) =
              -(Real.sqrt (lamc d) * (1 - Real.sqrt (1 - repRate P ε stγ.cur))) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        calc |Real.sqrt (lamB P ε B stγ.cur) - Real.sqrt (lamc d)| * Pprod
            ≤ |Real.sqrt (lamB P ε B stγ.cur) - Real.sqrt (lamc d)| * 1 :=
              mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
          _ = |Real.sqrt (lamB P ε B stγ.cur) - Real.sqrt (lamc d)| := mul_one _
          _ ≤ Real.sqrt (lamc d) * ε := hsq_le
      have hrms_err : |CriticalCounting.angF (lamc d) (fun i => yB (γ ++ [i])) -
            CriticalCounting.angF (lamc d) (fun i => yCrit (γ ++ [i]))| ≤
            (k : ℝ) * Real.sqrt (lamc d) * ε := by
        have hrms := SCAng.rms_le hd (lamc_pos hd).le le_rfl (fun i => yB (γ ++ [i])) (fun i => yCrit (γ ++ [i]))
        set M := (k : ℝ) * Real.sqrt (lamc d) * ε
        have hM0 : 0 ≤ M := by positivity
        have hsum_le : (∑ i : Fin d, (yB (γ ++ [i]) - yCrit (γ ++ [i])) ^ 2) / (d : ℝ) ≤ M ^ 2 := by
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          rw [div_le_iff₀ hd0]
          calc ∑ i : Fin d, (yB (γ ++ [i]) - yCrit (γ ++ [i])) ^ 2
              ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (ih (γ ++ [i]) (by simp; omega)) 2
            _ = M ^ 2 * (d : ℝ) := by simp [mul_comm]
        have hsq : |CriticalCounting.angF (lamc d) (fun i => yB (γ ++ [i])) -
              CriticalCounting.angF (lamc d) (fun i => yCrit (γ ++ [i]))| ^ 2 ≤ M ^ 2 := by
          rw [sq_abs]; exact hrms.trans hsum_le
        nlinarith [abs_nonneg (CriticalCounting.angF (lamc d) (fun i => yB (γ ++ [i])) -
          CriticalCounting.angF (lamc d) (fun i => yCrit (γ ++ [i])))]
      rw [hrec_yB, hrec_yC]
      have htri := abs_sub_le (CriticalCounting.angF (lamB P ε B stγ.cur) (fun i => yB (γ ++ [i])))
        (CriticalCounting.angF (lamc d) (fun i => yB (γ ++ [i])))
        (CriticalCounting.angF (lamc d) (fun i => yCrit (γ ++ [i])))
      push_cast
      linarith
  have h0 := hdiff R₀ [] (by simp)
  have htri := abs_sub_le (yB []) (yCrit []) (am_y0 d)
  change |yB [] - am_y0 d| ≤ _
  linarith

/-- **Unflagged-row small-box lemma**: for any `δ > 0`, there are `R₀ ≥ 1` and `ε₁ ∈ (0, 1/2]`
(depending only on `d` and `δ`) such that on every unflagged row (`¬ bareClose (R₀+3)` and
`¬ hitBall (R₀+3)`), all children are live and all parent/child log-vacancies lie in `[-δ, δ]`. -/
theorem unflagged_small_box {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R₀ : ℕ) (ε₁ : ℝ), 1 ≤ R₀ ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {ε : ℝ}, 0 ≤ ε → ε ≤ ε₁ → ∀ (B : V → Bool) {t : ℕ} (w : Word d t) (st : WalkState V),
          P.run w = some st → ¬ P.bareClose (R₀ + 3) w → ¬ hitBall P.GS (R₀ + 3) st.cur B →
            (∀ ℓ : Letter d, P.live (ext w ℓ)) ∧
            |Real.log (zwB P ε B w / qd d)| ≤ δ ∧
            ∀ (π : Equiv.Perm (Fin d)) (j : Fin d), |Real.log (zcB P ε B w π j / qd d)| ≤ δ := by
  classical
  obtain ⟨C_ssm, hC_nn, hssm⟩ := SCAng.critSSMGen_near hd
  set R₀ : ℕ := Nat.ceil ((4 * C_ssm / δ) ^ 2) + 1
  have hR₀_ge : 1 ≤ R₀ := Nat.le_add_left 1 _
  have hssm_le : 2 * C_ssm / Real.sqrt (R₀ + 1) ≤ δ / 2 := by
    have hge : (4 * C_ssm / δ) ^ 2 ≤ (R₀ : ℝ) + 1 := by
      have hc : (4 * C_ssm / δ) ^ 2 ≤ (Nat.ceil ((4 * C_ssm / δ) ^ 2) : ℝ) := Nat.le_ceil _
      have : (R₀ : ℝ) = (Nat.ceil ((4 * C_ssm / δ) ^ 2) : ℝ) + 1 := by simp [R₀]
      linarith
    have hsq : 4 * C_ssm / δ ≤ Real.sqrt ((R₀ : ℝ) + 1) := by
      calc 4 * C_ssm / δ = Real.sqrt ((4 * C_ssm / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((R₀ : ℝ) + 1) := Real.sqrt_le_sqrt hge
    have hspos : 0 < Real.sqrt ((R₀ : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hspos]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ δ / 2)
    have e : δ / 2 * (4 * C_ssm / δ) = 2 * C_ssm := by field_simp; ring
    linarith
  set ε₁ : ℝ := min (1 / 2) (δ / (4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε_err : 2 * ((R₀ : ℝ) * Real.sqrt (lamc d) * ε₁) ≤ δ / 2 := by
    have hden_pos : 0 < 4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1 := by positivity
    have hε_le : ε₁ ≤ δ / (4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1) := min_le_right _ _
    have h1 : 4 * ((R₀ : ℝ) * Real.sqrt (lamc d)) ≤ 4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1 := by
      nlinarith [Real.sqrt_nonneg (lamc d)]
    have h2 : 4 * ((R₀ : ℝ) * Real.sqrt (lamc d)) * ε₁ ≤
        (4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1) * (δ / (4 * ((R₀ : ℝ) + 1) * Real.sqrt (lamc d) + 1)) :=
      mul_le_mul h1 hε_le hε₁_pos.le hden_pos.le
    rw [mul_div_cancel₀ _ hden_pos.ne'] at h2
    linarith
  refine ⟨R₀, ε₁, hR₀_ge, hε₁_pos, hε₁_half, fun V _ _ P {ε} hε0 hεle B {t} w st hst hnbc hnh => ?_⟩
  have hw : P.live w := by simp [DirectedProblem.live, hst]
  have hε1 : ε ≤ 1 := by linarith
  have hFull2 : (P.toTree hd).FullR (R₀ + 2) w := by
    by_contra hnc
    exact hnbc (P.close_le_bareClose hd (R₀ + 2) w hw hnc)
  have hall_live : ∀ ℓ : Letter d, P.live (ext w ℓ) := fun ℓ => (hFull2 ℓ).1
  have hFull_mono : ∀ (a b : ℕ) {k : ℕ} (u : Word d k), a ≤ b →
      (P.toTree hd).FullR b u → (P.toTree hd).FullR a u := by
    intro a; induction a with
    | zero => intro _ _ _ _ _; trivial
    | succ a ih =>
      intro b k u hab hFb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      intro ℓ; exact ⟨(hFb ℓ).1, ih b' (ext u ℓ) (by omega) (hFb ℓ).2⟩
  have hhit_mono : ∀ {r₁ r₂ : ℕ} {v : V}, r₁ ≤ r₂ → ¬ hitBall P.GS r₂ v B → ¬ hitBall P.GS r₁ v B :=
    fun hr h ⟨u, hu_mem, hBu⟩ => by
      obtain ⟨p, hp⟩ := (mem_filter.1 hu_mem).2
      exact h ⟨u, mem_filter.2 ⟨mem_univ _, ⟨p, hp.trans hr⟩⟩, hBu⟩
  have h2ssm : 2 * (C_ssm / Real.sqrt ((R₀ : ℝ) + 1)) = 2 * C_ssm / Real.sqrt ((R₀ : ℝ) + 1) := by ring
  refine ⟨hall_live, ?_, fun π j => ?_⟩
  · have h1 := ang_near_of_fullR P hd hssm hε0 hε1 B R₀ w hst
      (hFull_mono R₀ (R₀ + 2) w (by omega) hFull2) (hhit_mono (by omega) hnh)
    have h2 := abs_log_div_qd_le_two_ang hd (zwB_pos P hd hε0 hε1 B w) (zwB_bounds P hd hε0 hε1 B w).2
    have h3 : 2 * ((R₀ : ℝ) * Real.sqrt (lamc d) * ε) ≤ 2 * ((R₀ : ℝ) * Real.sqrt (lamc d) * ε₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεle (by positivity)) (by norm_num)
    linarith only [h1, h2, h3, h2ssm, hssm_le, hε_err]
  · have hl_child : P.live (ext w (π, j)) := hall_live (π, j)
    have hzc_eq : zcB P ε B w π j = zwB P ε B (ext w (π, j)) := by unfold zcB; rw [if_pos hl_child]
    rw [hzc_eq]
    obtain ⟨st1, hst1⟩ := Option.isSome_iff_exists.1 hl_child
    have hstep : P.step st (π, j) = some st1 := by
      have : (P.run w).bind (fun s0 => P.step s0 (π, j)) = some st1 := hst1
      rwa [hst] at this
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hstep
    have I := stateInv_of_run P hst
    have hadj : P.GS.Adj st.cur u := ⟨(P.slot_adj st.cur st.pred _ u hu).1, I.sub I.cur_mem, I.sub huR⟩
    have hnh1 : ¬ hitBall P.GS (R₀ + 2) u B := fun ⟨v, hv_mem, hBv⟩ => by
      obtain ⟨p, hp⟩ := (mem_filter.1 hv_mem).2
      exact hnh ⟨v, mem_filter.2 ⟨mem_univ _, ⟨SimpleGraph.Walk.cons hadj p, by simp; omega⟩⟩, hBv⟩
    have hF1 : (P.toTree hd).FullR R₀ (ext w (π, j)) :=
      hFull_mono R₀ (R₀ + 1) (ext w (π, j)) (by omega) (hFull2 (π, j)).2
    have h1 := ang_near_of_fullR P hd hssm hε0 hε1 B R₀ (ext w (π, j)) hst1 hF1 hnh1
    have h2 := abs_log_div_qd_le_two_ang hd (zwB_pos P hd hε0 hε1 B (ext w (π, j)))
      (zwB_bounds P hd hε0 hε1 B (ext w (π, j))).2
    have h3 : 2 * ((R₀ : ℝ) * Real.sqrt (lamc d) * ε) ≤ 2 * ((R₀ : ℝ) * Real.sqrt (lamc d) * ε₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεle (by positivity)) (by norm_num)
    linarith only [h1, h2, h3, h2ssm, hssm_le, hε_err]

/-! ### 5.2. Elementary Taylor, permutation-average, and sibling helpers -/

/-- Second-order Taylor expansion of `fScal d m` for `|m| ≤ 1 / (20 d²)`. -/
theorem fScal_taylor2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : |m| ≤ 1 / (20 * (d : ℝ) ^ 2)) :
    |fScal d m + m + ((d : ℝ) - 1) / 2 * m ^ 2| ≤ 10 * (d : ℝ) ^ 2 * |m| ^ 3 ∧
    |fScal d m + m| ≤ (d : ℝ) * m ^ 2 ∧
    |fScal d m| ≤ 2 * |m| := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hM0 : 0 ≤ |m| := abs_nonneg m
  have hm2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
  have hd2m : (d : ℝ) ^ 2 * |m| ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at hm; nlinarith
  have hdm : (d : ℝ) * |m| ≤ 1 / 40 := by nlinarith
  have hm1 : |m| ≤ 1 / 80 := by nlinarith
  set u : ℝ := (Real.exp ((d : ℝ) * m) - 1) / (d : ℝ) with hu_def
  have hf_eq : fScal d m = -Real.log (1 + u) := by
    unfold fScal
    congr 1
    rw [hu_def]; unfold qd; field_simp; ring
  have hexp := tf_exp3 (u := (d : ℝ) * m) (by rw [abs_mul, abs_of_pos hd0]; linarith)
  rw [abs_mul, abs_of_pos hd0] at hexp
  have hexp' : |Real.exp ((d : ℝ) * m) - 1 - (d : ℝ) * m - ((d : ℝ) * m) ^ 2 / 2| ≤ (d : ℝ) ^ 3 * |m| ^ 3 := by
    calc _ ≤ ((d : ℝ) * |m|) ^ 3 := hexp
      _ = (d : ℝ) ^ 3 * |m| ^ 3 := by ring
  set r : ℝ := u - (m + (d : ℝ) * m ^ 2 / 2) with hr_def
  have hr_le : |r| ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by
    have hre : r = (Real.exp ((d : ℝ) * m) - 1 - (d : ℝ) * m - ((d : ℝ) * m) ^ 2 / 2) / (d : ℝ) := by
      rw [hr_def, hu_def]; field_simp; ring
    rw [hre, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |Real.exp ((d : ℝ) * m) - 1 - (d : ℝ) * m - ((d : ℝ) * m) ^ 2 / 2|
        ≤ (d : ℝ) ^ 3 * |m| ^ 3 := hexp'
      _ = (d : ℝ) ^ 2 * |m| ^ 3 * (d : ℝ) := by ring
  have hu_le : |u| ≤ 2 * |m| := by
    have heq : u = m + ((d : ℝ) * m ^ 2 / 2 + r) := by rw [hr_def]; ring
    rw [heq]
    have h1 := abs_add_le m ((d : ℝ) * m ^ 2 / 2 + r)
    have h2 := abs_add_le ((d : ℝ) * m ^ 2 / 2) r
    have h3 : |(d : ℝ) * m ^ 2 / 2| = (d : ℝ) * |m| ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hd0, abs_of_nonneg (sq_nonneg m), hm2]; norm_num
    have h4 : (d : ℝ) * |m| ^ 2 / 2 ≤ |m| / 80 := by nlinarith
    have h5 : (d : ℝ) ^ 2 * |m| ^ 3 ≤ |m| / 20 := by
      have : |m| ^ 2 ≤ |m| := by nlinarith
      nlinarith
    linarith
  have hlog := tf_log2 (u := u) (by linarith)
  have hlog2 : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 16 * |m| ^ 3 := by
    have hpow : |u| ^ 3 ≤ (2 * |m|) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le 3
    have : 2 * (2 * |m|) ^ 3 = 16 * |m| ^ 3 := by ring
    linarith
  set q : ℝ := (d : ℝ) * m ^ 2 / 2 + r with hq_def
  have hq_le : |q| ≤ (d : ℝ) * |m| ^ 2 := by
    have h1 := abs_add_le ((d : ℝ) * m ^ 2 / 2) r
    have h2 : |(d : ℝ) * m ^ 2 / 2| = (d : ℝ) * |m| ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hd0, abs_of_nonneg (sq_nonneg m), hm2]; norm_num
    have h3 : (d : ℝ) ^ 2 * |m| ^ 3 ≤ (d : ℝ) * |m| ^ 2 / 2 := by
      have : (d : ℝ) * |m| ≤ 1 / 2 := by linarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hd0.le (sq_nonneg |m|))
      nlinarith
    linarith
  have hu_eq : u = m + q := by rw [hq_def, hr_def]; ring
  have halg : -(Real.log (1 + u)) + m + ((d : ℝ) - 1) / 2 * m ^ 2 =
      -(Real.log (1 + u) - u + u ^ 2 / 2) - r + m * q + q ^ 2 / 2 := by
    rw [hu_eq, hq_def]; ring
  have hmain : |fScal d m + m + ((d : ℝ) - 1) / 2 * m ^ 2| ≤ 10 * (d : ℝ) ^ 2 * |m| ^ 3 := by
    rw [hf_eq, halg]
    have t1 := abs_add_le (-(Real.log (1 + u) - u + u ^ 2 / 2) - r + m * q) (q ^ 2 / 2)
    have t2 := abs_add_le (-(Real.log (1 + u) - u + u ^ 2 / 2) - r) (m * q)
    have t3 := abs_sub (-(Real.log (1 + u) - u + u ^ 2 / 2)) r
    rw [abs_neg] at t3
    have hmq : |m * q| ≤ (d : ℝ) * |m| ^ 3 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hq_le hM0
      nlinarith
    have hq2 : |q ^ 2 / 2| ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have hsq : |q| ^ 2 ≤ ((d : ℝ) * |m| ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg q) hq_le 2
      have h1 : ((d : ℝ) * |m| ^ 2) ^ 2 = (d : ℝ) ^ 2 * |m| ^ 3 * |m| := by ring
      have h2 : (d : ℝ) ^ 2 * |m| ^ 3 * |m| ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by
        have hnn : 0 ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by positivity
        nlinarith only [hnn, hm1]
      linarith only [hsq, h1, h2, show (0 : ℝ) ≤ |q| ^ 2 from sq_nonneg _]
    have h16 : 16 * |m| ^ 3 ≤ 4 * (d : ℝ) ^ 2 * |m| ^ 3 := by
      have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
      have hnn : 0 ≤ |m| ^ 3 := pow_nonneg hM0 3
      nlinarith only [this, hnn]
    have hd1 : (d : ℝ) * |m| ^ 3 ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
      have hnn : 0 ≤ |m| ^ 3 := pow_nonneg hM0 3
      nlinarith only [this, hnn]
    have hdm3 : 0 ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by positivity
    linarith only [t1, t2, t3, hlog2, hr_le, hmq, hq2, h16, hd1, hdm3]
  have hlin : |fScal d m + m| ≤ (d : ℝ) * m ^ 2 := by
    have heq : fScal d m + m = (fScal d m + m + ((d : ℝ) - 1) / 2 * m ^ 2) - ((d : ℝ) - 1) / 2 * m ^ 2 := by ring
    rw [heq]
    have htri := abs_sub (fScal d m + m + ((d : ℝ) - 1) / 2 * m ^ 2) (((d : ℝ) - 1) / 2 * m ^ 2)
    have hterm : |((d : ℝ) - 1) / 2 * m ^ 2| = ((d : ℝ) - 1) / 2 * m ^ 2 :=
      abs_of_nonneg (mul_nonneg (by linarith only [hd2]) (sq_nonneg m))
    have herr : 10 * (d : ℝ) ^ 2 * |m| ^ 3 ≤ m ^ 2 / 2 := by
      have h1 : 10 * ((d : ℝ) ^ 2 * |m|) ≤ 1 / 2 := by linarith only [hd2m]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg |m|)
      rw [hm2]; nlinarith only [h2]
    have hm2_half : (d : ℝ) / 2 * m ^ 2 ≤ (d : ℝ) * m ^ 2 := by nlinarith only [hd0, sq_nonneg m]
    linarith only [htri, hterm, herr, hmain, hm2_half]
  have hbd : |fScal d m| ≤ 2 * |m| := by
    have heq : fScal d m = (fScal d m + m) - m := by ring
    rw [heq]
    have htri := abs_sub (fScal d m + m) m
    have h1 : (d : ℝ) * m ^ 2 ≤ |m| := by
      rw [hm2]
      have h2 := mul_le_mul_of_nonneg_right hdm hM0
      nlinarith only [h2, hM0]
    linarith only [htri, hlin, h1]
  exact ⟨hmain, hlin, hbd⟩

theorem sum_fin_cast (n : ℕ) : 2 * ∑ j : Fin n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]; ring

theorem sum_fin_sq (n : ℕ) :
    6 * ∑ j : Fin n, ((j : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]; ring

theorem sum_fin_centered_sq (n : ℕ) :
    12 * ∑ j : Fin n, ((j : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have hexp : ∀ j : Fin n, ((j : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (j : ℝ) ^ 2 - ((n : ℝ) - 1) * (j : ℝ) + (((n : ℝ) - 1) / 2) ^ 2 := fun j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := sum_fin_cast n
  have h2 := sum_fin_sq n
  calc 12 * ((∑ j : Fin n, (j : ℝ) ^ 2) - ((n : ℝ) - 1) * (∑ j : Fin n, (j : ℝ)) +
        (n : ℝ) * (((n : ℝ) - 1) / 2) ^ 2)
      = 2 * (6 * ∑ j : Fin n, (j : ℝ) ^ 2) - 6 * ((n : ℝ) - 1) * (2 * ∑ j : Fin n, (j : ℝ)) +
        3 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by ring
    _ = 2 * ((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) -
        6 * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1)) +
        3 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by rw [h2, h1]
    _ = (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by ring

/-- Average of `f (π k)` over `π ∈ Perm(Fin d)` equals the average of `f s` over `s ∈ Fin d`. -/
theorem sum_perm_apply (d : ℕ) (k : Fin d) (f : Fin d → ℝ) :
    (d : ℝ) * ∑ π : Equiv.Perm (Fin d), f (π k) = (d.factorial : ℝ) * ∑ s : Fin d, f s := by
  have heq : ∀ a : Fin d, ∑ π : Equiv.Perm (Fin d), f (π a) = ∑ π : Equiv.Perm (Fin d), f (π k) := fun a => by
    let e : Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin d) :=
      { toFun := fun π => π * Equiv.swap k a
        invFun := fun π => π * Equiv.swap k a
        left_inv := fun π => by simp [mul_assoc]
        right_inv := fun π => by simp [mul_assoc] }
    rw [← Fintype.sum_equiv e (fun π => f (π k)) (fun π => f (π a))]
    intro π
    simp [e, Equiv.Perm.mul_apply]
  have h1 : (d : ℝ) * ∑ π : Equiv.Perm (Fin d), f (π k) =
      ∑ a : Fin d, ∑ π : Equiv.Perm (Fin d), f (π a) := by
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ π : Equiv.Perm (Fin d), ∑ a : Fin d, f (π a) = ∑ s : Fin d, f s := fun π =>
    Fintype.sum_equiv π (fun a => f (π a)) f (fun _ => rfl)
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Log-vacancy of the current history under `lamB`. -/
def xB {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) : ℝ :=
  Real.log (zwB P ε B w / qd d)

/-- Log-vacancy of child `(π, j)` under `lamB`. -/
def xcB {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  Real.log (zcB P ε B w π j / qd d)

/-- Unordered child log-vacancy at slot `s` (before erasing earlier siblings). -/
def unordXB {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) (st : WalkState V) (s : Fin d) : ℝ :=
  match P.slots st.cur st.pred s with
  | some u => Real.log (SCGen.vacf P.G (lamB P ε B) (st.R.erase st.cur) u / qd d)
  | none => 0

/-- Telescoping sibling deletions: `|xcB w π j - unordXB st (π j)| ≤ d * sibB w`. -/
theorem xcB_sub_unordXB_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool)
    {t : ℕ} (w : Word d t) {st : WalkState V} (hst : P.run w = some st)
    (hall : ∀ ℓ : Letter d, P.live (ext w ℓ)) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    |xcB P ε B w π j - unordXB P ε B st (π j)| ≤ (d : ℝ) * sibB P hd ε B w := by
  classical
  have hlam : ∀ v, 0 ≤ lamB P ε B v := fun v => (lamB_bounds P hd hε0 hε1 B v).1
  have hq : 0 < qd d := qd_pos hd
  -- Every slot `s` maps to `some u` with `u ∈ st.R`
  have hslot_mem : ∀ s : Fin d, ∃ u : V, P.slots st.cur st.pred s = some u ∧ u ∈ st.R := by
    intro s
    have hlive : P.live (ext w (Equiv.swap ⟨0, by omega⟩ s, ⟨0, by omega⟩)) :=
      hall (Equiv.swap ⟨0, by omega⟩ s, ⟨0, by omega⟩)
    obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.1 hlive
    have hstep : P.step st (Equiv.swap ⟨0, by omega⟩ s, ⟨0, by omega⟩) = some st' := by
      have : (P.run w).bind (fun s0 => P.step s0 _) = some st' := hst'
      rwa [hst] at this
    obtain ⟨u, hu, huR, _⟩ := P.step_eq_some hstep
    simp only [Equiv.swap_apply_left] at hu
    exact ⟨u, hu, huR⟩
  obtain ⟨z, hz_slot, hzR⟩ := hslot_mem (π j)
  -- Express `zcB w π j` via `earlierN`
  have hzc_val : zcB P ε B w π j =
      SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π j) z := by
    unfold zcB zwB
    rw [if_pos (hall (π, j))]
    have hrun : P.run (ext w (π, j)) = P.step st (π, j) := by rw [DirectedProblem.run_ext, hst]; rfl
    rw [hrun]
    unfold DirectedProblem.step
    simp only [hz_slot, hzR, ↓reduceIte, AH.earlier_eq_earlierN]
  -- Telescope `k = 0, ..., j`
  have htel : ∀ k : ℕ, k ≤ (j : ℕ) →
      |Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π k) z) -
        Real.log (SCGen.vacf P.G (lamB P ε B) (st.R.erase st.cur) z)| ≤
        (k : ℝ) * sibB P hd ε B w := by
    intro k
    induction k with
    | zero =>
      intro _
      have he0 : AH.earlierN P st π 0 = ∅ := by simp [AH.earlierN]
      rw [he0, sdiff_empty, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ k ih =>
      intro hkj
      have hk_lt : k < d := lt_of_lt_of_le (Nat.lt_of_succ_le hkj) j.isLt.le
      obtain ⟨u, hu_slot, huR⟩ := hslot_mem (π ⟨k, hk_lt⟩)
      set S : Finset (Fin d) := (univ.filter (fun r : Fin d => (r : ℕ) < k)).image π
      have hS_bi : AH.earlierN P st π k = S.biUnion (fun s => (P.slots st.cur st.pred s).toFinset) := by
        ext x; simp [AH.earlierN, S]
      have hne_idx : π ⟨k, hk_lt⟩ ≠ π j := fun h => by
        have hval : k = (j : ℕ) := congrArg Fin.val (π.injective h)
        omega
      have ha_notS : π ⟨k, hk_lt⟩ ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro r hr heq
        have hval : (r : ℕ) = k := congrArg Fin.val (π.injective heq)
        omega
      have hb_notS : π j ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro r hr heq
        have hval : (r : ℕ) = (j : ℕ) := congrArg Fin.val (π.injective heq)
        omega
      have hTS_succ : (st.R.erase st.cur) \ AH.earlierN P st π (k + 1) =
          ((st.R.erase st.cur) \ AH.earlierN P st π k).erase u := by
        rw [AH.earlierN_succ P st π k hk_lt, hu_slot]
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Option.toFinset_some,
          Finset.mem_singleton, Finset.mem_erase]; tauto
      have hstep : |Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π (k + 1)) z) -
            Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π k) z)| ≤
            sibB P hd ε B w := by
        have hsp : sibPair P ε B st S (π ⟨k, hk_lt⟩) (π j) =
            |Real.log (SCGen.vacf P.G (lamB P ε B) (((st.R.erase st.cur) \ AH.earlierN P st π k).erase u) z) -
              Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π k) z)| := by
          unfold sibPair
          rw [hu_slot, hz_slot]; dsimp only
          rw [if_pos ⟨huR, hzR, hne_idx, ha_notS, hb_notS⟩, ← hS_bi]
        rw [hTS_succ, ← hsp]
        exact sibPair_le_sibB P hd ε B w hst S (π ⟨k, hk_lt⟩) (π j)
      have htri := abs_sub_le
        (Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π (k + 1)) z))
        (Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π k) z))
        (Real.log (SCGen.vacf P.G (lamB P ε B) (st.R.erase st.cur) z))
      have hih := ih (Nat.le_of_succ_le hkj)
      push_cast; linarith
  have hdiff : xcB P ε B w π j - unordXB P ε B st (π j) =
      Real.log (SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π j) z) -
        Real.log (SCGen.vacf P.G (lamB P ε B) (st.R.erase st.cur) z) := by
    unfold xcB unordXB
    rw [hzc_val, hz_slot]; dsimp only
    have hv1 : 0 < SCGen.vacf P.G (lamB P ε B) ((st.R.erase st.cur) \ AH.earlierN P st π j) z :=
      div_pos (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _)) (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _))
    have hv2 : 0 < SCGen.vacf P.G (lamB P ε B) (st.R.erase st.cur) z :=
      div_pos (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _)) (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam _))
    rw [Real.log_div hv1.ne' hq.ne', Real.log_div hv2.ne' hq.ne']; ring
  rw [hdiff]
  have h1 := htel (j : ℕ) le_rfl
  have hj_le : ((j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast j.isLt.le
  exact h1.trans (mul_le_mul_of_nonneg_right hj_le (sibB_nonneg P hd ε B w))

/-! ### 5.3. Quadratic-corrected telescoping potential, row Taylor bound at `3/2`, and `(Y4)` at `5/4` -/

/-- Quadratic-corrected log-vacancy potential `P_a(x) = ((3 - d)/4) x - a x²`. -/
def Ppot (d : ℕ) (a x : ℝ) : ℝ := ((3 - (d : ℝ)) / 4) * x - a * x ^ 2

/-- Telescoping step log-increment `L(w, ℓ)` for `AwB` with potential `Ppot d a`. -/
def Lstep {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) (a : ℝ) : Factor d := fun _ w ℓ =>
  xB P ε B w + (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
    Ppot d a (xcB P ε B w ℓ.1 ℓ.2) - Ppot d a (xB P ε B w)

/-- Positivity of `AwB` on every live word. -/
theorem AwB_pos {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) :
    ∀ {t : ℕ} (w : Word d t), 0 < AwB P ε B t w
  | 0, _ => by simp [AwB]
  | t + 1, w => by
    simp only [AwB]
    exact mul_pos (mul_pos (AwB_pos P hd hε0 hε1 B (Fin.tail w))
      (div_pos (zwB_pos P hd hε0 hε1 B _) (qd_pos hd)))
      (Finset.prod_pos fun j _ => div_pos (zcB_pos P hd hε0 hε1 B _ _ _) (qd_pos hd))

/-- Telescoping identity: on live `w`, `moveSum (Lstep) = log AwB + Ppot(xB w) - Ppot(xB root)`. -/
theorem moveSum_Lstep_eq {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (B : V → Bool) (a : ℝ) :
    ∀ {t : ℕ} (w : Word d t), P.live w →
      moveSum (Lstep P ε B a) t w =
        Real.log (AwB P ε B t w) + Ppot d a (xB P ε B w) - Ppot d a (xB P ε B (hroot d))
  | 0, w, _ => by
    have hw : w = hroot d := Subsingleton.elim w (hroot d)
    subst hw
    simp [moveSum, AwB]
  | t + 1, w, hw => by
    have htail : P.live (Fin.tail w) := P.sdl_live_tail w hw
    have ih := moveSum_Lstep_eq P hd hε0 hε1 B a (Fin.tail w) htail
    have hstep_m : moveSum (Lstep P ε B a) (t + 1) w =
        moveSum (Lstep P ε B a) t (Fin.tail w) + Lstep P ε B a t (Fin.tail w) (w 0) := rfl
    have hext_self : ext (Fin.tail w) (w 0) = w := s1_ext_self w
    have hxc_w : xcB P ε B (Fin.tail w) (w 0).1 (w 0).2 = xB P ε B w := by
      unfold xcB xB zcB
      rw [hext_self, if_pos hw]
    have hlog_AwB : Real.log (AwB P ε B (t + 1) w) =
        Real.log (AwB P ε B t (Fin.tail w)) + xB P ε B (Fin.tail w) +
          ∑ k ∈ univ.filter (fun k : Fin d => k < (w 0).2), xcB P ε B (Fin.tail w) (w 0).1 k := by
      simp only [AwB]
      rw [Real.log_mul (mul_pos (AwB_pos P hd hε0 hε1 B _) (div_pos (zwB_pos P hd hε0 hε1 B _) (qd_pos hd))).ne'
          (Finset.prod_pos fun j _ => div_pos (zcB_pos P hd hε0 hε1 B _ _ _) (qd_pos hd)).ne',
        Real.log_mul (AwB_pos P hd hε0 hε1 B _).ne' (div_pos (zwB_pos P hd hε0 hε1 B _) (qd_pos hd)).ne',
        Real.log_prod fun j _ => (div_pos (zcB_pos P hd hε0 hε1 B _ _ _) (qd_pos hd)).ne']
      rfl
    rw [hstep_m, ih, hlog_AwB]
    unfold Lstep
    rw [hxc_w]
    ring

/-- Helper for `y4_row_exp_bound` Step D: second-moment bound `avgL (Lstep^2)` on an unflagged row. -/
private theorem y4_unflagged_L2_bound {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) {ε : ℝ} (B : V → Bool) {a δ m tv : ℝ} {t : ℕ}
    (w : Word d t) (ha_nn : 0 ≤ a) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (htv0 : 0 ≤ tv)
    (htv_half : tv ≤ 1 / 2) (hx_sm : |xB P ε B w| ≤ δ)
    (hxc_sm : ∀ π j, |xcB P ε B w π j| ≤ δ) (hm_sm : |m| ≤ δ)
    (hx_fScal : 0 ≤ xB P ε B w - fScal d m ∧ xB P ε B w - fScal d m ≤ 2 * tv)
    (hft : |fScal d m + m + ((d : ℝ) - 1) / 2 * m ^ 2| ≤ 10 * (d : ℝ) ^ 2 * |m| ^ 3 ∧
      |fScal d m + m| ≤ (d : ℝ) * m ^ 2 ∧ |fScal d m| ≤ 2 * |m|) :
    let e : Equiv.Perm (Fin d) → Fin d → ℝ := fun π j => xcB P ε B w π j - m
    let vbar : ℝ := DeletionTree.avgL (fun ℓ => e ℓ.1 ℓ.2 ^ 2)
    DeletionTree.avgL (fun ℓ => Lstep P ε B a t w ℓ ^ 2) ≤
      (3 / 2) * (((d : ℝ) ^ 2 - 1) / 12) * m ^ 2 +
        (48 * (d : ℝ) ^ 2 + 12 * a ^ 2 * δ ^ 2) * vbar +
        12 * ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2 * m ^ 2 +
        12 * (2 * (d : ℝ) + 2 * a) ^ 2 * tv := by
  classical
  intro e vbar
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  have hpt_L2 : ∀ ℓ : Letter d, Lstep P ε B a t w ℓ ^ 2 ≤
      (3 / 2) * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 * m ^ 2 +
      24 * (d : ℝ) * (∑ k : Fin d, e ℓ.1 k ^ 2) +
      (24 * (d : ℝ) ^ 2 + 12 * a ^ 2 * δ ^ 2) * e ℓ.1 ℓ.2 ^ 2 +
      12 * ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2 * m ^ 2 +
      12 * (2 * (d : ℝ) + 2 * a) ^ 2 * tv := fun ℓ => by
    set A_ℓ : ℝ := (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) * m
    set B_ℓ : ℝ := Lstep P ε B a t w ℓ - A_ℓ
    have hAB_sq : Lstep P ε B a t w ℓ ^ 2 ≤ (3 / 2) * A_ℓ ^ 2 + 3 * B_ℓ ^ 2 := by
      have : Lstep P ε B a t w ℓ = A_ℓ + B_ℓ := by simp only [B_ℓ]; ring
      rw [this]; nlinarith only [sq_nonneg (A_ℓ - 2 * B_ℓ)]
    have hB_eq : B_ℓ =
        ((∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k) + ((3 - (d : ℝ)) / 4) * e ℓ.1 ℓ.2) +
        ((d : ℝ) + 1) / 4 * (xB P ε B w + m) +
        a * (xB P ε B w ^ 2 - xcB P ε B w ℓ.1 ℓ.2 ^ 2) := by
      have hsum_e : ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k =
          ((ℓ.2 : ℕ) : ℝ) * m + ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k := by
        have : ∀ k, xcB P ε B w ℓ.1 k = m + e ℓ.1 k := fun k => by simp only [e]; ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, AH.card_filter_lt_fin, nsmul_eq_mul]
      have hxc_e : xcB P ε B w ℓ.1 ℓ.2 = m + e ℓ.1 ℓ.2 := by simp only [e]; ring
      simp only [B_ℓ, A_ℓ, Lstep, Ppot]
      rw [hsum_e]
      nth_rw 1 [hxc_e]
      ring
    set u₁ : ℝ := |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k| + (d : ℝ) * |e ℓ.1 ℓ.2|
    set u₂ : ℝ := ((d : ℝ) ^ 2 + 3 * a) * δ * |m|
    set u₃ : ℝ := a * δ * |e ℓ.1 ℓ.2|
    set u₄ : ℝ := (2 * (d : ℝ) + 2 * a) * tv
    have hB_abs : |B_ℓ| ≤ u₁ + u₂ + u₃ + u₄ := by
      rw [hB_eq]
      have h1 : |(∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k) +
          ((3 - (d : ℝ)) / 4) * e ℓ.1 ℓ.2| ≤ u₁ := by
        have t := abs_add_le (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k)
          (((3 - (d : ℝ)) / 4) * e ℓ.1 ℓ.2)
        rw [abs_mul] at t
        have hc : |(3 - (d : ℝ)) / 4| ≤ (d : ℝ) := by rw [abs_le]; constructor <;> linarith only [hd2]
        have hm := mul_le_mul_of_nonneg_right hc (abs_nonneg (e ℓ.1 ℓ.2))
        simp only [u₁]; linarith only [t, hm]
      have hxm : |xB P ε B w + m| ≤ 2 * tv + (d : ℝ) * δ * |m| := by
        have heq : xB P ε B w + m = (xB P ε B w - fScal d m) + (fScal d m + m) := by ring
        rw [heq]
        have t := abs_add_le (xB P ε B w - fScal d m) (fScal d m + m)
        have h1' : |xB P ε B w - fScal d m| ≤ 2 * tv := by rw [abs_of_nonneg hx_fScal.1]; exact hx_fScal.2
        have h2' : (d : ℝ) * m ^ 2 ≤ (d : ℝ) * δ * |m| := by
          rw [← sq_abs m, sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_sm hd0.le) (abs_nonneg m)
        linarith only [t, h1', h2', hft.2.1]
      have h2 : |((d : ℝ) + 1) / 4 * (xB P ε B w + m)| ≤ 2 * (d : ℝ) * tv + (d : ℝ) ^ 2 * δ * |m| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 4)]
        have hd_le : ((d : ℝ) + 1) / 4 ≤ (d : ℝ) := by linarith only [hd2]
        have ha := mul_le_mul_of_nonneg_right hd_le (abs_nonneg (xB P ε B w + m))
        have hb := mul_le_mul_of_nonneg_left hxm hd0.le
        have hdist : (d : ℝ) * (2 * tv + (d : ℝ) * δ * |m|) = 2 * (d : ℝ) * tv + (d : ℝ) ^ 2 * δ * |m| := by ring
        linarith only [ha, hb, hdist]
      have h3 : |a * (xB P ε B w ^ 2 - xcB P ε B w ℓ.1 ℓ.2 ^ 2)| ≤
          a * δ * (3 * |m| + |e ℓ.1 ℓ.2| + 2 * tv) := by
        rw [abs_mul, abs_of_nonneg ha_nn]
        have hx_lin : |xB P ε B w| ≤ 2 * |m| + 2 * tv := by
          have heq : xB P ε B w = (xB P ε B w - fScal d m) + fScal d m := by ring
          rw [heq]
          have t := abs_add_le (xB P ε B w - fScal d m) (fScal d m)
          rw [abs_of_nonneg hx_fScal.1] at t
          linarith only [t, hx_fScal.2, hft.2.2]
        have hxc_lin : |xcB P ε B w ℓ.1 ℓ.2| ≤ |m| + |e ℓ.1 ℓ.2| := by
          have : xcB P ε B w ℓ.1 ℓ.2 = m + e ℓ.1 ℓ.2 := by simp only [e]; ring
          rw [this]; exact abs_add_le _ _
        have hsq : |xB P ε B w ^ 2 - xcB P ε B w ℓ.1 ℓ.2 ^ 2| ≤ δ * (|xB P ε B w| + |xcB P ε B w ℓ.1 ℓ.2|) := by
          have t := abs_sub (xB P ε B w ^ 2) (xcB P ε B w ℓ.1 ℓ.2 ^ 2)
          rw [abs_pow, abs_pow] at t
          have h1' : |xB P ε B w| ^ 2 ≤ δ * |xB P ε B w| := by nlinarith only [hx_sm, abs_nonneg (xB P ε B w)]
          have h2' : |xcB P ε B w ℓ.1 ℓ.2| ^ 2 ≤ δ * |xcB P ε B w ℓ.1 ℓ.2| := by
            nlinarith only [abs_nonneg (xcB P ε B w ℓ.1 ℓ.2), hxc_sm ℓ.1 ℓ.2]
          linarith only [t, h1', h2']
        have hsum_lin : |xB P ε B w| + |xcB P ε B w ℓ.1 ℓ.2| ≤ 3 * |m| + |e ℓ.1 ℓ.2| + 2 * tv := by
          linarith only [hx_lin, hxc_lin]
        exact (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hsum_lin hδ_pos.le)) ha_nn).trans
          (le_of_eq (by ring))
      have t1 := abs_add_le ((∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k) +
        ((3 - (d : ℝ)) / 4) * e ℓ.1 ℓ.2 + ((d : ℝ) + 1) / 4 * (xB P ε B w + m))
        (a * (xB P ε B w ^ 2 - xcB P ε B w ℓ.1 ℓ.2 ^ 2))
      have t2 := abs_add_le ((∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k) +
        ((3 - (d : ℝ)) / 4) * e ℓ.1 ℓ.2) (((d : ℝ) + 1) / 4 * (xB P ε B w + m))
      have h2a : a * δ * (2 * tv) ≤ 2 * a * tv := by
        have h1' := mul_le_mul_of_nonneg_right hδ_le1 (mul_nonneg ha_nn (by linarith only [htv0] : 0 ≤ 2 * tv))
        linarith only [h1', show a * δ * (2 * tv) = δ * (a * (2 * tv)) by ring,
          show 1 * (a * (2 * tv)) = 2 * a * tv by ring]
      have h3_exp : a * δ * (3 * |m| + |e ℓ.1 ℓ.2| + 2 * tv) =
          3 * a * δ * |m| + a * δ * |e ℓ.1 ℓ.2| + a * δ * (2 * tv) := by ring
      have hsum_u : u₁ + (2 * (d : ℝ) * tv + (d : ℝ) ^ 2 * δ * |m|) +
          (3 * a * δ * |m| + a * δ * |e ℓ.1 ℓ.2| + 2 * a * tv) = u₁ + u₂ + u₃ + u₄ := by
        simp only [u₂, u₃, u₄]; ring
      linarith only [t1, t2, h1, h2, h3, h3_exp, h2a, hsum_u]
    have hB_sq : B_ℓ ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
      have h1 : B_ℓ ^ 2 ≤ (u₁ + u₂ + u₃ + u₄) ^ 2 := by
        rw [← sq_abs B_ℓ]; exact pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
      have h2 : (u₁ + u₂ + u₃ + u₄) ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
        nlinarith only [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₁ - u₄),
          sq_nonneg (u₂ - u₃), sq_nonneg (u₂ - u₄), sq_nonneg (u₃ - u₄)]
      exact h1.trans h2
    have hu1_sq : u₁ ^ 2 ≤ 2 * (d : ℝ) * (∑ k : Fin d, e ℓ.1 k ^ 2) + 2 * (d : ℝ) ^ 2 * e ℓ.1 ℓ.2 ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (fun k : Fin d => k < ℓ.2)) (f := fun k => e ℓ.1 k)
      have hsub : ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k ^ 2 ≤ ∑ k : Fin d, e ℓ.1 k ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hcard : ((univ.filter (fun k : Fin d => k < ℓ.2)).card : ℝ) ≤ (d : ℝ) := by
        rw [AH.card_filter_lt_fin]; exact_mod_cast ℓ.2.isLt.le
      have hsum_sq : |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k| ^ 2 ≤
          (d : ℝ) * ∑ k : Fin d, e ℓ.1 k ^ 2 := by
        rw [sq_abs]
        exact hcs.trans (mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd0.le)
      simp only [u₁]
      have h2ab : (|∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k| + (d : ℝ) * |e ℓ.1 ℓ.2|) ^ 2 ≤
          2 * |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k| ^ 2 + 2 * ((d : ℝ) * |e ℓ.1 ℓ.2|) ^ 2 := by
        nlinarith only [sq_nonneg (|∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), e ℓ.1 k| - (d : ℝ) * |e ℓ.1 ℓ.2|)]
      rw [sq_abs] at hsum_sq
      rw [mul_pow, sq_abs, sq_abs] at h2ab
      have hmul2 := mul_le_mul_of_nonneg_left hsum_sq (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h2ab, hmul2,
        show 2 * ((d : ℝ) * ∑ k : Fin d, e ℓ.1 k ^ 2) = 2 * (d : ℝ) * ∑ k : Fin d, e ℓ.1 k ^ 2 by ring,
        show 2 * ((d : ℝ) ^ 2 * e ℓ.1 ℓ.2 ^ 2) = 2 * (d : ℝ) ^ 2 * e ℓ.1 ℓ.2 ^ 2 by ring]
    have hu2_sq : u₂ ^ 2 = ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2 * m ^ 2 := by
      simp only [u₂]; rw [mul_pow, sq_abs]; ring
    have hu3_sq : u₃ ^ 2 = a ^ 2 * δ ^ 2 * e ℓ.1 ℓ.2 ^ 2 := by
      simp only [u₃]; rw [mul_pow, sq_abs]; ring
    have hu4_sq : u₄ ^ 2 ≤ (2 * (d : ℝ) + 2 * a) ^ 2 * tv := by
      simp only [u₄, mul_pow]
      have : tv ^ 2 ≤ tv := by nlinarith only [htv0, htv_half]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have hA_eq : A_ℓ ^ 2 = (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 * m ^ 2 := by
      simp only [A_ℓ, mul_pow]
    rw [hA_eq] at hAB_sq
    linarith only [hAB_sq, hB_sq, hu1_sq, hu2_sq, hu3_sq, hu4_sq]
  have havg_cent : DeletionTree.avgL (fun ℓ : Letter d => (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 * m ^ 2) =
      (((d : ℝ) ^ 2 - 1) / 12) * m ^ 2 := by
    unfold DeletionTree.avgL
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hc := sum_fin_centered_sq d
    have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
    have hsc : ∑ j : Fin d, (((j : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 = (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
      linarith only [hc]
    rw [hsc, Nat.cast_mul]
    calc ((d.factorial : ℝ) * (d : ℝ))⁻¹ * ((d.factorial : ℝ) * ((d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 * m ^ 2))
        = (((d.factorial : ℝ) * (d : ℝ))⁻¹ * ((d.factorial : ℝ) * (d : ℝ))) * ((((d : ℝ) ^ 2 - 1) / 12) * m ^ 2) := by ring
      _ = (((d : ℝ) ^ 2 - 1) / 12) * m ^ 2 := by rw [inv_mul_cancel₀ (mul_ne_zero hfac0 hd0.ne'), one_mul]
  have havg_esum : DeletionTree.avgL (fun ℓ : Letter d => ∑ k : Fin d, e ℓ.1 k ^ 2) = (d : ℝ) * vbar := by
    unfold vbar DeletionTree.avgL
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ π : Equiv.Perm (Fin d), ∑ _j : Fin d, ∑ k : Fin d, e π k ^ 2 =
        (d : ℝ) * ∑ k : Fin d, e π k ^ 2 := fun π => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  have hmono := DeletionTree.am_avgL_mono hpt_L2
  rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_add, DeletionTree.am_avgL_add, DeletionTree.am_avgL_add,
    DeletionTree.am_avgL_const hd, DeletionTree.am_avgL_const hd] at hmono
  have hA_smul : DeletionTree.avgL (fun ℓ : Letter d => (3 / 2) * (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 * m ^ 2) =
      (3 / 2) * ((((d : ℝ) ^ 2 - 1) / 12) * m ^ 2) := by
    rw [← havg_cent, ← DeletionTree.am_avgL_smul]; congr 1; funext ℓ; ring
  have hE_smul : DeletionTree.avgL (fun ℓ : Letter d => 24 * (d : ℝ) * ∑ k : Fin d, e ℓ.1 k ^ 2) =
      24 * (d : ℝ) * ((d : ℝ) * vbar) := by
    rw [DeletionTree.am_avgL_smul, havg_esum]
  have hV_smul : DeletionTree.avgL (fun ℓ : Letter d => (24 * (d : ℝ) ^ 2 + 12 * a ^ 2 * δ ^ 2) * e ℓ.1 ℓ.2 ^ 2) =
      (24 * (d : ℝ) ^ 2 + 12 * a ^ 2 * δ ^ 2) * vbar := by
    rw [DeletionTree.am_avgL_smul]
  rw [hA_smul, hE_smul, hV_smul] at hmono
  exact hmono.trans (le_of_eq (by ring))

open Classical in
/-- Helper for `y4_row_exp_bound` Steps E–F: combine `avgL Lstep` and `avgL (Lstep^2)` into
`avgL (1_{live} exp((3/2) Lstep)) ≤ 1 + C_sib * sibB + C_tv * tv`. -/
private theorem y4_unflagged_exp_combine {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) {ε : ℝ} (B : V → Bool) {δ m vbar tv : ℝ} {t : ℕ}
    (w : Word d t) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ2 : δ ≤ 1 / (24 * (3 * (d : ℝ) + 2 * (42 * (d : ℝ) ^ 2) + 1)))
    (hδ3 : δ ≤ 1 / (36 * (4 * (d : ℝ) ^ 3 + 3 * (42 * (d : ℝ) ^ 2) * (d : ℝ))))
    (hδ4 : δ ≤ 1 / (384 * ((d : ℝ) ^ 2 + 3 * (42 * (d : ℝ) ^ 2)) ^ 2))
    (hδ5 : δ ≤ 2 * (d : ℝ) ^ 2 / (16 * (42 * (d : ℝ) ^ 2) ^ 2))
    (hvbar_nn : 0 ≤ vbar) (htv0 : 0 ≤ tv)
    (hall : ∀ ℓ : Letter d, P.live (ext w ℓ))
    (hx_sm : |xB P ε B w| ≤ δ) (hxc_sm : ∀ π j, |xcB P ε B w π j| ≤ δ)
    (havg_L : DeletionTree.avgL (Lstep P ε B (42 * (d : ℝ) ^ 2) t w) ≤
      -(((d : ℝ) ^ 2 - 1) / 8) * m ^ 2 - (42 * (d : ℝ) ^ 2) * vbar +
        (4 * (d : ℝ) ^ 3 + 3 * (42 * (d : ℝ) ^ 2) * (d : ℝ)) * δ * m ^ 2 +
        2 * (d : ℝ) ^ 2 * sibB P hd ε B w + ((d : ℝ) + 4 * (42 * (d : ℝ) ^ 2)) * tv)
    (havg_L2 : DeletionTree.avgL (fun ℓ => Lstep P ε B (42 * (d : ℝ) ^ 2) t w ℓ ^ 2) ≤
      (3 / 2) * (((d : ℝ) ^ 2 - 1) / 12) * m ^ 2 +
        (48 * (d : ℝ) ^ 2 + 12 * (42 * (d : ℝ) ^ 2) ^ 2 * δ ^ 2) * vbar +
        12 * ((d : ℝ) ^ 2 + 3 * (42 * (d : ℝ) ^ 2)) ^ 2 * δ ^ 2 * m ^ 2 +
        12 * (2 * (d : ℝ) + 2 * (42 * (d : ℝ) ^ 2)) ^ 2 * tv) :
    DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then
        Real.exp (((3 : ℝ) / 2) * Lstep P ε B (42 * (d : ℝ) ^ 2) t w ℓ) else 0) ≤
      1 + (3 * (d : ℝ) ^ 2) * sibB P hd ε B w +
        ((3 / 2) * ((d : ℝ) + 4 * (42 * (d : ℝ) ^ 2)) + 16 * (2 * (d : ℝ) + 2 * (42 * (d : ℝ) ^ 2)) ^ 2) * tv := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  set a : ℝ := 42 * (d : ℝ) ^ 2
  have ha_nn : 0 ≤ a := by positivity
  have hexp_pt : ∀ ℓ : Letter d,
      (if P.live (ext w ℓ) then Real.exp (((3 : ℝ) / 2) * Lstep P ε B a t w ℓ) else 0) ≤
        1 + ((3 : ℝ) / 2) * Lstep P ε B a t w ℓ + ((81 : ℝ) / 64) * Lstep P ε B a t w ℓ ^ 2 := fun ℓ => by
    rw [if_pos (hall ℓ)]
    have hPpot_sm : ∀ {x : ℝ}, |x| ≤ δ → |Ppot d a x| ≤ ((d : ℝ) + a) * δ := fun {x} hx => by
      unfold Ppot
      have t := abs_sub (((3 - (d : ℝ)) / 4) * x) (a * x ^ 2)
      have h1 : |((3 - (d : ℝ)) / 4) * x| ≤ (d : ℝ) * δ := by
        rw [abs_mul]
        have hc : |(3 - (d : ℝ)) / 4| ≤ (d : ℝ) := by rw [abs_le]; constructor <;> linarith only [hd2]
        exact mul_le_mul hc hx (abs_nonneg x) hd0.le
      have h2 : |a * x ^ 2| ≤ a * δ := by
        rw [abs_mul, abs_of_nonneg ha_nn, abs_pow]
        have : |x| ^ 2 ≤ δ := by nlinarith only [hx, hδ_le1, abs_nonneg x]
        exact mul_le_mul_of_nonneg_left this ha_nn
      linarith only [t, h1, h2]
    have hL_sm : |Lstep P ε B a t w ℓ| ≤ (3 * (d : ℝ) + 2 * a + 1) * δ := by
      unfold Lstep
      have hsum : |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k| ≤ (d : ℝ) * δ := by
        calc |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k|
            ≤ ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), |xcB P ε B w ℓ.1 k| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ univ.filter (fun k : Fin d => k < ℓ.2), δ := Finset.sum_le_sum fun k _ => hxc_sm ℓ.1 k
          _ = ((univ.filter (fun k : Fin d => k < ℓ.2)).card : ℝ) * δ := by simp
          _ ≤ (d : ℝ) * δ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
              have : (univ.filter (fun k : Fin d => k < ℓ.2)).card ≤ d := by
                rw [AH.card_filter_lt_fin]; exact ℓ.2.isLt.le
              exact_mod_cast this
      have hp1 := hPpot_sm (hxc_sm ℓ.1 ℓ.2)
      have hp2 := hPpot_sm hx_sm
      have t1 := abs_sub (xB P ε B w + (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
        Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) (Ppot d a (xB P ε B w))
      have t2 := abs_add_le (xB P ε B w + ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k)
        (Ppot d a (xcB P ε B w ℓ.1 ℓ.2))
      have t3 := abs_add_le (xB P ε B w) (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k)
      linarith only [t1, t2, t3, hx_sm, hsum, hp1, hp2]
    set u : ℝ := ((3 : ℝ) / 2) * Lstep P ε B a t w ℓ
    have hu_sm : |u| ≤ 1 / 16 := by
      rw [show |u| = (3 / 2) * |Lstep P ε B a t w ℓ| by simp only [u, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]]
      have hmul := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 3 * (d : ℝ) + 2 * a + 1)
      have hcancel : (3 * (d : ℝ) + 2 * a + 1) * (1 / (24 * (3 * (d : ℝ) + 2 * a + 1))) = 1 / 24 := by
        field_simp [show (3 * (d : ℝ) + 2 * a + 1) ≠ 0 by positivity]
      linarith only [hL_sm, hmul, hcancel]
    have ht3 := tf_exp3 (u := u) (by linarith only [hu_sm])
    have hle := (abs_le.1 ht3).2
    have hu3 : |u| ^ 3 ≤ (1 / 16) * u ^ 2 := by
      rw [show |u| ^ 3 = |u| * |u| ^ 2 by ring, sq_abs]
      exact mul_le_mul_of_nonneg_right hu_sm (sq_nonneg u)
    have hu2_eq : u ^ 2 / 2 + (1 / 16) * u ^ 2 = ((81 : ℝ) / 64) * Lstep P ε B a t w ℓ ^ 2 := by
      simp only [u]; ring
    linarith only [hle, hu3, hu2_eq]
  have h1 := DeletionTree.am_avgL_mono hexp_pt
  rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd,
    DeletionTree.am_avgL_smul, DeletionTree.am_avgL_smul] at h1
  have hm2_coef : (3 / 2) * (-(((d : ℝ) ^ 2 - 1) / 8) + (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) * δ) +
      (81 / 64) * ((3 / 2) * (((d : ℝ) ^ 2 - 1) / 12) + 12 * ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2) ≤ 0 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith only [hd2]
    have hlead : (3 / 2) * (-(((d : ℝ) ^ 2 - 1) / 8)) + (81 / 64) * ((3 / 2) * (((d : ℝ) ^ 2 - 1) / 12)) ≤
        -(1 / 12) := by linarith only [hd3]
    have herr1 : (3 / 2) * ((4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) * δ) ≤ 1 / 24 := by
      have hmul := mul_le_mul_of_nonneg_left hδ3 (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ))
      have hcan : (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) * (1 / (36 * (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)))) = 1 / 36 := by
        field_simp [show (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) ≠ 0 by positivity]
      linarith only [hmul, hcan]
    have herr2 : (81 / 64) * (12 * ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2) ≤ 1 / 24 := by
      have hδsq : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le1]
      have hmul := mul_le_mul_of_nonneg_left hδ4 (by positivity : (0 : ℝ) ≤ ((d : ℝ) ^ 2 + 3 * a) ^ 2)
      have hcan : ((d : ℝ) ^ 2 + 3 * a) ^ 2 * (1 / (384 * ((d : ℝ) ^ 2 + 3 * a) ^ 2)) = 1 / 384 := by
        field_simp [show ((d : ℝ) ^ 2 + 3 * a) ^ 2 ≠ 0 by positivity]
      have hle1 : ((d : ℝ) ^ 2 + 3 * a) ^ 2 * δ ^ 2 ≤ 1 / 384 := by
        have hm1 := mul_le_mul_of_nonneg_left hδsq (sq_nonneg ((d : ℝ) ^ 2 + 3 * a))
        linarith only [hm1, hmul, hcan]
      linarith only [hle1]
    linarith only [hlead, herr1, herr2]
  have hv_coef : (3 / 2) * (-a) + (81 / 64) * (48 * (d : ℝ) ^ 2 + 12 * a ^ 2 * δ ^ 2) ≤ 0 := by
    have hδsq : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le1]
    have hmul := mul_le_mul_of_nonneg_left hδ5 (by positivity : (0 : ℝ) ≤ 16 * a ^ 2)
    have hcan : (16 * a ^ 2) * (2 * (d : ℝ) ^ 2 / (16 * a ^ 2)) = 2 * (d : ℝ) ^ 2 :=
      mul_div_cancel₀ _ (by positivity)
    have hle1 : 16 * a ^ 2 * δ ^ 2 ≤ 2 * (d : ℝ) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hδsq (by positivity : (0 : ℝ) ≤ 16 * a ^ 2)
      linarith only [hm1, hmul, hcan]
    have ha_eq : a = 42 * (d : ℝ) ^ 2 := rfl
    linarith only [hle1, ha_eq, sq_nonneg (d : ℝ)]
  have htv_coef : (3 / 2) * ((d : ℝ) + 4 * a) + (81 / 64) * (12 * (2 * (d : ℝ) + 2 * a) ^ 2) ≤
      (3 / 2) * ((d : ℝ) + 4 * a) + 16 * (2 * (d : ℝ) + 2 * a) ^ 2 := by
    nlinarith only [sq_nonneg (2 * (d : ℝ) + 2 * a)]
  have hA := mul_le_mul_of_nonneg_left havg_L (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hB := mul_le_mul_of_nonneg_left havg_L2 (by norm_num : (0 : ℝ) ≤ 81 / 64)
  have hM := mul_le_mul_of_nonneg_right hm2_coef (sq_nonneg m)
  have hV := mul_le_mul_of_nonneg_right hv_coef hvbar_nn
  have hT := mul_le_mul_of_nonneg_right htv_coef htv0
  have hcomb1 : (3 / 2) * DeletionTree.avgL (Lstep P ε B a t w) +
      (81 / 64) * DeletionTree.avgL (fun ℓ => Lstep P ε B a t w ℓ ^ 2) ≤
      (3 * (d : ℝ) ^ 2) * sibB P hd ε B w +
        ((3 / 2) * ((d : ℝ) + 4 * a) + 16 * (2 * (d : ℝ) + 2 * a) ^ 2) * tv := by
    linarith only [hA, hB, hM, hV, hT]
  linarith only [h1, hcomb1]

open Classical in
/-- **One-step row exponential bound at `h₂ = 3/2`** (`static.md:83–89`, R-16):
there are constants `a, C_sib, C_flag, C_pot ≥ 0`, `rb ≥ 1`, `l ≥ 1`, `ε₁ ∈ (0, 1/2]`
(depending only on `d`) such that on EVERY live row `w`:
`avgL (1_{live} exp((3/2) Lstep)) ≤ exp(C_sib * sibB + C_flag * (bareCloseInd + rowCostB))`
and `|Ppot d a (xB w)| ≤ C_pot`. -/
theorem y4_row_exp_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ (a C_sib C_flag C_pot : ℝ) (l rb : ℕ) (ε₁ : ℝ),
      0 ≤ a ∧ 0 ≤ C_sib ∧ 0 ≤ C_flag ∧ 0 ≤ C_pot ∧ 1 ≤ l ∧ 1 ≤ rb ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {ε : ℝ}, 0 ≤ ε → ε ≤ ε₁ → ∀ (B : V → Bool) {t : ℕ} (w : Word d t),
          P.live w →
            |Ppot d a (xB P ε B w)| ≤ C_pot ∧
            DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then
                Real.exp (((3 : ℝ) / 2) * Lstep P ε B a t w ℓ) else 0) ≤
              Real.exp (C_sib * sibB P hd ε B w +
                C_flag * (P.bareCloseInd (rb + 1) t w + rowCostB P ε B l t w)) := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq0 : 0 < qd d := qd_pos hd
  have hlam0 : 0 < lamc d := lamc_pos hd
  set a : ℝ := 42 * (d : ℝ) ^ 2
  have ha_ge1 : 1 ≤ a := by nlinarith
  have ha_nn : 0 ≤ a := by positivity
  -- Choose `δ > 0` depending only on `d`
  set δ : ℝ := min (1 / (20 * (d : ℝ) ^ 2))
    (min (1 / (24 * (3 * (d : ℝ) + 2 * a + 1)))
      (min (1 / (36 * (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ))))
        (min (1 / (384 * ((d : ℝ) ^ 2 + 3 * a) ^ 2))
          (2 * (d : ℝ) ^ 2 / (16 * a ^ 2)))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hδ1 : δ ≤ 1 / (20 * (d : ℝ) ^ 2) := min_le_left _ _
  have hδ2 : δ ≤ 1 / (24 * (3 * (d : ℝ) + 2 * a + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / (36 * (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / (384 * ((d : ℝ) ^ 2 + 3 * a) ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ5 : δ ≤ 2 * (d : ℝ) ^ 2 / (16 * a ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_le1 : δ ≤ 1 := by
    have : 1 / (20 * (d : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact hδ1.trans this
  obtain ⟨R₀, ε₁, hR₀_ge, hε₁_pos, hε₁_half, hbox⟩ := unflagged_small_box hd hδ_pos
  set rb : ℕ := R₀ + 2
  set l : ℕ := R₀ + 3
  -- Global bounds on `xB`, `xcB`, `Ppot`, `Lstep`
  set M_x : ℝ := |Real.log (1 / ((1 + lamc d) * qd d))| + |Real.log (1 / qd d)|
  have hMx_nn : 0 ≤ M_x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set C_pot : ℝ := (d : ℝ) * M_x + a * M_x ^ 2
  have hCpot_nn : 0 ≤ C_pot := by positivity
  set C_L : ℝ := ((d : ℝ) + 1) * M_x + 2 * C_pot
  have hCL_nn : 0 ≤ C_L := by positivity
  set C_sib : ℝ := 3 * (d : ℝ) ^ 2
  set C_tv : ℝ := (3 / 2) * ((d : ℝ) + 4 * a) + 16 * (2 * (d : ℝ) + 2 * a) ^ 2
  set C_flag : ℝ := max C_tv ((3 / 2) * C_L)
  have hCsib_nn : 0 ≤ C_sib := by positivity
  have hCflag_nn : 0 ≤ C_flag := le_trans (by positivity) (le_max_right _ _)
  refine ⟨a, C_sib, C_flag, C_pot, l, rb, ε₁, ha_nn, hCsib_nn, hCflag_nn, hCpot_nn,
    by omega, by omega, hε₁_pos, hε₁_half, fun V _ _ P {ε} hε0 hεle B {t} w hw => ?_⟩
  have hε1 : ε ≤ 1 := by linarith
  have hlog_bd : ∀ {z : ℝ}, 1 / (1 + lamc d) ≤ z → z ≤ 1 → |Real.log (z / qd d)| ≤ M_x := fun {z} hz1 hz2 => by
    have h1 : 1 / ((1 + lamc d) * qd d) ≤ z / qd d := by
      rw [div_le_div_iff₀ (by positivity) hq0]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + lamc d)).1 hz1
      nlinarith
    have h2 : z / qd d ≤ 1 / qd d := div_le_div_of_nonneg_right hz2 hq0.le
    have hlo : Real.log (1 / ((1 + lamc d) * qd d)) ≤ Real.log (z / qd d) :=
      Real.log_le_log (by positivity) h1
    have hhi : Real.log (z / qd d) ≤ Real.log (1 / qd d) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le (by positivity) hz1) hq0) h2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log (1 / ((1 + lamc d) * qd d))), abs_nonneg (Real.log (1 / qd d))]
    · linarith [le_abs_self (Real.log (1 / qd d)), abs_nonneg (Real.log (1 / ((1 + lamc d) * qd d)))]
  have hx_bd : |xB P ε B w| ≤ M_x :=
    hlog_bd (zwB_bounds P hd hε0 hε1 B w).1 (zwB_bounds P hd hε0 hε1 B w).2
  have hxc_bd : ∀ π j, |xcB P ε B w π j| ≤ M_x := fun π j =>
    hlog_bd (zcB_bounds P hd hε0 hε1 B w π j).1 (zcB_bounds P hd hε0 hε1 B w π j).2
  have hPpot_bd : ∀ {x : ℝ}, |x| ≤ M_x → |Ppot d a x| ≤ C_pot := fun {x} hx => by
    unfold Ppot
    have h1 := abs_sub (((3 - (d : ℝ)) / 4) * x) (a * x ^ 2)
    have h2 : |((3 - (d : ℝ)) / 4) * x| ≤ (d : ℝ) * M_x := by
      rw [abs_mul]
      have hc : |(3 - (d : ℝ)) / 4| ≤ (d : ℝ) := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hc hx (abs_nonneg x) hd0.le
    have h3 : |a * x ^ 2| ≤ a * M_x ^ 2 := by
      rw [abs_mul, abs_of_nonneg ha_nn, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 2) ha_nn
    linarith
  refine ⟨hPpot_bd hx_bd, ?_⟩
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  -- Split into flagged vs unflagged row
  by_cases hflag : P.bareClose (rb + 1) w ∨ hitBall P.GS l st.cur B
  · -- Flagged row: uniform global bound
    have hL_bd : ∀ ℓ : Letter d, |Lstep P ε B a t w ℓ| ≤ C_L := fun ℓ => by
      unfold Lstep
      have hsum : |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k| ≤ (d : ℝ) * M_x := by
        calc |∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k|
            ≤ ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), |xcB P ε B w ℓ.1 k| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ univ.filter (fun k : Fin d => k < ℓ.2), M_x := Finset.sum_le_sum fun k _ => hxc_bd ℓ.1 k
          _ = ((univ.filter (fun k : Fin d => k < ℓ.2)).card : ℝ) * M_x := by simp
          _ ≤ (d : ℝ) * M_x := by
              refine mul_le_mul_of_nonneg_right ?_ hMx_nn
              have : (univ.filter (fun k : Fin d => k < ℓ.2)).card ≤ d := by
                rw [AH.card_filter_lt_fin]; exact ℓ.2.isLt.le
              exact_mod_cast this
      have hp1 := hPpot_bd (hxc_bd ℓ.1 ℓ.2)
      have hp2 := hPpot_bd hx_bd
      have t1 := abs_sub (xB P ε B w + (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
        Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) (Ppot d a (xB P ε B w))
      have t2 := abs_add_le (xB P ε B w + ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k)
        (Ppot d a (xcB P ε B w ℓ.1 ℓ.2))
      have t3 := abs_add_le (xB P ε B w) (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k)
      linarith
    have havg_le : DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then
          Real.exp (((3 : ℝ) / 2) * Lstep P ε B a t w ℓ) else 0) ≤ Real.exp (((3 : ℝ) / 2) * C_L) := by
      refine (DeletionTree.am_avgL_mono fun ℓ => ?_).trans (le_of_eq (DeletionTree.am_avgL_const hd _))
      split_ifs
      · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hL_bd ℓ)) (by norm_num))
      · exact (Real.exp_pos _).le
    refine havg_le.trans (Real.exp_le_exp.2 ?_)
    have hcost_ge1 : 1 ≤ P.bareCloseInd (rb + 1) t w + rowCostB P ε B l t w := by
      rcases hflag with hbc | hhb
      · have h1 : P.bareCloseInd (rb + 1) t w = 1 := by unfold DirectedProblem.bareCloseInd; rw [if_pos hbc]
        have h2 := rowCostB_nonneg P hd hε0 B l w
        linarith
      · have h1 : 0 ≤ P.bareCloseInd (rb + 1) t w := by unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
        have h2 : 1 ≤ rowCostB P ε B l t w := by
          unfold rowCostB; rw [hst]; dsimp only; rw [if_pos hhb]; linarith only [(repRate_bounds P hd hε0 st.cur).1]
        linarith only [h1, h2]
    have h1 : (3 / 2) * C_L ≤ C_flag := le_max_right _ _
    have h2 : 0 ≤ C_sib * sibB P hd ε B w := mul_nonneg hCsib_nn (sibB_nonneg P hd ε B w)
    nlinarith
  · -- Unflagged row: Taylor expansion at `h₂ = 3/2`!
    push Not at hflag
    obtain ⟨hnbc, hnh⟩ := hflag
    have hbox_w := hbox V P hε0 hεle B w st hst hnbc hnh
    obtain ⟨hall, hx_sm, hxc_sm⟩ := hbox_w
    change |xB P ε B w| ≤ δ at hx_sm
    change ∀ π j, |xcB P ε B w π j| ≤ δ at hxc_sm
    set tv : ℝ := repRate P ε st.cur
    have htv0 : 0 ≤ tv := (repRate_bounds P hd hε0 st.cur).1
    have htv_le_ε : tv ≤ ε := (repRate_bounds P hd hε0 st.cur).2
    have htv_half : tv ≤ 1 / 2 := by linarith
    have hnh1 : ¬ hitBall P.GS 1 st.cur B := fun ⟨u, hu_mem, hBu⟩ => by
      obtain ⟨p, hp⟩ := (mem_filter.1 hu_mem).2
      exact hnh ⟨u, mem_filter.2 ⟨mem_univ _, ⟨p, hp.trans (by omega)⟩⟩, hBu⟩
    have hI := stateInv_of_run P hst
    have hlam_eq : lamB P ε B st.cur = lamc d * (1 - tv) :=
      lamB_eq_of_not_hitBall P ε B (hI.sub hI.cur_mem) hnh1
    -- Order-independent mean `m`, deviations `e`, average variance `vbar`
    set m : ℝ := (1 / (d : ℝ)) * ∑ j : Fin d, xcB P ε B w 1 j
    have hm_sum : ∀ π : Equiv.Perm (Fin d), ∑ j : Fin d, xcB P ε B w π j = (d : ℝ) * m := fun π => by
      have hprod : ∏ j : Fin d, (zcB P ε B w π j / qd d) = ∏ j : Fin d, (zcB P ε B w 1 j / qd d) := by
        rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
          prod_zcB_all P hd hε0 hε1 B w hst π, prod_zcB_all P hd hε0 hε1 B w hst 1]
      have hlog_eq : ∑ j : Fin d, xcB P ε B w π j = ∑ j : Fin d, xcB P ε B w 1 j := by
        unfold xcB
        rw [← Real.log_prod fun j _ => (div_pos (zcB_pos P hd hε0 hε1 B w π j) hq0).ne',
          ← Real.log_prod fun j _ => (div_pos (zcB_pos P hd hε0 hε1 B w 1 j) hq0).ne', hprod]
      rw [hlog_eq]; simp only [m]; field_simp [hd0.ne']
    have hm_sm : |m| ≤ δ := by
      have h1 : |∑ j : Fin d, xcB P ε B w 1 j| ≤ (d : ℝ) * δ := by
        calc |∑ j : Fin d, xcB P ε B w 1 j|
            ≤ ∑ j : Fin d, |xcB P ε B w 1 j| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ => hxc_sm 1 j
          _ = (d : ℝ) * δ := by simp
      simp only [m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ))]
      rw [one_div, inv_mul_le_iff₀ hd0]; exact h1
    let e : Equiv.Perm (Fin d) → Fin d → ℝ := fun π j => xcB P ε B w π j - m
    have he_sum : ∀ π : Equiv.Perm (Fin d), ∑ j : Fin d, e π j = 0 := fun π => by
      simp only [e, Finset.sum_sub_distrib, hm_sum π, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sub_self]
    set vbar : ℝ := DeletionTree.avgL (fun ℓ => e ℓ.1 ℓ.2 ^ 2)
    have hvbar_nn : 0 ≤ vbar := DeletionTree.am_avgL_nonneg fun _ => sq_nonneg _
    -- Compare `xB w` with `fScal d m`: `0 ≤ xB w - fScal d m ≤ 2 * tv`
    have hx_fScal : 0 ≤ xB P ε B w - fScal d m ∧ xB P ε B w - fScal d m ≤ 2 * tv := by
      have hprod_eq : ∏ j : Fin d, zcB P ε B w 1 j = (qd d * Real.exp m) ^ d := by
        have h1 : ∏ j : Fin d, (zcB P ε B w 1 j / qd d) = Real.exp ((d : ℝ) * m) := by
          rw [← hm_sum 1]
          unfold xcB
          rw [← Real.log_prod fun j _ => (div_pos (zcB_pos P hd hε0 hε1 B w 1 j) hq0).ne',
            Real.exp_log (Finset.prod_pos fun j _ => div_pos (zcB_pos P hd hε0 hε1 B w 1 j) hq0)]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          div_eq_iff (pow_ne_zero d hq0.ne')] at h1
        rw [h1, mul_pow, ← Real.exp_nat_mul]; ring
      set A : ℝ := lamc d * (qd d * Real.exp m) ^ d
      have hA_nn : 0 ≤ A := by positivity
      have h1 : 1 / (qd d * Real.exp (fScal d m)) = 1 + A := by
        rw [s1_fScal_vac hd m, one_div_one_div]
      have h2 : 1 / (qd d * Real.exp (xB P ε B w)) = 1 + (1 - tv) * A := by
        have hx_exp : qd d * Real.exp (xB P ε B w) = zwB P ε B w := by
          unfold xB
          rw [Real.exp_log (div_pos (zwB_pos P hd hε0 hε1 B w) hq0), mul_div_cancel₀ _ hq0.ne']
        rw [hx_exp, zwB_recur P hd hε0 hε1 B w hst 1, hlam_eq, hprod_eq]
        ring
      set u : ℝ := tv * (A / (1 + A))
      have hu0 : 0 ≤ u := by positivity
      have hu_le : u ≤ tv := mul_le_of_le_one_right htv0 ((div_le_one (by linarith)).2 (by linarith))
      have h1mu : 1 - u = (1 + (1 - tv) * A) / (1 + A) := by
        simp only [u]; field_simp [show (1 : ℝ) + A ≠ 0 by linarith]; ring
      have hexp_diff : Real.exp (xB P ε B w - fScal d m) = 1 / (1 - u) := by
        rw [Real.exp_sub, h1mu, one_div_div]
        have hfpos : 0 < qd d * Real.exp (fScal d m) := mul_pos hq0 (Real.exp_pos _)
        have hxpos : 0 < qd d * Real.exp (xB P ε B w) := mul_pos hq0 (Real.exp_pos _)
        have h1' : qd d * Real.exp (fScal d m) = 1 / (1 + A) := by rw [← h1, one_div_one_div]
        have h2' : qd d * Real.exp (xB P ε B w) = 1 / (1 + (1 - tv) * A) := by rw [← h2, one_div_one_div]
        have hr : Real.exp (xB P ε B w) / Real.exp (fScal d m) =
            (qd d * Real.exp (xB P ε B w)) / (qd d * Real.exp (fScal d m)) := by field_simp
        rw [hr, h1', h2']; field_simp
      have hdiff_eq : xB P ε B w - fScal d m = -Real.log (1 - u) := by
        have := congrArg Real.log hexp_diff
        rw [Real.log_exp, one_div, Real.log_inv] at this
        exact this
      rw [hdiff_eq]
      constructor
      · have : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        linarith
      · have htl := tf_log1 (u := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith only [hu_le, htv_half])
        rw [show 1 + (-u) = 1 - u by ring, neg_sq] at htl
        have hle := (abs_le.1 htl).1
        have hu2 : u ^ 2 ≤ u / 2 := by nlinarith only [hu0, hu_le, htv_half]
        linarith only [hle, hu2, hu_le]
    have hft := fScal_taylor2 hd (hm_sm.trans hδ1)
    -- Step A: `avgL (∑_{k < ℓ.2} xcB) ≤ ((d - 1)/2) * m + 2 d² sibB`
    have hsum_xc_avg : DeletionTree.avgL (fun ℓ =>
          ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) ≤
        ((d : ℝ) - 1) / 2 * m + 2 * (d : ℝ) ^ 2 * sibB P hd ε B w := by
      set mu : ℝ := (1 / (d : ℝ)) * ∑ s : Fin d, unordXB P ε B st s
      have havg_u : DeletionTree.avgL (fun ℓ =>
            ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), unordXB P ε B st (ℓ.1 k)) =
          ((d : ℝ) - 1) / 2 * mu := by
        unfold DeletionTree.avgL
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ j : Fin d,
            ∑ π : Equiv.Perm (Fin d), ∑ k ∈ univ.filter (fun k : Fin d => k < j), unordXB P ε B st (π k) =
            (d.factorial : ℝ) * ((j : ℕ) : ℝ) * mu := fun j => by
          rw [Finset.sum_comm]
          have hk : ∀ k ∈ univ.filter (fun k : Fin d => k < j),
              ∑ π : Equiv.Perm (Fin d), unordXB P ε B st (π k) = (d.factorial : ℝ) * mu := fun k _ => by
            have hs := sum_perm_apply d k (unordXB P ε B st)
            simp only [mu]
            have : (d : ℝ) * (∑ π : Equiv.Perm (Fin d), unordXB P ε B st (π k)) =
                (d : ℝ) * ((d.factorial : ℝ) * ((1 / (d : ℝ)) * ∑ s : Fin d, unordXB P ε B st s)) := by
              rw [hs]; field_simp
            exact mul_left_cancel₀ hd0.ne' this
          rw [Finset.sum_congr rfl hk, Finset.sum_const, AH.card_filter_lt_fin, nsmul_eq_mul]; ring
        simp_rw [hinner]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hcast := sum_fin_cast d
        have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
        push_cast
        have hsc : ∑ j : Fin d, (j : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by linarith only [hcast]
        rw [hsc]; field_simp [hfac0, hd0.ne']
      have hm_mu : |m - mu| ≤ (d : ℝ) * sibB P hd ε B w := by
        have heq : m - mu = (1 / (d : ℝ)) * ∑ j : Fin d, (xcB P ε B w 1 j - unordXB P ε B st ((1 : Equiv.Perm (Fin d)) j)) := by
          simp only [m, mu, Finset.sum_sub_distrib, Equiv.Perm.coe_one, id_eq]; ring
        rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ))]
        rw [one_div, inv_mul_le_iff₀ hd0]
        calc |∑ j : Fin d, (xcB P ε B w 1 j - unordXB P ε B st ((1 : Equiv.Perm (Fin d)) j))|
            ≤ ∑ j : Fin d, |xcB P ε B w 1 j - unordXB P ε B st ((1 : Equiv.Perm (Fin d)) j)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (d : ℝ) * sibB P hd ε B w := Finset.sum_le_sum fun j _ =>
              xcB_sub_unordXB_le P hd hε0 hε1 B w hst hall 1 j
          _ = (d : ℝ) * ((d : ℝ) * sibB P hd ε B w) := by simp
      have hpt_u : ∀ ℓ : Letter d,
          (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) ≤
            (∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), unordXB P ε B st (ℓ.1 k)) +
              (d : ℝ) ^ 2 * sibB P hd ε B w := fun ℓ => by
        have hdiff : ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2),
              (xcB P ε B w ℓ.1 k - unordXB P ε B st (ℓ.1 k)) ≤ (d : ℝ) ^ 2 * sibB P hd ε B w := by
          calc ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), (xcB P ε B w ℓ.1 k - unordXB P ε B st (ℓ.1 k))
              ≤ ∑ _k ∈ univ.filter (fun k : Fin d => k < ℓ.2), (d : ℝ) * sibB P hd ε B w :=
                Finset.sum_le_sum fun k _ => (le_abs_self _).trans
                  (xcB_sub_unordXB_le P hd hε0 hε1 B w hst hall ℓ.1 k)
            _ = ((univ.filter (fun k : Fin d => k < ℓ.2)).card : ℝ) * ((d : ℝ) * sibB P hd ε B w) := by simp
            _ ≤ (d : ℝ) * ((d : ℝ) * sibB P hd ε B w) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hd0.le (sibB_nonneg P hd ε B w))
                have : (univ.filter (fun k : Fin d => k < ℓ.2)).card ≤ d := by
                  rw [AH.card_filter_lt_fin]; exact ℓ.2.isLt.le
                exact_mod_cast this
            _ = (d : ℝ) ^ 2 * sibB P hd ε B w := by ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith only [hdiff]
      have h1 := DeletionTree.am_avgL_mono hpt_u
      rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd, havg_u] at h1
      have h2 : ((d : ℝ) - 1) / 2 * (mu - m) ≤ (d : ℝ) ^ 2 * sibB P hd ε B w := by
        have hmu : mu - m ≤ (d : ℝ) * sibB P hd ε B w := by linarith only [(abs_le.1 hm_mu).1]
        have hcoef : 0 ≤ ((d : ℝ) - 1) / 2 ∧ ((d : ℝ) - 1) / 2 ≤ (d : ℝ) := ⟨by linarith only [hd2], by linarith only [hd2]⟩
        nlinarith only [hmu, hcoef.1, hcoef.2, sibB_nonneg P hd ε B w]
      linarith only [h1, h2]
    -- Step B: `avgL (Ppot (xcB)) = ((3 - d)/4) * m - a * m^2 - a * vbar`
    have hPpot_avg : DeletionTree.avgL (fun ℓ => Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) =
        ((3 - (d : ℝ)) / 4) * m - a * m ^ 2 - a * vbar := by
      have he_avg : DeletionTree.avgL (fun ℓ => e ℓ.1 ℓ.2) = 0 := by
        unfold DeletionTree.avgL
        rw [Fintype.sum_prod_type]
        simp [he_sum]
      have hpt : ∀ ℓ : Letter d, Ppot d a (xcB P ε B w ℓ.1 ℓ.2) =
          (((3 - (d : ℝ)) / 4) * m - a * m ^ 2) +
            (((3 - (d : ℝ)) / 4 - 2 * a * m) * e ℓ.1 ℓ.2 + (-a) * e ℓ.1 ℓ.2 ^ 2) := fun ℓ => by
        unfold Ppot
        have : xcB P ε B w ℓ.1 ℓ.2 = m + e ℓ.1 ℓ.2 := by simp only [e]; ring
        rw [this]; ring
      simp_rw [hpt]
      rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd,
        DeletionTree.am_avgL_add, DeletionTree.am_avgL_smul, DeletionTree.am_avgL_smul, he_avg]
      simp only [vbar]; ring
    -- Step C: Combine for `avgL Lstep`
    have havg_L : DeletionTree.avgL (Lstep P ε B a t w) ≤
        -(((d : ℝ) ^ 2 - 1) / 8) * m ^ 2 - a * vbar +
          (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) * δ * m ^ 2 +
          2 * (d : ℝ) ^ 2 * sibB P hd ε B w + ((d : ℝ) + 4 * a) * tv := by
      have hlin : DeletionTree.avgL (Lstep P ε B a t w) =
          (((d : ℝ) + 1) / 4 * xB P ε B w + a * xB P ε B w ^ 2) +
          DeletionTree.avgL (fun ℓ => ∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
          DeletionTree.avgL (fun ℓ => Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) := by
        have hpt : ∀ ℓ : Letter d, Lstep P ε B a t w ℓ =
            (((d : ℝ) + 1) / 4 * xB P ε B w + a * xB P ε B w ^ 2) +
            ((∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
              Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) := fun ℓ => by unfold Lstep Ppot; ring
        rw [show Lstep P ε B a t w = fun ℓ =>
            (((d : ℝ) + 1) / 4 * xB P ε B w + a * xB P ε B w ^ 2) +
            ((∑ k ∈ univ.filter (fun k : Fin d => k < ℓ.2), xcB P ε B w ℓ.1 k) +
              Ppot d a (xcB P ε B w ℓ.1 ℓ.2)) from funext hpt]
        rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd, DeletionTree.am_avgL_add]
        ring
      rw [hlin, hPpot_avg]
      -- Bound `((d+1)/4) * (xB - fScal) + a * (xB^2 - fScal^2) ≤ (d + 4 a) * tv`
      have htv_part : ((d : ℝ) + 1) / 4 * (xB P ε B w - fScal d m) +
          a * (xB P ε B w ^ 2 - fScal d m ^ 2) ≤ ((d : ℝ) + 4 * a) * tv := by
        have hd_le : ((d : ℝ) + 1) / 4 ≤ (d : ℝ) := by linarith only [hd2]
        have h1 : ((d : ℝ) + 1) / 4 * (xB P ε B w - fScal d m) ≤ (d : ℝ) * tv := by
          have ha1 : ((d : ℝ) + 1) / 4 * (xB P ε B w - fScal d m) ≤ ((d : ℝ) + 1) / 4 * (2 * tv) :=
            mul_le_mul_of_nonneg_left hx_fScal.2 (by linarith only [hd2])
          nlinarith only [ha1, hd2, htv0]
        have h2 : a * (xB P ε B w ^ 2 - fScal d m ^ 2) ≤ 4 * a * tv := by
          have hsum_le : |xB P ε B w + fScal d m| ≤ 2 := by
            have hadd := abs_add_le (xB P ε B w) (fScal d m)
            have hf2 : |fScal d m| ≤ 2 * δ := by linarith only [hft.2.2, hm_sm]
            have hδ2' : 3 * δ ≤ 2 := by
              have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd2]
              have h1' : 1 / (20 * (d : ℝ) ^ 2) ≤ 1 / 80 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hd4]
              linarith only [hδ1, h1']
            linarith only [hadd, hx_sm, hf2, hδ2']
          have hmul : (xB P ε B w - fScal d m) * (xB P ε B w + fScal d m) ≤ 4 * tv := by
            have hle := (abs_le.1 hsum_le).2
            nlinarith only [hle, hx_fScal.1, hx_fScal.2, htv0]
          have hfac : xB P ε B w ^ 2 - fScal d m ^ 2 = (xB P ε B w - fScal d m) * (xB P ε B w + fScal d m) := by ring
          rw [hfac]; nlinarith only [hmul, ha_nn]
        linarith only [h1, h2]
      -- Bound `((d+1)/4) * (fScal + m) + a * (fScal^2 - m^2)`
      have hm_part : ((d : ℝ) + 1) / 4 * (fScal d m + m) + a * (fScal d m ^ 2 - m ^ 2) ≤
          -(((d : ℝ) ^ 2 - 1) / 8) * m ^ 2 + (4 * (d : ℝ) ^ 3 + 3 * a * (d : ℝ)) * δ * m ^ 2 := by
        have h1 : fScal d m + m ≤ -(((d : ℝ) - 1) / 2) * m ^ 2 + 10 * (d : ℝ) ^ 2 * δ * m ^ 2 := by
          have hle := (abs_le.1 hft.1).2
          have hm3 : |m| ^ 3 ≤ δ * m ^ 2 := by
            rw [show |m| ^ 3 = |m| * |m| ^ 2 by ring, sq_abs]
            exact mul_le_mul_of_nonneg_right hm_sm (sq_nonneg m)
          have h10 := mul_le_mul_of_nonneg_left hm3 (by positivity : (0 : ℝ) ≤ 10 * (d : ℝ) ^ 2)
          linarith only [hle, h10]
        have h2 : fScal d m ^ 2 - m ^ 2 ≤ 3 * (d : ℝ) * δ * m ^ 2 := by
          have hfac : fScal d m ^ 2 - m ^ 2 = (fScal d m + m) * (fScal d m - m) := by ring
          have hsub : |fScal d m - m| ≤ 3 * δ := by
            have hts := abs_sub (fScal d m) m
            linarith only [hts, hft.2.2, hm_sm]
          have habs : |fScal d m ^ 2 - m ^ 2| ≤ 3 * (d : ℝ) * δ * m ^ 2 := by
            rw [hfac, abs_mul]
            calc |fScal d m + m| * |fScal d m - m|
                ≤ ((d : ℝ) * m ^ 2) * (3 * δ) := mul_le_mul hft.2.1 hsub (abs_nonneg _) (by positivity)
              _ = 3 * (d : ℝ) * δ * m ^ 2 := by ring
          exact (le_abs_self _).trans habs
        have hc1 : ((d : ℝ) + 1) / 4 * (10 * (d : ℝ) ^ 2) ≤ 4 * (d : ℝ) ^ 3 := by nlinarith only [hd2]
        have hmul1 : ((d : ℝ) + 1) / 4 * (fScal d m + m) ≤
            -(((d : ℝ) ^ 2 - 1) / 8) * m ^ 2 + 4 * (d : ℝ) ^ 3 * δ * m ^ 2 := by
          have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) / 4)
          have hdm2 : 0 ≤ δ * m ^ 2 := mul_nonneg hδ_pos.le (sq_nonneg m)
          have h2' := mul_le_mul_of_nonneg_right hc1 hdm2
          linarith only [h1', h2']
        have hmul2 : a * (fScal d m ^ 2 - m ^ 2) ≤ 3 * a * (d : ℝ) * δ * m ^ 2 := by
          have h2' := mul_le_mul_of_nonneg_left h2 ha_nn; linarith only [h2']
        linarith only [hmul1, hmul2]
      linarith only [hsum_xc_avg, htv_part, hm_part]
    -- Steps D–F via the extracted helper lemmas
    have havg_L2 := y4_unflagged_L2_bound P hd B w ha_nn hδ_pos hδ_le1 htv0 htv_half hx_sm hxc_sm hm_sm hx_fScal hft
    have havg_exp : DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then
          Real.exp (((3 : ℝ) / 2) * Lstep P ε B a t w ℓ) else 0) ≤
        1 + C_sib * sibB P hd ε B w + C_tv * tv :=
      y4_unflagged_exp_combine P hd B w hδ_pos hδ_le1 hδ2 hδ3 hδ4 hδ5 hvbar_nn htv0 hall hx_sm hxc_sm havg_L havg_L2
    have h1_exp : 1 + C_sib * sibB P hd ε B w + C_tv * tv ≤
        Real.exp (C_sib * sibB P hd ε B w + C_tv * tv) := by
      linarith only [Real.add_one_le_exp (C_sib * sibB P hd ε B w + C_tv * tv)]
    refine (havg_exp.trans h1_exp).trans (Real.exp_le_exp.2 ?_)
    have hbc0 : P.bareCloseInd (rb + 1) t w = 0 := by unfold DirectedProblem.bareCloseInd; rw [if_neg hnbc]
    have hrc_eq : rowCostB P ε B l t w = tv := by unfold rowCostB; rw [hst]; dsimp only; rw [if_neg hnh]; simp [tv]
    rw [hbc0, hrc_eq, zero_add]
    have hCtv_le : C_tv ≤ C_flag := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hCtv_le htv0
    linarith only [hmul]

open Classical in
/-- **Section 5 capstone (`(Y4)` at `h₁ = 5/4`, `static.md:80`)**:
constants `C₄ ≥ 0, l ≥ 1, ε₁ ∈ (0, 1/2], rb ≥ 1` depending ONLY on `d`! -/
theorem y4_main {d : ℕ} (hd : 2 ≤ d) :
    ∃ (C₄ : ℝ) (l : ℕ) (ε₁ : ℝ) (rb : ℕ), 0 ≤ C₄ ∧ 1 ≤ l ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧ 1 ≤ rb ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {ε : ℝ}, 0 ≤ ε → ε ≤ ε₁ → ∀ (B : V → Bool) (t : ℕ),
          ∑ w : Word d t, (if P.live w then
              mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
                Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                          | some st => cycleSum P.GS d st.cur | none => 0) t w +
                        cumSum P.liveP (P.bareCloseInd (rb + 1)) t w +
                        cumSum P.liveP (rowCostB P ε B l) t w))
            else 0) ≤ Real.exp C₄ := by
  classical
  obtain ⟨a, C_sib, C_flag, C_pot, l, rb, ε₁, _, hCsib_nn, hCflag_nn, hCpot_nn, hl1, hrb1,
    hε₁_pos, hε₁_half, hrow⟩ := y4_row_exp_bound hd
  obtain ⟨C₅, hC5_nn, hsib_exp⟩ := sibB_exp_moment hd (5 * C_sib) (by positivity)
  set C₄ : ℝ := max (C_flag + C₅) (3 * C_pot + 1)
  have hC4_nn : 0 ≤ C₄ := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C₄, l, ε₁, rb, hC4_nn, hl1, hε₁_pos, hε₁_half, hrb1, fun V _ _ P {ε} hε0 hεle B t => ?_⟩
  have hε1 : ε ≤ 1 := by linarith
  -- Step 1: Backward induction for `h₂ = 3/2` martingale with `Lstep`
  let E32 : (s : ℕ) → Word d s → ℝ := fun s w =>
    Real.exp (((3 : ℝ) / 2) * moveSum (Lstep P ε B a) s w -
      C_sib * cumSum P.liveP (fun _ u => sibB P hd ε B u) s w -
      C_flag * (cumSum P.liveP (P.bareCloseInd (rb + 1)) s w + cumSum P.liveP (rowCostB P ε B l) s w))
  have hmart : ∀ s : ℕ, ∑ w : Word d s, (if P.live w then mass d s * E32 s w else 0) ≤ 1 := by
    intro s
    induction s with
    | zero =>
      rw [Fintype.sum_unique]
      have hw0 : (default : Word d 0) = hroot d := Subsingleton.elim _ _
      rw [hw0, if_pos P.live_root]
      simp only [mass, pow_zero, one_mul, E32, moveSum, cumSum]
      norm_num
    | succ s ih =>
      rw [← om_sum_ext]
      have hstep : ∀ w : Word d s,
          ∑ ℓ : Letter d, (if P.live (ext w ℓ) then mass d (s + 1) * E32 (s + 1) (ext w ℓ) else 0) ≤
            if P.live w then mass d s * E32 s w else 0 := fun w => by
        by_cases hw : P.live w
        · rw [if_pos hw]
          have hmass_eq : mass d (s + 1) = mass d s * ((d.factorial * d : ℕ) : ℝ)⁻¹ := by
            unfold mass; rw [pow_succ]
          have hE_ext : ∀ ℓ : Letter d, E32 (s + 1) (ext w ℓ) =
              E32 s w * Real.exp (((3 : ℝ) / 2) * Lstep P ε B a s w ℓ) *
                Real.exp (-(C_sib * sibB P hd ε B w +
                  C_flag * (P.bareCloseInd (rb + 1) s w + rowCostB P ε B l s w))) := fun ℓ => by
            have hhead : ext w ℓ 0 = ℓ := Fin.cons_zero _ _
            simp only [E32, moveSum, cumSum, s1_ext_tail, hhead, if_pos (show P.liveP s w from hw)]
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          have hlhs : ∑ ℓ : Letter d, (if P.live (ext w ℓ) then mass d (s + 1) * E32 (s + 1) (ext w ℓ) else 0) =
              mass d s * E32 s w *
                Real.exp (-(C_sib * sibB P hd ε B w +
                  C_flag * (P.bareCloseInd (rb + 1) s w + rowCostB P ε B l s w))) *
                DeletionTree.avgL (fun ℓ => if P.live (ext w ℓ) then
                  Real.exp (((3 : ℝ) / 2) * Lstep P ε B a s w ℓ) else 0) := by
            unfold DeletionTree.avgL
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            split_ifs
            · rw [hmass_eq, hE_ext ℓ]; ring
            · ring
          rw [hlhs]
          have hrb := (hrow V P hε0 hεle B w hw).2
          have hnn : 0 ≤ mass d s * E32 s w *
              Real.exp (-(C_sib * sibB P hd ε B w +
                C_flag * (P.bareCloseInd (rb + 1) s w + rowCostB P ε B l s w))) :=
            mul_nonneg (mul_nonneg (mass_nonneg d s) (Real.exp_pos _).le) (Real.exp_pos _).le
          calc _ ≤ mass d s * E32 s w *
                Real.exp (-(C_sib * sibB P hd ε B w +
                  C_flag * (P.bareCloseInd (rb + 1) s w + rowCostB P ε B l s w))) *
                Real.exp (C_sib * sibB P hd ε B w +
                  C_flag * (P.bareCloseInd (rb + 1) s w + rowCostB P ε B l s w)) :=
                mul_le_mul_of_nonneg_left hrb hnn
            _ = mass d s * E32 s w := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        · rw [if_neg hw]
          have h0 : ∀ ℓ : Letter d, ¬ P.live (ext w ℓ) := fun ℓ h => hw (P.live_of_ext w ℓ h)
          rw [Finset.sum_eq_zero fun ℓ _ => if_neg (h0 ℓ)]
      exact (Finset.sum_le_sum fun w _ => hstep w).trans ih
  -- Step 2: Strip `Ppot` to get `AwB^(3/2)` bound
  let P1 : Word d t → ℝ := fun w =>
    AwB P ε B t w ^ ((3 : ℝ) / 2) *
      Real.exp (-C_sib * cumSum P.liveP (fun _ u => sibB P hd ε B u) t w -
        C_flag * (cumSum P.liveP (P.bareCloseInd (rb + 1)) t w + cumSum P.liveP (rowCostB P ε B l) t w))
  have hP1_sum : ∑ w : Word d t, (if P.live w then mass d t * P1 w else 0) ≤ Real.exp (3 * C_pot) := by
    have hpt : ∀ w : Word d t, (if P.live w then mass d t * P1 w else 0) ≤
        Real.exp (3 * C_pot) * (if P.live w then mass d t * E32 t w else 0) := fun w => by
      by_cases hw : P.live w
      · rw [if_pos hw, if_pos hw]
        have hms := moveSum_Lstep_eq P hd hε0 hε1 B a w hw
        have hp1 := (hrow V P hε0 hεle B w hw).1
        have hp0 := (hrow V P hε0 hεle B (hroot d) P.live_root).1
        have hpot_diff : -(2 * C_pot) ≤ Ppot d a (xB P ε B w) - Ppot d a (xB P ε B (hroot d)) := by
          linarith only [(abs_le.1 hp1).1, (abs_le.1 hp0).2]
        have hAw_exp : AwB P ε B t w ^ ((3 : ℝ) / 2) = Real.exp (((3 : ℝ) / 2) * Real.log (AwB P ε B t w)) := by
          rw [Real.rpow_def_of_pos (AwB_pos P hd hε0 hε1 B w), mul_comm]
        simp only [P1, E32]
        rw [hAw_exp, ← Real.exp_add, mul_left_comm (Real.exp (3 * C_pot)), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mass_nonneg d t)
        rw [hms]; linarith only [hpot_diff]
      · rw [if_neg hw, if_neg hw, mul_zero]
    calc ∑ w : Word d t, (if P.live w then mass d t * P1 w else 0)
        ≤ ∑ w : Word d t, Real.exp (3 * C_pot) * (if P.live w then mass d t * E32 t w else 0) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = Real.exp (3 * C_pot) * ∑ w : Word d t, (if P.live w then mass d t * E32 t w else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (3 * C_pot) * 1 := mul_le_mul_of_nonneg_left (hmart t) (Real.exp_pos _).le
      _ = Real.exp (3 * C_pot) := mul_one _
  -- Step 3: 2-term weighted AM-GM (`5/6, 1/6`) with `sibB_exp_moment`!
  let P2 : Word d t → ℝ := fun w =>
    Real.exp (5 * C_sib * cumSum P.liveP (fun _ u => sibB P hd ε B u) t w -
      C₅ * (cumSum P.liveP (fun _ u => match P.run u with
              | some st => cycleSum P.GS d st.cur | none => 0) t w +
            cumSum P.liveP (rowCostB P ε B l) t w))
  have hP2_sum : ∑ w : Word d t, (if P.live w then mass d t * P2 w else 0) ≤ 2 :=
    hsib_exp V P hε0 hε1 B hl1 t
  have hS_nn : ∀ w : Word d t,
      (0 : ℝ) ≤ cumSum P.liveP (fun _ u => match P.run u with | some st => cycleSum P.GS d st.cur | none => 0) t w ∧
      (0 : ℝ) ≤ cumSum P.liveP (P.bareCloseInd (rb + 1)) t w ∧
      (0 : ℝ) ≤ cumSum P.liveP (rowCostB P ε B l) t w := fun w => by
    have hD_nn : ∀ (s : ℕ) (u : Word d s),
        (0 : ℝ) ≤ match P.run u with | some st => cycleSum P.GS d st.cur | none => 0 := fun _ u => by
      cases P.run u with
      | none => exact le_rfl
      | some st =>
        unfold cycleSum
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Walks.greenTail_nonneg P.GS d 2 v st.cur))
    have hbc_nn : ∀ (s : ℕ) (u : Word d s), (0 : ℝ) ≤ P.bareCloseInd (rb + 1) s u := fun _ u => by
      unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    exact ⟨sdl_cumSum_nonneg P.liveP _ hD_nn t w,
      sdl_cumSum_nonneg P.liveP _ hbc_nn t w,
      sdl_cumSum_nonneg P.liveP _ (fun _ u => rowCostB_nonneg P hd hε0 B l u) t w⟩
  have hpt_amgm : ∀ w : Word d t,
      (if P.live w then
          mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (P.bareCloseInd (rb + 1)) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w))
        else 0) ≤
      (5 / 6) * (if P.live w then mass d t * P1 w else 0) +
        (1 / 6) * (if P.live w then mass d t * P2 w else 0) := fun w => by
    by_cases hw : P.live w
    · rw [if_pos hw, if_pos hw, if_pos hw]
      have hP1_nn : 0 ≤ P1 w := mul_nonneg (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _) (Real.exp_pos _).le
      have hP2_nn : 0 ≤ P2 w := (Real.exp_pos _).le
      have ham := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 5 / 6)
        (by norm_num : (0 : ℝ) ≤ 1 / 6) hP1_nn hP2_nn (by norm_num)
      have hprod_ge : AwB P ε B t w ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (P.bareCloseInd (rb + 1)) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w)) ≤
          P1 w ^ ((5 : ℝ) / 6) * P2 w ^ ((1 : ℝ) / 6) := by
        simp only [P1, P2]
        rw [Real.mul_rpow (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _) (Real.exp_pos _).le,
          ← Real.rpow_mul (AwB_pos P hd hε0 hε1 B w).le,
          show ((3 : ℝ) / 2) * ((5 : ℝ) / 6) = (5 : ℝ) / 4 by norm_num,
          ← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _)
        obtain ⟨hSD, hSbc, hSrc⟩ := hS_nn w
        have hC4_ge : C_flag + C₅ ≤ C₄ := le_max_left _ _
        nlinarith
      calc mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) * _
          = mass d t * (AwB P ε B t w ^ ((5 : ℝ) / 4) * _) := by ring
        _ ≤ mass d t * ((5 / 6) * P1 w + (1 / 6) * P2 w) :=
            mul_le_mul_of_nonneg_left (hprod_ge.trans ham) (mass_nonneg d t)
        _ = (5 / 6) * (mass d t * P1 w) + (1 / 6) * (mass d t * P2 w) := by ring
    · rw [if_neg hw, if_neg hw, if_neg hw]; norm_num
  calc ∑ w : Word d t, (if P.live w then
          mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (P.bareCloseInd (rb + 1)) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w))
        else 0)
      ≤ ∑ w : Word d t, ((5 / 6) * (if P.live w then mass d t * P1 w else 0) +
          (1 / 6) * (if P.live w then mass d t * P2 w else 0)) :=
        Finset.sum_le_sum fun w _ => hpt_amgm w
    _ = (5 / 6) * (∑ w : Word d t, if P.live w then mass d t * P1 w else 0) +
          (1 / 6) * (∑ w : Word d t, if P.live w then mass d t * P2 w else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (5 / 6) * Real.exp (3 * C_pot) + (1 / 6) * 2 := by linarith [hP1_sum, hP2_sum]
    _ ≤ Real.exp (3 * C_pot + 1) := by
        rw [Real.exp_add]
        have he1 : (1 : ℝ) ≤ Real.exp (3 * C_pot) := Real.one_le_exp (by positivity)
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
    _ ≤ Real.exp C₄ := Real.exp_le_exp.2 (le_max_right _ _)

end Y4Main

/-! ## Section 6 (`Y3-ENT` + final assembly): bare entropy/D₀ bounds and `y3_proof` -/

section Y3Ent

/-! ### 6.1. Quadrature margin, `rpow` Jensen, `bern_gOrd_eq_Arho`, DV-Jensen -/

theorem quad_sum_mass {d m : ℕ} (Qd : AH.Quadrature d m) : ∑ l : Fin m, Qd.mass l = 1 := by
  have h := Qd.exact 0 (Nat.zero_le _)
  simpa using h

theorem quad_nonempty {d m : ℕ} (Qd : AH.Quadrature d m) : Nonempty (Fin m) := by
  by_contra h
  have : IsEmpty (Fin m) := not_nonempty_iff.1 h
  have h1 := quad_sum_mass Qd
  simp at h1

theorem quad_margin {d m : ℕ} (Qd : AH.Quadrature d m) :
    ∃ τ : ℝ, 0 < τ ∧ (∀ l : Fin m, τ ≤ Qd.node l) ∧ (∀ l : Fin m, Qd.node l + τ ≤ 1) ∧
      (∀ l : Fin m, 2 * τ ≤ 1 - Qd.node l) := by
  have hne : (univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.2 (quad_nonempty Qd)
  set μ : ℝ := univ.inf' hne (fun l : Fin m => min (Qd.node l) (1 - Qd.node l))
  have hμ_pos : 0 < μ :=
    (Finset.lt_inf'_iff hne).2 fun l _ => lt_min (Qd.node_mem l).1 (by linarith [(Qd.node_mem l).2])
  refine ⟨μ / 2, by linarith, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · have := (Finset.inf'_le (f := fun l : Fin m => min (Qd.node l) (1 - Qd.node l)) (mem_univ l)).trans (min_le_left _ _)
    linarith
  · have := (Finset.inf'_le (f := fun l : Fin m => min (Qd.node l) (1 - Qd.node l)) (mem_univ l)).trans (min_le_right _ _)
    linarith
  · have := (Finset.inf'_le (f := fun l : Fin m => min (Qd.node l) (1 - Qd.node l)) (mem_univ l)).trans (min_le_right _ _)
    linarith

/-- Jensen's inequality for `x ↦ x^p` (`p > 1`) via 2-term weighted AM-GM. -/
theorem rpow_sum_le {ι : Type*} [Fintype ι] {w g : ι → ℝ} {p : ℝ} (hp : 1 < p)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hg0 : ∀ i, 0 ≤ g i) :
    (∑ i, w i * g i) ^ p ≤ ∑ i, w i * g i ^ p := by
  set A : ℝ := ∑ i, w i * g i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hg0 i)
  rcases hA0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (Real.rpow_nonneg (hg0 i) p)
  · have hp0 : 0 < p := by linarith
    have hα : 0 ≤ 1 / p := by positivity
    have hβ : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; exact hp.le
    have hpt : ∀ i : ι, g i / A ≤ (1 / p) * (g i / A) ^ p + (1 - 1 / p) := fun i => by
      have hgA0 : 0 ≤ g i / A := div_nonneg (hg0 i) hpos.le
      have ham := Real.geom_mean_le_arith_mean2_weighted hα hβ (Real.rpow_nonneg hgA0 p) zero_le_one (by ring)
      rw [← Real.rpow_mul hgA0, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow, mul_one, mul_one] at ham
      exact ham
    have hsum : (∑ i, w i * (g i / A)) ≤ ∑ i, w i * ((1 / p) * (g i / A) ^ p + (1 - 1 / p)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw0 i)
    have hL : ∑ i, w i * (g i / A) = 1 := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, div_self hpos.ne']
    have hR : ∑ i, w i * ((1 / p) * (g i / A) ^ p + (1 - 1 / p)) =
        (1 / p) * ((∑ i, w i * g i ^ p) / A ^ p) + (1 - 1 / p) := by
      have hterm : ∀ i : ι, w i * ((1 / p) * (g i / A) ^ p + (1 - 1 / p)) =
          (1 / p) * (w i * g i ^ p / A ^ p) + (1 - 1 / p) * w i := fun i => by
        rw [Real.div_rpow (hg0 i) hpos.le]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, hw1, mul_one]
    rw [hL, hR] at hsum
    have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hpos p
    have h1 : 1 / p ≤ (1 / p) * ((∑ i, w i * g i ^ p) / A ^ p) := by linarith
    have h2 : 1 ≤ (∑ i, w i * g i ^ p) / A ^ p := by
      have := mul_le_mul_of_nonneg_left h1 hp0.le
      rw [mul_one_div_cancel hp0.ne', ← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at this
      exact this
    rwa [one_le_div hAp] at h2

/-- Exact expectation of `gOrd` under `⊗Bern(ρ)` equals `Arho`. -/
theorem bern_gOrd_eq_Arho {V : Type} [Fintype V] [DecidableEq V] {d m t n : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (e : Fin n ≃ ordPairs P w) :
    ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * gOrd P w e x =
      Arho P Qd w ρ := by
  have h1 : ∑ x : Fin n → Bool, SCGen.bernW (fun i => priAt Qd ρ (e i).1.1) x * gOrd P w e x =
      SCGen.mlExt (gOrd P w e) (fun i => priAt Qd ρ (e i).1.1) := by
    unfold SCGen.mlExt; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, mlExt_gOrd_eq]; unfold Arho
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
  exact (Fintype.prod_equiv e
    (fun j => ellA d (priAt Qd ρ (e j).1.1) (σ (ordAddr P w (e j))))
    (fun p => ellA d (priAt Qd ρ p.1.1) (σ (ordAddr P w p.1))) fun _ => rfl).trans
    (Finset.prod_coe_sort (ordPairs P w) (fun p => ellA d (priAt Qd ρ p.1) (σ (ordAddr P w p))))

/-- Bernoulli product weights sum to `1`. -/
theorem sum_bernW {n : ℕ} (u : Fin n → ℝ) : ∑ x : Fin n → Bool, SCGen.bernW u x = 1 := by
  unfold SCGen.bernW
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then u i else 1 - u i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]; simp

theorem bernW_nonneg {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (x : Fin n → Bool) :
    0 ≤ SCGen.bernW u x :=
  Finset.prod_nonneg fun i _ => by cases x i <;> simp [(hu i).1, sub_nonneg.2 (hu i).2]

/-- DV-Jensen bound for `∑ μ (ν/μ)^{5/4} exp(-C R) ≥ exp((1/4) KL(ν‖μ) - C E_ν[R])`. -/
theorem kl_exp_ge {Ω : Type*} [Fintype Ω] {ν μ R : Ω → ℝ} {C : ℝ}
    (hν0 : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0) :
    Real.exp ((1 / 4 : ℝ) * SCProb.kl ν μ - C * ∑ ω, ν ω * R ω) ≤
      ∑ ω, μ ω * (ν ω / μ ω) ^ ((5 : ℝ) / 4) * Real.exp (-C * R ω) := by
  let F : Ω → ℝ := fun ω => (1 / 4 : ℝ) * Real.log (ν ω / μ ω) - C * R ω
  have hdv := SCProb.dv_gibbs ν ν F hν0 hν1 hν0 (fun _ h => h)
  have hkl0 : SCProb.kl ν ν = 0 := by
    unfold SCProb.kl
    refine Finset.sum_eq_zero fun ω _ => ?_
    rcases (hν0 ω).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [div_self hpos.ne', Real.log_one, mul_zero]
  have hLHS : ∑ ω, ν ω * F ω = (1 / 4 : ℝ) * SCProb.kl ν μ - C * ∑ ω, ν ω * R ω := by
    simp only [F, mul_sub, Finset.sum_sub_distrib, SCProb.kl]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hkl0, zero_add, hLHS] at hdv
  have hZpos : 0 < ∑ ω, ν ω * Real.exp (F ω) := by
    by_contra h
    have h0 : ∑ ω, ν ω * Real.exp (F ω) = 0 := le_antisymm (not_lt.1 h)
      (Finset.sum_nonneg fun ω _ => mul_nonneg (hν0 ω) (Real.exp_pos _).le)
    have hall0 : ∀ ω, ν ω = 0 := fun ω => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
        mul_nonneg (hν0 ω) (Real.exp_pos (F ω)).le).1 h0 ω (mem_univ ω)
      exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'
    have : ∑ ω, ν ω = 0 := Finset.sum_eq_zero fun ω _ => hall0 ω
    linarith
  have hexp : Real.exp ((1 / 4 : ℝ) * SCProb.kl ν μ - C * ∑ ω, ν ω * R ω) ≤
      ∑ ω, ν ω * Real.exp (F ω) := by
    calc _ ≤ Real.exp (Real.log (∑ ω, ν ω * Real.exp (F ω))) := Real.exp_le_exp.2 hdv
      _ = ∑ ω, ν ω * Real.exp (F ω) := Real.exp_log hZpos
  refine hexp.trans (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hν0 ω).eq_or_lt with h0 | hνp
  · rw [← h0, zero_mul]
    exact mul_nonneg (mul_nonneg (hμ0 ω) (Real.rpow_nonneg (div_nonneg le_rfl (hμ0 ω)) _)) (Real.exp_pos _).le
  · have hμp : 0 < μ ω := by
      rcases (hμ0 ω).eq_or_lt with h | h
      · exact absurd (hac ω h.symm) hνp.ne'
      · exact h
    have hrp : 0 < ν ω / μ ω := div_pos hνp hμp
    simp only [F, sub_eq_add_neg, Real.exp_add]
    have h14 : Real.exp ((1 / 4 : ℝ) * Real.log (ν ω / μ ω)) = (ν ω / μ ω) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hrp, mul_comm]
    have h54 : (ν ω / μ ω) ^ ((5 : ℝ) / 4) = (ν ω / μ ω) * (ν ω / μ ω) ^ ((1 : ℝ) / 4) := by
      rw [show (5 : ℝ) / 4 = 1 + (1 : ℝ) / 4 by norm_num, Real.rpow_add hrp, Real.rpow_one]
    rw [h14, h54, ← mul_assoc (μ ω), mul_div_cancel₀ _ hμp.ne']
    have : -(C * R ω) = -C * R ω := by ring
    rw [this, mul_assoc]

/-! ### 6.2. `bareRowCostB`, `excZero` fiber mass, and `Zbar` moment from `Y1Stmt` -/

open Classical in
/-- Bare-path sum of `rowCostB` along the departed pivots (depends only on `chosenSeq w`). -/
def bareRowCostB {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} (w : Word d t) : ℝ :=
  ∑ k : Fin t, (repRate P ε (AH.pivAt P w k) + if hitBall P.GS l (AH.pivAt P w k) B then 1 else 0)

theorem bareRowCostB_congr {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) (l : ℕ) {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    bareRowCostB P ε B l w = bareRowCostB P ε B l w' :=
  Finset.sum_congr rfl fun k _ => by rw [pivAt_congr P h k]

theorem cumSum_rowCostB_eq {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (ε : ℝ) (B : V → Bool) (l : ℕ) :
    ∀ (t : ℕ) (w : Word d t), P.live w →
      cumSum P.liveP (rowCostB P ε B l) t w = bareRowCostB P ε B l w
  | 0, _, _ => by simp [cumSum, bareRowCostB]
  | t + 1, w, hl => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hlt : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by rw [← hw]; exact hl)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    have ih := cumSum_rowCostB_eq P ε B l t (Fin.tail w) hlt
    change cumSum P.liveP (rowCostB P ε B l) (t + 1) w =
      ∑ k : Fin (t + 1), (repRate P ε (AH.pivAt P w k) + if hitBall P.GS l (AH.pivAt P w k) B then 1 else 0)
    rw [Fin.sum_univ_castSucc]
    simp only [AH.pivAt_castSucc]
    rw [show (∑ x : Fin t, (repRate P ε (AH.pivAt P (Fin.tail w) x) +
        if hitBall P.GS l (AH.pivAt P (Fin.tail w) x) B then 1 else 0)) =
        bareRowCostB P ε B l (Fin.tail w) from rfl, ← ih]
    have e1 : cumSum P.liveP (rowCostB P ε B l) (t + 1) w =
        cumSum P.liveP (rowCostB P ε B l) t (Fin.tail w) +
          (if P.liveP t (Fin.tail w) then rowCostB P ε B l t (Fin.tail w) else 0) := rfl
    rw [e1, if_pos (show P.liveP t (Fin.tail w) from hlt)]
    unfold rowCostB; rw [hst]; dsimp only
    congr 1
    have hp : AH.pivAt P w (Fin.last t) = bs.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hbs]
    rw [hp, hcur]

theorem canonWord_excZero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    excZero P (canonWord (by omega : 1 ≤ d) c) := fun _ _ => rfl

open Classical in
/-- Exact nominal mass of the fiber `{w | chosenSeq w = c ∧ excZero P w}`:
equals `(1/d)^t * (1/d)^{excCount(c)}`. -/
theorem sum_mass_excZero_fiber {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (c : Fin t → Fin d) :
    ∑ w : Word d t, (if chosenSeq w = c ∧ excZero P w then mass d t else 0) =
      ((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ excCount P (canonWord (by omega : 1 ≤ d) c) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  set w₀ : Word d t := canonWord hd1 c with hw₀_def
  have hcw₀ : chosenSeq w₀ = c := chosenSeq_canonWord hd1 c
  let allow : Fin t → Letter d → Prop := fun j ℓ =>
    ℓ.1 ℓ.2 = c j ∧ (excDep P w₀ (Fin.rev j) → (ℓ.2 : ℕ) = 0)
  have hiff : ∀ w : Word d t, (chosenSeq w = c ∧ excZero P w) ↔ ∀ j : Fin t, allow j (w j) := fun w => by
    constructor
    · rintro ⟨hc, hz⟩ j
      refine ⟨congrFun hc j, fun he => ?_⟩
      have he' : excDep P w (Fin.rev j) := (excDep_congr P (hc.trans hcw₀.symm) (Fin.rev j)).2 he
      have h0 := hz (Fin.rev j) he'
      simpa [AH.letterAt] using h0
    · intro hall
      have hc : chosenSeq w = c := funext fun j => (hall j).1
      refine ⟨hc, fun k hk => ?_⟩
      have hk' : excDep P w₀ k := (excDep_congr P (hc.trans hcw₀.symm) k).1 hk
      have := (hall (Fin.rev k)).2 (by rwa [Fin.rev_rev])
      simpa [AH.letterAt] using this
  have hmass_prod : mass d t = ∏ _j : Fin t, mass d 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; unfold mass; rw [pow_one]
  have hterm : ∀ w : Word d t,
      (if chosenSeq w = c ∧ excZero P w then mass d t else 0) =
        ∏ j : Fin t, (if allow j (w j) then mass d 1 else 0) := fun w => by
    by_cases h : chosenSeq w = c ∧ excZero P w
    · rw [if_pos h, hmass_prod]
      refine Finset.prod_congr rfl fun j _ => by rw [if_pos ((hiff w).1 h j)]
    · rw [if_neg h]
      have hnot : ¬ ∀ j : Fin t, allow j (w j) := fun ha => h ((hiff w).2 ha)
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      symm; exact Finset.prod_eq_zero (mem_univ j₀) (if_neg hj₀)
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin t) (ℓ : Letter d) => if allow j ℓ then mass d 1 else 0)]
  -- Evaluate each factor `∑ ℓ, if allow j ℓ then mass d 1 else 0`
  have hfactor : ∀ j : Fin t,
      ∑ ℓ : Letter d, (if allow j ℓ then mass d 1 else 0) =
        (d : ℝ)⁻¹ * (if excDep P w₀ (Fin.rev j) then (d : ℝ)⁻¹ else 1) := fun j => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases he : excDep P w₀ (Fin.rev j)
    · rw [if_pos he]
      have hcard : (univ.filter (fun ℓ : Letter d => allow j ℓ)).card = (d - 1).factorial := by
        have hperm := card_perm_fiber (c j) (∅ : Finset (Fin d)) (by simp) (by simp; omega)
        simp only [Finset.card_empty, Nat.factorial_zero, one_mul, Nat.sub_zero] at hperm
        rw [← hperm]
        refine Finset.card_bij (fun ℓ _ => ℓ.1) (fun ℓ hℓ => ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h => ?_) (fun π hπ => ?_)
        · obtain ⟨h1, h2⟩ := (mem_filter.1 hℓ).2
          have hi0 : ℓ.2 = ⟨0, hd1⟩ := Fin.ext (h2 he)
          rw [hi0] at h1
          exact mem_filter.2 ⟨mem_univ _, h1, fun s => by simp [Fin.lt_def]⟩
        · obtain ⟨_, h2₁⟩ := (mem_filter.1 hℓ₁).2
          obtain ⟨_, h2₂⟩ := (mem_filter.1 hℓ₂).2
          exact Prod.ext h (Fin.ext ((h2₁ he).trans (h2₂ he).symm))
        · obtain ⟨h1, _⟩ := (mem_filter.1 hπ).2
          exact ⟨(π, ⟨0, hd1⟩), mem_filter.2 ⟨mem_univ _, h1, fun _ => rfl⟩, rfl⟩
      rw [hcard]
      unfold mass; rw [pow_one]
      have hd_fac : (d : ℝ) * ((d - 1).factorial : ℝ) = (d.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega : d ≠ 0)
      push_cast; rw [← hd_fac]; field_simp [hd0, (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (d - 1)))]
    · rw [if_neg he, mul_one]
      have hfil : univ.filter (fun ℓ : Letter d => allow j ℓ) =
          univ.filter (fun ℓ : Letter d => ℓ.1 ℓ.2 = c j) := by
        ext ℓ; simp [allow, he]
      rw [hfil, card_letter_chosen (c j)]
      unfold mass; rw [pow_one]; push_cast; field_simp [hfac0, hd0]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Fintype.prod_equiv (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Equiv.Perm (Fin t))
    (fun k => if excDep P w₀ k then (d : ℝ)⁻¹ else 1)
    (fun j => if excDep P w₀ (Fin.rev j) then (d : ℝ)⁻¹ else 1) (fun k => by simp)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-! ### 6.3. Bare-path `(Y4)+I` bound and bare-path `D₀` bound -/

/-- Sum of `∏_j (d⁻¹ * Qd.mass (ρ j))` over `(c, ρ)` equals `1`. -/
theorem sum_bare_prior_eq_one {d m : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m) (t : ℕ) :
    ∑ _c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : ∑ ρ : Fin t → Fin m, (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) = ((d : ℝ)⁻¹) ^ t := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    rw [← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ => quad_sum_mass Qd), mul_one]
  rw [Finset.sum_const, h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hd0, one_pow]

open Classical in
/-- Lower bound on `∏_{k exc} (1 - priAt Qd ρ k)^(d - 1)` via `bareR`. -/
theorem exc_one_sub_priAt_ge {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m) {τ : ℝ} (hτ : 0 < τ)
    (h2τ : ∀ l : Fin m, 2 * τ ≤ 1 - Qd.node l) (Dp : V → ℝ) (hDp0 : ∀ v, 0 ≤ Dp v) {rb : ℕ}
    (hrb : 1 ≤ rb) {t : ℕ} (w : Word d t) (hb : (P.bareRun w).isSome) (ρ : Fin t → Fin m) :
    let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
    Real.exp (-Kτ * ((d + 3 : ℕ) : ℝ) - Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t w) ≤
      ∏ k ∈ univ.filter (fun k : Fin t => excDep P w k), (1 - priAt Qd ρ k) ^ (d - 1) := by
  classical
  intro Kτ
  have hKτ_nn : 0 ≤ Kτ := mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  have h2τ_pos : 0 < 2 * τ := by linarith
  have hterm : ∀ k : Fin t, Real.exp (-Kτ) ≤ (1 - priAt Qd ρ k) ^ (d - 1) := fun k => by
    have hge : 2 * τ ≤ 1 - priAt Qd ρ k := h2τ (ρ (Fin.rev k))
    have hpow : (2 * τ) ^ (d - 1) ≤ (1 - priAt Qd ρ k) ^ (d - 1) := pow_le_pow_left₀ h2τ_pos.le hge _
    refine (?_ : Real.exp (-Kτ) ≤ (2 * τ) ^ (d - 1)).trans hpow
    rw [← Real.exp_log (pow_pos h2τ_pos (d - 1)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have hle : -Real.log (2 * τ) ≤ max 0 (-Real.log (2 * τ)) := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (d - 1) : (0 : ℝ) ≤ (d - 1 : ℕ))
    simp only [Kτ]; linarith
  have hprod : Real.exp (-Kτ * (excCount P w : ℝ)) ≤
      ∏ k ∈ univ.filter (fun k : Fin t => excDep P w k), (1 - priAt Qd ρ k) ^ (d - 1) := by
    calc Real.exp (-Kτ * (excCount P w : ℝ))
        = (Real.exp (-Kτ)) ^ excCount P w := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = ∏ _k ∈ univ.filter (fun k : Fin t => excDep P w k), Real.exp (-Kτ) := by
          rw [Finset.prod_const]; rfl
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k _ => hterm k
  refine (Real.exp_le_exp.2 ?_).trans hprod
  have hexc := excCount_le_bareR P hd Dp hDp0 hrb w hb
  have hmul := mul_le_mul_of_nonneg_left hexc hKτ_nn
  linarith

open Classical in
/-- **Bare-path `(Y4)` + `Irep` + `Zbar` bound** (`static.md:142–147`). -/
theorem y3_bare_Irep_bound {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {τ C₄ Cl ε : ℝ} {l rb₄ rb : ℕ}
    (hτ : 0 < τ) (h2τ : ∀ j : Fin m, 2 * τ ≤ 1 - Qd.node j)
    (hC4 : 0 ≤ C₄) (hCl : 0 ≤ Cl) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrb4 : 1 ≤ rb₄) (hrb_le : rb₄ ≤ rb)
    (hY4 : ∀ (B : V → Bool) (t : ℕ),
      ∑ w : Word d t, (if P.live w then
          mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w))
        else 0) ≤ Real.exp C₄)
    (Dp : V → ℝ) {n : ℕ} (hDamp : P.DampSandwich Dp n)
    {Z : Fn d} (hZ_nn : ∀ t w, 0 ≤ Z t w)
    (hY1_ineq : ∀ (t : ℕ) (w : Word d t), P.live w →
      ∑ k : Fin t, SCClkRows.ballSum P.GS (fun v => AH.biasAt P v ^ 2) l (AH.pivAt P w k) ≤
        Cl * ∑ k : Fin t, AH.biasAt P (AH.pivAt P w k) ^ 2 + Z t w)
    (t : ℕ) :
    let hd1 : 1 ≤ d := by omega
    let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
    let C₀ : ℝ := 4 * C₄ * (1 + Cl)
    let Zbar : (Fin t → Fin d) → ℝ := fun c =>
      (univ.filter (fun w : Word d t => chosenSeq w = c ∧ excZero P w)).inf'
        ⟨canonWord hd1 c, mem_filter.2 ⟨mem_univ _, chosenSeq_canonWord hd1 c, canonWord_excZero P hd c⟩⟩
        (fun w => Z t w)
    ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
            Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε (canonWord hd1 c) ρ -
                C₀ * ε * bareBiasCharge P (canonWord hd1 c)) -
              (C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)) * bareR P Dp rb t (canonWord hd1 c) -
              C₄ * Zbar c)
        else 0) ≤ Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) := by
  intro hd1 Kτ C₀ Zbar
  have hDp_bd : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := fun v => P.sdl_sandwich_bounds hDamp v
  have hrep_bd : ∀ z, 0 ≤ repRate P ε z ∧ repRate P ε z ≤ 1 := fun z =>
    ⟨(repRate_bounds P hd hε0 z).1, (repRate_bounds P hd hε0 z).2.trans hε1⟩
  have hmuG_prob := SCProb.hcMu_prob P.GS (actG P) (actG_nonneg P hd)
  have hpiG_nn : ∀ B, 0 ≤ repLaw (muG P) (repRate P ε) B :=
    fun B => repLaw_nonneg hmuG_prob.1 hrep_bd B
  have hpiG_sum : ∑ B, repLaw (muG P) (repRate P ε) B = 1 :=
    sum_repLaw hmuG_prob.2 (repRate P ε)
  -- Step 1: Integrate `hY4 B t` against `π_G(B)`
  have hint : ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
      ∑ w : Word d t, (if P.live w then
          mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                      | some st => cycleSum P.GS d st.cur | none => 0) t w +
                    cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w +
                    cumSum P.liveP (rowCostB P ε B l) t w))
        else 0) ≤ Real.exp C₄ := by
    calc _ ≤ ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B * Real.exp C₄ :=
          Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hY4 B t) (hpiG_nn B)
      _ = (∑ B, repLaw (muG P) (repRate P ε) B) * Real.exp C₄ := by rw [← Finset.sum_mul]
      _ = Real.exp C₄ := by rw [hpiG_sum, one_mul]
  -- Step 2: For each `B`, pass from `AwB` to `AB`, `bareR`, `bareRowCostB`, and apply `sum_word_genW` + `sum_markW_ord_excZero` + Jensen
  have hforB : ∀ B : V → Bool,
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              (∏ k ∈ univ.filter (fun k : Fin t => excDep P (canonWord hd1 c) k),
                (1 - priAt Qd ρ k) ^ (d - 1)) *
              Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c) -
                C₄ * bareRowCostB P ε B l (canonWord hd1 c)) *
              Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
              (repLaw (muG P) (repRate P ε) B *
                (repLaw (muH P Qd (canonWord hd1 c) ρ) (repRate P ε) B /
                  repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4))
          else 0) ≤
      repLaw (muG P) (repRate P ε) B *
        ∑ w : Word d t, (if P.live w then
            mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
              Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                        | some st => cycleSum P.GS d st.cur | none => 0) t w +
                      cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w +
                      cumSum P.liveP (rowCostB P ε B l) t w))
          else 0) := fun B => by
    rcases (hpiG_nn B).eq_or_lt with hB0 | hBpos
    · rw [← hB0, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun ρ _ => ?_)
      split_ifs <;> simp
    · -- First compare `w`-sum on `live` vs `bareLive ∧ excZero` with `AB`
      have hcharge_le : ∀ w : Word d t, P.live w →
          cumSum P.liveP (fun _ u => match P.run u with | some st => cycleSum P.GS d st.cur | none => 0) t w +
            cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w ≤ bareR P Dp rb t w := fun w hw => by
        rw [← dampCharge_eq_bareR P Dp rb w hw]
        have hstep_le : ∀ (s : ℕ) (u : Word d s),
            cumSum P.liveP (fun _ v => match P.run v with | some st => cycleSum P.GS d st.cur | none => 0) s u +
              cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) s u ≤ P.dampCharge Dp rb s u := by
          intro s; induction s with
          | zero => intro u; simp [cumSum, DirectedProblem.dampCharge]
          | succ s ih =>
            intro u
            show (cumSum P.liveP _ s (Fin.tail u) + if P.liveP s (Fin.tail u) then _ else 0) +
              (cumSum P.liveP _ s (Fin.tail u) + if P.liveP s (Fin.tail u) then _ else 0) ≤
              P.dampCharge Dp rb s (Fin.tail u) + if P.liveP s (Fin.tail u) then _ else 0
            have hih := ih (Fin.tail u)
            by_cases hl : P.liveP s (Fin.tail u)
            · rw [if_pos hl, if_pos hl, if_pos hl]
              obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
              have hD : (match P.run (Fin.tail u) with | some st => cycleSum P.GS d st.cur | none => 0) ≤
                  P.chargeD Dp s (Fin.tail u) := by
                unfold DirectedProblem.chargeD; rw [hst]; exact (hDamp st.cur).1
              have hbc : P.bareCloseInd (rb₄ + 1) s (Fin.tail u) ≤ P.bareCloseInd (rb + 1) s (Fin.tail u) := by
                unfold DirectedProblem.bareCloseInd
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd (AH.bareClose_mono P (by omega) h1) h2
                · exact zero_le_one
                · exact le_rfl
              linarith
            · rw [if_neg hl, if_neg hl, if_neg hl]; linarith
        exact hstep_le t w
      -- Define function `G c ρ M` on `(c, ρ, M)` for `sum_word_genW`
      let eOrd : ∀ c : Fin t → Fin d, Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P (canonWord hd1 c) :=
        fun c => (ordPairs P (canonWord hd1 c)).equivFin.symm
      let G : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun c ρ M =>
        if (P.bareRun (canonWord hd1 c)).isSome then
          if ∀ k : Fin t, excDep P (canonWord hd1 c) k →
              ∀ s ∈ AH.sideSlots (AH.letterAt (canonWord hd1 c) k), M (Fin.rev k) s = false then
            Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c) - C₄ * bareRowCostB P ε B l (canonWord hd1 c)) *
              gOrdB P ε B (canonWord hd1 c) (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) ^ ((5 : ℝ) / 4)
          else 0
        else 0
      -- Lower bound the `w`-sum by `∑ w, mass * ∑ ρ, postW * G (chosenSeq w) ρ (markSeq w)`
      have hW_le : ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
            G (chosenSeq w) ρ (markSeq w) ≤
          ∑ w : Word d t, (if P.live w then
            mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) *
              Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                        | some st => cycleSum P.GS d st.cur | none => 0) t w +
                      cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w +
                      cumSum P.liveP (rowCostB P ε B l) t w))
          else 0) := by
        refine Finset.sum_le_sum fun w _ => ?_
        set c := chosenSeq w
        have hcw : chosenSeq (canonWord hd1 c) = chosenSeq w := chosenSeq_canonWord hd1 c
        by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
        · by_cases hmz : ∀ k : Fin t, excDep P (canonWord hd1 c) k →
              ∀ s ∈ AH.sideSlots (AH.letterAt (canonWord hd1 c) k), markSeq w (Fin.rev k) s = false
          · have hbl_w : (P.bareRun w).isSome := by rwa [bareRun_congr P hcw] at hbl
            have hmz_w : ∀ k : Fin t, excDep P w k →
                ∀ s ∈ AH.sideSlots (AH.letterAt w k), markSeq w (Fin.rev k) s = false := fun k hk s hs =>
              hmz k ((excDep_congr P hcw k).2 hk) s ((sideSlots_congr hcw k).symm ▸ hs)
            have hxz : excZero P w := (excZero_iff_markSeq P w).2 hmz_w
            have hlive : P.live w := live_of_bareLive_excZero P w hbl_w hxz
            rw [if_pos hlive]
            have hG_val : ∀ ρ : Fin t → Fin m, G c ρ (markSeq w) =
                Real.exp (-C₄ * bareR P Dp rb t w - C₄ * bareRowCostB P ε B l w) *
                  AB P ε B t w ^ ((5 : ℝ) / 4) := fun ρ => by
              simp only [G, if_pos hbl, if_pos hmz]
              rw [bareR_congr P Dp rb hcw, bareRowCostB_congr P ε B l hcw]
              congr 2
              let he_w : Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P w :=
                (eOrd c).trans (Set.equivOfEq (congrArg SetLike.coe (ordPairs_congr P hcw)))
              rw [AB_eq_gOrdB_of_excZero P hd ε B w hbl_w hxz he_w]
              unfold gOrdB
              congr 1; congr 1
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [pivSet_congr P hcw]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              have hpair : (he_w i).1 = (eOrd c i).1 := rfl
              simp only [hpair, ordAddr_congr P hcw]
            simp_rw [hG_val, ← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
            have hAB := AB_bounds P hd hε0 hε1 B hBpos w hlive
            have hpow_le : AB P ε B t w ^ ((5 : ℝ) / 4) ≤ AwB P ε B t w ^ ((5 : ℝ) / 4) :=
              Real.rpow_le_rpow hAB.1 hAB.2 (by norm_num)
            have hexp_le : Real.exp (-C₄ * bareR P Dp rb t w - C₄ * bareRowCostB P ε B l w) ≤
                Real.exp (-C₄ * (cumSum P.liveP (fun _ u => match P.run u with
                          | some st => cycleSum P.GS d st.cur | none => 0) t w +
                        cumSum P.liveP (P.bareCloseInd (rb₄ + 1)) t w +
                        cumSum P.liveP (rowCostB P ε B l) t w)) := by
              rw [cumSum_rowCostB_eq P ε B l t w hlive]
              refine Real.exp_le_exp.2 ?_
              have hch := hcharge_le w hlive
              nlinarith
            calc mass d t * (Real.exp _ * AB P ε B t w ^ ((5 : ℝ) / 4))
                = mass d t * AB P ε B t w ^ ((5 : ℝ) / 4) * Real.exp _ := by ring
              _ ≤ mass d t * AwB P ε B t w ^ ((5 : ℝ) / 4) * Real.exp _ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (mass_nonneg d t)) hexp_le
                    (Real.exp_pos _).le (mul_nonneg (mass_nonneg d t) (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _))
          · have hG0 : ∀ ρ, G c ρ (markSeq w) = 0 := fun ρ => by simp only [G, if_pos hbl, if_neg hmz]
            simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]
            split_ifs
            · exact mul_nonneg (mul_nonneg (mass_nonneg d t) (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _)) (Real.exp_pos _).le
            · exact le_rfl
        · have hG0 : ∀ ρ, G c ρ (markSeq w) = 0 := fun ρ => by simp only [G, if_neg hbl]
          simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]
          split_ifs
          · exact mul_nonneg (mul_nonneg (mass_nonneg d t) (Real.rpow_nonneg (AwB_pos P hd hε0 hε1 B w).le _)) (Real.exp_pos _).le
          · exact le_rfl
      -- Now rewrite LHS via `sum_word_genW`, pull out `(c, ρ)` factors, and apply `sum_markW_ord_excZero` + Jensen!
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hW_le hBpos.le)
      rw [sum_word_genW Qd t G, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ _ => ?_
      set w₀ := canonWord hd1 c with hw₀_def
      by_cases hbl : (P.bareRun w₀).isSome
      · rw [if_pos hbl]
        have hgen : ∀ M : Fin t → Fin d → Bool,
            ∏ j : Fin t, genW Qd (c j) (ρ j) (M j) =
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                ∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j) := fun M => by
          unfold genW; simp_rw [hw₀_def, chosenSeq_canonWord]; rw [Finset.prod_mul_distrib]
        have hM_eq : ∑ M : Fin t → Fin d → Bool, (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M =
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              Real.exp (-C₄ * bareR P Dp rb t w₀ - C₄ * bareRowCostB P ε B l w₀) *
              ((∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1)) *
                ∑ x : Fin (ordPairs P w₀).card → Bool,
                  SCGen.bernW (fun i => priAt Qd ρ (eOrd c i).1.1) x *
                    gOrdB P ε B w₀ (eOrd c) x ^ ((5 : ℝ) / 4)) := by
          have hterm : ∀ M : Fin t → Fin d → Bool,
              (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M =
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                Real.exp (-C₄ * bareR P Dp rb t w₀ - C₄ * bareRowCostB P ε B l w₀) *
                ((∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
                  (if ∀ k : Fin t, excDep P w₀ k → ∀ s ∈ AH.sideSlots (AH.letterAt w₀ k),
                      M (Fin.rev k) s = false then 1 else 0) *
                  gOrdB P ε B w₀ (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) ^ ((5 : ℝ) / 4)) := fun M => by
            rw [hgen M]; simp only [G, ← hw₀_def, if_pos hbl]
            split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]
          rw [sum_markW_ord_excZero P Qd w₀ ρ (eOrd c) (fun x => gOrdB P ε B w₀ (eOrd c) x ^ ((5 : ℝ) / 4))]
        rw [hM_eq]
        -- Apply Jensen `rpow_sum_le (5/4)` and `bern_gOrdB_eq`!
        have hgOrdB_nn : ∀ x, 0 ≤ gOrdB P ε B w₀ (eOrd c) x := fun x => by
          unfold gOrdB
          refine mul_nonneg (pow_nonneg (inv_nonneg.2 (qd_pos hd).le) _) (div_nonneg ?_ hBpos.le)
          refine Finset.sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (mul_nonneg (hmuG_prob.1 σ)
            (repK_nonneg hrep_bd σ B)) (by split_ifs <;> norm_num))
            (Finset.prod_nonneg fun i _ => ellA_nonneg hd (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) _)
        have hjen := rpow_sum_le
          (w := SCGen.bernW (fun i => priAt Qd ρ (eOrd c i).1.1))
          (g := gOrdB P ε B w₀ (eOrd c)) (p := (5 : ℝ) / 4) (by norm_num)
          (fun x => bernW_nonneg (u := fun i => priAt Qd ρ (eOrd c i).1.1)
            (fun i => ⟨(Qd.node_mem (ρ (Fin.rev (eOrd c i).1.1))).1.le,
              (Qd.node_mem (ρ (Fin.rev (eOrd c i).1.1))).2.le⟩) x)
          (sum_bernW (fun i => priAt Qd ρ (eOrd c i).1.1)) hgOrdB_nn
        rw [bern_gOrdB_eq P hd Qd ε B w₀ ρ (eOrd c)] at hjen
        have hrepH_nn : 0 ≤ repLaw (muH P Qd w₀ ρ) (repRate P ε) B :=
          repLaw_nonneg (SCProb.hcMu_prob P.GS (actH P Qd w₀ ρ) (actH_nonneg P hd Qd w₀ ρ)).1 hrep_bd B
        rw [Real.mul_rpow (Arho_pos P hd Qd w₀ ρ).le (div_nonneg hrepH_nn hBpos.le)] at hjen
        have hfac_nn : 0 ≤ repLaw (muG P) (repRate P ε) B *
            ((∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              Real.exp (-C₄ * bareR P Dp rb t w₀ - C₄ * bareRowCostB P ε B l w₀) *
              (∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1))) := by
          refine mul_nonneg hBpos.le (mul_nonneg (mul_nonneg
            (Finset.prod_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le)
            (Real.exp_pos _).le)
            (Finset.prod_nonneg fun k _ => pow_nonneg (by unfold priAt; linarith [(Qd.node_mem (ρ (Fin.rev k))).2]) _))
        have hmul := mul_le_mul_of_nonneg_left hjen hfac_nn
        calc _ = repLaw (muG P) (repRate P ε) B *
                ((∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                  Real.exp (-C₄ * bareR P Dp rb t w₀ - C₄ * bareRowCostB P ε B l w₀) *
                  (∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1))) *
                (Arho P Qd w₀ ρ ^ ((5 : ℝ) / 4) *
                  (repLaw (muH P Qd w₀ ρ) (repRate P ε) B / repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4)) := by ring
          _ ≤ _ := hmul
          _ = _ := by ring
      · rw [if_neg hbl]
        have hG0 : ∀ M, G c ρ M = 0 := fun M => by simp only [G, ← hw₀_def, if_neg hbl]
        simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]; exact le_rfl
  -- Step 3: Sum `hforB` over `B`, swap `∑ B` inside `∑ c, ∑ ρ`, apply `kl_exp_ge` + `H_y1` + `exc_one_sub_priAt_ge`!
  have hsumB : ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            (∏ k ∈ univ.filter (fun k : Fin t => excDep P (canonWord hd1 c) k),
              (1 - priAt Qd ρ k) ^ (d - 1)) *
            Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c)) *
            Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
            ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
              (repLaw (muH P Qd (canonWord hd1 c) ρ) (repRate P ε) B /
                repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4) *
              Real.exp (-C₄ * bareRowCostB P ε B l (canonWord hd1 c))
        else 0) ≤ Real.exp C₄ := by
    have hswap : ∑ B : V → Bool, ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          (if (P.bareRun (canonWord hd1 c)).isSome then
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                (∏ k ∈ univ.filter (fun k : Fin t => excDep P (canonWord hd1 c) k),
                  (1 - priAt Qd ρ k) ^ (d - 1)) *
                Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c) -
                  C₄ * bareRowCostB P ε B l (canonWord hd1 c)) *
                Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
                (repLaw (muG P) (repRate P ε) B *
                  (repLaw (muH P Qd (canonWord hd1 c) ρ) (repRate P ε) B /
                    repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4))
            else 0) =
        ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          (if (P.bareRun (canonWord hd1 c)).isSome then
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                (∏ k ∈ univ.filter (fun k : Fin t => excDep P (canonWord hd1 c) k),
                  (1 - priAt Qd ρ k) ^ (d - 1)) *
                Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c)) *
                Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
                ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
                  (repLaw (muH P Qd (canonWord hd1 c) ρ) (repRate P ε) B /
                    repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4) *
                  Real.exp (-C₄ * bareRowCostB P ε B l (canonWord hd1 c))
            else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
      · simp only [if_pos hbl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [show -C₄ * bareR P Dp rb t (canonWord hd1 c) - C₄ * bareRowCostB P ε B l (canonWord hd1 c) =
            (-C₄ * bareR P Dp rb t (canonWord hd1 c)) + (-C₄ * bareRowCostB P ε B l (canonWord hd1 c)) by ring,
          Real.exp_add]; ring
      · simp [hbl]
    rw [← hswap]
    exact (Finset.sum_le_sum fun B _ => hforB B).trans hint
  -- Bound each `(c, ρ)` term from below using `kl_exp_ge`, `H_y1`, and `exc_one_sub_priAt_ge`!
  have hterm_ge : ∀ (c : Fin t → Fin d) (ρ : Fin t → Fin m),
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
            Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε (canonWord hd1 c) ρ -
                C₀ * ε * bareBiasCharge P (canonWord hd1 c)) -
              (C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)) * bareR P Dp rb t (canonWord hd1 c) -
              C₄ * Zbar c)
        else 0) ≤
      Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) *
        (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            (∏ k ∈ univ.filter (fun k : Fin t => excDep P (canonWord hd1 c) k),
              (1 - priAt Qd ρ k) ^ (d - 1)) *
            Real.exp (-C₄ * bareR P Dp rb t (canonWord hd1 c)) *
            Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
            ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
              (repLaw (muH P Qd (canonWord hd1 c) ρ) (repRate P ε) B /
                repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4) *
              Real.exp (-C₄ * bareRowCostB P ε B l (canonWord hd1 c))
        else 0) := fun c ρ => by
    set w₀ := canonWord hd1 c
    by_cases hbl : (P.bareRun w₀).isSome
    · rw [if_pos hbl, if_pos hbl]
      have hmuH_prob := SCProb.hcMu_prob P.GS (actH P Qd w₀ ρ) (actH_nonneg P hd Qd w₀ ρ)
      have hpiH_nn : ∀ B, 0 ≤ repLaw (muH P Qd w₀ ρ) (repRate P ε) B :=
        fun B => repLaw_nonneg hmuH_prob.1 hrep_bd B
      have hpiH_sum : ∑ B, repLaw (muH P Qd w₀ ρ) (repRate P ε) B = 1 :=
        sum_repLaw hmuH_prob.2 (repRate P ε)
      have hac : ∀ B, repLaw (muG P) (repRate P ε) B = 0 → repLaw (muH P Qd w₀ ρ) (repRate P ε) B = 0 :=
        repLaw_ac (actG_nonneg P hd) (actH_nonneg P hd Qd w₀ ρ) (actH_supp P Qd w₀ ρ) hrep_bd
      have hkl := kl_exp_ge (R := fun B => bareRowCostB P ε B l w₀) (C := C₄) hpiH_nn hpiH_sum hpiG_nn hac
      -- Bound `∑ B, π_H(B) * bareRowCostB B ≤ (1 + Cl) * ε * bareBiasCharge + Zbar c`
      have hE_rc : ∑ B : V → Bool, repLaw (muH P Qd w₀ ρ) (repRate P ε) B * bareRowCostB P ε B l w₀ ≤
          (1 + Cl) * ε * bareBiasCharge P w₀ + Zbar c := by
        -- First pick the minimizer `w_min ∈ F(c)` achieving `Zbar c`
        have hne : (univ.filter (fun w : Word d t => chosenSeq w = c ∧ excZero P w)).Nonempty :=
          ⟨w₀, mem_filter.2 ⟨mem_univ _, chosenSeq_canonWord hd1 c, canonWord_excZero P hd c⟩⟩
        obtain ⟨w_min, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf' hne (fun w => Z t w)
        obtain ⟨hc_min, hxz_min⟩ := (mem_filter.1 hw_mem).2
        have hcw_min : chosenSeq w_min = chosenSeq w₀ := hc_min.trans (chosenSeq_canonWord hd1 c).symm
        have hbl_min : (P.bareRun w_min).isSome := by rwa [bareRun_congr P hcw_min]
        have hl_min : P.live w_min := live_of_bareLive_excZero P w_min hbl_min hxz_min
        have hy1 := hY1_ineq t w_min hl_min
        have hpiv_eq : ∀ k : Fin t, AH.pivAt P w_min k = AH.pivAt P w₀ k := fun k => pivAt_congr P hcw_min k
        simp_rw [hpiv_eq] at hy1
        have hY0_le : Y0 P w₀ ≤ bareBiasCharge P w₀ := by
          have hl0 : P.live w₀ := live_of_bareLive_excZero P w₀ hbl (canonWord_excZero P hd c)
          unfold bareBiasCharge
          rw [← biasCharge_eq_sum P t w₀ hl0]; exact Y0_le_biasCharge P w₀ hl0
        have hZbar_eq : Zbar c = Z t w_min := hw_eq
        have hsum_swap : ∑ B : V → Bool, repLaw (muH P Qd w₀ ρ) (repRate P ε) B * bareRowCostB P ε B l w₀ =
            ∑ k : Fin t, (repRate P ε (AH.pivAt P w₀ k) +
              ∑ B : V → Bool, repLaw (muH P Qd w₀ ρ) (repRate P ε) B *
                (if hitBall P.GS l (AH.pivAt P w₀ k) B then 1 else 0)) := by
          unfold bareRowCostB
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpiH_sum, one_mul]
        rw [hsum_swap]
        have hle_ball : ∑ k : Fin t, (repRate P ε (AH.pivAt P w₀ k) +
              ∑ B : V → Bool, repLaw (muH P Qd w₀ ρ) (repRate P ε) B *
                (if hitBall P.GS l (AH.pivAt P w₀ k) B then 1 else 0)) ≤
            ∑ k : Fin t, (repRate P ε (AH.pivAt P w₀ k) +
              SCClkRows.ballSum P.GS (repRate P ε) l (AH.pivAt P w₀ k)) :=
          Finset.sum_le_sum fun k _ => add_le_add le_rfl (repLaw_hitBall_le hmuH_prob.1 hmuH_prob.2 hrep_bd l _)
        have hscale : ∑ k : Fin t, SCClkRows.ballSum P.GS (repRate P ε) l (AH.pivAt P w₀ k) =
            ε * ∑ k : Fin t, SCClkRows.ballSum P.GS (fun v => AH.biasAt P v ^ 2) l (AH.pivAt P w₀ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold SCClkRows.ballSum repRate
          rw [Finset.mul_sum]
        have hY0_def : ∑ k : Fin t, repRate P ε (AH.pivAt P w₀ k) = ε * Y0 P w₀ := by
          unfold Y0 repRate; rw [Finset.mul_sum]
        have hrhs_eq : ∑ k : Fin t, (repRate P ε (AH.pivAt P w₀ k) +
              SCClkRows.ballSum P.GS (repRate P ε) l (AH.pivAt P w₀ k)) =
            ε * Y0 P w₀ + ε * ∑ k : Fin t, SCClkRows.ballSum P.GS (fun v => AH.biasAt P v ^ 2) l (AH.pivAt P w₀ k) := by
          rw [Finset.sum_add_distrib, hY0_def, hscale]
        rw [hrhs_eq] at hle_ball
        have hZ_le : ε * Z t w_min ≤ Zbar c := by
          rw [hZbar_eq]; nlinarith only [hε0, hε1, hZ_nn t w_min]
        have hmul_y1 := mul_le_mul_of_nonneg_left hy1 hε0
        have hY0_bc := mul_le_mul_of_nonneg_left hY0_le (mul_nonneg (by linarith only [hCl] : 0 ≤ 1 + Cl) hε0)
        unfold Y0 at hY0_le hY0_bc hle_ball
        linarith only [hle_ball, hmul_y1, hZ_le, hY0_bc]
      have hkl' : Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε w₀ ρ - C₀ * ε * bareBiasCharge P w₀) - C₄ * Zbar c) ≤
          ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
            (repLaw (muH P Qd w₀ ρ) (repRate P ε) B / repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4) *
            Real.exp (-C₄ * bareRowCostB P ε B l w₀) := by
        refine (Real.exp_le_exp.2 ?_).trans hkl
        have hmul := mul_le_mul_of_nonneg_left hE_rc hC4
        change (1 / 4 : ℝ) * (SCProb.kl (repLaw (muH P Qd w₀ ρ) (repRate P ε)) (repLaw (muG P) (repRate P ε)) -
            4 * C₄ * (1 + Cl) * ε * bareBiasCharge P w₀) - C₄ * Zbar c ≤ _
        linarith only [hmul]
      have hexc_ge := exc_one_sub_priAt_ge P hd Qd hτ h2τ Dp (fun v => (hDp_bd v).1) (hrb4.trans hrb_le) w₀ hbl ρ
      have hnn_pre : 0 ≤ (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * Arho P Qd w₀ ρ ^ ((5 : ℝ) / 4) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le)
          (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _)
      have hcomb_exp : Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε w₀ ρ - C₀ * ε * bareBiasCharge P w₀) -
            (C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)) * bareR P Dp rb t w₀ - C₄ * Zbar c) ≤
          Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) *
            ((∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1)) *
              Real.exp (-C₄ * bareR P Dp rb t w₀) *
              ∑ B : V → Bool, repLaw (muG P) (repRate P ε) B *
                (repLaw (muH P Qd w₀ ρ) (repRate P ε) B / repLaw (muG P) (repRate P ε) B) ^ ((5 : ℝ) / 4) *
                Real.exp (-C₄ * bareRowCostB P ε B l w₀)) := by
        have hmul := mul_le_mul
          (mul_le_mul_of_nonneg_right hexc_ge (Real.exp_pos (-C₄ * bareR P Dp rb t w₀)).le)
          hkl'
          (Real.exp_pos ((1 / 4 : ℝ) * (Irep P Qd ε w₀ ρ - C₀ * ε * bareBiasCharge P w₀) - C₄ * Zbar c)).le
          (mul_nonneg
            (Finset.prod_nonneg fun k _ => pow_nonneg (by unfold priAt; linarith [(Qd.node_mem (ρ (Fin.rev k))).2]) _)
            (Real.exp_pos (-C₄ * bareR P Dp rb t w₀)).le)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (Kτ * ((d + 3 : ℕ) : ℝ))).le
        refine le_trans (le_of_eq ?_) hmul2
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [Kτ]; ring
      calc _ ≤ (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * Arho P Qd w₀ ρ ^ ((5 : ℝ) / 4) * _ :=
            mul_le_mul_of_nonneg_left hcomb_exp hnn_pre
        _ = _ := by ring
    · rw [if_neg hbl, if_neg hbl, mul_zero]
  calc ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _
      ≤ ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) * _ :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => hterm_ge c ρ
    _ = Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) * ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) * Real.exp C₄ :=
        mul_le_mul_of_nonneg_left hsumB (Real.exp_pos _).le
    _ = Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

open Classical in
/-- **Bare-path `D₀` moment bound** from HYP-M `p₀ > 2` + Lemma S1 (`Arho_D0_le_bern_gOrd`). -/
theorem y3_bare_D0_bound {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {τ p₀ C_M : ℝ} {rb b_base : ℕ}
    (hτ : 0 < τ) (hlo : ∀ j : Fin m, τ ≤ Qd.node j) (hhi : ∀ j : Fin m, Qd.node j + τ ≤ 1)
    (h2τ : ∀ j : Fin m, 2 * τ ≤ 1 - Qd.node j)
    (hp₀ : 1 ≤ p₀) (hrb : 1 ≤ rb)
    (Dp : V → ℝ) {n : ℕ} (hDamp : P.DampSandwich Dp n)
    (t : ℕ)
    (hMom : ∑ w : Word d t, (if P.live w then
        mass d t * (P.dampU Dp rb b_base t w * (P.toTree hd).Aw t w) ^ p₀ else 0) ≤ C_M) :
    let hd1 : 1 ≤ d := by omega
    let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
    ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P Dp rb b_base t (canonWord hd1 c) ^ p₀ *
            Arho P Qd (canonWord hd1 c) ρ ^ p₀ *
            Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd (canonWord hd1 c) ρ / 2 -
              Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t (canonWord hd1 c))
        else 0) ≤ C_M * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) := by
  intro hd1 Kτ
  have hDp_bd : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := fun v => P.sdl_sandwich_bounds hDamp v
  let eOrd : ∀ c : Fin t → Fin d, Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P (canonWord hd1 c) :=
    fun c => (ordPairs P (canonWord hd1 c)).equivFin.symm
  let G : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun c ρ M =>
    if (P.bareRun (canonWord hd1 c)).isSome then
      if ∀ k : Fin t, excDep P (canonWord hd1 c) k →
          ∀ s ∈ AH.sideSlots (AH.letterAt (canonWord hd1 c) k), M (Fin.rev k) s = false then
        bareU P Dp rb b_base t (canonWord hd1 c) ^ p₀ *
          gOrd P (canonWord hd1 c) (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) ^ p₀
      else 0
    else 0
  have hW_le : ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
        G (chosenSeq w) ρ (markSeq w) ≤ C_M := by
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hMom
    set c := chosenSeq w
    have hcw : chosenSeq (canonWord hd1 c) = chosenSeq w := chosenSeq_canonWord hd1 c
    by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
    · by_cases hmz : ∀ k : Fin t, excDep P (canonWord hd1 c) k →
          ∀ s ∈ AH.sideSlots (AH.letterAt (canonWord hd1 c) k), markSeq w (Fin.rev k) s = false
      · have hbl_w : (P.bareRun w).isSome := by rwa [bareRun_congr P hcw] at hbl
        have hmz_w : ∀ k : Fin t, excDep P w k →
            ∀ s ∈ AH.sideSlots (AH.letterAt w k), markSeq w (Fin.rev k) s = false := fun k hk s hs =>
          hmz k ((excDep_congr P hcw k).2 hk) s ((sideSlots_congr hcw k).symm ▸ hs)
        have hxz : excZero P w := (excZero_iff_markSeq P w).2 hmz_w
        have hlive : P.live w := live_of_bareLive_excZero P w hbl_w hxz
        rw [if_pos hlive]
        have hG_val : ∀ ρ : Fin t → Fin m, G c ρ (markSeq w) =
            (P.dampU Dp rb b_base t w * (P.toTree hd).Aw t w) ^ p₀ := fun ρ => by
          simp only [G, if_pos hbl, if_pos hmz]
          rw [bareU_congr P Dp rb b_base hcw, ← dampU_eq_bareU P Dp rb b_base w hlive]
          let he_w : Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P w :=
            (eOrd c).trans (Set.equivOfEq (congrArg SetLike.coe (ordPairs_congr P hcw)))
          have hg_eq : gOrd P (canonWord hd1 c) (eOrd c) (fun i => markSeq w (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) =
              (P.toTree hd).Aw t w := by
            rw [Aw_eq_gOrd_of_excZero P hd w hbl_w hxz he_w]
            unfold gOrd; congr 1
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [pivSet_congr P hcw]; congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            have hpair : (he_w i).1 = (eOrd c i).1 := rfl
            simp only [hpair, ordAddr_congr P hcw]
          rw [hg_eq, Real.mul_rpow
            (by rw [dampU_eq_bareU P Dp rb b_base w hlive]; exact bareU_nonneg P Dp hDp_bd rb b_base w)
            ((P.toTree hd).sdl_Aw_nonneg hd t w hlive)]
        simp_rw [hG_val, ← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
        exact le_rfl
      · have hG0 : ∀ ρ, G c ρ (markSeq w) = 0 := fun ρ => by simp only [G, if_pos hbl, if_neg hmz]
        simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]
        split_ifs with hl
        · exact mul_nonneg (mass_nonneg d t) (Real.rpow_nonneg
            (mul_nonneg (by rw [dampU_eq_bareU P Dp rb b_base w hl]; exact bareU_nonneg P Dp hDp_bd rb b_base w)
              ((P.toTree hd).sdl_Aw_nonneg hd t w hl)) _)
        · exact le_rfl
    · have hG0 : ∀ ρ, G c ρ (markSeq w) = 0 := fun ρ => by simp only [G, if_neg hbl]
      simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]
      split_ifs with hl
      · exact mul_nonneg (mass_nonneg d t) (Real.rpow_nonneg
          (mul_nonneg (by rw [dampU_eq_bareU P Dp rb b_base w hl]; exact bareU_nonneg P Dp hDp_bd rb b_base w)
            ((P.toTree hd).sdl_Aw_nonneg hd t w hl)) _)
      · exact le_rfl
  rw [sum_word_genW Qd t G] at hW_le
  have hterm : ∀ (c : Fin t → Fin d) (ρ : Fin t → Fin m),
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P Dp rb b_base t (canonWord hd1 c) ^ p₀ *
            Arho P Qd (canonWord hd1 c) ρ ^ p₀ *
            Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd (canonWord hd1 c) ρ / 2 -
              Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t (canonWord hd1 c))
        else 0) ≤
      Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) *
        ∑ M : Fin t → Fin d → Bool, (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M := fun c ρ => by
    set w₀ := canonWord hd1 c with hw₀_def
    by_cases hbl : (P.bareRun w₀).isSome
    · rw [if_pos hbl]
      have hgen : ∀ M : Fin t → Fin d → Bool,
          ∏ j : Fin t, genW Qd (c j) (ρ j) (M j) =
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              ∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j) := fun M => by
        unfold genW; simp_rw [hw₀_def, chosenSeq_canonWord]; rw [Finset.prod_mul_distrib]
      have hM_eq : ∑ M : Fin t → Fin d → Bool, (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M =
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P Dp rb b_base t w₀ ^ p₀ *
            ((∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1)) *
              ∑ x : Fin (ordPairs P w₀).card → Bool,
                SCGen.bernW (fun i => priAt Qd ρ (eOrd c i).1.1) x * gOrd P w₀ (eOrd c) x ^ p₀) := by
        have ht' : ∀ M : Fin t → Fin d → Bool,
            (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M =
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P Dp rb b_base t w₀ ^ p₀ *
              ((∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
                (if ∀ k : Fin t, excDep P w₀ k → ∀ s ∈ AH.sideSlots (AH.letterAt w₀ k),
                    M (Fin.rev k) s = false then 1 else 0) *
                gOrd P w₀ (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) ^ p₀) := fun M => by
          rw [hgen M]; simp only [G, ← hw₀_def, if_pos hbl]; split_ifs <;> ring
        simp_rw [ht', ← Finset.mul_sum]
        rw [sum_markW_ord_excZero P Qd w₀ ρ (eOrd c) (fun x => gOrd P w₀ (eOrd c) x ^ p₀)]
      rw [hM_eq]
      have hS1 := Arho_D0_le_bern_gOrd P hd Qd w₀ ρ (eOrd c) hτ hlo hhi hp₀
      have hexc_ge := exc_one_sub_priAt_ge P hd Qd hτ h2τ Dp (fun v => (hDp_bd v).1) hrb w₀ hbl ρ
      have hpre_nn : 0 ≤ (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P Dp rb b_base t w₀ ^ p₀ :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le)
          (Real.rpow_nonneg (bareU_nonneg P Dp hDp_bd rb b_base w₀) _)
      have hprod_ge : Real.exp (-(Kτ * ((d + 3 : ℕ) : ℝ)) - Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t w₀) *
            (Arho P Qd w₀ ρ ^ p₀ * Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2)) ≤
          (∏ k ∈ univ.filter (fun k : Fin t => excDep P w₀ k), (1 - priAt Qd ρ k) ^ (d - 1)) *
            ∑ x : Fin (ordPairs P w₀).card → Bool,
              SCGen.bernW (fun i => priAt Qd ρ (eOrd c i).1.1) x * gOrd P w₀ (eOrd c) x ^ p₀ :=
        mul_le_mul (by simpa [neg_mul] using hexc_ge) hS1
          (mul_nonneg (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _) (Real.exp_pos _).le)
          (Finset.prod_nonneg fun k _ => pow_nonneg (by unfold priAt; linarith [(Qd.node_mem (ρ (Fin.rev k))).2]) _)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge hpre_nn)
        (Real.exp_pos (Kτ * ((d + 3 : ℕ) : ℝ))).le
      refine le_trans (le_of_eq ?_) hmul
      rw [show (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P Dp rb b_base t w₀ ^ p₀ *
            Arho P Qd w₀ ρ ^ p₀ *
            Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 -
              Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t w₀) =
          ((∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P Dp rb b_base t w₀ ^ p₀ *
            Arho P Qd w₀ ρ ^ p₀) *
            (Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) *
              Real.exp (-(Kτ * ((d + 3 : ℕ) : ℝ)) - Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P Dp rb t w₀) *
              Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2)) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring]
      ring
    · rw [if_neg hbl]
      have hG0 : ∀ M, G c ρ M = 0 := fun M => by simp only [G, ← hw₀_def, if_neg hbl]
      simp_rw [hG0, mul_zero, Finset.sum_const_zero, mul_zero]; exact le_rfl
  calc ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _
      ≤ ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) *
          ∑ M : Fin t → Fin d → Bool, (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => hterm c ρ
    _ = Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) * ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          ∑ M : Fin t → Fin d → Bool, (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G c ρ M := by
        simp_rw [← Finset.mul_sum]
    _ ≤ Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) * C_M :=
        mul_le_mul_of_nonneg_left hW_le (Real.exp_pos _).le
    _ = C_M * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)) := mul_comm _ _

/-! ### 6.4. Extracted assembly helpers (`Step C`, `Step B`, `Step A`) -/

open Classical in
/-- Step C helper: combine bare-path `(Y4)+I`, `D₀`, and `Zbar` bounds into the bare-path
first-moment bound for `D0 + max 0 (I - C₀ ε 𝒴)`. -/
private theorem y3_bare_combined_bound {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {τ C₄ Cl c_Y1 C_Y1 ε p₀ C_M0 w₁ w₂ w₃ c' : ℝ} {rb bexp₀ k_mid n t : ℕ}
    (DpR : V → ℝ) (hDp_bd : ∀ v, 0 ≤ DpR v ∧ DpR v ≤ 1) (hrb1 : 1 ≤ rb)
    (_hτ : 0 < τ) (hC4 : 0 ≤ C₄) (_hcY1 : 0 < c_Y1) (hp₀ : 2 < p₀)
    (hw₁_pos : 0 < w₁) (hw₁_le : w₁ ≤ 2 / 5) (hw₂_pos : 0 < w₂) (hw₂_ge : 1 / (2 * p₀) ≤ w₂)
    (hw₃_pos : 0 < w₃) (hw_sum : w₁ + w₂ + w₃ = 1) (hw_A : ((5 : ℝ) / 4) * w₁ + p₀ * w₂ = 1)
    (hw_Zbar : w₁ * C₄ ≤ w₃ * c_Y1)
    (hc'_w1 : c' ≤ w₁ / 4) (hc'_D0 : c' ≤ (p₀ - 1) * τ ^ 2 / (4 * p₀))
    (Zbar : (Fin t → Fin d) → ℝ) (hZbar_nn : ∀ c, 0 ≤ Zbar c)
    (hkmid_ge :
      (C₄ + (max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)) * ((d * d + d + 1 : ℕ) : ℝ)) +
      (max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)) * ((d * d + d + 1 : ℕ) : ℝ) +
      ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (k_mid : ℝ) / 2)
    (hBI :
      let hd1 : 1 ≤ d := by omega
      let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
      let C₀ : ℝ := 4 * C₄ * (1 + Cl)
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
              Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε (canonWord hd1 c) ρ -
                  C₀ * ε * bareBiasCharge P (canonWord hd1 c)) -
                (C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)) * bareR P DpR rb t (canonWord hd1 c) -
                C₄ * Zbar c)
          else 0) ≤ Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)))
    (hBD :
      let hd1 : 1 ≤ d := by omega
      let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              bareU P DpR rb bexp₀ t (canonWord hd1 c) ^ p₀ *
              Arho P Qd (canonWord hd1 c) ρ ^ p₀ *
              Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd (canonWord hd1 c) ρ / 2 -
                Kτ * ((d * d + d + 1 : ℕ) : ℝ) * bareR P DpR rb t (canonWord hd1 c))
          else 0) ≤ max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ)))
    (hZbar_mom :
      let hd1 : 1 ≤ d := by omega
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
          else 0) ≤ (2 * (n : ℝ) + 2) ^ C_Y1) :
    let hd1 : 1 ≤ d := by omega
    let Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
    let C₀ : ℝ := 4 * C₄ * (1 + Cl)
    let M_I : ℝ := (1 / p₀) * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + (1 - 1 / p₀)
    let M_II : ℝ := Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) *
      (w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
        w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + w₃)
    ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
            Arho P Qd (canonWord hd1 c) ρ *
            Real.exp (c' * (D0 P Qd (canonWord hd1 c) ρ +
              max 0 (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c))))
        else 0) ≤ (M_I + M_II) * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by
  intro hd1 Kτ C₀ M_I M_II
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith only [hd2])
  have hKτ_nn : 0 ≤ Kτ := mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  set C_R1 : ℝ := C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)
  set C_R2 : ℝ := Kτ * ((d * d + d + 1 : ℕ) : ℝ)
  have hCR1_nn : 0 ≤ C_R1 := by positivity
  have hCR2_nn : 0 ≤ C_R2 := by positivity
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hn0]
  have h2n_pow_ge1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
    Real.one_le_rpow (by linarith only [h2n_ge2]) (le_max_left _ _)
  have hCY1_le : (2 * (n : ℝ) + 2) ^ C_Y1 ≤ (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [h2n_ge2]) (le_max_right _ _)
  let f1 : (Fin t → Fin d) → (Fin t → Fin m) → ℝ := fun c ρ =>
    if (P.bareRun (canonWord hd1 c)).isSome then
      (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
        Arho P Qd (canonWord hd1 c) ρ ^ ((5 : ℝ) / 4) *
        Real.exp ((1 / 4 : ℝ) * (Irep P Qd ε (canonWord hd1 c) ρ -
            C₀ * ε * bareBiasCharge P (canonWord hd1 c)) -
          C_R1 * bareR P DpR rb t (canonWord hd1 c) - C₄ * Zbar c)
    else 0
  let f2 : (Fin t → Fin d) → (Fin t → Fin m) → ℝ := fun c ρ =>
    if (P.bareRun (canonWord hd1 c)).isSome then
      (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
        bareU P DpR rb bexp₀ t (canonWord hd1 c) ^ p₀ *
        Arho P Qd (canonWord hd1 c) ρ ^ p₀ *
        Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd (canonWord hd1 c) ρ / 2 -
          C_R2 * bareR P DpR rb t (canonWord hd1 c))
    else 0
  let f3 : (Fin t → Fin d) → (Fin t → Fin m) → ℝ := fun c ρ =>
    if (P.bareRun (canonWord hd1 c)).isSome then
      (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
        ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
    else 0
  have hTermI_pt : ∀ (c : Fin t → Fin d) (ρ : Fin t → Fin m),
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
            Arho P Qd (canonWord hd1 c) ρ *
            Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ)
        else 0) ≤
      (1 / p₀) * f2 c ρ + (1 - 1 / p₀) * (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) := fun c ρ => by
    set w₀ := canonWord hd1 c with hw₀_def
    have hpr_nn : 0 ≤ ∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j) :=
      Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le
    by_cases hbl : (P.bareRun w₀).isSome
    · simp only [f2, ← hw₀_def, if_pos hbl]
      set Q := bareU P DpR rb bexp₀ t w₀ ^ p₀ * Arho P Qd w₀ ρ ^ p₀ *
          Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀)
      have hQ_nn : 0 ≤ Q := mul_nonneg (mul_nonneg (Real.rpow_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) _)
        (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _)) (Real.exp_pos _).le
      have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / p₀)
        (by rw [sub_nonneg, div_le_one (by linarith only [hp₀])]; linarith only [hp₀] : (0 : ℝ) ≤ 1 - 1 / p₀)
        hQ_nn zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at ham
      have hQ_ge : bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ * Real.exp (c' * D0 P Qd w₀ ρ) ≤
          Q ^ (1 / p₀) := by
        have hQp : Q ^ (1 / p₀) = bareU P DpR rb bexp₀ t w₀ * Arho P Qd w₀ ρ *
            Real.exp (((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) * (1 / p₀)) := by
          simp only [Q]
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) _)
              (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _)) (Real.exp_pos _).le,
            Real.mul_rpow (Real.rpow_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) _)
              (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _),
            ← Real.rpow_mul (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀),
            ← Real.rpow_mul (Arho_pos P hd Qd w₀ ρ).le,
            mul_one_div_cancel (by linarith only [hp₀] : p₀ ≠ 0), Real.rpow_one, Real.rpow_one, ← Real.exp_mul]
        rw [hQp]
        have hU_le := bareU_add_le P DpR hDp_bd rb bexp₀ k_mid w₀ hbl
        have hR_nn : 0 ≤ bareR P DpR rb t w₀ := by
          unfold bareR
          refine sdl_cumSum_nonneg P.bareLiveP _ (fun _ u => add_nonneg ?_ ?_) t w₀
          · cases P.bareRun u with | none => exact le_rfl | some bs => exact (hDp_bd bs.cur).1
          · unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
        have hD0_nn := D0_nonneg P Qd w₀ ρ
        have hexp_le : Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2) * Real.exp (c' * D0 P Qd w₀ ρ) ≤
            Real.exp (((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) * (1 / p₀)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have hc1 : c' * D0 P Qd w₀ ρ ≤ ((p₀ - 1) * τ ^ 2 / (2 * p₀)) * D0 P Qd w₀ ρ := by
            refine mul_le_mul_of_nonneg_right ?_ hD0_nn
            have htau : (p₀ - 1) * τ ^ 2 / (4 * p₀) ≤ (p₀ - 1) * τ ^ 2 / (2 * p₀) := by
              rw [div_le_div_iff₀ (by linarith only [hp₀]) (by linarith only [hp₀])]
              have hnn : 0 ≤ (p₀ - 1) * τ ^ 2 := mul_nonneg (by linarith only [hp₀]) (sq_nonneg τ)
              nlinarith only [hp₀, hnn]
            exact hc'_D0.trans htau
          have hc2 : C_R2 * (1 / p₀) ≤ (k_mid : ℝ) / 2 := by
            have h1 : C_R2 * (1 / p₀) ≤ C_R2 :=
              mul_le_of_le_one_right hCR2_nn ((div_le_one (by linarith only [hp₀])).2 (by linarith only [hp₀]))
            have hlog_nn : 0 ≤ ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) hlogd_nn
            linarith only [h1, hkmid_ge, hCR1_nn, hlog_nn]
          have hc2' := mul_le_mul_of_nonneg_right hc2 hR_nn
          have hneg : -(k_mid : ℝ) * bareR P DpR rb t w₀ / 2 = -(((k_mid : ℝ) / 2) * bareR P DpR rb t w₀) := by ring
          have hsimp : ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) * (1 / p₀) =
              ((p₀ - 1) * τ ^ 2 / (2 * p₀)) * D0 P Qd w₀ ρ - (C_R2 * (1 / p₀)) * bareR P DpR rb t w₀ := by ring
          rw [hneg, hsimp]; linarith only [hc1, hc2']
        calc bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ * Real.exp (c' * D0 P Qd w₀ ρ)
            ≤ (bareU P DpR rb bexp₀ t w₀ * Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2)) *
                Arho P Qd w₀ ρ * Real.exp (c' * D0 P Qd w₀ ρ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU_le (Arho_pos P hd Qd w₀ ρ).le) (Real.exp_pos _).le
          _ = (bareU P DpR rb bexp₀ t w₀ * Arho P Qd w₀ ρ) *
                (Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2) * Real.exp (c' * D0 P Qd w₀ ρ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) (Arho_pos P hd Qd w₀ ρ).le)
      calc (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ * Real.exp (c' * D0 P Qd w₀ ρ)
          = (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              (bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ * Real.exp (c' * D0 P Qd w₀ ρ)) := by ring
        _ ≤ (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * ((1 / p₀) * Q + (1 - 1 / p₀)) :=
            mul_le_mul_of_nonneg_left (hQ_ge.trans ham) hpr_nn
        _ = _ := by simp only [Q]; ring
    · simp only [f2, ← hw₀_def, if_neg hbl, mul_zero, zero_add]
      exact mul_nonneg (by show (0 : ℝ) ≤ 1 - 1 / p₀; rw [sub_nonneg, div_le_one (by linarith only [hp₀])]; linarith only [hp₀]) hpr_nn
  have hTermII_pt : ∀ (c : Fin t → Fin d) (ρ : Fin t → Fin m),
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
            Arho P Qd (canonWord hd1 c) ρ *
            Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ +
              (w₁ / 4) * (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c)))
        else 0) ≤
      Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) * (w₁ * f1 c ρ + w₂ * f2 c ρ + w₃ * f3 c ρ) := fun c ρ => by
    set w₀ := canonWord hd1 c with hw₀_def
    by_cases hbl : (P.bareRun w₀).isSome
    · simp only [f1, f2, f3, ← hw₀_def, if_pos hbl]
      set X : ℝ := Irep P Qd ε w₀ ρ - C₀ * ε * bareBiasCharge P w₀
      set T1 : ℝ := Arho P Qd w₀ ρ ^ ((5 : ℝ) / 4) *
        Real.exp ((1 / 4 : ℝ) * X - C_R1 * bareR P DpR rb t w₀ - C₄ * Zbar c)
      set T2 : ℝ := bareU P DpR rb bexp₀ t w₀ ^ p₀ * Arho P Qd w₀ ρ ^ p₀ *
        Real.exp ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀)
      set T3 : ℝ := ((d : ℝ)⁻¹) ^ excCount P w₀ * Real.exp (c_Y1 * Zbar c)
      have hT1_nn : 0 ≤ T1 := mul_nonneg (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _) (Real.exp_pos _).le
      have hT2_nn : 0 ≤ T2 := mul_nonneg (mul_nonneg (Real.rpow_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) _)
        (Real.rpow_nonneg (Arho_pos P hd Qd w₀ ρ).le _)) (Real.exp_pos _).le
      have hT3_nn : 0 ≤ T3 := mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _) (Real.exp_pos _).le
      have ham := Real.geom_mean_le_arith_mean3_weighted hw₁_pos.le hw₂_pos.le hw₃_pos.le
        hT1_nn hT2_nn hT3_nn hw_sum
      have hR_nn : 0 ≤ bareR P DpR rb t w₀ := by
        unfold bareR
        refine sdl_cumSum_nonneg P.bareLiveP _ (fun _ u => add_nonneg ?_ ?_) t w₀
        · cases P.bareRun u with | none => exact le_rfl | some bs => exact (hDp_bd bs.cur).1
        · unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
      have hT3_exp : T3 = Real.exp (-(excCount P w₀ : ℝ) * Real.log (d : ℝ) + c_Y1 * Zbar c) := by
        simp only [T3]
        have hd_pos : (0 : ℝ) < d := by linarith only [hd2]
        have h1 : ((d : ℝ)⁻¹) ^ excCount P w₀ = Real.exp (-(excCount P w₀ : ℝ) * Real.log (d : ℝ)) := by
          rw [← Real.exp_log (pow_pos (inv_pos.2 hd_pos) _), Real.log_pow, Real.log_inv]; congr 1; ring
        rw [h1, ← Real.exp_add]
      have hgeom : T1 ^ w₁ * T2 ^ w₂ * T3 ^ w₃ =
          bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) * Arho P Qd w₀ ρ *
            Real.exp (w₁ * ((1 / 4 : ℝ) * X - C_R1 * bareR P DpR rb t w₀ - C₄ * Zbar c) +
              w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) +
              w₃ * (-(excCount P w₀ : ℝ) * Real.log (d : ℝ) + c_Y1 * Zbar c)) := by
        have hA_nn : 0 ≤ Arho P Qd w₀ ρ := (Arho_pos P hd Qd w₀ ρ).le
        have hU_nn : 0 ≤ bareU P DpR rb bexp₀ t w₀ := bareU_nonneg P DpR hDp_bd rb bexp₀ w₀
        rw [hT3_exp]
        simp only [T1, T2]
        rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.exp_pos _).le,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hA_nn _)) (Real.exp_pos _).le,
          Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hA_nn _),
          ← Real.rpow_mul hA_nn, ← Real.rpow_mul hU_nn, ← Real.rpow_mul hA_nn,
          ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
        have hA_comb : Arho P Qd w₀ ρ ^ (((5 : ℝ) / 4) * w₁) * Arho P Qd w₀ ρ ^ (p₀ * w₂) = Arho P Qd w₀ ρ := by
          rw [← Real.rpow_add (Arho_pos P hd Qd w₀ ρ), hw_A, Real.rpow_one]
        have hrearr : ∀ a b c e1 e2 e3 : ℝ, a * e1 * (b * c * e2) * e3 = b * (a * c) * (e1 * e2 * e3) :=
          fun _ _ _ _ _ _ => by ring
        rw [hrearr, hA_comb, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      have hU_pow : bareU P DpR rb bexp₀ t w₀ ≤ bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) := by
        have hU0 := bareU_nonneg P DpR hDp_bd rb bexp₀ w₀
        have hU1 := bareU_le_one P DpR hDp_bd rb bexp₀ w₀
        have hex1 : p₀ * w₂ ≤ 1 := by linarith only [hw_A, hw₁_pos]
        rcases hU0.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (mul_pos (by linarith only [hp₀]) hw₂_pos).ne']
        · calc bareU P DpR rb bexp₀ t w₀ = bareU P DpR rb bexp₀ t w₀ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) := Real.rpow_le_rpow_of_exponent_ge hpos hU1 hex1
      have hbound_geom : bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ *
            Real.exp (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X) ≤
          Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) * (T1 ^ w₁ * T2 ^ w₂ * T3 ^ w₃) := by
        rw [hgeom]
        have hU_add := bareU_add_le P DpR hDp_bd rb bexp₀ k_mid w₀ hbl
        have hexp_le : Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2) *
              Real.exp (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X) ≤
            Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) *
              Real.exp (w₁ * ((1 / 4 : ℝ) * X - C_R1 * bareR P DpR rb t w₀ - C₄ * Zbar c) +
                w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) +
                w₃ * (-(excCount P w₀ : ℝ) * Real.log (d : ℝ) + c_Y1 * Zbar c)) := by
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have hD0_le : c' * D0 P Qd w₀ ρ ≤ w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2) := by
            have h1 : (p₀ - 1) * τ ^ 2 / (4 * p₀) ≤ w₂ * ((p₀ - 1) * τ ^ 2 / 2) := by
              have hnn : 0 ≤ (p₀ - 1) * τ ^ 2 / 2 := div_nonneg (mul_nonneg (by linarith only [hp₀]) (sq_nonneg τ)) (by norm_num)
              have hm := mul_le_mul_of_nonneg_right hw₂_ge hnn
              have heq : 1 / (2 * p₀) * ((p₀ - 1) * τ ^ 2 / 2) = (p₀ - 1) * τ ^ 2 / (4 * p₀) := by ring
              linarith only [hm, heq]
            have hm := mul_le_mul_of_nonneg_right (hc'_D0.trans h1) (D0_nonneg P Qd w₀ ρ)
            have heq : w₂ * ((p₀ - 1) * τ ^ 2 / 2) * D0 P Qd w₀ ρ =
              w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2) := by ring
            linarith only [hm, heq]
          have hZb_le : 0 ≤ (w₃ * c_Y1 - w₁ * C₄) * Zbar c :=
            mul_nonneg (by linarith only [hw_Zbar]) (hZbar_nn c)
          have hexc := excCount_le_bareR P hd DpR (fun v => (hDp_bd v).1) hrb1 w₀ hbl
          have hexc_w3 : w₃ * ((excCount P w₀ : ℝ) * Real.log (d : ℝ)) ≤
              ((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ) +
                ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) * bareR P DpR rb t w₀ := by
            have h1 : w₃ * ((excCount P w₀ : ℝ) * Real.log (d : ℝ)) ≤ (excCount P w₀ : ℝ) * Real.log (d : ℝ) :=
              mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hlogd_nn) (by linarith only [hw₁_pos, hw₂_pos, hw_sum])
            have h2 := mul_le_mul_of_nonneg_right hexc hlogd_nn
            have hdist : (((d + 3 : ℕ) : ℝ) + ((d * d + d + 1 : ℕ) : ℝ) * bareR P DpR rb t w₀) * Real.log (d : ℝ) =
                ((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ) +
                ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) * bareR P DpR rb t w₀ := by ring
            linarith only [h1, h2, hdist]
          have hR_le : w₁ * C_R1 * bareR P DpR rb t w₀ + w₂ * C_R2 * bareR P DpR rb t w₀ +
              ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) * bareR P DpR rb t w₀ ≤
              ((k_mid : ℝ) / 2) * bareR P DpR rb t w₀ := by
            have h1 : w₁ * C_R1 ≤ C_R1 := mul_le_of_le_one_left hCR1_nn (by linarith only [hw₁_le])
            have h2 : w₂ * C_R2 ≤ C_R2 := mul_le_of_le_one_left hCR2_nn (by linarith only [hw₁_pos, hw₃_pos, hw_sum])
            have hm := mul_le_mul_of_nonneg_right (by linarith only [h1, h2, hkmid_ge] :
              w₁ * C_R1 + w₂ * C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (k_mid : ℝ) / 2) hR_nn
            have hdist : (w₁ * C_R1 + w₂ * C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ)) * bareR P DpR rb t w₀ =
                w₁ * C_R1 * bareR P DpR rb t w₀ + w₂ * C_R2 * bareR P DpR rb t w₀ +
                ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) * bareR P DpR rb t w₀ := by ring
            linarith only [hm, hdist]
          have hLHS_r : -(k_mid : ℝ) * bareR P DpR rb t w₀ / 2 + (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X) =
              -((k_mid : ℝ) / 2) * bareR P DpR rb t w₀ + c' * D0 P Qd w₀ ρ + (w₁ / 4) * X := by ring
          have hRHS_r : ((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ) +
                (w₁ * ((1 / 4 : ℝ) * X - C_R1 * bareR P DpR rb t w₀ - C₄ * Zbar c) +
                  w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2 - C_R2 * bareR P DpR rb t w₀) +
                  w₃ * (-(excCount P w₀ : ℝ) * Real.log (d : ℝ) + c_Y1 * Zbar c)) =
              ((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ) - w₃ * ((excCount P w₀ : ℝ) * Real.log (d : ℝ)) +
              w₂ * ((p₀ - 1) * τ ^ 2 * D0 P Qd w₀ ρ / 2) + (w₁ / 4) * X +
              (w₃ * c_Y1 - w₁ * C₄) * Zbar c -
              (w₁ * C_R1 * bareR P DpR rb t w₀ + w₂ * C_R2 * bareR P DpR rb t w₀) := by ring
          have hR_neg : -((k_mid : ℝ) / 2) * bareR P DpR rb t w₀ = -(((k_mid : ℝ) / 2) * bareR P DpR rb t w₀) := by ring
          rw [hLHS_r, hRHS_r, hR_neg]
          linarith only [hD0_le, hZb_le, hexc_w3, hR_le]
        have hU_comb : bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ *
              Real.exp (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X) ≤
            (bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) * Arho P Qd w₀ ρ) *
              (Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2) * Real.exp (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X)) := by
          have h1 := mul_le_mul_of_nonneg_right hU_add (Arho_pos P hd Qd w₀ ρ).le
          have h2 := mul_le_mul_of_nonneg_right hU_pow
            (mul_nonneg (Real.exp_pos (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2)).le (Arho_pos P hd Qd w₀ ρ).le)
          have h3 : bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ ≤
              bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) * Arho P Qd w₀ ρ *
                Real.exp (-(k_mid : ℝ) * bareR P DpR rb t w₀ / 2) :=
            h1.trans ((le_of_eq (by ring)).trans (h2.trans (le_of_eq (by ring))))
          exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X)).le).trans
            (le_of_eq (by ring))
        calc _ ≤ _ := hU_comb
          _ ≤ (bareU P DpR rb bexp₀ t w₀ ^ (p₀ * w₂) * Arho P Qd w₀ ρ) *
                (Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) * Real.exp _) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (Real.rpow_nonneg (bareU_nonneg P DpR hDp_bd rb bexp₀ w₀) _) (Arho_pos P hd Qd w₀ ρ).le)
          _ = _ := by ring
      have hpr_nn : 0 ≤ ∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le
      have hstep := mul_le_mul_of_nonneg_left
        (hbound_geom.trans (mul_le_mul_of_nonneg_left ham (Real.exp_pos _).le)) hpr_nn
      calc _ = (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            (bareU P DpR rb (bexp₀ + k_mid) t w₀ * Arho P Qd w₀ ρ *
              Real.exp (c' * D0 P Qd w₀ ρ + (w₁ / 4) * X)) := by ring
        _ ≤ _ := hstep
        _ = _ := by simp only [T1, T2, T3]; ring
    · simp only [f1, f2, f3, ← hw₀_def, if_neg hbl, mul_zero, add_zero]; exact le_rfl
  have hsplit : ∀ (c : Fin t → Fin d) (ρ : Fin t → Fin m),
      Real.exp (c' * (D0 P Qd (canonWord hd1 c) ρ +
          max 0 (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c)))) ≤
      Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ) +
        Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ +
          (w₁ / 4) * (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c))) := fun c ρ => by
    set X := Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c)
    by_cases hX : 0 ≤ X
    · rw [max_eq_right hX]
      have hle : c' * (D0 P Qd (canonWord hd1 c) ρ + X) ≤
          c' * D0 P Qd (canonWord hd1 c) ρ + (w₁ / 4) * X := by
        have := mul_le_mul_of_nonneg_right hc'_w1 hX; linarith only [this]
      exact (Real.exp_le_exp.2 hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [max_eq_left (le_of_not_ge hX), add_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hsum_I : ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
            Arho P Qd (canonWord hd1 c) ρ *
            Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ)
        else 0) ≤ M_I := by
    calc _ ≤ ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          ((1 / p₀) * f2 c ρ + (1 - 1 / p₀) * (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j))) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => hTermI_pt c ρ
      _ = (1 / p₀) * (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, f2 c ρ) +
          (1 - 1 / p₀) * (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / p₀) * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + (1 - 1 / p₀) * 1 := by
          rw [sum_bare_prior_eq_one hd Qd t]
          exact add_le_add (mul_le_mul_of_nonneg_left hBD (by positivity)) le_rfl
      _ = M_I := by simp only [M_I, mul_one]
  have hsum_II : ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
            Arho P Qd (canonWord hd1 c) ρ *
            Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ +
              (w₁ / 4) * (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c)))
        else 0) ≤ M_II * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by
    calc _ ≤ ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) * (w₁ * f1 c ρ + w₂ * f2 c ρ + w₃ * f3 c ρ) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => hTermII_pt c ρ
      _ = Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) *
            (w₁ * (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, f1 c ρ) +
              w₂ * (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, f2 c ρ) +
              w₃ * (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, f3 c ρ)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) *
            (w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
              w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) +
              w₃ * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBI hw₁_pos.le)
            (mul_le_mul_of_nonneg_left hBD hw₂_pos.le))
            (mul_le_mul_of_nonneg_left (hZbar_mom.trans hCY1_le) hw₃_pos.le)
      _ ≤ M_II * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by
          simp only [M_II]
          have h1 : 0 ≤ w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
              w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) :=
            add_nonneg (mul_nonneg hw₁_pos.le (Real.exp_pos _).le)
              (mul_nonneg hw₂_pos.le (mul_nonneg (le_max_left _ _) (Real.exp_pos _).le))
          have h2 := mul_le_mul_of_nonneg_left h2n_pow_ge1 h1
          have h3 : w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
                w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) +
                w₃ * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) ≤
              (w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
                w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + w₃) *
                (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by
            rw [add_mul]; linarith only [h2]
          exact (mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ))).le).trans (le_of_eq (by ring))
  have hMI_nn : 0 ≤ M_I := add_nonneg (mul_nonneg (by positivity) (mul_nonneg (le_max_left _ _) (Real.exp_pos _).le))
    (by rw [sub_nonneg, div_le_one (by linarith only [hp₀])]; linarith only [hp₀])
  calc ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _
      ≤ ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
          ((if (P.bareRun (canonWord hd1 c)).isSome then
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
                Arho P Qd (canonWord hd1 c) ρ *
                Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ)
            else 0) +
          (if (P.bareRun (canonWord hd1 c)).isSome then
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
                Arho P Qd (canonWord hd1 c) ρ *
                Real.exp (c' * D0 P Qd (canonWord hd1 c) ρ +
                  (w₁ / 4) * (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c)))
            else 0)) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ρ _ => ?_
        by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
        · rw [if_pos hbl, if_pos hbl, if_pos hbl, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hsplit c ρ)
            (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (Qd.mass_pos _).le)
              (bareU_nonneg P DpR hDp_bd rb (bexp₀ + k_mid) _)) (Arho_pos P hd Qd _ ρ).le)
        · rw [if_neg hbl, if_neg hbl, if_neg hbl, add_zero]
    _ = (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _) +
        (∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, _) := by simp_rw [Finset.sum_add_distrib]
    _ ≤ M_I + M_II * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := add_le_add hsum_I hsum_II
    _ ≤ M_I * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) + M_II * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
        add_le_add (by nlinarith only [hMI_nn, h2n_pow_ge1]) le_rfl
    _ = (M_I + M_II) * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by ring

open Classical in
/-- Step B helper: bridge live-word first moment to the bare-path bound. -/
private theorem y3_live_first_moment {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {C₀ ε c' M_bare : ℝ} {rb bexp₀ k_mid k_exc t : ℕ}
    (DpR : V → ℝ) (hDp_bd : ∀ v, 0 ≤ DpR v ∧ DpR v ≤ 1) (hrb1 : 1 ≤ rb)
    (hkexc_ge : ((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹) ≤ (k_exc : ℝ) / 2)
    (hbare_tot :
      let hd1 : 1 ≤ d := by omega
      ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
              Arho P Qd (canonWord hd1 c) ρ *
              Real.exp (c' * (D0 P Qd (canonWord hd1 c) ρ +
                max 0 (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c))))
          else 0) ≤ M_bare) :
    AH.augLiveSum P Qd (fun t w ρ =>
        (P.toTree hd).exactA (P.dampStep DpR rb (bexp₀ + k_mid + k_exc)) t w *
          Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      ((qd d)⁻¹ ^ ((d - 1) * (d + 3))) * M_bare := by
  have hd1 : 1 ≤ d := by omega
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  have hlogq_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg ((one_le_inv₀ hq0).2 hq1.le)
  set C_q : ℝ := (qd d)⁻¹ ^ ((d - 1) * (d + 3))
  have hCq_pos : 0 < C_q := pow_pos (inv_pos.2 hq0) _
  let eOrd : ∀ c : Fin t → Fin d, Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P (canonWord hd1 c) :=
    fun c => (ordPairs P (canonWord hd1 c)).equivFin.symm
  let G1 : (Fin t → Fin d) → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun c ρ M =>
    if (P.bareRun (canonWord hd1 c)).isSome then
      C_q * bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
        gOrd P (canonWord hd1 c) (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) *
        Real.exp (c' * (D0 P Qd (canonWord hd1 c) ρ +
          max 0 (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c))))
    else 0
  have hpt_live : AH.augLiveSum P Qd (fun t w ρ =>
        (P.toTree hd).exactA (P.dampStep DpR rb (bexp₀ + k_mid + k_exc)) t w *
          Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
        G1 (chosenSeq w) ρ (markSeq w) := by
    unfold AH.augLiveSum
    refine Finset.sum_le_sum fun w _ => ?_
    set c := chosenSeq w
    have hcw : chosenSeq (canonWord hd1 c) = chosenSeq w := chosenSeq_canonWord hd1 c
    by_cases hw : P.live w
    · rw [if_pos hw]
      have hbl_w : (P.bareRun w).isSome := P.sdl_bareLive_of_live w hw
      have hbl_c : (P.bareRun (canonWord hd1 c)).isSome := by rwa [bareRun_congr P hcw]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ =>
        mul_le_mul_of_nonneg_left ?_ (AH.postW_nonneg Qd w ρ)) (mass_nonneg d t)
      simp only [G1, if_pos hbl_c]
      have hbc_eq : bareBiasCharge P (canonWord hd1 c) = AH.biasCharge P t w := by
        rw [bareBiasCharge_congr P hcw]; exact (biasCharge_eq_sum P t w hw).symm
      rw [D0_congr P Qd hcw ρ, Irep_congr P Qd ε hcw ρ, hbc_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      let he_w : Fin (ordPairs P (canonWord hd1 c)).card ≃ ordPairs P w :=
        (eOrd c).trans (Set.equivOfEq (congrArg SetLike.coe (ordPairs_congr P hcw)))
      have hAw_le := Aw_le_gOrd_of_live P hd w hw he_w
      have hg_eq : gOrd P w he_w (fun i => markSeq w (Fin.rev (he_w i).1.1) (he_w i).1.2) =
          gOrd P (canonWord hd1 c) (eOrd c) (fun i => markSeq w (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2) := by
        unfold gOrd; congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pivSet_congr P hcw]; congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpair : (he_w i).1 = (eOrd c i).1 := rfl
        simp only [hpair, ordAddr_congr P hcw]
      rw [hg_eq] at hAw_le
      have hU_eq : Dw (P.dampStep DpR rb (bexp₀ + k_mid + k_exc)) t w =
          bareU P DpR rb (bexp₀ + k_mid + k_exc) t w :=
        dampU_eq_bareU P DpR rb (bexp₀ + k_mid + k_exc) w hw
      have hU_le := bareU_add_le P DpR hDp_bd rb (bexp₀ + k_mid) k_exc w hbl_w
      have hq_exp : (qd d)⁻¹ ^ ((d - 1) * excCount P w) ≤
          C_q * Real.exp ((k_exc : ℝ) * bareR P DpR rb t w / 2) := by
        have hexc := excCount_le_bareR P hd DpR (fun v => (hDp_bd v).1) hrb1 w hbl_w
        have hR_nn : 0 ≤ bareR P DpR rb t w := by
          unfold bareR
          refine sdl_cumSum_nonneg P.bareLiveP _ (fun _ u => add_nonneg ?_ ?_) t w
          · cases P.bareRun u with | none => exact le_rfl | some bs => exact (hDp_bd bs.cur).1
          · unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
        rw [← Real.exp_log (pow_pos (inv_pos.2 hq0) _), Real.log_pow,
          show C_q = Real.exp (Real.log C_q) from (Real.exp_log hCq_pos).symm,
          show Real.log C_q = (((d - 1) * (d + 3) : ℕ) : ℝ) * Real.log ((qd d)⁻¹) by simp only [C_q, Real.log_pow],
          ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left hexc (Nat.cast_nonneg (α := ℝ) (d - 1))
        have h2 := mul_le_mul_of_nonneg_right h1 hlogq_nn
        have h3 := mul_le_mul_of_nonneg_right hkexc_ge hR_nn
        have hL : (((d - 1) * excCount P w : ℕ) : ℝ) * Real.log ((qd d)⁻¹) =
            ((d - 1 : ℕ) : ℝ) * (excCount P w : ℝ) * Real.log ((qd d)⁻¹) := by push_cast; ring
        have hM : ((d - 1 : ℕ) : ℝ) * (((d + 3 : ℕ) : ℝ) + ((d * d + d + 1 : ℕ) : ℝ) * bareR P DpR rb t w) *
              Real.log ((qd d)⁻¹) =
            (((d - 1) * (d + 3) : ℕ) : ℝ) * Real.log ((qd d)⁻¹) +
              ((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹) * bareR P DpR rb t w := by
          rw [Nat.cast_mul]; ring
        have hR : ((k_exc : ℝ) / 2) * bareR P DpR rb t w = (k_exc : ℝ) * bareR P DpR rb t w / 2 := by ring
        linarith only [h2, h3, hL, hM, hR]
      have hg_nn := gOrd_nonneg P hd (canonWord hd1 c) (eOrd c)
        (fun i => markSeq w (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2)
      have hU_nn := bareU_nonneg P DpR hDp_bd rb (bexp₀ + k_mid) w
      show Dw (P.dampStep DpR rb (bexp₀ + k_mid + k_exc)) t w * (P.toTree hd).Aw t w ≤ _
      rw [hU_eq, bareU_congr P DpR rb (bexp₀ + k_mid) hcw]
      calc bareU P DpR rb (bexp₀ + k_mid + k_exc) t w * (P.toTree hd).Aw t w
          ≤ (bareU P DpR rb (bexp₀ + k_mid) t w * Real.exp (-(k_exc : ℝ) * bareR P DpR rb t w / 2)) *
              ((qd d)⁻¹ ^ ((d - 1) * excCount P w) * gOrd P (canonWord hd1 c) (eOrd c) _) :=
            mul_le_mul hU_le hAw_le ((P.toTree hd).sdl_Aw_nonneg hd t w hw) (mul_nonneg hU_nn (Real.exp_pos _).le)
        _ ≤ (bareU P DpR rb (bexp₀ + k_mid) t w * Real.exp (-(k_exc : ℝ) * bareR P DpR rb t w / 2)) *
              (C_q * Real.exp ((k_exc : ℝ) * bareR P DpR rb t w / 2) * gOrd P (canonWord hd1 c) (eOrd c) _) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_exp hg_nn) (mul_nonneg hU_nn (Real.exp_pos _).le)
        _ = C_q * bareU P DpR rb (bexp₀ + k_mid) t w * gOrd P (canonWord hd1 c) (eOrd c) _ *
              (Real.exp (-(k_exc : ℝ) * bareR P DpR rb t w / 2) * Real.exp ((k_exc : ℝ) * bareR P DpR rb t w / 2)) := by ring
        _ = C_q * bareU P DpR rb (bexp₀ + k_mid) t w * gOrd P (canonWord hd1 c) (eOrd c) _ := by
            rw [← Real.exp_add, show -(k_exc : ℝ) * bareR P DpR rb t w / 2 +
              (k_exc : ℝ) * bareR P DpR rb t w / 2 = 0 by ring, Real.exp_zero, mul_one]
    · rw [if_neg hw]
      refine mul_nonneg (mass_nonneg d t) (Finset.sum_nonneg fun ρ _ => mul_nonneg (AH.postW_nonneg Qd w ρ) ?_)
      simp only [G1]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg hCq_pos.le (bareU_nonneg P DpR hDp_bd rb (bexp₀ + k_mid) _))
          (gOrd_nonneg P hd _ _ _)) (Real.exp_pos _).le
      · exact le_rfl
  rw [sum_word_genW Qd t G1] at hpt_live
  have hM_sum : ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m, ∑ M : Fin t → Fin d → Bool,
        (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G1 c ρ M =
      C_q * ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              bareU P DpR rb (bexp₀ + k_mid) t (canonWord hd1 c) *
              Arho P Qd (canonWord hd1 c) ρ *
              Real.exp (c' * (D0 P Qd (canonWord hd1 c) ρ +
                max 0 (Irep P Qd ε (canonWord hd1 c) ρ - C₀ * ε * bareBiasCharge P (canonWord hd1 c))))
          else 0) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ρ _ => ?_
    set w₀ := canonWord hd1 c with hw₀_def
    by_cases hbl : (P.bareRun w₀).isSome
    · rw [if_pos hbl]
      have hgen : ∀ M : Fin t → Fin d → Bool,
          ∏ j : Fin t, genW Qd (c j) (ρ j) (M j) =
            (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
              ∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j) := fun M => by
        unfold genW; simp_rw [hw₀_def, chosenSeq_canonWord]; rw [Finset.prod_mul_distrib]
      have hterm : ∀ M : Fin t → Fin d → Bool,
          (∏ j : Fin t, genW Qd (c j) (ρ j) (M j)) * G1 c ρ M =
          C_q * (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) * bareU P DpR rb (bexp₀ + k_mid) t w₀ *
            Real.exp (c' * (D0 P Qd w₀ ρ + max 0 (Irep P Qd ε w₀ ρ - C₀ * ε * bareBiasCharge P w₀))) *
            ((∏ j : Fin t, markW Qd (chosenSeq w₀ j) (ρ j) (M j)) *
              gOrd P w₀ (eOrd c) (fun i => M (Fin.rev (eOrd c i).1.1) (eOrd c i).1.2)) := fun M => by
        rw [hgen M]; simp only [G1, ← hw₀_def, if_pos hbl]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_markW_ord_all P Qd w₀ ρ (eOrd c) (gOrd P w₀ (eOrd c)), bern_gOrd_eq_Arho P Qd w₀ ρ (eOrd c)]
      ring
    · rw [if_neg hbl, mul_zero]
      exact Finset.sum_eq_zero fun M _ => by simp only [G1, ← hw₀_def, if_neg hbl, mul_zero]
  rw [hM_sum] at hpt_live
  exact hpt_live.trans (mul_le_mul_of_nonneg_left hbare_tot hCq_pos.le)

open Classical in
/-- Step A helper: raise exponent `1 → 2` via 2-term AM-GM with HYP-M `p₀ > 2` and absorb
multiplicative constants into `(2n+2)^C_final`. -/
private theorem y3_second_moment_of_first {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : AH.Quadrature d m)
    {C₀ ε c' p₀ C_Mb C_1 C_Y1 : ℝ} {rb bexp n t : ℕ}
    (DpR : V → ℝ) (hDp_bd : ∀ v, 0 ≤ DpR v ∧ DpR v ≤ 1)
    (hp₀ : 2 < p₀) (hCMb_nn : 0 ≤ C_Mb)
    (hMomb : ∑ w : Word d t, (if P.live w then
      mass d t * (P.dampU DpR rb bexp t w * (P.toTree hd).Aw t w) ^ p₀ else 0) ≤ C_Mb)
    (hlive_one : AH.augLiveSum P Qd (fun t w ρ =>
        (P.toTree hd).exactA (P.dampStep DpR rb bexp) t w *
          Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      C_1 * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1)) :
    let α : ℝ := 1 / (p₀ - 1)
    let β : ℝ := (p₀ - 2) / (p₀ - 1)
    let c : ℝ := β * c'
    let M_tot : ℝ := max 1 (α * C_Mb + β * C_1)
    let C_final : ℝ := max 0 C_Y1 + (Real.log M_tot / Real.log 2 + 1)
    AH.augLiveSum P Qd (fun t w ρ =>
        ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ 2 *
          Real.exp (c * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      (2 * (n : ℝ) + 2) ^ C_final := by
  intro α β c M_tot C_final
  have hα_pos : 0 < α := div_pos one_pos (by linarith only [hp₀])
  have hβ_pos : 0 < β := div_pos (by linarith only [hp₀]) (by linarith only [hp₀])
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [show p₀ - 1 ≠ 0 by linarith only [hp₀]]; ring
  have hMtot_ge1 : 1 ≤ M_tot := le_max_left _ _
  set K_exp : ℝ := Real.log M_tot / Real.log 2 + 1
  have hKexp_pos : 0 < K_exp := by
    have : 0 ≤ Real.log M_tot / Real.log 2 := div_nonneg (Real.log_nonneg hMtot_ge1) (Real.log_pos (by norm_num)).le
    linarith only [this]
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [hn0]
  have h2n_pow_ge1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
    Real.one_le_rpow (by linarith only [h2n_ge2]) (le_max_left _ _)
  have hlive_p0 : AH.augLiveSum P Qd (fun t w _ =>
      ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ p₀) t ≤ C_Mb := by
    unfold AH.augLiveSum
    have heq : ∀ w : Word d t,
        (if P.live w then mass d t * ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
            ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ p₀ else 0) =
        if P.live w then mass d t * (P.dampU DpR rb bexp t w * (P.toTree hd).Aw t w) ^ p₀ else 0 := fun w => by
      by_cases hw : P.live w
      · rw [if_pos hw, if_pos hw, ← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]; rfl
      · rw [if_neg hw, if_neg hw]
    simp_rw [heq]; exact hMomb
  have hpt : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
      ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ 2 *
        Real.exp (c * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w))) ≤
      α * ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ p₀ +
        β * ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w *
          Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) := fun w ρ hw => by
    set A := (P.toTree hd).exactA (P.dampStep DpR rb bexp) t w
    set Y := D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)
    have hA_nn : 0 ≤ A := mul_nonneg
      (by rw [show Dw (P.dampStep DpR rb bexp) t w = bareU P DpR rb bexp t w from dampU_eq_bareU P DpR rb bexp w hw]
          exact bareU_nonneg P DpR hDp_bd rb bexp w)
      ((P.toTree hd).sdl_Aw_nonneg hd t w hw)
    have ham := Real.geom_mean_le_arith_mean2_weighted hα_pos.le hβ_pos.le
      (Real.rpow_nonneg hA_nn p₀) (mul_nonneg hA_nn (Real.exp_pos (c' * Y)).le) hαβ
    have hLHS_eq : A ^ 2 * Real.exp (c * Y) = (A ^ p₀) ^ α * (A * Real.exp (c' * Y)) ^ β := by
      rw [Real.mul_rpow hA_nn (Real.exp_pos _).le, ← Real.rpow_mul hA_nn, ← Real.exp_mul, ← mul_assoc]
      have hA_sq : A ^ (p₀ * α) * A ^ β = A ^ 2 := by
        rcases hA_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (mul_pos (by linarith only [hp₀]) hα_pos).ne', zero_mul]; norm_num
        · rw [← Real.rpow_add hpos]
          have hex2 : p₀ * α + β = 2 := by
            simp only [α, β]; field_simp [show p₀ - 1 ≠ 0 by linarith only [hp₀]]; ring
          rw [hex2, Real.rpow_two]
      rw [hA_sq]; congr 2; simp only [c]; ring
    rw [hLHS_eq]; exact ham
  have hsum_le : AH.augLiveSum P Qd (fun t w ρ =>
        ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ 2 *
          Real.exp (c * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      α * AH.augLiveSum P Qd (fun t w _ => ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ p₀) t +
        β * AH.augLiveSum P Qd (fun t w ρ =>
          (P.toTree hd).exactA (P.dampStep DpR rb bexp) t w *
            Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t := by
    unfold AH.augLiveSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : P.live w
    · rw [if_pos hw, if_pos hw, if_pos hw]
      have h1 : ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ *
            (((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ 2 *
              Real.exp (c * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) ≤
          α * (∑ ρ, AH.postW Qd w ρ * ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ p₀) +
            β * (∑ ρ, AH.postW Qd w ρ * ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w *
              Real.exp (c' * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w))))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ρ _ => ?_
        exact (mul_le_mul_of_nonneg_left (hpt w ρ hw) (AH.postW_nonneg Qd w ρ)).trans (le_of_eq (by ring))
      exact (mul_le_mul_of_nonneg_left h1 (mass_nonneg d t)).trans (le_of_eq (by ring))
    · rw [if_neg hw, if_neg hw, if_neg hw]; norm_num
  have hfinal_amgm : AH.augLiveSum P Qd (fun t w ρ =>
        ((P.toTree hd).exactA (P.dampStep DpR rb bexp) t w) ^ 2 *
          Real.exp (c * (D0 P Qd w ρ + max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)))) t ≤
      α * C_Mb + β * (C_1 * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1)) :=
    hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_left hlive_p0 hα_pos.le)
      (mul_le_mul_of_nonneg_left hlive_one hβ_pos.le))
  have hMtot_le : M_tot ≤ (2 * (n : ℝ) + 2) ^ K_exp := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_le : M_tot ≤ (2 : ℝ) ^ K_exp := by
      rw [← Real.exp_log (lt_of_lt_of_le one_pos hMtot_ge1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      simp only [K_exp]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hlog2_pos.ne']
      linarith only [hlog2_pos]
    exact h2_le.trans (Real.rpow_le_rpow (by norm_num) h2n_ge2 hKexp_pos.le)
  have hpow_nn : 0 ≤ (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := Real.rpow_nonneg (by linarith only [h2n_ge2]) _
  calc _ ≤ α * C_Mb + β * (C_1 * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1)) := hfinal_amgm
    _ ≤ (α * C_Mb + β * C_1) * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) := by
        have h1 : 0 ≤ α * C_Mb := mul_nonneg hα_pos.le hCMb_nn
        have hm := mul_le_mul_of_nonneg_left h2n_pow_ge1 h1
        have hdist : (α * C_Mb + β * C_1) * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) =
            α * C_Mb * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) + β * (C_1 * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1)) := by ring
        linarith only [hm, hdist]
    _ ≤ M_tot * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn
    _ ≤ (2 * (n : ℝ) + 2) ^ K_exp * (2 * (n : ℝ) + 2) ^ (max 0 C_Y1) :=
        mul_le_mul_of_nonneg_right hMtot_le hpow_nn
    _ = (2 * (n : ℝ) + 2) ^ C_final := by
        rw [← Real.rpow_add (by linarith only [h2n_ge2] : (0 : ℝ) < 2 * (n : ℝ) + 2)]
        congr 1; simp only [C_final, K_exp]; ring

end Y3Ent

end Y3

/-! ## Final frozen node `[Y3]` (`SCStaticNodes.lean:77`) -/

namespace N

open Finset Y3

/-- **[Y3]** (`static.md:56–153`, §2 with (Y4), (Y5), §2.1, §2.2). -/
theorem y3_proof {d : ℕ} (hd : 2 ≤ d) (H_y1 : Y1Stmt d) : Y3Stmt d hd := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  intro m Qd
  obtain ⟨τ, hτ, hlo, hhi, h2τ⟩ := quad_margin Qd
  obtain ⟨C₄, l, ε₁, rb₄, hC4, hl1, hε₁_pos, hε₁_half, hrb4, hY4⟩ := y4_main hd
  obtain ⟨Cl, c_Y1, C_Y1, hCl, hcY1, hY1⟩ := H_y1 l
  obtain ⟨r, Nf, tab, Cb, p₀, C_h, _, _, hp₀, _, _, hdamp_hypm⟩ := CritFPTAS.hypm hd
  set C₀ : ℝ := 4 * C₄ * (1 + Cl)
  have hC0_nn : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC0_nn, ε₁, hε₁_pos, fun ε hε_pos hε_le => ?_⟩
  have hε1 : ε ≤ 1 := by linarith only [hε_le, hε₁_half]
  set rb : ℕ := max rb₄ Nf
  have hrb_ge4 : rb₄ ≤ rb := le_max_left _ _
  have hrb_geNf : Nf ≤ rb := le_max_right _ _
  have hrb1 : 1 ≤ rb := hrb4.trans hrb_ge4
  obtain ⟨bexp₀, hbexp_hypm⟩ := hdamp_hypm rb hrb_geNf
  set Kτ : ℝ := max 0 (-Real.log (2 * τ)) * ((d - 1 : ℕ) : ℝ)
  set C_R1 : ℝ := C₄ + Kτ * ((d * d + d + 1 : ℕ) : ℝ)
  set C_R2 : ℝ := Kτ * ((d * d + d + 1 : ℕ) : ℝ)
  set k_mid : ℕ := Nat.ceil (2 * (C_R1 + C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ))) + 1
  set k_exc : ℕ := Nat.ceil (2 * (((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹))) + 1
  set bexp : ℕ := bexp₀ + k_mid + k_exc
  obtain ⟨_, C_M0, _, hDM0⟩ := hbexp_hypm bexp₀ le_rfl
  obtain ⟨_, C_Mb, _, hDMb⟩ := hbexp_hypm bexp (by omega)
  set w₁ : ℝ := min (2 / 5) (c_Y1 / (20 * (C₄ + 1)))
  have hw₁_pos : 0 < w₁ := lt_min (by norm_num) (div_pos hcY1 (by positivity))
  have hw₁_le : w₁ ≤ 2 / 5 := min_le_left _ _
  have hw₁_Y1 : w₁ ≤ c_Y1 / (20 * (C₄ + 1)) := min_le_right _ _
  set w₂ : ℝ := (1 - (5 / 4) * w₁) / p₀
  have hw₂_pos : 0 < w₂ := div_pos (by linarith only [hw₁_le]) (by linarith only [hp₀])
  have hw₂_ge : 1 / (2 * p₀) ≤ w₂ := by
    rw [show (1 : ℝ) / (2 * p₀) = (1 / 2) / p₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hw₁_le]) (by linarith only [hp₀])
  have hw_A : ((5 : ℝ) / 4) * w₁ + p₀ * w₂ = 1 := by
    simp only [w₂]; field_simp [show p₀ ≠ 0 by linarith only [hp₀]]; ring
  set w₃ : ℝ := 1 - w₁ - w₂
  have hw₃_gt : (1 : ℝ) / 10 < w₃ := by
    have hp2 : (1 : ℝ) / p₀ < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith only [hp₀]) (by norm_num)]; linarith only [hp₀]
    have h1 : w₂ < 1 / 2 := by
      have : 1 - (5 / 4) * w₁ < 1 := by linarith only [hw₁_pos]
      calc w₂ = (1 - (5 / 4) * w₁) / p₀ := rfl
        _ < 1 / p₀ := div_lt_div_of_pos_right this (by linarith only [hp₀])
        _ < 1 / 2 := hp2
    linarith only [hw₁_le, h1]
  have hw₃_pos : 0 < w₃ := by linarith only [hw₃_gt]
  have hw_sum : w₁ + w₂ + w₃ = 1 := by ring
  have hw_Zbar : w₁ * C₄ ≤ w₃ * c_Y1 := by
    have h1 : w₁ * C₄ ≤ c_Y1 / 20 := by
      have hC_le : C₄ / (20 * (C₄ + 1)) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hC4]
      calc w₁ * C₄ ≤ (c_Y1 / (20 * (C₄ + 1))) * C₄ := mul_le_mul_of_nonneg_right hw₁_Y1 hC4
        _ = c_Y1 * (C₄ / (20 * (C₄ + 1))) := by ring
        _ ≤ c_Y1 * (1 / 20) := mul_le_mul_of_nonneg_left hC_le hcY1.le
        _ = c_Y1 / 20 := by ring
    nlinarith only [h1, hw₃_gt, hcY1]
  set c' : ℝ := min (w₁ / 4) ((p₀ - 1) * τ ^ 2 / (4 * p₀))
  have hc'_pos : 0 < c' := lt_min (by linarith only [hw₁_pos])
    (div_pos (mul_pos (by linarith only [hp₀]) (sq_pos_of_pos hτ)) (by linarith only [hp₀]))
  have hc'_w1 : c' ≤ w₁ / 4 := min_le_left _ _
  have hc'_D0 : c' ≤ (p₀ - 1) * τ ^ 2 / (4 * p₀) := min_le_right _ _
  set α : ℝ := 1 / (p₀ - 1)
  set β : ℝ := (p₀ - 2) / (p₀ - 1)
  have hβ_pos : 0 < β := div_pos (by linarith only [hp₀]) (by linarith only [hp₀])
  set c : ℝ := β * c'
  have hc_pos : 0 < c := mul_pos hβ_pos hc'_pos
  set C_q : ℝ := (qd d)⁻¹ ^ ((d - 1) * (d + 3))
  set M_I : ℝ := (1 / p₀) * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + (1 - 1 / p₀)
  set M_II : ℝ := Real.exp (((d + 3 : ℕ) : ℝ) * Real.log (d : ℝ)) *
    (w₁ * Real.exp (C₄ + Kτ * ((d + 3 : ℕ) : ℝ)) +
      w₂ * (max 0 C_M0 * Real.exp (Kτ * ((d + 3 : ℕ) : ℝ))) + w₃)
  set M_tot : ℝ := max 1 (α * max 0 C_Mb + β * (C_q * (M_I + M_II)))
  set C_final : ℝ := max 0 C_Y1 + (Real.log M_tot / Real.log 2 + 1)
  have hkmid_ge : C_R1 + C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (k_mid : ℝ) / 2 := by
    have h1 := Nat.le_ceil (2 * (C_R1 + C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ)))
    have h2 : (k_mid : ℝ) = (Nat.ceil (2 * (C_R1 + C_R2 + ((d * d + d + 1 : ℕ) : ℝ) * Real.log (d : ℝ))) : ℝ) + 1 := by
      simp [k_mid]
    linarith only [h1, h2]
  have hkexc_ge : ((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹) ≤ (k_exc : ℝ) / 2 := by
    have h1 := Nat.le_ceil (2 * (((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹)))
    have h2 : (k_exc : ℝ) = (Nat.ceil (2 * (((d - 1 : ℕ) : ℝ) * ((d * d + d + 1 : ℕ) : ℝ) * Real.log ((qd d)⁻¹))) : ℝ) + 1 := by
      simp [k_exc]
    linarith only [h1, h2]
  refine ⟨c, C_final, rb, bexp, hc_pos, fun V _ _ P Dp n hnS hnV hDamp t => ?_⟩
  set DpR : V → ℝ := fun v => (Dp v : ℝ)
  have hDp_bd : ∀ v, 0 ≤ DpR v ∧ DpR v ≤ 1 := fun v => P.sdl_sandwich_bounds hDamp v
  obtain ⟨Z, hZ_nn, hZ_mom, hY1_ineq⟩ := hY1 V P n hnS hnV (fun v => AH.biasAt P v ^ 2)
    (fun v => ⟨sq_nonneg _, biasAt_sq_le_one P hd v⟩)
  have hDM0_t := (hDM0 V P n DpR hnS hDamp).1 t
  have hDMb_t := (hDMb V P n DpR hnS hDamp).1 t
  have hMom_of_DM : ∀ (b : ℕ) (CM : ℝ),
      nomE (liveMax P.liveP (fun s w =>
        (P.dampU DpR rb b s w * (P.toTree hd).Aw s w) ^ p₀ +
        (P.dampU DpR rb b s w * (P.toTree hd).Avee s w) ^ p₀)) t ≤ CM →
      ∑ w : Word d t, (if P.live w then
        mass d t * (P.dampU DpR rb b t w * (P.toTree hd).Aw t w) ^ p₀ else 0) ≤ max 0 CM := fun b CM hDM => by
    refine le_trans ?_ (hDM.trans (le_max_right 0 CM))
    unfold nomE
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : P.live w
    · rw [if_pos hw]
      refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg d t)
      have hAvee_nn : 0 ≤ (P.dampU DpR rb b t w * (P.toTree hd).Avee t w) ^ p₀ :=
        Real.rpow_nonneg (mul_nonneg (by rw [dampU_eq_bareU P DpR rb b w hw]; exact bareU_nonneg P DpR hDp_bd rb b w)
          ((P.toTree hd).sdl_Avee_nonneg hd t w)) p₀
      have hle1 : (P.dampU DpR rb b t w * (P.toTree hd).Aw t w) ^ p₀ ≤
          (P.dampU DpR rb b t w * (P.toTree hd).Aw t w) ^ p₀ +
            (P.dampU DpR rb b t w * (P.toTree hd).Avee t w) ^ p₀ := by linarith only [hAvee_nn]
      exact hle1.trans (le_liveMax P.liveP (fun s w =>
        (P.dampU DpR rb b s w * (P.toTree hd).Aw s w) ^ p₀ +
        (P.dampU DpR rb b s w * (P.toTree hd).Avee s w) ^ p₀) t w hw)
    · rw [if_neg hw]
      exact mul_nonneg (mass_nonneg d t) (liveMaxFrom_nonneg P.liveP 0 _ t w)
  have hMom0 := hMom_of_DM bexp₀ C_M0 hDM0_t
  have hMomb := hMom_of_DM bexp C_Mb hDMb_t
  let Zbar : (Fin t → Fin d) → ℝ := fun c =>
    (univ.filter (fun w : Word d t => chosenSeq w = c ∧ excZero P w)).inf'
      ⟨canonWord hd1 c, mem_filter.2 ⟨mem_univ _, chosenSeq_canonWord hd1 c, canonWord_excZero P hd c⟩⟩
      (fun w => Z t w)
  have hZbar_nn : ∀ c : Fin t → Fin d, 0 ≤ Zbar c := fun c =>
    (Finset.le_inf'_iff _ (fun w => Z t w)).2 fun w _ => hZ_nn t w
  have hZbar_mom : ∑ c : Fin t → Fin d, ∑ ρ : Fin t → Fin m,
      (if (P.bareRun (canonWord hd1 c)).isSome then
          (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
            ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
        else 0) ≤ (2 * (n : ℝ) + 2) ^ C_Y1 := by
    have hsumρ : ∀ c : Fin t → Fin d,
        ∑ ρ : Fin t → Fin m,
          (if (P.bareRun (canonWord hd1 c)).isSome then
              (∏ j : Fin t, (d : ℝ)⁻¹ * Qd.mass (ρ j)) *
                ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
            else 0) =
        if (P.bareRun (canonWord hd1 c)).isSome then
          ((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
        else 0 := fun c => by
      by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
      · simp only [if_pos hbl, ← Finset.sum_mul]
        congr 2
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
        rw [← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ => quad_sum_mass Qd), mul_one]
      · simp [hbl]
    simp_rw [hsumρ]
    have hfib : ∀ c : Fin t → Fin d,
        (if (P.bareRun (canonWord hd1 c)).isSome then
            ((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ excCount P (canonWord hd1 c) * Real.exp (c_Y1 * Zbar c)
          else 0) ≤
        ∑ w ∈ univ.filter (fun w : Word d t => chosenSeq w = c),
          (if P.live w then mass d t * Real.exp (c_Y1 * Z t w) else 0) := fun c => by
      by_cases hbl : (P.bareRun (canonWord hd1 c)).isSome
      · rw [if_pos hbl, ← sum_mass_excZero_fiber P hd c, Finset.sum_mul]
        calc ∑ w : Word d t, (if chosenSeq w = c ∧ excZero P w then mass d t else 0) * Real.exp (c_Y1 * Zbar c)
            = ∑ w ∈ univ.filter (fun w : Word d t => chosenSeq w = c),
                (if chosenSeq w = c ∧ excZero P w then mass d t * Real.exp (c_Y1 * Zbar c) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hc : chosenSeq w = c
              · rw [if_pos hc]; split_ifs <;> ring
              · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul]
          _ ≤ ∑ w ∈ univ.filter (fun w : Word d t => chosenSeq w = c),
                (if P.live w then mass d t * Real.exp (c_Y1 * Z t w) else 0) := by
              refine Finset.sum_le_sum fun w _ => ?_
              by_cases h : chosenSeq w = c ∧ excZero P w
              · have hbl_w : (P.bareRun w).isSome := by
                  rwa [bareRun_congr P ((chosenSeq_canonWord hd1 c).trans h.1.symm)] at hbl
                have hl_w : P.live w := live_of_bareLive_excZero P w hbl_w h.2
                rw [if_pos h, if_pos hl_w]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hcY1.le)) (mass_nonneg d t)
                exact Finset.inf'_le (fun u => Z t u) (mem_filter.2 ⟨mem_univ _, h⟩)
              · rw [if_neg h]
                split_ifs
                · exact mul_nonneg (mass_nonneg d t) (Real.exp_pos _).le
                · exact le_rfl
      · rw [if_neg hbl]
        exact Finset.sum_nonneg fun w _ => by split_ifs; exact mul_nonneg (mass_nonneg d t) (Real.exp_pos _).le; exact le_rfl
    calc ∑ c : Fin t → Fin d, _
        ≤ ∑ c : Fin t → Fin d, ∑ w ∈ univ.filter (fun w : Word d t => chosenSeq w = c),
            (if P.live w then mass d t * Real.exp (c_Y1 * Z t w) else 0) := Finset.sum_le_sum fun c _ => hfib c
      _ = ∑ w : Word d t, (if P.live w then mass d t * Real.exp (c_Y1 * Z t w) else 0) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
      _ ≤ (2 * (n : ℝ) + 2) ^ C_Y1 := hZ_mom t
  have hBI := y3_bare_Irep_bound P hd Qd hτ h2τ hC4 hCl hε_pos.le hε1 hrb4 hrb_ge4
    (fun B s => hY4 V P hε_pos.le hε_le B s) DpR hDamp hZ_nn hY1_ineq t
  have hBD := y3_bare_D0_bound P hd Qd hτ hlo hhi h2τ (by linarith only [hp₀]) hrb1 DpR hDamp t hMom0
  have hbare_tot := y3_bare_combined_bound P hd Qd DpR hDp_bd hrb1 hτ hC4 hcY1 hp₀
    hw₁_pos hw₁_le hw₂_pos hw₂_ge hw₃_pos hw_sum hw_A hw_Zbar hc'_w1 hc'_D0 Zbar hZbar_nn
    hkmid_ge hBI hBD hZbar_mom
  have hlive_one := y3_live_first_moment P hd Qd DpR hDp_bd hrb1 hkexc_ge hbare_tot
  rw [← mul_assoc] at hlive_one
  exact y3_second_moment_of_first P hd Qd DpR hDp_bd hp₀ (le_max_left 0 C_Mb) hMomb hlive_one

end N
end SCStatic
end CritFPTAS
