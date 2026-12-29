import CritFPTAS.SCClkRowsRd
import CritFPTAS.SCClockGrid
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCTransportN_v0_bundle_node

/-!
# scclkrows plan-v2 node `rdn_ss` [REST-SS]: the short–short rest term — PROVED

Round-2 prover, 2026-12-23. Frozen statement: `RdSSNode d` (`SCClkRowsRd.lean:3052`, with
`RdSSStmt` at `:2985`), the node `N.rdn_ss` of the template `SCClkRowsRdNodes.lean:65`; prover
signature `frozen/scclkrows/plan2/PlanSigs2.lean:54` (copied verbatim for `rdn_ss_proof` and
`rdn_ss`). Design report: `reports/SCCLKROWS-design.md` §14 (plan v2) and the prover entry
"`rdn_ss`". AI work, Lean-checked; not human-reviewed.

**Result.** `rdn_ss_main hd H_rdn_chain : RdSSNode d`: of the eight `may_assume` hypotheses only
the helper `RdChainStmt d` is used. Constants: `α₀ = 1/44`, `δ₀ = 1`, and for every `α ≤ 1/44`,
`δ ∈ (0,1]` one `C = C_f²` (depending on `d`, `α` and the constants of `RdChainStmt`) works for every
instance with `C_n = 0`, `j₀ = 0`: in fact `|rdSS(v,x)| ≤ C_f Γ(v,x)^{1/2}` for every `x ≠ v`, where
`Γ(v,x) = Σ_{k≤|V|} 2^{-8k} G^H_{≤10·2^k}(v,x)`.

**Proof (clocks.md §5 for two short pieces).**
1. (§2) (C10) entry bounds keeping the activity factors: `|R^s(z,z)| ≤ a_z^{-1/2}`,
   `|R^s(x,z)| ≤ d√(K a_z) Σ intW`, `|A(z,z)| ≤ C_A`, `|A(x,z)| ≤ dK a_z Σ intW` over the short
   descent paths (`rdn_ss_Rs_le`, `rdn_ss_A_le`; variants of `rd_R_paths_le`, `rd_A_le`).
2. (§3–§5) Activity bookkeeping by gauges: with `σ(v,w) = [v=w] + [v≠w]a_w` and
   `τ(v,z) = [v=z]a_v^{-1/2} + [v≠z]a_z^{1/2}`, `|B_r| ≤ σ ⊙ Π_r`, `|B_rR^s_r| ≤ τ ⊙ Π_rC_RP_r`
   (one step `rdn_ss_step` per factor, `λ'²` charged to the off-diagonal part only, so no factor
   compounds in the number of steps), and `τ(v,z)τ(x,z) ≤ λ'` for `v ≠ x` (clocks.md (C10): "On a
   length-zero main piece any negative power in (C10) is canceled either by the other main piece or
   by the last positive prefix piece entering that endpoint").
3. (§6) The majorant arm `Π_rC_RP_r` is a weighted list of chains of pieces `(κ_{r'}, l)`
   (`rdn_ss_Arm`, `rdn_ss_Arm_eq`): "expand both prefix series".
4. (§7) One matched pair of chains: `RdChainStmt` (`m^{p'} ≤ C^{n+1}∏(1+l)² G^{G[T]}_{≤Σl}`), with
   `G[T] ≤ H`, `G^H_{≤Λ} ≤ 2(Λ+1)` and `G^H_{≤Λ} ≤ (Λ+1)^8 Γ`, interpolated
   (`m² = m^{p'} m^{2−p'}`): `m ≤ 2A Φ(L₁)Φ(L₂) Γ^{1/2}`, `Φ(L) = ∏_{q∈L} A(1+l_q)^{10}`.
5. (§8) Moments in time instead of dyadic grouping: the prefix mass is `∏_i(1 + εC_BΣ_{l≤t_i^{-α}}φ)
   ≤ exp(C ∫_0^δ u^{-11α})` ((C16)), and the two short main pieces cost
   `Σ_k ε (Σ_{m≤t_k^{-α}}φ(m))² ≤ C ∫_0^δ u^{-22α} du` ("time is at most `b^{-1/α}`" in moment
   form). `SCClock.riemann_rpow` on the exact grid `t_k = kδ/(j+1)`.
6. (§9–§10) Sum over records (`Σ_r P(r) = 1`), then over the targets `x ∈ U`.

**Reused** (exact names): `rd_path_props`, `rd_occf_mem`, `rd_occf_le_act`, `rd_abs_opathW_eq`,
`rd_intW_congr`, `rd_intW_nonneg`, `rd_intRow_nonneg`, `rd_list_abs_sum_le_sum`,
`rd_list_sum_map_mul_left`, `rd_prod_map_mul_const`, `rd_sum_filter_le_len`, `rd_postMean_avail`,
`rd_occ_lower`, `rd_actK_eq`, `rd_amax`, `rd_A_le`, `rd_eps_facts`, `rdM_valid`, `rdOrd_isSlotOrder`,
`row_disc_postMean_mem`, `rdB`, `rdKappa` (all `SCClkRowsRd`); `SCClock.riemann_rpow`,
`SCClock.gridT_bounds`, `SCClock.ClockData.sum_recordProb`, `recordProb_nonneg`,
`length_of_mem_recs`, `mem_avail`, `actK_nonneg`; `SCGreen.greenLe_mono_graph`, `greenLe_mono`,
`greenLe_of_card_le`, `greenLe_le_greenFn`, `greenLe_nonneg`; `SCTransport.v0b_rowSum` (row sums of
`G_l`); `DirectedProblem.GS_degree_le`; Mathlib `Real.rpow_*`, `Real.add_one_le_exp`,
`Real.exp_sum`, `Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`, `List.sum_map_mul_left/right`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix

/-! ## §1. Constants and the majorant kernel -/

/-- `λ' = max 1 λ_c`. -/
def rdn_ss_Lam (d : ℕ) : ℝ := max 1 (lamc d)

/-- The vacancy constant `K = (1+λ')^{d+1} + λ'` (`rd_occ_lower`). -/
def rdn_ss_Kv (d : ℕ) : ℝ := (1 + rdn_ss_Lam d) ^ (d + 1) + rdn_ss_Lam d

theorem rdn_ss_one_le_Lam (d : ℕ) : 1 ≤ rdn_ss_Lam d := le_max_left _ _

theorem rdn_ss_one_le_Kv (d : ℕ) : 1 ≤ rdn_ss_Kv d := by
  unfold rdn_ss_Kv
  have h1 := rdn_ss_one_le_Lam d
  have : 1 ≤ (1 + rdn_ss_Lam d) ^ (d + 1) := one_le_pow₀ (by linarith)
  linarith

section kernel

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The majorant row kernel of the record `r`: `P_r = Σ_{l ≤ cutL} IW_l^{κ_r}` (sources restricted
to the available set `κ_r.T`), clocks.md (C10) "the above positive path sums". -/
def rdn_ss_Pt (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) (r : List (Finset V)) : Matrix V V ℝ :=
  ∑ l ∈ range (cutL α δ (j + 1) r.length + 1), rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) l

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem rdn_ss_Pt_nonneg {α : ℝ} {d j : ℕ} (hb : ∀ v, 0 ≤ b v) (r : List (Finset V)) (x z : V) :
    0 ≤ rdn_ss_Pt G T b α δ d j r x z := by
  unfold rdn_ss_Pt
  rw [Matrix.sum_apply]
  refine sum_nonneg fun l _ => ?_
  unfold rdIntRowT
  split_ifs
  · exact rd_intRow_nonneg hb _ rfl x l z
  · exact le_rfl

/-- At an available source, `P_r(x,z)` is the sum of the interior weights of the short descent
paths `x → z`. -/
theorem rdn_ss_Pt_eq {α : ℝ} {d j : ℕ} (r : List (Finset V)) {x : V}
    (hx : x ∈ (rdM G T b δ j).avail (SCClock.annSet r)) (z : V) :
    rdn_ss_Pt G T b α δ d j r x z =
      (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
        (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)).map
          (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum := by
  unfold rdn_ss_Pt
  rw [Matrix.sum_apply, rd_sum_filter_le_len]
  refine sum_congr rfl fun l _ => ?_
  unfold rdIntRowT
  rw [if_pos (show x ∈ (rdKappa G T b δ j (rdOrd G) r).T from hx)]
  rfl

/-- The only descent path from a vertex to itself is the empty one. -/
theorem rdn_ss_opaths_self (ord : Finset V → V → List V) (S : Finset V) (z : V) :
    SCGen.opaths ord S z z = [[]] := by
  unfold SCGen.opaths
  change (if z = z then [[]] else _) = _
  rw [if_pos rfl]

end kernel

/-! ## §2. (C10) entry bounds keeping the activity factors (clocks.md (C10): `R_t`: `√a_z W`,
`a_z^{-1/2}`; `A_t`: `a_z W`, `1`) -/

section entries

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The core of (C10) off the diagonal: `|var(x) Σ_Γ w(Γ)| ≤ a_x · d c_z Σ_Γ intW(Γ)` for a family
of descent paths `x → z`, `x ≠ z`. -/
theorem rdn_ss_core {d : ℕ} (hd : 0 < d) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) {x z : V} (hxz : x ≠ z) (P : List (Finset V × V) → Prop)
    [DecidablePred P] :
    |SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) x *
        (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter P).map
          (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum| ≤
      (rdM G T b δ j).a x * ((d : ℝ) * (rdM G T b δ j).actK r.length z *
        (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter P).map
          (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum) := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
  have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  have hca : ∀ v, c v ≤ M.a v := by
    intro v
    change M.actK k v ≤ M.a v
    unfold SCClock.ClockData.actK
    split_ifs
    · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
        _ = M.a v := mul_one _
    · exact le_rfl
  set L := (SCGen.opaths (rdOrd G) S x z).filter P
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
      (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
    rd_path_props G (rdOrd_isSlotOrder G) z _ S x Γ (List.mem_of_mem_filter hΓ)
  have hne : ∀ Γ ∈ L, Γ ≠ [] := fun Γ hΓ h => hxz ((hprops Γ hΓ).2.1 h)
  have hax0 : 0 ≤ M.a x := hM.a_nonneg x
  have hocx := rd_occf_mem G hc0 S x
  have hvarf : |SCGen.varf G c S x| ≤ M.a x := by
    unfold SCGen.varf
    rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
    calc SCGen.occf G c S x * (1 - SCGen.occf G c S x) ≤ SCGen.occf G c S x * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
      _ ≤ c x := by rw [mul_one]; exact rd_occf_le_act G hc0 S x
      _ ≤ M.a x := hca x
  have hcW : ∀ Γ ∈ L, intW G d c Γ = W Γ := by
    intro Γ hΓ
    refine rd_intW_congr G (S := S) (fun v hv => ?_) Γ (fun q hq => ((hprops Γ hΓ).1 q hq).1)
    have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
    exact rd_actK_eq hδ j k hvT
  have hterm : ∀ Γ ∈ L, |SCGen.opathW G c Γ| ≤ (d : ℝ) * c z * W Γ := by
    intro Γ hΓ
    have hW0 : 0 ≤ W Γ := rd_intW_nonneg d hbd Γ
    have hΓ0 := hne Γ hΓ
    have heq := rd_abs_opathW_eq G hd hc0 Γ hΓ0
    have hocl : SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤ c z := by
      rw [(hprops Γ hΓ).2.2 hΓ0]; exact rd_occf_le_act G hc0 _ z
    rw [heq, hcW Γ hΓ]
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2
        ≤ (d : ℝ) * W Γ * c z := mul_le_mul_of_nonneg_left hocl (mul_nonneg hdR hW0)
      _ = (d : ℝ) * c z * W Γ := by ring
  have hsum : |(L.map (SCGen.opathW G c)).sum| ≤ (d : ℝ) * c z * (L.map W).sum := by
    calc |(L.map (SCGen.opathW G c)).sum| ≤ (L.map (fun Γ => (d : ℝ) * c z * W Γ)).sum :=
          rd_list_abs_sum_le_sum _ _ L hterm
      _ = (d : ℝ) * c z * (L.map W).sum := by rw [← rd_list_sum_map_mul_left]
  rw [abs_mul]
  exact mul_le_mul hvarf hsum (abs_nonneg _) hax0

/-- Posterior activities are at most the initial ones. -/
theorem rdn_ss_act_le (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (j k : ℕ) (v : V) :
    (rdM G T b δ j).actK k v ≤ (rdM G T b δ j).a v := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have h1ε : 0 ≤ 1 - (rdM G T b δ j).ε := by linarith [hM.eps_le_one]
  have hpow : (1 - (rdM G T b δ j).ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  unfold SCClock.ClockData.actK
  split_ifs
  · calc (rdM G T b δ j).a v * (1 - (rdM G T b δ j).ε) ^ k ≤ (rdM G T b δ j).a v * 1 :=
          mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
      _ = (rdM G T b δ j).a v := mul_one _
  · exact le_rfl

/-- The posterior occupancy at an available site is `0` or the hard-core occupancy, which is at
least the posterior activity over `K` (`rd_occ_lower`). -/
theorem rdn_ss_post_lower {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ) (r : List (Finset V)) {z : V}
    (hz : z ∈ (rdM G T b δ j).avail (SCClock.annSet r)) :
    (rdM G T b δ j).postMean (SCClock.annSet r) r.length z = 0 ∨
      ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z =
          SCGen.occf G ((rdM G T b δ j).actK r.length)
            ((rdM G T b δ j).avail (SCClock.annSet r)) z ∧
        (rdM G T b δ j).actK r.length z ≤
          rdn_ss_Kv d * (rdM G T b δ j).postMean (SCClock.annSet r) r.length z) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hc0 : ∀ v, 0 ≤ (rdM G T b δ j).actK r.length v := SCClock.ClockData.actK_nonneg hM _
  have hcl : ∀ v, (rdM G T b δ j).actK r.length v ≤ rdn_ss_Lam d := fun v =>
    (rdn_ss_act_le (fun w => (hb w).1) hδ j _ v).trans (rd_amax (fun w => (hb w).2) v)
  rcases rd_postMean_avail hM (SCClock.annSet r) r.length hz with h | h
  · exact Or.inl h
  · have h' : (rdM G T b δ j).postMean (SCClock.annSet r) r.length z =
        SCGen.occf G ((rdM G T b δ j).actK r.length)
          ((rdM G T b δ j).avail (SCClock.annSet r)) z := h
    refine Or.inr ⟨h', ?_⟩
    have hlow := rd_occ_lower G hdeg hc0 hcl hz
    rw [← SCGen.occf_eq_hcOcc, ← h'] at hlow
    have hK : 0 < rdn_ss_Kv d := lt_of_lt_of_le one_pos (rdn_ss_one_le_Kv d)
    have hlow' : (rdM G T b δ j).actK r.length z / rdn_ss_Kv d ≤
        (rdM G T b δ j).postMean (SCClock.annSet r) r.length z := hlow
    rw [div_le_iff₀ hK] at hlow'
    linarith

/-- **(C10) for `R^s`, keeping the activity factors**: `|R^s_r(z,z)| ≤ a_z^{-1/2}` and
`|R^s_r(x,z)| ≤ d √(K a_z) Σ intW` for `x ≠ z` (clocks.md (C10), column `R_t`). -/
theorem rdn_ss_Rs_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (x z : V) :
    |rdRs (rdM G T b δ j) (rdOrd G) α δ j r x z| ≤
      (if x = z then 1 / Real.sqrt ((rdM G T b δ j).a z)
        else (d : ℝ) * Real.sqrt (rdn_ss_Kv d * (rdM G T b δ j).a z)) *
        rdn_ss_Pt G T b α δ d j r x z := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  have hca : ∀ v, c v ≤ M.a v := fun v => rdn_ss_act_le (fun w => (hb w).1) hδ j k v
  have hK : 0 < rdn_ss_Kv d := lt_of_lt_of_le one_pos (rdn_ss_one_le_Kv d)
  have hcoef : 0 ≤ (if x = z then 1 / Real.sqrt (M.a z)
      else (d : ℝ) * Real.sqrt (rdn_ss_Kv d * M.a z)) := by
    split_ifs <;> positivity
  have hP0 := rdn_ss_Pt_nonneg (G := G) (T := T) (δ := δ) (α := α) (d := d) (j := j)
    (fun v => (hb v).1) r x z
  unfold rdRs
  by_cases hc : k < j + 1 ∧ x ∈ S ∧ z ∈ M.B
  swap
  · rw [if_neg hc, abs_zero]; exact mul_nonneg hcoef hP0
  rw [if_pos hc, rdn_ss_Pt_eq r hc.2.1 z]
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  set p := M.postMean A k z
  have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k z).1
  split_ifs with hxz
  · -- the diagonal: the empty path only
    subst hxz
    rw [rdn_ss_opaths_self]
    have hf : ([[]] : List (List (Finset V × V))).filter
        (fun Γ => Γ.length ≤ cutL α δ (j + 1) k) = [[]] := by simp
    rw [hf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hW1 : W [] = 1 := by simp [W, intW]
    rw [hW1]
    simp only [SCGen.opathW, List.map_nil, List.prod_nil, mul_one]
    rcases rdn_ss_post_lower hdeg hb hδ j r hc.2.1 with hpz | ⟨hpo, -⟩
    · change |SCGen.varf G c S x / (M.a x * Real.sqrt p)| ≤ _
      rw [show p = 0 from hpz]; simp
    by_cases hpp : p = 0
    · change |SCGen.varf G c S x / (M.a x * Real.sqrt p)| ≤ _
      rw [hpp]; simp
    have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
    have hocx := rd_occf_mem G hc0 S x
    set o := SCGen.occf G c S x with ho
    have hpo' : p = o := hpo
    have hoa : o ≤ M.a x := (rd_occf_le_act G hc0 S x).trans (hca x)
    have hapos : 0 < M.a x := lt_of_lt_of_le (hpo' ▸ hpos) hoa
    have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
    change |SCGen.varf G c S x / (M.a x * Real.sqrt p)| ≤ _
    unfold SCGen.varf
    rw [← ho, ← hpo']
    have hvn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by rw [hpo']; linarith [hocx.2])
    rw [abs_of_nonneg (div_nonneg hvn (mul_nonneg hapos.le hsqp.le))]
    rw [div_le_div_iff₀ (mul_pos hapos hsqp) (Real.sqrt_pos.mpr hapos)]
    have hsa : Real.sqrt p ≤ Real.sqrt (M.a x) := Real.sqrt_le_sqrt (hpo' ▸ hoa)
    have hpp' : p * (1 - p) ≤ p := by nlinarith [hocx.1, hpo']
    have e1 : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
    have e2 : M.a x = Real.sqrt (M.a x) * Real.sqrt (M.a x) := (Real.mul_self_sqrt hapos.le).symm
    have hsx0 : 0 ≤ Real.sqrt (M.a x) := Real.sqrt_nonneg _
    calc p * (1 - p) * Real.sqrt (M.a x) ≤ p * Real.sqrt (M.a x) :=
          mul_le_mul_of_nonneg_right hpp' hsx0
      _ = Real.sqrt p * (Real.sqrt p * Real.sqrt (M.a x)) := by rw [← mul_assoc, ← e1]
      _ ≤ Real.sqrt p * (Real.sqrt (M.a x) * Real.sqrt (M.a x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsa hsx0) hsqp.le
      _ = 1 * (M.a x * Real.sqrt p) := by rw [← e2]; ring
  · -- off the diagonal
    set L := (SCGen.opaths (rdOrd G) S x z).filter (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
    have hcore := rdn_ss_core (G := G) (T := T) hd hb hδ j r hxz
      (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
    have hW0 : 0 ≤ (L.map W).sum := List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact rd_intW_nonneg d hbd Γ
    have hRHS0 : 0 ≤ (d : ℝ) * Real.sqrt (rdn_ss_Kv d * M.a z) * (L.map W).sum :=
      mul_nonneg (by positivity) hW0
    change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p)| ≤ _
    have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
        (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
      rd_path_props G (rdOrd_isSlotOrder G) z _ S x Γ (List.mem_of_mem_filter hΓ)
    by_cases hzS : z ∈ S
    swap
    · have hL : L = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun Γ hΓ => ?_
        obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
        have hΓ0 : Γ ≠ [] := fun h => hxz (h2 h)
        exact hzS ((h1 _ (List.getLast_mem hΓ0)).1 (h3 hΓ0 ▸ (h1 _ (List.getLast_mem hΓ0)).2))
      have : (L.map (SCGen.opathW G c)).sum = 0 := by rw [hL]; rfl
      rw [this]; simp [hRHS0]
    rcases rdn_ss_post_lower hdeg hb hδ j r hzS with hpz | ⟨-, hcp⟩
    · rw [show p = 0 from hpz]; simp [hRHS0]
    by_cases hpp : p = 0
    · rw [hpp]; simp [hRHS0]
    have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
    have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
    have hax0 : 0 ≤ M.a x := hM.a_nonneg x
    rcases hax0.eq_or_lt with hx0 | haxp
    · rw [← hx0]; simp [hRHS0]
    rw [abs_div, abs_of_pos (mul_pos haxp hsqp), div_le_iff₀ (mul_pos haxp hsqp)]
    -- `c_z ≤ √(K a_z) √p`
    have hcz : c z ≤ Real.sqrt (rdn_ss_Kv d * M.a z) * Real.sqrt p := by
      rw [← Real.sqrt_mul (mul_nonneg hK.le (hM.a_nonneg z))]
      apply Real.le_sqrt_of_sq_le
      have h1 : c z ^ 2 ≤ c z * (rdn_ss_Kv d * p) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hcp (hc0 z)
      have h2 : c z * (rdn_ss_Kv d * p) ≤ M.a z * (rdn_ss_Kv d * p) :=
        mul_le_mul_of_nonneg_right (hca z) (by positivity)
      nlinarith
    calc |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum|
        ≤ M.a x * ((d : ℝ) * c z * (L.map W).sum) := hcore
      _ ≤ M.a x * ((d : ℝ) * (Real.sqrt (rdn_ss_Kv d * M.a z) * Real.sqrt p) * (L.map W).sum) := by
          apply mul_le_mul_of_nonneg_left _ hax0
          apply mul_le_mul_of_nonneg_right _ hW0
          exact mul_le_mul_of_nonneg_left hcz (Nat.cast_nonneg d)
      _ = (d : ℝ) * Real.sqrt (rdn_ss_Kv d * M.a z) * (L.map W).sum * (M.a x * Real.sqrt p) := by
          ring

/-- **(C10) for `A`, keeping the activity factor**: `|A_r(z,z)| ≤ C_A` and
`|A_r(x,z)| ≤ d K a_z Σ intW` for `x ≠ z` (clocks.md (C10), column `A_t`). -/
theorem rdn_ss_A_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (x z : V) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r x z| ≤
      (if x = z then rdCA d else (d : ℝ) * rdn_ss_Kv d * (rdM G T b δ j).a z) *
        rdn_ss_Pt G T b α δ d j r x z := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  have hK : 0 < rdn_ss_Kv d := lt_of_lt_of_le one_pos (rdn_ss_one_le_Kv d)
  have hcoef : 0 ≤ (if x = z then rdCA d else (d : ℝ) * rdn_ss_Kv d * M.a z) := by
    split_ifs
    · linarith [one_le_rdCA d]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hK.le) (hM.a_nonneg z)
  have hP0 := rdn_ss_Pt_nonneg (G := G) (T := T) (δ := δ) (α := α) (d := d) (j := j)
    (fun v => (hb v).1) r x z
  by_cases hc : k < j + 1 ∧ x ∈ S
  swap
  · have h0 : rdRs M (rdOrd G) α δ j r x = 0 := by
      funext w; unfold rdRs; rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]; rfl
    unfold rdAf
    rw [Matrix.mul_apply]
    simp only [h0, Pi.zero_apply, zero_mul, sum_const_zero, abs_zero]
    exact mul_nonneg hcoef hP0
  rw [rdn_ss_Pt_eq r hc.2 z]
  split_ifs with hxz
  · subst hxz
    exact rd_A_le hd hdeg hb hδ (rdOrd_isSlotOrder G) α j r x x
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  set L := (SCGen.opaths (rdOrd G) S x z).filter (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
  have hW0 : 0 ≤ (L.map W).sum := List.sum_nonneg fun y hy => by
    rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact rd_intW_nonneg d hbd Γ
  have hRHS0 : 0 ≤ (d : ℝ) * rdn_ss_Kv d * M.a z * (L.map W).sum :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hK.le) (hM.a_nonneg z)) hW0
  have hcore := rdn_ss_core (G := G) (T := T) hd hb hδ j r hxz
    (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
  set p := M.postMean A k z
  have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k z).1
  unfold rdAf rdD
  rw [Matrix.mul_diagonal]
  unfold rdRs
  by_cases hzB : z ∈ M.B
  swap
  · rw [if_neg hzB, mul_zero, abs_zero]; exact hRHS0
  rw [if_pos ⟨hc.1, hc.2, hzB⟩, if_pos hzB]
  change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p) *
    (M.a z / Real.sqrt p)| ≤ _
  have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
      (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
    rd_path_props G (rdOrd_isSlotOrder G) z _ S x Γ (List.mem_of_mem_filter hΓ)
  by_cases hzS : z ∈ S
  swap
  · have hL : L = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun Γ hΓ => ?_
      obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
      have hΓ0 : Γ ≠ [] := fun h => hxz (h2 h)
      exact hzS ((h1 _ (List.getLast_mem hΓ0)).1 (h3 hΓ0 ▸ (h1 _ (List.getLast_mem hΓ0)).2))
    have : (L.map (SCGen.opathW G c)).sum = 0 := by rw [hL]; rfl
    rw [this]; simp [hRHS0]
  rcases rdn_ss_post_lower hdeg hb hδ j r hzS with hpz | ⟨-, hcp⟩
  · rw [show p = 0 from hpz]; simp [hRHS0]
  by_cases hpp : p = 0
  · rw [hpp]; simp [hRHS0]
  have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
  have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
  have hax0 : 0 ≤ M.a x := hM.a_nonneg x
  have haz0 : 0 ≤ M.a z := hM.a_nonneg z
  rcases hax0.eq_or_lt with hx0 | haxp
  · rw [← hx0]; simp [hRHS0]
  set N := SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
  have e : N / (M.a x * Real.sqrt p) * (M.a z / Real.sqrt p) = N * M.a z / (M.a x * p) := by
    rw [div_mul_div_comm, mul_assoc (M.a x), hsq]
  rw [e, abs_div, abs_mul, abs_of_nonneg haz0, abs_of_pos (mul_pos haxp hpos),
    div_le_iff₀ (mul_pos haxp hpos)]
  calc |N| * M.a z ≤ M.a x * ((d : ℝ) * c z * (L.map W).sum) * M.a z :=
        mul_le_mul_of_nonneg_right hcore haz0
    _ ≤ M.a x * ((d : ℝ) * (rdn_ss_Kv d * p) * (L.map W).sum) * M.a z := by
        apply mul_le_mul_of_nonneg_right _ haz0
        apply mul_le_mul_of_nonneg_left _ hax0
        apply mul_le_mul_of_nonneg_right _ hW0
        exact mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg d)
    _ = (d : ℝ) * rdn_ss_Kv d * M.a z * (L.map W).sum * (M.a x * p) := by ring

end entries

/-! ## §3. Activity bookkeeping by gauges (clocks.md (C10): "On a length-zero main piece any
negative power in (C10) is canceled either by the other main piece or by the last positive prefix
piece entering that endpoint")

The weights `σ(v,w) = [v = w] + [v ≠ w] a_w` and `τ(v,z) = [v = z] a_v^{-1/2} + [v ≠ z] a_z^{1/2}`
record the activity factor carried by a nonempty chain of pieces `v → w` (`σ`) and by a chain
followed by a main piece of `R` (`τ`). Each factor `I + εA` of `B` maps `σ` to `σ`, `R^s` maps `σ`
to `τ`, at the cost of a factor `λ'²` on the off-diagonal part only; and two arms ending at a
common `z` from `v ≠ x` carry `τ(v,z) τ(x,z) ≤ λ'`. -/

section gauge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `σ(v,w)`: `1` on the diagonal, `a_w` off it. -/
def rdn_ss_Sig (a : V → ℝ) (v w : V) : ℝ := if v = w then 1 else a w

/-- `τ(v,z)`: `a_v^{-1/2}` on the diagonal, `a_z^{1/2}` off it. -/
def rdn_ss_Tau (a : V → ℝ) (v z : V) : ℝ := if v = z then 1 / Real.sqrt (a v) else Real.sqrt (a z)

variable {a : V → ℝ} {Λ : ℝ}

theorem rdn_ss_Sig_nonneg (ha : ∀ v, 0 < a v) (v w : V) : 0 ≤ rdn_ss_Sig a v w := by
  unfold rdn_ss_Sig; split_ifs
  · exact zero_le_one
  · exact (ha w).le

theorem rdn_ss_Tau_nonneg (v z : V) : 0 ≤ rdn_ss_Tau a v z := by
  unfold rdn_ss_Tau; split_ifs <;> positivity

theorem rdn_ss_Sig_off (ha : ∀ v, 0 < a v) (hal : ∀ v, a v ≤ Λ) (hΛ : 1 ≤ Λ) {v w w' : V}
    (hww : w ≠ w') : rdn_ss_Sig a v w * a w' ≤ Λ ^ 2 * rdn_ss_Sig a v w' := by
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have h0 := (ha w).le
  have h0' := (ha w').le
  unfold rdn_ss_Sig
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) hww
  · rw [one_mul]; nlinarith
  · rw [mul_one]
    calc a w * a w' ≤ Λ * Λ := mul_le_mul (hal w) (hal w') h0' (by linarith)
      _ = Λ ^ 2 := by ring
  · have : a w ≤ Λ ^ 2 := (hal w).trans (by nlinarith)
    nlinarith

theorem rdn_ss_Sig_R_off (ha : ∀ v, 0 < a v) (hal : ∀ v, a v ≤ Λ) (hΛ : 1 ≤ Λ) {v w z : V}
    (hwz : w ≠ z) : rdn_ss_Sig a v w * Real.sqrt (a z) ≤ Λ ^ 2 * rdn_ss_Tau a v z := by
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hs0 := Real.sqrt_nonneg (a z)
  unfold rdn_ss_Sig rdn_ss_Tau
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) hwz
  · rw [one_mul]; nlinarith
  · -- `v ≠ w`, `v = z`: `a_w a_v ≤ λ'²`
    subst h2
    have hsv : 0 < Real.sqrt (a v) := Real.sqrt_pos.mpr (ha v)
    rw [mul_one_div, le_div_iff₀ hsv, mul_assoc, Real.mul_self_sqrt (ha v).le]
    calc a w * a v ≤ Λ * Λ := mul_le_mul (hal w) (hal v) (ha v).le (by linarith)
      _ = Λ ^ 2 := by ring
  · have : a w ≤ Λ ^ 2 := (hal w).trans (by nlinarith)
    exact mul_le_mul_of_nonneg_right this hs0

theorem rdn_ss_Sig_R_diag (ha : ∀ v, 0 < a v) (v z : V) :
    rdn_ss_Sig a v z * (1 / Real.sqrt (a z)) ≤ rdn_ss_Tau a v z := by
  unfold rdn_ss_Sig rdn_ss_Tau
  split_ifs with h
  · subst h; rw [one_mul]
  · have hs : 0 < Real.sqrt (a z) := Real.sqrt_pos.mpr (ha z)
    rw [mul_one_div, div_le_iff₀ hs, Real.mul_self_sqrt (ha z).le]

theorem rdn_ss_Tau_pair (ha : ∀ v, 0 < a v) (hal : ∀ v, a v ≤ Λ) (hΛ : 1 ≤ Λ) {v x : V}
    (hvx : v ≠ x) (z : V) : rdn_ss_Tau a v z * rdn_ss_Tau a x z ≤ Λ := by
  unfold rdn_ss_Tau
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hvx
  · subst h1
    have hs : 0 < Real.sqrt (a v) := Real.sqrt_pos.mpr (ha v)
    rw [one_div_mul_eq_div, div_self hs.ne']; exact hΛ
  · subst h2
    have hs : 0 < Real.sqrt (a x) := Real.sqrt_pos.mpr (ha x)
    rw [mul_one_div, div_self hs.ne']; exact hΛ
  · rw [Real.mul_self_sqrt (ha z).le]; exact hal z

/-- **One multiplication step** of the gauged domination: if `|P| ≤ σ ⊙ Q` and the factor `X` maps
`σ` to `ρ` with majorant `Y`, then `|PX| ≤ ρ ⊙ (QY)`. -/
theorem rdn_ss_step {P Q X Y : Matrix V V ℝ} {σ ρ : V → V → ℝ} (hQ : ∀ v w, 0 ≤ Q v w)
    (hP : ∀ v w, |P v w| ≤ σ v w * Q v w)
    (hXY : ∀ v w w', σ v w * |X w w'| ≤ ρ v w' * Y w w') (v w' : V) :
    |(P * X) v w'| ≤ ρ v w' * (Q * Y) v w' := by
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [abs_mul]
  calc |P v w| * |X w w'| ≤ σ v w * Q v w * |X w w'| :=
        mul_le_mul_of_nonneg_right (hP v w) (abs_nonneg _)
    _ = Q v w * (σ v w * |X w w'|) := by ring
    _ ≤ Q v w * (ρ v w' * Y w w') := mul_le_mul_of_nonneg_left (hXY v w w') (hQ v w)
    _ = ρ v w' * (Q v w * Y w w') := by ring

/-- The factor `I + εA` maps `σ` to `σ`, with majorant `I + ε C_B P` (diagonal: `|A(w,w)| ≤ c₁P`;
off it: `|A(w,w')| ≤ c₂ a_{w'} P`). -/
theorem rdn_ss_dom_B (ha : ∀ v, 0 < a v) (hal : ∀ v, a v ≤ Λ) (hΛ : 1 ≤ Λ) {ε c₁ c₂ CB : ℝ}
    (hε : 0 ≤ ε) (hc₁ : c₁ ≤ CB) (hc₂ : c₂ * Λ ^ 2 ≤ CB) (hc₂0 : 0 ≤ c₂) {X Pt : Matrix V V ℝ}
    (hPt : ∀ w w', 0 ≤ Pt w w')
    (hX : ∀ w w', |X w w'| ≤ (if w = w' then c₁ else c₂ * a w') * Pt w w') (v w w' : V) :
    rdn_ss_Sig a v w * |(1 + ε • X) w w'| ≤ rdn_ss_Sig a v w' * (1 + ε • (CB • Pt)) w w' := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hww : w = w'
  · subst hww
    rw [Matrix.one_apply_eq]
    have h1 := hX w w
    rw [if_pos rfl] at h1
    apply mul_le_mul_of_nonneg_left _ (rdn_ss_Sig_nonneg ha v w)
    calc |1 + ε * X w w| ≤ 1 + ε * |X w w| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul, abs_of_nonneg hε]
      _ ≤ 1 + ε * (CB * Pt w w) := by
          have : |X w w| ≤ CB * Pt w w :=
            h1.trans (mul_le_mul_of_nonneg_right hc₁ (hPt w w))
          linarith [mul_le_mul_of_nonneg_left this hε]
  · rw [Matrix.one_apply_ne hww, zero_add, zero_add, abs_mul, abs_of_nonneg hε]
    have h1 := hX w w'
    rw [if_neg hww] at h1
    have hs := rdn_ss_Sig_off ha hal hΛ (v := v) hww
    have hP0 := hPt w w'
    calc rdn_ss_Sig a v w * (ε * |X w w'|) ≤ rdn_ss_Sig a v w * (ε * (c₂ * a w' * Pt w w')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hε) (rdn_ss_Sig_nonneg ha v w)
      _ = ε * c₂ * Pt w w' * (rdn_ss_Sig a v w * a w') := by ring
      _ ≤ ε * c₂ * Pt w w' * (Λ ^ 2 * rdn_ss_Sig a v w') :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = rdn_ss_Sig a v w' * (ε * ((c₂ * Λ ^ 2) * Pt w w')) := by ring
      _ ≤ rdn_ss_Sig a v w' * (ε * (CB * Pt w w')) := by
          apply mul_le_mul_of_nonneg_left _ (rdn_ss_Sig_nonneg ha v w')
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₂ hP0) hε

/-- The main piece `R^s` maps `σ` to `τ`, with majorant `C_R P`. -/
theorem rdn_ss_dom_R (ha : ∀ v, 0 < a v) (hal : ∀ v, a v ≤ Λ) (hΛ : 1 ≤ Λ) {c₃ CR : ℝ}
    (hCR : 1 ≤ CR) (hc₃ : c₃ * Λ ^ 2 ≤ CR) (hc₃0 : 0 ≤ c₃) {R Pt : Matrix V V ℝ}
    (hPt : ∀ w w', 0 ≤ Pt w w')
    (hR : ∀ w z, |R w z| ≤ (if w = z then 1 / Real.sqrt (a z) else c₃ * Real.sqrt (a z)) *
      Pt w z) (v w z : V) :
    rdn_ss_Sig a v w * |R w z| ≤ rdn_ss_Tau a v z * (CR • Pt) w z := by
  rw [Matrix.smul_apply, smul_eq_mul]
  have hP0 := hPt w z
  have hτ0 := rdn_ss_Tau_nonneg (a := a) v z
  by_cases hwz : w = z
  · subst hwz
    have h1 := hR w w
    rw [if_pos rfl] at h1
    calc rdn_ss_Sig a v w * |R w w| ≤ rdn_ss_Sig a v w * (1 / Real.sqrt (a w) * Pt w w) :=
          mul_le_mul_of_nonneg_left h1 (rdn_ss_Sig_nonneg ha v w)
      _ = rdn_ss_Sig a v w * (1 / Real.sqrt (a w)) * Pt w w := by ring
      _ ≤ rdn_ss_Tau a v w * Pt w w :=
          mul_le_mul_of_nonneg_right (rdn_ss_Sig_R_diag ha v w) hP0
      _ ≤ rdn_ss_Tau a v w * (CR * Pt w w) := by
          apply mul_le_mul_of_nonneg_left _ hτ0; nlinarith
  · have h1 := hR w z
    rw [if_neg hwz] at h1
    have hs := rdn_ss_Sig_R_off ha hal hΛ (v := v) hwz
    calc rdn_ss_Sig a v w * |R w z| ≤ rdn_ss_Sig a v w * (c₃ * Real.sqrt (a z) * Pt w z) :=
          mul_le_mul_of_nonneg_left h1 (rdn_ss_Sig_nonneg ha v w)
      _ = c₃ * Pt w z * (rdn_ss_Sig a v w * Real.sqrt (a z)) := by ring
      _ ≤ c₃ * Pt w z * (Λ ^ 2 * rdn_ss_Tau a v z) :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg hc₃0 hP0)
      _ = rdn_ss_Tau a v z * ((c₃ * Λ ^ 2) * Pt w z) := by ring
      _ ≤ rdn_ss_Tau a v z * (CR * Pt w z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₃ hP0) hτ0

end gauge

/-! ## §4. The gauged domination at the model: `|B_r| ≤ σ ⊙ Π_r`, `|B_rR^s_r| ≤ τ ⊙ Π_r C_R P_r` -/

/-- `C_B = C_A + d K λ'²` (diagonal and off-diagonal parts of `A`). -/
def rdn_ss_CB (d : ℕ) : ℝ := rdCA d + (d : ℝ) * rdn_ss_Kv d * rdn_ss_Lam d ^ 2

/-- `C_R = 1 + d √K λ'²`. -/
def rdn_ss_CR (d : ℕ) : ℝ := 1 + (d : ℝ) * Real.sqrt (rdn_ss_Kv d) * rdn_ss_Lam d ^ 2

theorem rdn_ss_CB_pos (d : ℕ) : 0 < rdn_ss_CB d := by
  unfold rdn_ss_CB
  have h1 := one_le_rdCA d
  have : 0 ≤ (d : ℝ) * rdn_ss_Kv d * rdn_ss_Lam d ^ 2 := by
    have := rdn_ss_one_le_Kv d; positivity
  linarith

theorem rdn_ss_one_le_CR (d : ℕ) : 1 ≤ rdn_ss_CR d := by
  unfold rdn_ss_CR
  have : 0 ≤ (d : ℝ) * Real.sqrt (rdn_ss_Kv d) * rdn_ss_Lam d ^ 2 := by positivity
  linarith

section model

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The majorant `Π_r` of `B_r`: the discrete ordered product of `I + ε C_B P_{r'}`. -/
def rdn_ss_Pi (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) (r : List (Finset V)) : Matrix V V ℝ :=
  rdB (rdM G T b δ j) (fun r' => rdn_ss_CB d • rdn_ss_Pt G T b α δ d j r') r

theorem rdn_ss_rdA_pos (hb : ∀ v, 0 ≤ b v) (hbT : ∀ x ∈ T, 0 < b x) (v : V) : 0 < rdA T b v := by
  unfold rdA; split_ifs with h
  · exact hbT v h
  · exact one_pos

theorem rdn_ss_rdB_nonneg (M : SCClock.ClockData V) (hε : 0 ≤ M.ε)
    (At : List (Finset V) → Matrix V V ℝ) (hAt : ∀ r x y, 0 ≤ At r x y) :
    ∀ r v w, 0 ≤ rdB M At r v w := by
  intro r
  induction r with
  | nil => intro v w; simp only [rdB]; rw [Matrix.one_apply]; split_ifs <;> norm_num
  | cons N r ih =>
    intro v w
    simp only [rdB]
    rw [Matrix.mul_apply]
    refine sum_nonneg fun y _ => mul_nonneg (ih v y) ?_
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := mul_nonneg hε (hAt r y w)
    rw [Matrix.one_apply]; split_ifs <;> linarith

theorem rdn_ss_Pi_nonneg {α : ℝ} {d j : ℕ} (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (r : List (Finset V))
    (v w : V) : 0 ≤ rdn_ss_Pi G T b α δ d j r v w :=
  rdn_ss_rdB_nonneg _ (rdM_valid hb hδ j).eps_nonneg _
    (fun r x y => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (rdn_ss_CB_pos d).le (rdn_ss_Pt_nonneg hb r x y)) r v w

/-- **`|B_r| ≤ σ ⊙ Π_r`** (clocks.md (C12) "Write `B̃_t` for its absolute majorant with the entries
in (C10) replaced by the above positive path sums and a fixed sufficiently large factor per
piece"), with the activity factor `a_w` of the last piece entering `w` kept in `σ`. -/
theorem rdn_ss_B_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) :
    ∀ (r : List (Finset V)) (v w : V),
      |rdBm G T b α δ j r v w| ≤ rdn_ss_Sig (rdA T b) v w * rdn_ss_Pi G T b α δ d j r v w := by
  have ha : ∀ v, 0 < rdA T b v := rdn_ss_rdA_pos (fun v => (hb v).1) hbT
  have hal : ∀ v, rdA T b v ≤ rdn_ss_Lam d := fun v => rd_amax (fun w => (hb w).2) v
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  intro r
  induction r with
  | nil =>
    intro v w
    simp only [rdBm, rdn_ss_Pi, rdB]
    rw [Matrix.one_apply]
    unfold rdn_ss_Sig
    split_ifs <;> simp
  | cons N r ih =>
    intro v w
    change |(rdBm G T b α δ j r * (1 + (rdM G T b δ j).ε •
        rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r)) v w| ≤
      rdn_ss_Sig (rdA T b) v w * (rdn_ss_Pi G T b α δ d j r * (1 + (rdM G T b δ j).ε •
        (rdn_ss_CB d • rdn_ss_Pt G T b α δ d j r))) v w
    refine rdn_ss_step (fun v w => rdn_ss_Pi_nonneg (fun v => (hb v).1) hδ r v w) ih ?_ v w
    intro v' w₁ w₂
    refine rdn_ss_dom_B ha hal (rdn_ss_one_le_Lam d) hM.eps_nonneg (c₁ := rdCA d)
      (c₂ := (d : ℝ) * rdn_ss_Kv d) ?_ ?_ ?_ (fun x y => rdn_ss_Pt_nonneg (fun v => (hb v).1) r x y)
      (fun x y => rdn_ss_A_le hd hdeg hb hδ α j r x y) v' w₁ w₂
    · unfold rdn_ss_CB
      have : 0 ≤ (d : ℝ) * rdn_ss_Kv d * rdn_ss_Lam d ^ 2 := by
        have := rdn_ss_one_le_Kv d; positivity
      linarith
    · unfold rdn_ss_CB
      have := one_le_rdCA d
      linarith
    · have := rdn_ss_one_le_Kv d; positivity

/-- **`|B_rR^s_r| ≤ τ ⊙ (Π_r C_R P_r)`**. -/
theorem rdn_ss_BR_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ)
    (r : List (Finset V)) (v z : V) :
    |(rdBm G T b α δ j r * rdRs (rdM G T b δ j) (rdOrd G) α δ j r) v z| ≤
      rdn_ss_Tau (rdA T b) v z *
        (rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r)) v z := by
  have ha : ∀ v, 0 < rdA T b v := rdn_ss_rdA_pos (fun v => (hb v).1) hbT
  have hal : ∀ v, rdA T b v ≤ rdn_ss_Lam d := fun v => rd_amax (fun w => (hb w).2) v
  refine rdn_ss_step (fun v w => rdn_ss_Pi_nonneg (fun v => (hb v).1) hδ r v w)
    (rdn_ss_B_le hd hdeg hb hbT hδ α j r) ?_ v z
  intro v' w z'
  refine rdn_ss_dom_R ha hal (rdn_ss_one_le_Lam d) (rdn_ss_one_le_CR d)
    (c₃ := (d : ℝ) * Real.sqrt (rdn_ss_Kv d)) ?_ (by positivity)
    (fun x y => rdn_ss_Pt_nonneg (fun v => (hb v).1) r x y) (fun x y => ?_) v' w z'
  · unfold rdn_ss_CR; linarith
  · have h := rdn_ss_Rs_le (T := T) hd hdeg hb hδ α j r x y
    have hK0 : 0 ≤ rdn_ss_Kv d := le_trans zero_le_one (rdn_ss_one_le_Kv d)
    refine h.trans (le_of_eq ?_)
    congr 1
    split_ifs
    · rfl
    · rw [Real.sqrt_mul hK0, ← mul_assoc]; rfl

end model

/-! ## §5. The pair entry of the short–short integrand -/

section pair

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem rdn_ss_mat_identity (X Y : Matrix V V ℝ) : X * (Y * Yᵀ) * Xᵀ = (X * Y) * (X * Y)ᵀ := by
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- **Off-diagonal entries of `(B_rR^s_r)(B_rR^s_r)ᵀ`**: for `v ≠ x`,
`|Σ_z (BR^s)(v,z)(BR^s)(x,z)| ≤ λ' Σ_z Q(v,z)Q(x,z)` with `Q = Π_r C_R P_r` (the negative
activity powers of (C10) cancel, `rdn_ss_Tau_pair`). -/
theorem rdn_ss_pair_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ)
    (r : List (Finset V)) {v x : V} (hvx : v ≠ x) :
    |(rdBm G T b α δ j r * (rdRs (rdM G T b δ j) (rdOrd G) α δ j r *
        (rdRs (rdM G T b δ j) (rdOrd G) α δ j r)ᵀ) * (rdBm G T b α δ j r)ᵀ) v x| ≤
      rdn_ss_Lam d * ∑ z, (rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r)) v z *
        (rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r)) x z := by
  have ha : ∀ v, 0 < rdA T b v := rdn_ss_rdA_pos (fun v => (hb v).1) hbT
  have hal : ∀ v, rdA T b v ≤ rdn_ss_Lam d := fun v => rd_amax (fun w => (hb w).2) v
  set Q := rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r)
  have hQ : ∀ v z, 0 ≤ Q v z := by
    intro v z
    simp only [Q]
    rw [Matrix.mul_apply]
    refine sum_nonneg fun y _ => mul_nonneg (rdn_ss_Pi_nonneg (fun v => (hb v).1) hδ r v y) ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (le_trans zero_le_one (rdn_ss_one_le_CR d))
      (rdn_ss_Pt_nonneg (fun v => (hb v).1) r y z)
  rw [rdn_ss_mat_identity, Matrix.mul_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [Matrix.transpose_apply, abs_mul]
  have h1 := rdn_ss_BR_le hd hdeg hb hbT hδ α j r v z
  have h2 := rdn_ss_BR_le hd hdeg hb hbT hδ α j r x z
  have hτ := rdn_ss_Tau_pair ha hal (rdn_ss_one_le_Lam d) hvx z
  calc |(rdBm G T b α δ j r * rdRs (rdM G T b δ j) (rdOrd G) α δ j r) v z| *
        |(rdBm G T b α δ j r * rdRs (rdM G T b δ j) (rdOrd G) α δ j r) x z|
      ≤ (rdn_ss_Tau (rdA T b) v z * Q v z) * (rdn_ss_Tau (rdA T b) x z * Q x z) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (rdn_ss_Tau_nonneg v z) (hQ v z))
    _ = (rdn_ss_Tau (rdA T b) v z * rdn_ss_Tau (rdA T b) x z) * (Q v z * Q x z) := by ring
    _ ≤ rdn_ss_Lam d * (Q v z * Q x z) :=
        mul_le_mul_of_nonneg_right hτ (mul_nonneg (hQ v z) (hQ x z))

end pair

/-! ## §6. Expansion of the majorants into chains of pieces (clocks.md §5 "For the rest expand
both prefix series") -/

section expand

theorem rdn_ss_list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ l ∈ range n, f l
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, rdn_ss_list_range_sum f n,
      Finset.sum_range_succ]
    simp

theorem rdn_ss_list_flatMap_sum {α β M : Type*} [AddCommMonoid M] (g : α → List β) (f : β → M) :
    ∀ E : List α, ((E.flatMap g).map f).sum = (E.map (fun a => ((g a).map f).sum)).sum
  | [] => by simp
  | a :: E => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, rdn_ss_list_flatMap_sum g f E,
      List.map_cons, List.sum_cons]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rdn_ss_chainK_append (d : ℕ) (L : List (DescCfg V × ℕ)) (q : DescCfg V × ℕ) :
    rdChainK G d (L ++ [q]) = rdChainK G d L * rdIntRowT G d q.1 q.2 := by
  unfold rdChainK
  rw [List.map_append, List.prod_append]
  simp

/-- A weighted list of chains as a matrix: `Σ_p w_p K_{L_p}`. -/
def rdn_ss_Mat (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (E : List (ℝ × List (DescCfg V × ℕ))) : Matrix V V ℝ :=
  (E.map (fun p => p.1 • rdChainK G d p.2)).sum

/-- Its mass under a length weight `φ`: `Σ_p w_p ∏_{q ∈ L_p} φ(l_q)`. -/
def rdn_ss_Mass (φ : ℕ → ℝ) (E : List (ℝ × List (DescCfg V × ℕ))) : ℝ :=
  (E.map (fun p => p.1 * (p.2.map (fun q => φ q.2)).prod)).sum

/-- Appending one more factor `Σ_{l<n} c IW_l^κ` on the right of each chain of `E`. -/
def rdn_ss_App (c : ℝ) (κ : DescCfg V) (n : ℕ) (E : List (ℝ × List (DescCfg V × ℕ))) :
    List (ℝ × List (DescCfg V × ℕ)) :=
  E.flatMap (fun p => (List.range n).map (fun l => (c * p.1, p.2 ++ [(κ, l)])))

theorem rdn_ss_mat_app (d : ℕ) (c : ℝ) (κ : DescCfg V) (n : ℕ)
    (E : List (ℝ × List (DescCfg V × ℕ))) :
    rdn_ss_Mat G d (rdn_ss_App c κ n E) =
      rdn_ss_Mat G d E * (c • ∑ l ∈ range n, rdIntRowT G d κ l) := by
  unfold rdn_ss_Mat rdn_ss_App
  rw [rdn_ss_list_flatMap_sum, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, rdn_ss_list_range_sum]
  simp only [Function.comp_def, rdn_ss_chainK_append]
  rw [Matrix.mul_smul, Matrix.mul_sum, Finset.smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, smul_smul]

theorem rdn_ss_mass_app (φ : ℕ → ℝ) (c : ℝ) (κ : DescCfg V) (n : ℕ)
    (E : List (ℝ × List (DescCfg V × ℕ))) :
    rdn_ss_Mass φ (rdn_ss_App c κ n E) = rdn_ss_Mass φ E * (c * ∑ l ∈ range n, φ l) := by
  unfold rdn_ss_Mass rdn_ss_App
  rw [rdn_ss_list_flatMap_sum, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, rdn_ss_list_range_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [Function.comp_def, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  ring

theorem rdn_ss_mem_app {c : ℝ} {κ : DescCfg V} {n : ℕ} {E : List (ℝ × List (DescCfg V × ℕ))}
    {p : ℝ × List (DescCfg V × ℕ)} (hp : p ∈ rdn_ss_App c κ n E) :
    ∃ p' ∈ E, ∃ l < n, p = (c * p'.1, p'.2 ++ [(κ, l)]) := by
  unfold rdn_ss_App at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨p', hp', hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨l, hl, rfl⟩ := hp
  exact ⟨p', hp', l, List.mem_range.mp hl, rfl⟩

end expand

/-! ### The prefix expansion of the record -/

section prefixexp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The expansion of `Π_r`**: weighted chains of pieces `(κ_{r'}, l)`, one optional piece per
past step `r'` (oldest first). -/
def rdn_ss_E (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) : List (Finset V) → List (ℝ × List (DescCfg V × ℕ))
  | [] => [(1, [])]
  | _ :: r => rdn_ss_E G T b α δ d j r ++
      rdn_ss_App ((rdM G T b δ j).ε * rdn_ss_CB d) (rdKappa G T b δ j (rdOrd G) r)
        (cutL α δ (j + 1) r.length + 1) (rdn_ss_E G T b α δ d j r)

/-- **The expansion of one arm `Π_r C_R P_r`**: the prefix chains followed by the main piece. -/
def rdn_ss_Arm (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ)
    (d j : ℕ) (r : List (Finset V)) : List (ℝ × List (DescCfg V × ℕ)) :=
  rdn_ss_App (rdn_ss_CR d) (rdKappa G T b δ j (rdOrd G) r) (cutL α δ (j + 1) r.length + 1)
    (rdn_ss_E G T b α δ d j r)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem rdn_ss_Pi_eq {α : ℝ} {d j : ℕ} :
    ∀ r : List (Finset V), rdn_ss_Pi G T b α δ d j r = rdn_ss_Mat G d (rdn_ss_E G T b α δ d j r)
  | [] => by
    simp [rdn_ss_Pi, rdB, rdn_ss_E, rdn_ss_Mat, rdChainK]
  | N :: r => by
    have ih := rdn_ss_Pi_eq (α := α) (d := d) (j := j) r
    change rdn_ss_Pi G T b α δ d j r * (1 + (rdM G T b δ j).ε • (rdn_ss_CB d • rdn_ss_Pt G T b α δ d j r)) =
      rdn_ss_Mat G d (rdn_ss_E G T b α δ d j r ++
        rdn_ss_App ((rdM G T b δ j).ε * rdn_ss_CB d) (rdKappa G T b δ j (rdOrd G) r)
          (cutL α δ (j + 1) r.length + 1) (rdn_ss_E G T b α δ d j r))
    rw [ih]
    have hsplit : ∀ E E' : List (ℝ × List (DescCfg V × ℕ)),
        rdn_ss_Mat G d (E ++ E') = rdn_ss_Mat G d E + rdn_ss_Mat G d E' := by
      intro E E'; unfold rdn_ss_Mat; rw [List.map_append, List.sum_append]
    rw [hsplit, rdn_ss_mat_app, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_smul, smul_smul]
    rfl

theorem rdn_ss_Arm_eq {α : ℝ} {d j : ℕ} (r : List (Finset V)) :
    rdn_ss_Pi G T b α δ d j r * (rdn_ss_CR d • rdn_ss_Pt G T b α δ d j r) =
      rdn_ss_Mat G d (rdn_ss_Arm G T b α δ d j r) := by
  rw [rdn_ss_Pi_eq, rdn_ss_Arm, rdn_ss_mat_app]
  rfl

theorem rdn_ss_mass_E {α : ℝ} {d j : ℕ} (φ : ℕ → ℝ) :
    ∀ r : List (Finset V), rdn_ss_Mass φ (rdn_ss_E G T b α δ d j r) =
      ∏ i ∈ range r.length, (1 + (rdM G T b δ j).ε * rdn_ss_CB d *
        ∑ l ∈ range (cutL α δ (j + 1) i + 1), φ l)
  | [] => by simp [rdn_ss_E, rdn_ss_Mass]
  | N :: r => by
    have ih := rdn_ss_mass_E (α := α) (d := d) (j := j) φ r
    have hsplit : ∀ E E' : List (ℝ × List (DescCfg V × ℕ)),
        rdn_ss_Mass φ (E ++ E') = rdn_ss_Mass φ E + rdn_ss_Mass φ E' := by
      intro E E'; unfold rdn_ss_Mass; rw [List.map_append, List.sum_append]
    change rdn_ss_Mass φ (rdn_ss_E G T b α δ d j r ++
        rdn_ss_App ((rdM G T b δ j).ε * rdn_ss_CB d) (rdKappa G T b δ j (rdOrd G) r)
          (cutL α δ (j + 1) r.length + 1) (rdn_ss_E G T b α δ d j r)) = _
    rw [hsplit, rdn_ss_mass_app, ih, List.length_cons, Finset.prod_range_succ]
    ring

theorem rdn_ss_mass_Arm {α : ℝ} {d j : ℕ} (φ : ℕ → ℝ) (r : List (Finset V)) :
    rdn_ss_Mass φ (rdn_ss_Arm G T b α δ d j r) =
      rdn_ss_Mass φ (rdn_ss_E G T b α δ d j r) *
        (rdn_ss_CR d * ∑ l ∈ range (cutL α δ (j + 1) r.length + 1), φ l) := by
  rw [rdn_ss_Arm, rdn_ss_mass_app]

theorem rdn_ss_pieceOK_kappa {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ)
    (r : List (Finset V)) (l : ℕ) : RdPieceOK G d T (rdKappa G T b δ j (rdOrd G) r, l) := by
  refine ⟨?_, hb, ?_, rdOrd_isSlotOrder G⟩
  · intro y hy
    exact (SCClock.ClockData.mem_avail.mp hy).1
  · have hε1 := (rd_eps_facts hδ j).2.2.2
    have hε0 := (rd_eps_facts hδ j).2.1
    have := (SCClock.gridT_bounds hε1 r.length).1
    change 0 ≤ SCClock.gridT (rdM G T b δ j).ε r.length
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) hε0) this

theorem rdn_ss_E_props {α : ℝ} {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j : ℕ) :
    ∀ r : List (Finset V), ∀ p ∈ rdn_ss_E G T b α δ d j r,
      0 ≤ p.1 ∧ ∀ q ∈ p.2, RdPieceOK G d T q
  | [] => by
    intro p hp
    simp only [rdn_ss_E, List.mem_singleton] at hp
    subst hp
    exact ⟨zero_le_one, fun q hq => by simp at hq⟩
  | N :: r => by
    intro p hp
    have ih := rdn_ss_E_props (α := α) hb hδ j r
    change p ∈ rdn_ss_E G T b α δ d j r ++
        rdn_ss_App ((rdM G T b δ j).ε * rdn_ss_CB d) (rdKappa G T b δ j (rdOrd G) r)
          (cutL α δ (j + 1) r.length + 1) (rdn_ss_E G T b α δ d j r) at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨p', hp', l, -, rfl⟩ := rdn_ss_mem_app hp
      have hε := (rdM_valid (G := G) (T := T) (fun v => (hb v).1) hδ j).eps_nonneg
      refine ⟨mul_nonneg (mul_nonneg hε (rdn_ss_CB_pos d).le) (ih p' hp').1, fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact (ih p' hp').2 q hq
      · rw [List.mem_singleton] at hq; subst hq
        exact rdn_ss_pieceOK_kappa (G := G) hb hδ j r l

theorem rdn_ss_Arm_props {α : ℝ} {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ)
    (j : ℕ) (r : List (Finset V)) :
    ∀ p ∈ rdn_ss_Arm G T b α δ d j r, 0 ≤ p.1 ∧ ∀ q ∈ p.2, RdPieceOK G d T q := by
  intro p hp
  obtain ⟨p', hp', l, -, rfl⟩ := rdn_ss_mem_app hp
  have h := rdn_ss_E_props (G := G) (α := α) hb hδ j r p' hp'
  refine ⟨mul_nonneg (le_trans zero_le_one (rdn_ss_one_le_CR d)) h.1, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact h.2 q hq
  · rw [List.mem_singleton] at hq; subst hq
    exact rdn_ss_pieceOK_kappa (G := G) hb hδ j r l

end prefixexp

/-! ## §7. One matched pair of chains (clocks.md (C15) "Use Hölder with `p_*, p'`" through the
helper `RdChainStmt`, then the dyadic Green sum of the target) -/

section chainpair

/-- **Interpolation.** From `m^p ≤ Y` and `m^p ≤ YΓ` (`1 < p < 2`, `Y ≥ 1`) follows `m ≤ Y √Γ`
(`m² = m^p m^{2−p}` and `m^{2−p} ≤ Y^{(2−p)/p} ≤ Y`). -/
theorem rdn_ss_interp {m p Y Γ : ℝ} (hm : 0 ≤ m) (hp1 : 1 < p) (hp2 : p < 2) (hY : 1 ≤ Y)
    (hΓ : 0 ≤ Γ) (h1 : m ^ p ≤ Y) (h2 : m ^ p ≤ Y * Γ) : m ≤ Y * Real.sqrt Γ := by
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  rcases hm.eq_or_lt with h | hpos
  · rw [← h]; exact mul_nonneg hY0 (Real.sqrt_nonneg _)
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hmp0 : 0 ≤ m ^ p := Real.rpow_nonneg hm p
  have hsplit : m ^ (2 : ℝ) = m ^ p * (m ^ p) ^ ((2 - p) / p) := by
    rw [← Real.rpow_mul hm, ← Real.rpow_add hpos]
    congr 1
    field_simp
    ring
  have hq0 : 0 ≤ (2 - p) / p := div_nonneg (by linarith) hp0.le
  have hq1 : (2 - p) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have hb : (m ^ p) ^ ((2 - p) / p) ≤ Y :=
    (Real.rpow_le_rpow hmp0 h1 hq0).trans (Real.rpow_le_self_of_one_le hY hq1)
  have hsq : m ^ 2 ≤ Y ^ 2 * Γ := by
    rw [← Real.rpow_two, hsplit]
    calc m ^ p * (m ^ p) ^ ((2 - p) / p) ≤ (Y * Γ) * Y :=
          mul_le_mul h2 hb (Real.rpow_nonneg hmp0 _) (mul_nonneg hY0 hΓ)
      _ = Y ^ 2 * Γ := by ring
  calc m ≤ Real.sqrt (Y ^ 2 * Γ) := Real.le_sqrt_of_sq_le hsq
    _ = Y * Real.sqrt Γ := by rw [Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY0]

theorem rdn_ss_one_le_prod : ∀ L : List ℝ, (∀ y ∈ L, 1 ≤ y) → 1 ≤ L.prod
  | [], _ => by simp
  | y :: L, h => by
    rw [List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h y List.mem_cons_self)
      (rdn_ss_one_le_prod L fun z hz => h z (List.mem_cons_of_mem y hz))

theorem rdn_ss_prod_map_pow {α : Type*} (f : α → ℝ) (n : ℕ) :
    ∀ L : List α, (L.map (fun q => f q ^ n)).prod = (L.map f).prod ^ n
  | [] => by simp
  | q :: L => by
    rw [List.map_cons, List.prod_cons, rdn_ss_prod_map_pow f n L, List.map_cons, List.prod_cons,
      mul_pow]

theorem rdn_ss_len_le_prod {V : Type*} :
    ∀ L : List (DescCfg V × ℕ),
      (((L.map Prod.snd).sum : ℕ) : ℝ) + 1 ≤ (L.map (fun q => (q.2 : ℝ) + 1)).prod
  | [] => by simp
  | q :: L => by
    have ih := rdn_ss_len_le_prod L
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, Nat.cast_add]
    have h0 : (0 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (((L.map Prod.snd).sum : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ (q.2 : ℝ) + 1)
    nlinarith

variable {V : Type} [Fintype V] [DecidableEq V]

theorem rdn_ss_intRowT_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (κ : DescCfg V)
    (hκ : ∀ v, 0 ≤ κ.b v) (l : ℕ) (x z : V) : 0 ≤ rdIntRowT G d κ l x z := by
  unfold rdIntRowT
  split_ifs
  · exact rd_intRow_nonneg (G := G) hκ κ rfl x l z
  · exact le_rfl

theorem rdn_ss_chainK_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) → ∀ v z, 0 ≤ rdChainK G d L v z
  | [], _ => by
    intro v z; simp only [rdChainK, List.map_nil, List.prod_nil]
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  | q :: L, hL => by
    intro v z
    have ih := rdn_ss_chainK_nonneg G d L (fun q' hq' => hL q' (List.mem_cons_of_mem q hq'))
    have e : rdChainK G d (q :: L) = rdIntRowT G d q.1 q.2 * rdChainK G d L := by
      unfold rdChainK; rw [List.map_cons, List.prod_cons]
    rw [e, Matrix.mul_apply]
    exact sum_nonneg fun y _ => mul_nonneg
      (rdn_ss_intRowT_nonneg G d q.1 (hL q List.mem_cons_self) q.2 v y) (ih y z)

/-- `G_{≤Λ} ≤ 2(Λ+1)` at maximum degree `≤ d+1` (row sums of `G_l` are `≤ (d+1)/d`). -/
theorem rdn_ss_greenLe_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (Λ : ℕ) (v x : V) :
    SCGreen.greenLe G d Λ v x ≤ 2 * ((Λ : ℝ) + 1) := by
  have hsum : SCGreen.greenLe G d Λ v x = ∑ k ∈ range (Λ + 1), Walks.greenLen G d k v x := by
    unfold SCGreen.greenLe Walks.greenLen
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq (range (Λ + 1)) p.1.length]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hdpos]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hk : ∀ k, Walks.greenLen G d k v x ≤ 2 := by
    intro k
    have hnn : ∀ y, 0 ≤ Walks.greenLen G d k v y := fun y =>
      Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    calc Walks.greenLen G d k v x ≤ ∑ y, Walks.greenLen G d k v y :=
          Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
      _ ≤ ((d : ℝ) + 1) / d := SCTransport.v0b_rowSum G hd hdeg k v
      _ ≤ 2 := h2
  rw [hsum]
  calc ∑ k ∈ range (Λ + 1), Walks.greenLen G d k v x ≤ ∑ k ∈ range (Λ + 1), (2 : ℝ) :=
        sum_le_sum fun k _ => hk k
    _ = 2 * ((Λ : ℝ) + 1) := by rw [sum_const, card_range]; ring

/-- `G^H_{≤Λ}(v,x) ≤ (Λ+1)^8 Σ_{k ≤ |V|} 2^{-8k} G^H_{≤10·2^k}(v,x)` (the dyadic scale `2^k ≤ Λ+1`
with `Λ ≤ 10·2^k`, or `k = |V|` beyond which nothing is cut). -/
theorem rdn_ss_green_le_Gamma (H : SimpleGraph V) [DecidableRel H.Adj] (d Λ : ℕ) (v x : V) :
    SCGreen.greenLe H d Λ v x ≤ ((Λ : ℝ) + 1) ^ 8 *
      ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        SCGreen.greenLe H d (10 * 2 ^ k) v x := by
  obtain ⟨Q, hQV, hG, hQΛ⟩ : ∃ Q, Q ≤ Fintype.card V ∧
      SCGreen.greenLe H d Λ v x ≤ SCGreen.greenLe H d (10 * 2 ^ Q) v x ∧
      ((2 : ℝ) ^ Q) ≤ (Λ : ℝ) + 1 := by
    have hpowΛ : ((2 : ℝ) ^ Nat.log 2 Λ) ≤ (Λ : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos Λ with h0 | hpos
      · subst h0; simp
      · have := Nat.pow_log_le_self 2 hpos.ne'
        have : ((2 ^ Nat.log 2 Λ : ℕ) : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
    by_cases hlog : Nat.log 2 Λ ≤ Fintype.card V
    · refine ⟨Nat.log 2 Λ, hlog, SCGreen.greenLe_mono H d ?_ v x, hpowΛ⟩
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Λ
      rw [pow_succ] at h1
      omega
    · push Not at hlog
      refine ⟨Fintype.card V, le_rfl, ?_, ?_⟩
      · rw [SCGreen.greenLe_of_card_le H d (h := 10 * 2 ^ Fintype.card V) ?_ v x]
        · exact SCGreen.greenLe_le_greenFn H d Λ v x
        · have := Nat.lt_two_pow_self (n := Fintype.card V)
          omega
      · calc ((2 : ℝ) ^ Fintype.card V) ≤ (2 : ℝ) ^ Nat.log 2 Λ :=
              pow_le_pow_right₀ (by norm_num) hlog.le
          _ ≤ (Λ : ℝ) + 1 := hpowΛ
  have hg0 : ∀ k, 0 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 8 * SCGreen.greenLe H d (10 * 2 ^ k) v x := fun k =>
    mul_nonneg (by positivity) (SCGreen.greenLe_nonneg H d _ v x)
  have hsingle := Finset.single_le_sum (fun k _ => hg0 k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hQV))
  have h2Q : (0 : ℝ) < (2 : ℝ) ^ Q := by positivity
  calc SCGreen.greenLe H d Λ v x ≤ SCGreen.greenLe H d (10 * 2 ^ Q) v x := hG
    _ = ((2 : ℝ) ^ Q) ^ 8 * ((((2 : ℝ) ^ Q)⁻¹) ^ 8 * SCGreen.greenLe H d (10 * 2 ^ Q) v x) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2Q.ne', one_pow, one_mul]
    _ ≤ ((Λ : ℝ) + 1) ^ 8 * ∑ k ∈ range (Fintype.card V + 1),
          (((2 : ℝ) ^ k)⁻¹) ^ 8 * SCGreen.greenLe H d (10 * 2 ^ k) v x :=
        mul_le_mul (pow_le_pow_left₀ h2Q.le hQΛ 8) hsingle (hg0 Q) (by positivity)

/-- `G[T] ≤ H` for `T ⊆ V(H)`. -/
theorem rdn_ss_restr_le_exH {d : ℕ} (P : DirectedProblem V d) (l : List V) {T : Finset V}
    (hT : T ⊆ extV P l) : restr P.GS T ≤ SCForest.exH P l := by
  intro x y h
  have hx := Finset.mem_sdiff.mp (hT h.2.1)
  have hy := Finset.mem_sdiff.mp (hT h.2.2)
  exact ⟨h.1, hx.2, hy.2⟩

/-- The weight `φ(l) = A (l+1)^{10}` of a piece of length `l`, and its product along a chain. -/
def rdn_ss_Phi (A : ℝ) (l : ℕ) : ℝ := A * ((l : ℝ) + 1) ^ 10

/-- **One matched pair of chains.** For chains of admissible pieces inside `T ⊆ V(H)`:
`Σ_z K_{L₁}(v,z) K_{L₂}(x,z) ≤ 2A Φ(L₁) Φ(L₂) (Σ_{k≤|V|} 2^{-8k} G^H_{≤10·2^k}(v,x))^{1/2}`. -/
theorem rdn_ss_chain_pair {d : ℕ} (hd : 1 ≤ d) (H_rdn_chain : RdChainStmt d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (l : List V) (T : Finset V), T ⊆ extV P l →
      ∀ L₁ L₂ : List (DescCfg V × ℕ), (∀ q ∈ L₁ ++ L₂, RdPieceOK P.GS d T q) → ∀ v x : V,
        ∑ z, rdChainK P.GS d L₁ v z * rdChainK P.GS d L₂ x z ≤
          2 * A * (L₁.map (fun q => rdn_ss_Phi A q.2)).prod * (L₂.map (fun q => rdn_ss_Phi A q.2)).prod *
            Real.sqrt (∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
              SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) v x) := by
  obtain ⟨p, C₀, hp1, hp2, hC₀, hch⟩ := H_rdn_chain
  refine ⟨max 1 C₀, le_max_left _ _, ?_⟩
  intro V _ _ P l T hT L₁ L₂ hok v x
  set A := max 1 C₀ with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  set Γ := ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
    SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) v x
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (SCGreen.greenLe_nonneg _ d _ v x)
  set L := L₁ ++ L₂
  set Λ := (L.map Prod.snd).sum
  set m := ∑ z, rdChainK P.GS d L₁ v z * rdChainK P.GS d L₂ x z
  have hbL : ∀ q ∈ L₁ ++ L₂, ∀ v, 0 ≤ q.1.b v := fun q hq v => ((hok q hq).2.1 v).1
  have hm0 : 0 ≤ m := sum_nonneg fun z _ => mul_nonneg
    (rdn_ss_chainK_nonneg P.GS d L₁ (fun q hq => hbL q (List.mem_append_left _ hq)) v z)
    (rdn_ss_chainK_nonneg P.GS d L₂ (fun q hq => hbL q (List.mem_append_right _ hq)) x z)
  have hc := hch V P.GS (fun w => P.GS_degree_le w) T L₁ L₂ hok v x
  set Pi2 := (L.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod
  have hPi2 : 1 ≤ Pi2 := by
    refine rdn_ss_one_le_prod _ fun y hy => ?_
    rw [List.mem_map] at hy; obtain ⟨q, -, rfl⟩ := hy
    have : (1 : ℝ) ≤ (q.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) q.2; linarith
    exact one_le_pow₀ this
  set X := A ^ (L.length + 1) * Pi2
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) hPi2
  have hGT := SCGreen.greenLe_mono_graph (d := d) (rdn_ss_restr_le_exH P l hT) Λ v x
  have hGT0 : 0 ≤ SCGreen.greenLe (restr P.GS T) d Λ v x := SCGreen.greenLe_nonneg _ d _ v x
  have hGH_GS := SCGreen.greenLe_mono_graph (d := d)
    (show SCForest.exH P l ≤ P.GS from fun a c h => h.1) Λ v x
  have hGS := rdn_ss_greenLe_le P.GS hd (fun w => P.GS_degree_le w) Λ v x
  have hGΓ := rdn_ss_green_le_Gamma (SCForest.exH P l) d Λ v x
  have hmX : m ^ p ≤ X * SCGreen.greenLe (SCForest.exH P l) d Λ v x := by
    refine hc.trans ?_
    have hC : C₀ ^ (L.length + 1) ≤ A ^ (L.length + 1) :=
      pow_le_pow_left₀ hC₀ (le_max_right _ _) _
    calc C₀ ^ (L.length + 1) * Pi2 * SCGreen.greenLe (restr P.GS T) d Λ v x
        ≤ A ^ (L.length + 1) * Pi2 * SCGreen.greenLe (restr P.GS T) d Λ v x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by linarith)) hGT0
      _ ≤ X * SCGreen.greenLe (SCForest.exH P l) d Λ v x :=
          mul_le_mul_of_nonneg_left hGT (by linarith)
  have hΛ1 : (1 : ℝ) ≤ (Λ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) Λ; linarith
  set Y := 2 * X * ((Λ : ℝ) + 1) ^ 8
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ ((Λ : ℝ) + 1) ^ 8 := one_le_pow₀ hΛ1
    have : 1 ≤ X * ((Λ : ℝ) + 1) ^ 8 := one_le_mul_of_one_le_of_one_le hX1 this
    simp only [Y]; nlinarith
  have h1 : m ^ p ≤ Y := by
    refine hmX.trans ?_
    calc X * SCGreen.greenLe (SCForest.exH P l) d Λ v x ≤ X * (2 * ((Λ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hGH_GS.trans hGS) (by linarith)
      _ ≤ X * (2 * ((Λ : ℝ) + 1) ^ 8) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : ((Λ : ℝ) + 1) ≤ ((Λ : ℝ) + 1) ^ 8 := le_self_pow₀ hΛ1 (by norm_num)
          linarith
      _ = Y := by simp only [Y]; ring
  have h2 : m ^ p ≤ Y * Γ := by
    refine hmX.trans ?_
    calc X * SCGreen.greenLe (SCForest.exH P l) d Λ v x ≤ X * (((Λ : ℝ) + 1) ^ 8 * Γ) :=
          mul_le_mul_of_nonneg_left hGΓ (by linarith)
      _ ≤ Y * Γ := by
          have : 0 ≤ X * (((Λ : ℝ) + 1) ^ 8 * Γ) :=
            mul_nonneg (by linarith) (mul_nonneg (by positivity) hΓ0)
          have e : Y * Γ = 2 * (X * (((Λ : ℝ) + 1) ^ 8 * Γ)) := by simp only [Y]; ring
          rw [e]; linarith
  have hmY := rdn_ss_interp hm0 hp1 hp2 hY1 hΓ0 h1 h2
  -- `Y ≤ 2A Φ(L₁)Φ(L₂)`
  have hΛprod := rdn_ss_len_le_prod L
  have hY : Y ≤ 2 * A * (L₁.map (fun q => rdn_ss_Phi A q.2)).prod *
      (L₂.map (fun q => rdn_ss_Phi A q.2)).prod := by
    have hPhi : (L₁.map (fun q => rdn_ss_Phi A q.2)).prod * (L₂.map (fun q => rdn_ss_Phi A q.2)).prod =
        A ^ L.length * (L.map (fun q => ((q.2 : ℝ) + 1) ^ 10)).prod := by
      rw [← List.prod_append, ← List.map_append]
      unfold rdn_ss_Phi
      exact rd_prod_map_mul_const A (fun q : DescCfg V × ℕ => ((q.2 : ℝ) + 1) ^ 10) L
    have hP8 : ((Λ : ℝ) + 1) ^ 8 ≤ (L.map (fun q => ((q.2 : ℝ) + 1) ^ 8)).prod := by
      have e : (L.map (fun q => ((q.2 : ℝ) + 1) ^ 8)).prod =
          ((L.map (fun q => (q.2 : ℝ) + 1)).prod) ^ 8 := by
        exact rdn_ss_prod_map_pow _ _ L
      rw [e]
      exact pow_le_pow_left₀ (by linarith) hΛprod 8
    have e10 : (L.map (fun q => ((q.2 : ℝ) + 1) ^ 10)).prod =
        Pi2 * (L.map (fun q => ((q.2 : ℝ) + 1) ^ 8)).prod := by
      simp only [Pi2]
      rw [← List.prod_map_mul]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      ring
    rw [mul_assoc (2 * A), hPhi, e10]
    simp only [Y, X]
    have hPi20 : 0 ≤ Pi2 := by linarith
    calc 2 * (A ^ (L.length + 1) * Pi2) * ((Λ : ℝ) + 1) ^ 8
        = 2 * A * (A ^ L.length * (Pi2 * ((Λ : ℝ) + 1) ^ 8)) := by ring
      _ ≤ 2 * A * (A ^ L.length * (Pi2 * (L.map (fun q => ((q.2 : ℝ) + 1) ^ 8)).prod)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hP8 hPi20
  calc m ≤ Y * Real.sqrt Γ := hmY
    _ ≤ _ := mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg _)

end chainpair

/-! ## §8. Time sums (clocks.md (C16) "`Σ_k ∫ C^k ∏_j (Σ_{l ≤ t_j^{-α}} (1+l)^D) dt ≤
exp(C' ∫_0^δ u^{-α(D+1)} du)`", and "For two short pieces in the integral, time is at most
`b^{-1/α}`" in moment form: `∫_0^δ (Σ_{m ≤ t^{-α}} (1+m)^D)² dt < ∞` for small `α`) -/

section time

/-- `cutL + 1 ≤ 2 u^{-α}` at the grid time `u = (i+1)δ/(j+1) ≤ 1`. -/
theorem rdn_ss_cut_le {α δ : ℝ} (hα : 0 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    ((cutL α δ (j + 1) i : ℕ) : ℝ) + 1 ≤ 2 * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-α) := by
  set u : ℝ := ((i : ℝ) + 1) * (δ / ((j : ℝ) + 1)) with hu
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, ← mul_div_assoc, div_le_one hj]
    have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    nlinarith
  have hupow : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have hcut : cutL α δ (j + 1) i = ⌊u ^ (-α)⌋₊ := by
    unfold cutL; rw [hu, ← mul_div_assoc]; push_cast; rfl
  rw [hcut]
  have := Nat.floor_le (le_trans zero_le_one hupow)
  linarith

theorem rdn_ss_phisum_le (A : ℝ) (hA : 0 ≤ A) (c : ℕ) :
    ∑ l ∈ range (c + 1), rdn_ss_Phi A l ≤ A * ((c : ℝ) + 1) ^ 11 := by
  have hterm : ∀ l ∈ range (c + 1), rdn_ss_Phi A l ≤ A * ((c : ℝ) + 1) ^ 10 := by
    intro l hl
    have hl' : (l : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)
    unfold rdn_ss_Phi
    apply mul_le_mul_of_nonneg_left _ hA
    exact pow_le_pow_left₀ (by positivity) (by linarith) 10
  calc ∑ l ∈ range (c + 1), rdn_ss_Phi A l ≤ ∑ l ∈ range (c + 1), A * ((c : ℝ) + 1) ^ 10 :=
        sum_le_sum hterm
    _ = A * ((c : ℝ) + 1) ^ 11 := by rw [sum_const, card_range]; ring

/-- `Σ_{l ≤ cutL} φ(l) ≤ 2^{11} A u^{-11α}`. -/
theorem rdn_ss_phisum_cut {α δ A : ℝ} (hα : 0 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A)
    {i j : ℕ} (hij : i ≤ j) :
    ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l ≤
      2 ^ 11 * A * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(11 * α)) := by
  set u : ℝ := ((i : ℝ) + 1) * (δ / ((j : ℝ) + 1)) with hu
  have hu0 : 0 < u := by positivity
  refine (rdn_ss_phisum_le A hA _).trans ?_
  have h1 := rdn_ss_cut_le hα hδ0 hδ1 hij
  rw [← hu] at h1
  have h2 : (((cutL α δ (j + 1) i : ℕ) : ℝ) + 1) ^ 11 ≤ (2 * u ^ (-α)) ^ 11 :=
    pow_le_pow_left₀ (by positivity) h1 11
  have e : (2 * u ^ (-α)) ^ 11 = 2 ^ 11 * u ^ (-(11 * α)) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (-α)), ← Real.rpow_mul hu0.le]
    congr 2; push_cast; ring
  rw [e] at h2
  calc A * (((cutL α δ (j + 1) i : ℕ) : ℝ) + 1) ^ 11 ≤ A * (2 ^ 11 * u ^ (-(11 * α))) :=
        mul_le_mul_of_nonneg_left h2 hA
    _ = 2 ^ 11 * A * u ^ (-(11 * α)) := by ring

/-- The Riemann sum on the grid `u_i = (i+1)δ/(j+1)`: `Σ_{i≤j} ε u_i^{-β} ≤ 1/(1−β)`. -/
theorem rdn_ss_time_sum {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j : ℕ) :
    ∑ i ∈ range (j + 1), epsJ δ (j + 1) * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-β) ≤
      1 / (1 - β) := by
  set h : ℝ := δ / ((j : ℝ) + 1) with hh
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hε := (rd_eps_facts hδ0.le j).2.2.1
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  have hR := SCClock.riemann_rpow hβ0 hβ1 hh0 (j + 1)
  have hKh : ((j + 1 : ℕ) : ℝ) * h = δ := by rw [hh]; push_cast; field_simp
  rw [hKh] at hR
  have hδpow : δ ^ (1 - β) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
  have hb1 : 0 < 1 - β := by linarith
  calc ∑ i ∈ range (j + 1), epsJ δ (j + 1) * (((i : ℝ) + 1) * h) ^ (-β)
      ≤ ∑ i ∈ range (j + 1), h * (((i : ℝ) + 1) * h) ^ (-β) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hh]; exact hε
    _ ≤ δ ^ (1 - β) / (1 - β) := hR
    _ ≤ 1 / (1 - β) := div_le_div_of_nonneg_right hδpow hb1.le

/-- **(C16), discrete**: the prefix mass of every record of length `k ≤ j+1` is at most
`exp(C_B 2^{11} A/(1 − 11α))`. -/
theorem rdn_ss_prefix_le {α δ A CB : ℝ} (hα : 0 ≤ α) (hα1 : 11 * α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hCB : 0 ≤ CB) (j k : ℕ) (hk : k ≤ j + 1) :
    ∏ i ∈ range k, (1 + epsJ δ (j + 1) * CB *
        ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l) ≤
      Real.exp (CB * (2 ^ 11 * A) * (1 / (1 - 11 * α))) := by
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  set g : ℕ → ℝ := fun i => epsJ δ (j + 1) * CB *
    ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => mul_nonneg (mul_nonneg hε0 hCB)
    (sum_nonneg fun l _ => mul_nonneg hA (by positivity))
  have h1 : ∏ i ∈ range k, (1 + g i) ≤ ∏ i ∈ range k, Real.exp (g i) :=
    prod_le_prod₀ (fun i _ => by linarith [hg0 i]) (fun i _ => by
      have := Real.add_one_le_exp (g i); linarith)
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  calc ∑ i ∈ range k, g i ≤ ∑ i ∈ range (j + 1), g i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) (fun i _ _ => hg0 i)
    _ ≤ ∑ i ∈ range (j + 1), CB * (2 ^ 11 * A) *
          (epsJ δ (j + 1) * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(11 * α))) := by
        refine sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have := rdn_ss_phisum_cut hα hδ0 hδ1 hA hij
        simp only [hg]
        calc epsJ δ (j + 1) * CB * ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l
            ≤ epsJ δ (j + 1) * CB *
                (2 ^ 11 * A * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(11 * α))) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg hε0 hCB)
          _ = _ := by ring
    _ = CB * (2 ^ 11 * A) * ∑ i ∈ range (j + 1),
          epsJ δ (j + 1) * (((i : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(11 * α)) := by
        rw [mul_sum]
    _ ≤ CB * (2 ^ 11 * A) * (1 / (1 - 11 * α)) :=
        mul_le_mul_of_nonneg_left (rdn_ss_time_sum (by linarith) hα1 hδ0 hδ1 j)
          (by positivity)

/-- **The two short main pieces in time**: `Σ_{k≤j} ε (C_R Σ_{m ≤ cutL} φ(m))² ≤
C_R² 2^{22} A²/(1 − 22α)`. -/
theorem rdn_ss_main_le {α δ A CR : ℝ} (hα : 0 ≤ α) (hα1 : 22 * α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (j : ℕ) :
    ∑ k ∈ range (j + 1), epsJ δ (j + 1) *
        (CR * ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2 ≤
      CR ^ 2 * (2 ^ 11 * A) ^ 2 * (1 / (1 - 22 * α)) := by
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  calc ∑ k ∈ range (j + 1), epsJ δ (j + 1) *
        (CR * ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2
      ≤ ∑ k ∈ range (j + 1), CR ^ 2 * (2 ^ 11 * A) ^ 2 *
          (epsJ δ (j + 1) * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(22 * α))) := by
        refine sum_le_sum fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h1 := rdn_ss_phisum_cut hα hδ0 hδ1 hA hkj
        have h0 : 0 ≤ ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m :=
          sum_nonneg fun l _ => mul_nonneg hA (by positivity)
        set u : ℝ := ((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))
        have hu0 : 0 < u := by positivity
        have hsq : (∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2 ≤
            (2 ^ 11 * A) ^ 2 * u ^ (-(22 * α)) := by
          have e : u ^ (-(22 * α)) = (u ^ (-(11 * α))) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
          rw [e, ← mul_pow]
          exact pow_le_pow_left₀ h0 (by linarith) 2
        calc epsJ δ (j + 1) * (CR * ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2
            = epsJ δ (j + 1) * (CR ^ 2 *
                (∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2) := by ring
          _ ≤ epsJ δ (j + 1) * (CR ^ 2 * ((2 ^ 11 * A) ^ 2 * u ^ (-(22 * α)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hε0
          _ = _ := by ring
    _ = CR ^ 2 * (2 ^ 11 * A) ^ 2 * ∑ k ∈ range (j + 1),
          epsJ δ (j + 1) * (((k : ℝ) + 1) * (δ / ((j : ℝ) + 1))) ^ (-(22 * α)) := by
        rw [mul_sum]
    _ ≤ CR ^ 2 * (2 ^ 11 * A) ^ 2 * (1 / (1 - 22 * α)) :=
        mul_le_mul_of_nonneg_left (rdn_ss_time_sum (by linarith) hα1 hδ0 hδ1 j) (by positivity)

end time

/-! ## §9. The bilinear bound for one arm and the assembly -/

section assembly

theorem rdn_ss_list_sum_le {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ g a) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | a :: L, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (rdn_ss_list_sum_le f g L fun b hb => h b (List.mem_cons_of_mem a hb))

theorem rdn_ss_fsum_list {ι α : Type*} [Fintype ι] (h : α → ι → ℝ) :
    ∀ L : List α, ∑ z, (L.map (fun q => h q z)).sum = (L.map (fun q => ∑ z, h q z)).sum
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add_distrib, rdn_ss_fsum_list h L]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rdn_ss_mat_apply (d : ℕ) :
    ∀ (E : List (ℝ × List (DescCfg V × ℕ))) (v z : V),
      rdn_ss_Mat G d E v z = (E.map (fun q => q.1 * rdChainK G d q.2 v z)).sum
  | [], v, z => by simp [rdn_ss_Mat]
  | q :: E, v, z => by
    have ih := rdn_ss_mat_apply d E v z
    unfold rdn_ss_Mat at ih ⊢
    rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, Matrix.smul_apply, smul_eq_mul,
      List.map_cons, List.sum_cons]

/-- **The bilinear bound**: if every matched pair of chains of `E` has
`Σ_z K_L(v,z) K_{L'}(x,z) ≤ B Φ(L) Φ(L')`, then `Σ_z (Σ_E w K)(v,z)(Σ_E w K)(x,z) ≤ B mass(E)²`. -/
theorem rdn_ss_bilinear (d : ℕ) (φ : ℕ → ℝ) {B : ℝ} (E : List (ℝ × List (DescCfg V × ℕ)))
    (hw : ∀ q ∈ E, 0 ≤ q.1) {v x : V}
    (hpair : ∀ q ∈ E, ∀ q' ∈ E, ∑ z, rdChainK G d q.2 v z * rdChainK G d q'.2 x z ≤
      B * (q.2.map (fun c => φ c.2)).prod * (q'.2.map (fun c => φ c.2)).prod) :
    ∑ z, rdn_ss_Mat G d E v z * rdn_ss_Mat G d E x z ≤ B * rdn_ss_Mass φ E ^ 2 := by
  simp only [rdn_ss_mat_apply]
  have e1 : ∀ z, (E.map (fun q => q.1 * rdChainK G d q.2 v z)).sum *
      (E.map (fun q => q.1 * rdChainK G d q.2 x z)).sum =
      (E.map (fun q => (E.map (fun q' => q.1 * rdChainK G d q.2 v z *
        (q'.1 * rdChainK G d q'.2 x z))).sum)).sum := by
    intro z
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [← List.sum_map_mul_left]
  simp only [e1]
  rw [rdn_ss_fsum_list]
  have e2 : ∀ q ∈ E, ∑ z, (E.map (fun q' => q.1 * rdChainK G d q.2 v z *
      (q'.1 * rdChainK G d q'.2 x z))).sum =
      (E.map (fun q' => q.1 * q'.1 * ∑ z, rdChainK G d q.2 v z * rdChainK G d q'.2 x z)).sum := by
    intro q _
    rw [rdn_ss_fsum_list]
    congr 1
    refine List.map_congr_left fun q' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    ring
  rw [List.map_congr_left e2]
  set Φ : List (DescCfg V × ℕ) → ℝ := fun L => (L.map (fun c => φ c.2)).prod
  calc (E.map (fun q => (E.map (fun q' => q.1 * q'.1 *
        ∑ z, rdChainK G d q.2 v z * rdChainK G d q'.2 x z)).sum)).sum
      ≤ (E.map (fun q => (E.map (fun q' => q.1 * q'.1 * (B * Φ q.2 * Φ q'.2))).sum)).sum := by
        refine rdn_ss_list_sum_le _ _ E fun q hq => rdn_ss_list_sum_le _ _ E fun q' hq' => ?_
        exact mul_le_mul_of_nonneg_left (hpair q hq q' hq') (mul_nonneg (hw q hq) (hw q' hq'))
    _ = B * rdn_ss_Mass φ E ^ 2 := by
        unfold rdn_ss_Mass
        rw [sq, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun q' _ => ?_
        simp only [Φ]
        ring

end assembly

/-! ## §10. The node -/

/-- **[REST-SS] proved** (from the helper `RdChainStmt` only). For `α ≤ 1/44` and every
`δ ∈ (0,1]`, with `C = C_f²`, `C_f = 2λ'A e^{2G} T`: every short–short entry satisfies
`|rdSS(v,x)| ≤ C_f (Σ_{k≤|V|} 2^{-8k} G^H_{≤10·2^k}(v,x))^{1/2}`, at every grid `j`
(so `C_n = 0`, `j₀ = 0`). -/
theorem rdn_ss_main {d : ℕ} (hd : 2 ≤ d) (H_rdn_chain : RdChainStmt d) : RdSSNode d := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨A, hA1, hpair⟩ := rdn_ss_chain_pair hd1 H_rdn_chain
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨1 / 44, by norm_num, fun α hα0 hα1 => ⟨1, one_pos, le_rfl, fun δ hδ0 hδ1 => ?_⟩⟩
  have hα11 : 11 * α < 1 := by linarith
  have hα22 : 22 * α < 1 := by linarith
  set Gt := rdn_ss_CB d * (2 ^ 11 * A) * (1 / (1 - 11 * α)) with hGt
  set Tt := rdn_ss_CR d ^ 2 * (2 ^ 11 * A) ^ 2 * (1 / (1 - 22 * α)) with hTt
  set Cf := rdn_ss_Lam d * (2 * A) * Real.exp Gt ^ 2 * Tt with hCf
  have hCf0 : 0 ≤ Cf := by
    have h1 : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
    have h2 : 0 ≤ Tt := by
      have : 0 < 1 - 22 * α := by linarith
      positivity
    positivity
  refine ⟨Cf ^ 2, sq_nonneg _, ?_⟩
  intro V _ _ P t u hlive T b hmod hbT v hvB hvT U hU
  refine ⟨0, 0, fun j _ => ?_⟩
  set l := SCGreen.barePath P u
  have hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d := hmod.2
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hdeg : ∀ w, P.GS.degree w ≤ d + 1 := fun w => P.GS_degree_le w
  set M := rdM P.GS T b δ j with hM
  have hMv : M.Valid := rdM_valid hb0 hδ0.le j
  set Γ : V → ℝ := fun x => ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
    SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) v x with hΓ
  have hΓ0 : ∀ x, 0 ≤ Γ x := fun x => sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (SCGreen.greenLe_nonneg _ d _ v x)
  -- the pointwise bound
  have key : ∀ x ∈ U, |rdSS P.GS T b α δ j v x| ≤ Cf * Real.sqrt (Γ x) := by
    intro x hx
    have hxv : x ≠ v := (Finset.mem_erase.mp (hU hx)).1
    have hvx : v ≠ x := fun h => hxv h.symm
    have hε0 : 0 ≤ M.ε := hMv.eps_nonneg
    -- per record
    have hrec : ∀ k ∈ range (j + 1), ∀ r ∈ M.recs k,
        |M.recordProb r * (M.ε • (rdBm P.GS T b α δ j r *
          (rdRs M (rdOrd P.GS) α δ j r * (rdRs M (rdOrd P.GS) α δ j r)ᵀ) *
            (rdBm P.GS T b α δ j r)ᵀ)) v x| ≤
          M.recordProb r * (M.ε * (rdn_ss_Lam d * (2 * A * Real.sqrt (Γ x) *
            (Real.exp Gt * (rdn_ss_CR d *
              ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m)) ^ 2))) := by
      intro k hk r hr
      have hrlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
      have hkj : k ≤ j + 1 := by have := mem_range.mp hk; omega
      have hP0 := SCClock.ClockData.recordProb_nonneg hMv r
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hP0, abs_mul,
        abs_of_nonneg hε0]
      apply mul_le_mul_of_nonneg_left _ hP0
      apply mul_le_mul_of_nonneg_left _ hε0
      refine (rdn_ss_pair_le hd0 hdeg hb hbT hδ0.le α j r hvx).trans ?_
      apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (rdn_ss_one_le_Lam d))
      rw [rdn_ss_Arm_eq]
      have hprops := rdn_ss_Arm_props (G := P.GS) (T := T) (α := α) hb hδ0.le j r
      have hbil := rdn_ss_bilinear (G := P.GS) d (rdn_ss_Phi A) (B := 2 * A * Real.sqrt (Γ x))
        (rdn_ss_Arm P.GS T b α δ d j r) (fun q hq => (hprops q hq).1) (v := v) (x := x)
        (fun q hq q' hq' => by
          have h := hpair V P l T hmod.1 q.2 q'.2 (fun c hc => by
            rcases List.mem_append.mp hc with hc | hc
            · exact (hprops q hq).2 c hc
            · exact (hprops q' hq').2 c hc) v x
          calc _ ≤ _ := h
            _ = _ := by ring)
      refine hbil.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [rdn_ss_mass_Arm, rdn_ss_mass_E, hrlen]
      have hpre := rdn_ss_prefix_le hα0.le hα11 hδ0 hδ1 hA0 (rdn_ss_CB_pos d).le j k hkj
      have hpre0 : 0 ≤ ∏ i ∈ range k, (1 + M.ε * rdn_ss_CB d *
          ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l) :=
        prod_nonneg fun i _ => by
          have : 0 ≤ M.ε * rdn_ss_CB d * ∑ l ∈ range (cutL α δ (j + 1) i + 1), rdn_ss_Phi A l :=
            mul_nonneg (mul_nonneg hε0 (rdn_ss_CB_pos d).le)
              (sum_nonneg fun l _ => mul_nonneg hA0 (by positivity))
          linarith
      have hS0 : 0 ≤ rdn_ss_CR d * ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m :=
        mul_nonneg (le_trans zero_le_one (rdn_ss_one_le_CR d))
          (sum_nonneg fun l _ => mul_nonneg hA0 (by positivity))
      apply pow_le_pow_left₀ (mul_nonneg hpre0 hS0) _ 2
      exact mul_le_mul_of_nonneg_right hpre hS0
    unfold rdSS
    calc |∑ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r *
          (M.ε • (rdBm P.GS T b α δ j r *
            (rdRs M (rdOrd P.GS) α δ j r * (rdRs M (rdOrd P.GS) α δ j r)ᵀ) *
              (rdBm P.GS T b α δ j r)ᵀ)) v x|
        ≤ ∑ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * (M.ε * (rdn_ss_Lam d *
            (2 * A * Real.sqrt (Γ x) * (Real.exp Gt * (rdn_ss_CR d *
              ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m)) ^ 2))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => hrec k hk r hr)
      _ = ∑ k ∈ range (j + 1), M.ε * (rdn_ss_Lam d *
            (2 * A * Real.sqrt (Γ x) * (Real.exp Gt * (rdn_ss_CR d *
              ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m)) ^ 2)) := by
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_mul, SCClock.ClockData.sum_recordProb hMv k, one_mul]
      _ = rdn_ss_Lam d * (2 * A) * Real.exp Gt ^ 2 * Real.sqrt (Γ x) *
            ∑ k ∈ range (j + 1), epsJ δ (j + 1) *
              (rdn_ss_CR d * ∑ m ∈ range (cutL α δ (j + 1) k + 1), rdn_ss_Phi A m) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          change M.ε * _ = _ * (M.ε * _)
          ring
      _ ≤ rdn_ss_Lam d * (2 * A) * Real.exp Gt ^ 2 * Real.sqrt (Γ x) * Tt := by
          apply mul_le_mul_of_nonneg_left (rdn_ss_main_le hα0.le hα22 hδ0 hδ1 hA0 j)
          have : 0 ≤ rdn_ss_Lam d := le_trans zero_le_one (rdn_ss_one_le_Lam d)
          positivity
      _ = Cf * Real.sqrt (Γ x) := by rw [hCf]; ring
  -- sum over the targets
  have hsq : ∀ x ∈ U, rdSS P.GS T b α δ j v x ^ 2 ≤ Cf ^ 2 * Γ x := by
    intro x hx
    have h := key x hx
    calc rdSS P.GS T b α δ j v x ^ 2 = |rdSS P.GS T b α δ j v x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cf * Real.sqrt (Γ x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Cf ^ 2 * Γ x := by rw [mul_pow, Real.sq_sqrt (hΓ0 x)]
  calc ∑ x ∈ U, rdSS P.GS T b α δ j v x ^ 2 ≤ ∑ x ∈ U, Cf ^ 2 * Γ x := sum_le_sum hsq
    _ = Cf ^ 2 * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) v x := by
        rw [← mul_sum]
        congr 1
        simp only [hΓ]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
    _ = _ := by rw [zero_div, add_zero]

/-- **[REST-SS]** (frozen statement `RdSSNode d`, `SCClkRowsRd.lean:3052`, with `RdSSStmt` at
`:2985`; template `SCClkRowsRdNodes.lean:65`; prover signature copied verbatim from
`frozen/scclkrows/plan2/PlanSigs2.lean:54`; clocks.md §5: "For two short pieces in the integral,
time is at most `b^{-1/α}` … the total squared norm of the remaining entries of row `v` on a target
set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"). Of the eight `may_assume`
hypotheses only `H_rdn_chain` is used (`rdn_ss_main`). -/
theorem rdn_ss_proof {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdSSNode d :=
  rdn_ss_main hd H_rdn_chain

/-- **[REST-SS]** under its plan name (node-file convention, report §11.2 / §14.4). -/
theorem rdn_ss {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdSSNode d :=
  rdn_ss_proof hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
    H_rdn_intwpow H_rdn_chain

end NP
end SCClkRows
end CritFPTAS
