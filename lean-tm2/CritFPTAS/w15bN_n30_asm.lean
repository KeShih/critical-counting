import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node N30_ASM: (30) from DV, (31), (32), (33) and the edge term

Proves `n30_asm_proof`, the node `n30_asm_node` of `WalksT2Sub.lean` (same type; `may_assume` =
DV, (31a), (31b), (32a), (32b), (33), EDGE-H1, EDGE-H2, EDGE-P, taken as explicit hypotheses), and
restates it under the template's name `n30_asm_node`. The conclusion `N30Stmt d` is the frozen type
of `t2_n30` (`WalksT2Nodes.lean`).

Source: `proof/walks.md` (sha256 `f99aa840…`) §5, lines 324–327 (`J(x) = Σ_r b_r(x)²/r`), line 351
and 357 ((31): `b_r(x) ≤ C_d h_{Mr}(x)`), lines 359–387 ((32):
`Σ_x f(x)² Σ_r h_{Mr}(x)²/r ≤ C_d 𝓔(f)`), lines 389–399 ((33)), lines 401–420 (the edge term), and
line 422: "Together with (33) and (32) this proves `E_ν Σ_{i=0}^t J(X_i) ≤ C_d(1+H_ν)`. The entropy
variational formula on the finite path space implies (30), by taking `c_d` so that `c_d C_d < 1`."

## Proof

Fix `d ≥ 2`, the constants of the hypotheses (`C_A` of (31a), `M ≥ 1`, `C_B` of (31b), `C_E` of
(32a) at this `M`, `C_C` of (32b), `C_3` of (33), `C_2` of EDGE-H2, `C_P` of EDGE-P), and put
(`x⁺ = max x 0`)
`K = C_A⁺ C_B`, `C_b = C_P⁺ (1 + 2 C_2⁺) + C_3⁺`, `C_t = K² C_E⁺ C_C⁺ C_b ≥ 0`,
`c = 1/max(C_t, 1)`. All depend on `d` only (chosen before the graph).

1. *(31)* (`w15bN30_fail_sq_le`): `0 ≤ b_r(x)` (`failProb_nonneg`), `0 ≤ E min(1,W)`
   (`w15bN30_Wexp_nonneg`), so `b_r(x) ≤ C_A⁺ E min(1,W) ≤ K h_{Mr}(x)` and
   `b_r(x)² ≤ K² h_{Mr}(x)²`. Hence `J_N(x) ≤ K² Σ_{j<N} h_{M2^j}(x)²/2^j` (`w15bN30_Jdy_le`).
2. Fix a law `ν` on `pathsT G t`, `H = H(ν|ρ_t)`, `f = √occT` (so `f² = occT ≥ 0`). Since the paths
   are simple, `E_ν Σ_{x∈P} J_N(x) = Σ_x J_N(x) occT(x)` (`w15bN30_occ`).
3. *(32)*: `Σ_x f(x)² Σ_j h_{M2^j}(x)²/2^j ≤ C_E excMax(f) ≤ C_E⁺ excMax(f) ≤ C_E⁺ C_C⁺ 𝓔(f)`
   (`excMax ≥ 0`, `𝓔 ≥ 0`: `w15bN30_excMax_nonneg`, `w15bN30_energy_nonneg`).
4. *Energy*: `𝓔(f) = edgeE(f)/(d+1) + Σ λ occT`. EDGE-P, EDGE-H2 and EDGE-H1 give
   `edgeE(f) ≤ C_P⁺ (1 + Σ_v portSum) ≤ C_P⁺(1 + C_2⁺ (klL + klR)) ≤ C_P⁺(1 + 2 C_2⁺ H)`, using
   `Σ portSum ≥ 0` (`w15bN30_portSum_nonneg`) and `klL, klR ≥ 0` (`w15bN30_klL_nonneg`,
   `w15bN30_klR_nonneg`: the termwise bound `W log(dW/l) ≥ W − l/d` and at most `d` terms per
   port, `w15bN30_kl_aux`). (33) gives `Σ λ occT ≤ C_3⁺(1+H)`. With `H ≥ 0` (DV (i) at `g = 0`
   and `Σ ρ_t ≤ 1`): `𝓔(f) ≤ C_b (1 + H)`.
5. Hence `E_ν Σ_{x∈P} J_N(x) ≤ C_t (1 + H)` for every law `ν`. DV (ii) on `s = pathsT G t`,
   `ρ = ρ_t > 0`, `Σ ρ_t ≤ 1`, `F = pathSum J_N`, `C = C_t`, `c C_t ≤ 1` gives
   `Σ_P ρ_t(P) e^{cF(P)} ≤ e^{c C_t} ≤ e`, and the bridge `Σ_P ρ_t(P) F(P) = unifE G d t F`
   (`w15bN30_sum_rhoT`) turns this into the body of `N30Stmt`, with `K = e`, uniformly in `N`, `t`.

## Reused (exact names)

`Walks.failProb_nonneg` (`WalksPaths.lean`), `Walks.liveWt_nonneg` (`WalksModel.lean`),
`Walks.cycD_nonneg` (`WalksCycleA.lean`), `Walks.vertE_le_stopE` (`Walks15.lean`),
`Walks.sum_disp` (`WalksDisp.lean`), `Walks.unifE_le_of_vertE_le` (`WalksT2Help.lean`); Mathlib
`Real.one_sub_inv_le_log_of_pos`, `Real.sq_sqrt`, `Real.log_nonpos`, `pow_le_pow_left₀`,
`div_le_self`, `List.prod_nonneg`, `Finset.single_le_sum`, `Finset.card_erase_of_mem`,
`SimpleGraph.card_neighborFinset_eq_degree`, `List.sum_toFinset`, `Finset.sum_comm`.
`w15bN30_pathSum_nonneg`, `w15bN30_mChg_nonneg`, `w15bN30_live_filter`, `w15bN30_sum_pathsT`,
`w15bN30_sum_rhoT`, `w15bN30_occ`, `w15bN30_rhoT_pos`, `w15bN30_mass` are verbatim copies (renamed)
of `W15b.w15bLam33_*` of `w15bN_lam33.lean` (another node's proof file, which the prover contract
forbids importing). The old project's finite KL lemmas
(`CriticalCounting.Walks.Prop31.Moment.PowerGap.{ylogy_ge, gibbs, kl_ge}`) are stated on `Fin d`
with powers `x^q` and do not fit `klL`/`klR`; `w15bN30_kl_aux` is new (12 lines).

No hypotheses beyond the template's; standard axioms only.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section n30

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-! ### Copies of the `pathsT`/`ρ_t` bridge of `w15bN_lam33.lean` -/

omit [Fintype V] [DecidableEq V] in
/-- Path sums of a nonnegative charge are nonnegative (copy of `w15bLam33_pathSum_nonneg`). -/
lemma w15bN30_pathSum_nonneg {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (l : List V) :
    0 ≤ pathSum f l :=
  List.sum_nonneg fun y hy => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; exact hf v

omit [DecidableEq V] in
/-- `m(x) ≥ 0` when `deg ≤ d + 1` (copy of `w15bLam33_mChg_nonneg`). -/
lemma w15bN30_mChg_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ mChg G d x := by
  unfold mChg
  have h1 : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
  have h2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [sub_nonneg, div_le_one h2]
  exact h1

/-- The live prefixes from `a` with `t+1` vertices are the paths of `pathsT G t` ending at `a`
(copy of `w15bLam33_live_filter`). -/
lemma w15bN30_live_filter (t : ℕ) (a : V) :
    (liveSet G a).filter (fun l => l.length = t + 1) =
      (pathsT G t).filter (fun l => l.getLast? = some a) := by
  ext l
  simp only [liveSet, pathsT, Finset.mem_filter, IsLive]
  tauto

/-- Sum over `pathsT G t` = sum over the last vertex (copy of `w15bLam33_sum_pathsT`). -/
lemma w15bN30_sum_pathsT (t : ℕ) (h : List V → ℝ) :
    ∑ l ∈ pathsT G t, h l =
      ∑ a, ∑ l ∈ (liveSet G a).filter (fun l => l.length = t + 1), h l := by
  simp_rw [w15bN30_live_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : l ≠ [] := by
    rintro rfl
    have := (Finset.mem_filter.1 hl).2.1
    simp at this
  rw [List.getLast?_eq_some_getLast hne]
  simp

/-- **Bridge**: `Σ_{P ∈ pathsT} ρ_t(P) F(P) = unifE G d t F` (copy of `w15bLam33_sum_rhoT`). -/
lemma w15bN30_sum_rhoT (t : ℕ) (F : List V → ℝ) :
    ∑ l ∈ pathsT G t, rhoT d l * F l = unifE G d t F := by
  unfold unifE vertE rhoT
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, w15bN30_sum_pathsT]

/-- **Occupation as a path sum**: `Σ_x f(x) occT(x) = Σ_P ν(P) Σ_{x∈P} f(x)` (simple paths; copy
of `w15bLam33_occ`). -/
lemma w15bN30_occ (t : ℕ) (f : V → ℝ) (ν : List V → ℝ) :
    ∑ x, f x * occT G t ν x = ∑ l ∈ pathsT G t, ν l * pathSum f l := by
  unfold occT
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hnd : l.Nodup := (Finset.mem_filter.1 hl).2.2.1
  calc ∑ x, f x * (ν l * if x ∈ l then 1 else 0)
      = ∑ x, if x ∈ l.toFinset then ν l * f x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [List.mem_toFinset]; split_ifs <;> ring
    _ = ∑ x ∈ l.toFinset, ν l * f x := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ν l * pathSum f l := by
        rw [← Finset.mul_sum, List.sum_toFinset _ hnd]; rfl

/-- `ρ_t(P) > 0` on its support (copy of `w15bLam33_rhoT_pos`). -/
lemma w15bN30_rhoT_pos (hd : 1 ≤ d) (t : ℕ) {l : List V} (hl : l ∈ pathsT G t) :
    0 < rhoT d l := by
  have hlen : l.length = t + 1 := (Finset.mem_filter.1 hl).2.1
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold rhoT liveWt
  split_ifs <;> positivity

/-- `ρ_t` is a subprobability: `Σ_P ρ_t(P) ≤ 1` (copy of `w15bLam33_mass`). -/
lemma w15bN30_mass (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (t : ℕ) :
    ∑ l ∈ pathsT G t, rhoT d l ≤ 1 := by
  have h := w15bN30_sum_rhoT (G := G) (d := d) t (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine unifE_le_of_vertE_le t zero_le_one fun a => ?_
  refine (vertE_le_stopE hd hdeg a t (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)).trans ?_
  unfold stopE
  simp only [mul_one]
  exact (sum_disp a).le

/-! ### Signs of the objects of §5 -/

/-- `λ(x) ≥ 0`. -/
lemma w15bN30_lamC_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ lamC G d x :=
  add_nonneg (w15bN30_mChg_nonneg hdeg x) (cycD_nonneg d x)

/-- `E min(1, W) ≥ 0`. -/
lemma w15bN30_Wexp_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (r : ℕ) (x : V) :
    0 ≤ Wexp G d r x := by
  unfold Wexp
  refine add_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun ω _ => ?_)
    (Finset.sum_nonneg fun ω _ => ?_)
  · have hs : 0 ≤ stepP d ω := by unfold stepP; split_ifs <;> positivity
    have hm : 0 ≤ misS G d (ω.headD x) := by
      unfold misS
      have : (G.degree (ω.headD x) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg _
      linarith
    exact mul_nonneg (mul_nonneg (liveWt_nonneg d ω) hs) hm
  · exact mul_nonneg (liveWt_nonneg d ω)
      (le_min zero_le_one (w15bN30_pathSum_nonneg (fun v => cycD_nonneg d v) _))

omit [Fintype V] [DecidableEq V] in
/-- `max_{v∈e} f(v)² ≥ 0`. -/
lemma w15bN30_maxSq_nonneg (f : V → ℝ) (e : List V) : 0 ≤ maxSq f e := by
  cases e with
  | nil => simp [maxSq]
  | cons v e =>
    simp only [maxSq, List.foldr_cons]
    exact le_max_of_le_left (sq_nonneg _)

/-- The excursion weight is nonnegative. -/
lemma w15bN30_excW_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (e : List V) : 0 ≤ excW G d e := by
  unfold excW
  split
  · refine mul_nonneg (mul_nonneg (mul_nonneg (w15bN30_lamC_nonneg hdeg _)
      (w15bN30_lamC_nonneg hdeg _)) (List.prod_nonneg fun a ha => ?_)) (by positivity)
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact inv_nonneg.2 (by linarith [cycD_nonneg (G := G) d v])
  · exact le_refl 0

/-- `excMax ≥ 0`. -/
lemma w15bN30_excMax_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) (L : ℕ) :
    0 ≤ excMax G d f L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ =>
    mul_nonneg (w15bN30_excW_nonneg hdeg e) (w15bN30_maxSq_nonneg f e)

omit [DecidableEq V] in
/-- `edgeE ≥ 0`. -/
lemma w15bN30_edgeE_nonneg (f : V → ℝ) : 0 ≤ edgeE G f := by
  unfold edgeE
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)

/-- `𝓔(f) ≥ 0`. -/
lemma w15bN30_energy_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) :
    0 ≤ energy G d f := by
  unfold energy
  exact add_nonneg (div_nonneg (w15bN30_edgeE_nonneg f) (by positivity))
    (Finset.sum_nonneg fun x _ => mul_nonneg (w15bN30_lamC_nonneg hdeg x) (sq_nonneg _))

/-- `occT ≥ 0` for a law on `pathsT`. -/
lemma w15bN30_occT_nonneg {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) (x : V) :
    0 ≤ occT G t ν x := by
  unfold occT
  exact Finset.sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (by split_ifs <;> norm_num)

/-- `W_v(p,q) ≥ 0` for a law on `pathsT`. -/
lemma w15bN30_transW_nonneg {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν)
    (v p q : V) : 0 ≤ transW G t ν v p q := by
  unfold transW
  exact Finset.sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (Nat.cast_nonneg _)

/-- The full-port sum is nonnegative. -/
lemma w15bN30_portSum_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) {t : ℕ} {ν : List V → ℝ}
    (hν : IsLawOn (pathsT G t) ν) (v : V) : 0 ≤ portSum G d t ν v := by
  unfold portSum
  have ha : 0 ≤ aPort G t ν v := by
    unfold aPort lPort
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      w15bN30_transW_nonneg hν v p q
  have hm : 0 ≤ (d : ℝ) + 1 - G.degree v := by
    have : (G.degree v : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg v
    linarith
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hm) ha)

end n30

/-! ### The Kullback–Leibler sums are nonnegative -/

/-- For `w ≥ 0` on a finset of at most `d` elements, `Σ_i w_i log(d w_i / Σ_j w_j) ≥ 0`: termwise
`w log(dw/L) ≥ w − L/d` (`log x ≥ 1 − 1/x`), and `Σ_i (w_i − L/d) ≥ L − L = 0`. -/
lemma w15bN30_kl_aux {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {d : ℕ}
    (hd : 1 ≤ d) (hcard : s.card ≤ d) :
    0 ≤ ∑ i ∈ s, w i * Real.log ((d : ℝ) * w i / ∑ j ∈ s, w j) := by
  have hL0 : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg hw
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ i ∈ s, w i - (∑ j ∈ s, w j) / d ≤
      w i * Real.log ((d : ℝ) * w i / ∑ j ∈ s, w j) := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_sub, neg_nonpos]
      exact div_nonneg hL0 hd0.le
    · have hwL : w i ≤ ∑ j ∈ s, w j := Finset.single_le_sum hw hi
      have hLpos : 0 < ∑ j ∈ s, w j := hpos.trans_le hwL
      have hx : 0 < (d : ℝ) * w i / ∑ j ∈ s, w j := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h4 : w i * (1 - (∑ j ∈ s, w j) / ((d : ℝ) * w i)) = w i - (∑ j ∈ s, w j) / d := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) * ((∑ j ∈ s, w j) / d) ≤ ∑ j ∈ s, w j := by
    rw [mul_div_assoc', div_le_iff₀ hd0]
    have : (s.card : ℝ) ≤ d := by exact_mod_cast hcard
    nlinarith
  linarith

section kl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- `klL ≥ 0` (each port `p` of `v` has at most `d` continuations `q ≠ p`). -/
lemma w15bN30_klL_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {t : ℕ}
    {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) : 0 ≤ klL G d t ν := by
  unfold klL
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun p hp => ?_
  have hcard : ((G.neighborFinset v).erase p).card ≤ d := by
    rw [Finset.card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  exact w15bN30_kl_aux _ (fun q => transW G t ν v p q)
    (fun q _ => w15bN30_transW_nonneg hν v p q) hd hcard

/-- `klR ≥ 0`. -/
lemma w15bN30_klR_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {t : ℕ}
    {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) : 0 ≤ klR G d t ν := by
  unfold klR
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun q hq => ?_
  have hcard : ((G.neighborFinset v).erase q).card ≤ d := by
    rw [Finset.card_erase_of_mem hq, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  exact w15bN30_kl_aux _ (fun p => transW G t ν v p q)
    (fun p _ => w15bN30_transW_nonneg hν v p q) hd hcard

/-! ### (31): `b_r ≤ K h_{Mr}`, squared and summed over the dyadic scales -/

/-- `b_r(x)² ≤ (C_A⁺ C_B)² h_{Mr}(x)²` from (31a), (31b). -/
lemma w15bN30_fail_sq_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {CA CB : ℝ} {M : ℕ}
    (hA : ∀ (x : V) (r : ℕ), failProb G d r x ≤ CA * Wexp G d r x)
    (hB : ∀ (x : V) (r : ℕ), Wexp G d r x ≤ CB * hitP G d (M * r) x) (x : V) (r : ℕ) :
    failProb G d r x ^ 2 ≤ (max CA 0 * CB) ^ 2 * hitP G d (M * r) x ^ 2 := by
  have h0 : 0 ≤ failProb G d r x := failProb_nonneg hd hdeg r x
  have hW := w15bN30_Wexp_nonneg hdeg r x
  have h1 : failProb G d r x ≤ max CA 0 * Wexp G d r x :=
    (hA x r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
  have h2 : max CA 0 * Wexp G d r x ≤ max CA 0 * (CB * hitP G d (M * r) x) :=
    mul_le_mul_of_nonneg_left (hB x r) (le_max_right _ _)
  have h3 : failProb G d r x ≤ max CA 0 * CB * hitP G d (M * r) x := by
    rw [mul_assoc]; exact h1.trans h2
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h3 2

/-- `J_N(x) ≤ K² Σ_{j<N} h_{M2^j}(x)²/2^j`. -/
lemma w15bN30_Jdy_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {CA CB : ℝ} {M : ℕ}
    (hA : ∀ (x : V) (r : ℕ), failProb G d r x ≤ CA * Wexp G d r x)
    (hB : ∀ (x : V) (r : ℕ), Wexp G d r x ≤ CB * hitP G d (M * r) x) (N : ℕ) (x : V) :
    Jdy G d N x ≤
      (max CA 0 * CB) ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j := by
  unfold Jdy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (w15bN30_fail_sq_le hd hdeg hA hB x (2 ^ j)) (by positivity)

end kl

/-! ### (30) -/

/-- **(30)** (walks.md line 422: "Together with (33) and (32) this proves
`E_ν Σ_{i=0}^t J(X_i) ≤ C_d(1+H_ν)`. The entropy variational formula on the finite path space
implies (30), by taking `c_d` so that `c_d C_d < 1`."), from DV, (31a), (31b), (32a), (32b), (33),
EDGE-H1, EDGE-H2, EDGE-P. The constants are `c = 1/max(C_t, 1)` and `K = e`, with
`C_t = (C_A⁺ C_B)² C_E⁺ C_C⁺ (C_P⁺(1 + 2C_2⁺) + C_3⁺)` (`x⁺ = max x 0`), depending on `d` only. -/
theorem n30_asm_proof {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (h31a : Kill31AStmt d)
    (h31b : Kill31BStmt d) (hexc : Exc32Stmt d) (hcap : Cap32Stmt d) (h33 : Lam33Stmt d)
    (hh1 : EdgeH1Stmt d) (hh2 : EdgeH2Stmt d) (hp : EdgePStmt d) : N30Stmt d := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CA, hA⟩ := h31a
  obtain ⟨M, CB, hM1, hB⟩ := h31b
  obtain ⟨CE, hE⟩ := hexc M hM1
  obtain ⟨CC, hC⟩ := hcap
  obtain ⟨C3, h3⟩ := h33
  obtain ⟨C2, h2⟩ := hh2
  obtain ⟨CP, hP⟩ := hp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max CA 0 * CB := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = max CP 0 * (1 + 2 * max C2 0) + max C3 0 := ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = K ^ 2 * (max CE 0 * (max CC 0 * Cb)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ max CP 0 := le_max_right _ _
  have h20 : 0 ≤ max C2 0 := le_max_right _ _
  have h30 : 0 ≤ max C3 0 := le_max_right _ _
  have hE0 : 0 ≤ max CE 0 := le_max_right _ _
  have hC0 : 0 ≤ max CC 0 := le_max_right _ _
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have hCt0 : 0 ≤ Ct := by rw [hCt]; positivity
  have hmax : (0 : ℝ) < max Ct 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc0 : (0 : ℝ) ≤ 1 / max Ct 1 := by positivity
  have hcC : 1 / max Ct 1 * Ct ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hmax]
    exact le_max_left _ _
  refine ⟨1 / max Ct 1, Real.exp 1, by positivity, fun V _ _ G _ hdeg N t => ?_⟩
  rw [← w15bN30_sum_rhoT]
  have hρ : ∀ l ∈ pathsT G t, 0 < rhoT d l := fun l hl => w15bN30_rhoT_pos hd1 t hl
  refine (hdv.2 (pathsT G t) (rhoT d) (pathSum (Jdy G d N)) Ct (1 / max Ct 1) hρ
    (w15bN30_mass hd1 hdeg t) hCt0 hc0 hcC ?_).trans (Real.exp_le_exp.2 hcC)
  intro ν hν
  have hne : (pathsT G t).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (pathsT G t) with h | h
    · exfalso
      have h1 := hν.2
      rw [h, Finset.sum_empty] at h1
      exact zero_ne_one h1
    · exact h
  -- `H_ν ≥ 0`: Gibbs (DV (i)) with `g = 0` and `Σ ρ_t ≤ 1`
  have hH : 0 ≤ relEnt (pathsT G t) ν (rhoT d) := by
    have h0 := hdv.1 (pathsT G t) (rhoT d) ν (fun _ => 0) hρ hν
    simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one] at h0
    have hpos : 0 < ∑ l ∈ pathsT G t, rhoT d l := Finset.sum_pos hρ hne
    have hlog : Real.log (∑ l ∈ pathsT G t, rhoT d l) ≤ 0 :=
      Real.log_nonpos hpos.le (w15bN30_mass hd1 hdeg t)
    linarith
  have hocc0 : ∀ x, 0 ≤ occT G t ν x := w15bN30_occT_nonneg hν
  -- the energy of `f = √occT`: `𝓔(f) ≤ C_b (1 + H)`
  have hS0 : 0 ≤ ∑ v, portSum G d t ν v :=
    Finset.sum_nonneg fun v _ => w15bN30_portSum_nonneg hdeg hν v
  have hkl := hh1 V G hdeg t ν hν
  have hklL0 := w15bN30_klL_nonneg hd1 hdeg hν
  have hklR0 := w15bN30_klR_nonneg hd1 hdeg hν
  have hS : ∑ v, portSum G d t ν v ≤ max C2 0 * (2 * relEnt (pathsT G t) ν (rhoT d)) :=
    calc ∑ v, portSum G d t ν v ≤ C2 * (klL G d t ν + klR G d t ν) := h2 V G hdeg t ν hν
      _ ≤ max C2 0 * (klL G d t ν + klR G d t ν) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hklL0 hklR0)
      _ ≤ max C2 0 * (2 * relEnt (pathsT G t) ν (rhoT d)) :=
          mul_le_mul_of_nonneg_left (by linarith [hkl.1, hkl.2]) h20
  have hEdge : edgeE G (fun x => Real.sqrt (occT G t ν x)) ≤
      max CP 0 * (1 + 2 * max C2 0) * (1 + relEnt (pathsT G t) ν (rhoT d)) :=
    calc edgeE G (fun x => Real.sqrt (occT G t ν x))
        ≤ CP * (1 + ∑ v, portSum G d t ν v) := hP V G hdeg t ν hν
      _ ≤ max CP 0 * (1 + ∑ v, portSum G d t ν v) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max CP 0 * (1 + max C2 0 * (2 * relEnt (pathsT G t) ν (rhoT d))) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0
      _ ≤ max CP 0 * (1 + 2 * max C2 0) * (1 + relEnt (pathsT G t) ν (rhoT d)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hP0
          nlinarith [mul_nonneg h20 hH]
  have hLam : ∑ x, lamC G d x * occT G t ν x ≤
      max C3 0 * (1 + relEnt (pathsT G t) ν (rhoT d)) :=
    (h3 V G hdeg t ν hν).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hEn : energy G d (fun x => Real.sqrt (occT G t ν x)) ≤
      Cb * (1 + relEnt (pathsT G t) ν (rhoT d)) := by
    unfold energy
    have he0 := w15bN30_edgeE_nonneg (G := G) (fun x => Real.sqrt (occT G t ν x))
    have hd' : (1 : ℝ) ≤ (d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have he1 : edgeE G (fun x => Real.sqrt (occT G t ν x)) / ((d : ℝ) + 1) ≤
        edgeE G (fun x => Real.sqrt (occT G t ν x)) := div_le_self he0 hd'
    have hsq : ∑ x, lamC G d x * Real.sqrt (occT G t ν x) ^ 2 =
        ∑ x, lamC G d x * occT G t ν x :=
      Finset.sum_congr rfl fun x _ => by rw [Real.sq_sqrt (hocc0 x)]
    rw [hsq, hCb]
    calc edgeE G (fun x => Real.sqrt (occT G t ν x)) / ((d : ℝ) + 1) +
          ∑ x, lamC G d x * occT G t ν x
        ≤ max CP 0 * (1 + 2 * max C2 0) * (1 + relEnt (pathsT G t) ν (rhoT d)) +
          max C3 0 * (1 + relEnt (pathsT G t) ν (rhoT d)) := by linarith
      _ = (max CP 0 * (1 + 2 * max C2 0) + max C3 0) *
          (1 + relEnt (pathsT G t) ν (rhoT d)) := by ring
  -- (31), (32a), (32b) at `f = √occT`
  have hJ : ∀ x, Jdy G d N x ≤
      K ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j := fun x => by
    rw [hK]; exact w15bN30_Jdy_le hd1 hdeg (hA V G hdeg) (hB V G hdeg) N x
  have hexcG := hE V G hdeg (fun x => Real.sqrt (occT G t ν x)) N
  have hcapG := hC V G hdeg (fun x => Real.sqrt (occT G t ν x)) (2 * M * 2 ^ N)
  have hX0 := w15bN30_excMax_nonneg hdeg (fun x => Real.sqrt (occT G t ν x)) (2 * M * 2 ^ N)
  have hEn0 := w15bN30_energy_nonneg hdeg (fun x => Real.sqrt (occT G t ν x))
  rw [← w15bN30_occ]
  calc ∑ x, Jdy G d N x * occT G t ν x
      ≤ ∑ x, (K ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j) *
          occT G t ν x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hJ x) (hocc0 x)
    _ = K ^ 2 * ∑ x, Real.sqrt (occT G t ν x) ^ 2 *
          ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Real.sq_sqrt (hocc0 x)]
        ring
    _ ≤ K ^ 2 * (CE * excMax G d (fun x => Real.sqrt (occT G t ν x)) (2 * M * 2 ^ N)) :=
        mul_le_mul_of_nonneg_left hexcG (sq_nonneg K)
    _ ≤ K ^ 2 * (max CE 0 * (CC * energy G d (fun x => Real.sqrt (occT G t ν x)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0).trans
          (mul_le_mul_of_nonneg_left hcapG hE0)
    _ ≤ K ^ 2 * (max CE 0 * (max CC 0 * (Cb * (1 + relEnt (pathsT G t) ν (rhoT d))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE0) (sq_nonneg K)
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hEn0).trans
          (mul_le_mul_of_nonneg_left hEn hC0)
    _ = Ct * (1 + relEnt (pathsT G t) ν (rhoT d)) := by rw [hCt]; ring

/-- The template `n30_asm_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem n30_asm_node {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (h31a : Kill31AStmt d)
    (h31b : Kill31BStmt d) (hexc : Exc32Stmt d) (hcap : Cap32Stmt d) (h33 : Lam33Stmt d)
    (hh1 : EdgeH1Stmt d) (hh2 : EdgeH2Stmt d) (hp : EdgePStmt d) : N30Stmt d :=
  n30_asm_proof hd hdv h31a h31b hexc hcap h33 hh1 hh2 hp

end W15b
end Walks
end CritFPTAS
