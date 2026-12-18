import CriticalCounting.Walks.Prop31.Final.JRetB

/-!
# Walks Prop 3.1, lane L18-J: (J4) the weighted join `hJW` (I7(b))

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.3 "The two return terms",
tex 840–853):

> Both bounds in (eq:twohazards) are independent of the split at `v`. They can thus multiply the
> entire sum in (eq:sharing). Now fix `ξ, j`. [...] Floors and discarded paths are paid as in
> (eq:join).

**`hJW_of_wcore`** is L17's / the lead's `hJW` (unchanged `retN`, which carries `goodP` and hence
the cutoff), for every window `W`, with `M = (64e⁵b²)² C L^K ‖u‖²` and
`E_b = (64e⁵b²)² C (4W + 15)(n+2)² e^{-L²} ‖u‖²` (constants of `exists_wcore`).

Proof: dead continuation words or a missing word dart give `retN = 0` and the right side is `≥ 0`
(`Fret_nonneg_Wd`); `goodP` implies the cutoff (`cutOK_of_goodP`), so the continuation prior is
in range (`cont_cost`); the weighted core `JWProp` applies with `Act = goodP`, `r = retM ≤ 2W+3`,
`φ = phiR(g_γ, ·) ≤ 3` and the domination `dom_retM`; `sum_phiR_le` converts the joined-word sum
to L14's `Wd`-sum of `Fret`.

## Deviations
`M` contains the factor `‖u‖²` (`nu`), whereas L14's `hJW` has no `nu`: the return integrand is
quadratic in `u`, so `hJW` with an `nu`-free `M` is not homogeneous (see `JAll.lean` for the common
`M = K·max(1, nu)` used with `hJ`, `hJz`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk
  CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  {c0 : Ctx V d (Supp ρ)}

/-- The continuation state of a live continuation word is a simple path of `G[S_*]`. -/
lemma gOf_mem_SP (P : PortNumbering G d) {j : Fin m} {χ : Word d (ℓ j)} {t : ℕ}
    (ht : t ∈ Tt P Sst σ ρ c0.D j χ) {s : ℕ} {γ : Word d s}
    (hlive : (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome) :
    gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ ∈ SP (Geom.onSet G Sst) := by
  set cs := cstF P Sst σ c0.D j χ t
  have hroot := (rootOK_of_mem_Tt P Sst σ ρ c0.D ht).1
  obtain ⟨hq, hqR⟩ := qf_spec P hroot
  have hRS := cst_S_subset P Sst c0.D (σ j) χ t
  obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hlive
  have h₁' : P.runF ⟨cs.S, cs.x, cs.inc⟩ s γ = some s₁ := h₁
  obtain ⟨e, hn, hl, hnd, hch, heS, -, -⟩ := live_data P hroot.1 hq hqR h₁'
  have hgsp : eOf P cs.x (qfF P Sst σ c0.D j χ t) cs.inc s γ ++ [cs.x] ∈
      spaths (Geom.onSet G Sst) s cs.x := by
    rw [eOf_eq P hn hl]; exact probe_mem_spaths hRS hroot.1 hl hnd hch heS
  exact (mem_spaths_iff_SP.1 hgsp).1

/-- `0 ≤ r_s + q_p ≤ 2W + 3`. -/
lemma retM_bounds (hd : 2 ≤ d) (W : ℕ) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ)
    (γ : Word d s) :
    0 ≤ retM P Sst σ ρ c0 W p j χ t s γ ∧ retM P Sst σ ρ c0 W p j χ t s γ ≤ 2 * (W : ℝ) + 3 := by
  have hd1 : 1 ≤ d := by omega
  have hdegH := Geom.onSet_degree (degree_le_of_portNumbering P) Sst
  unfold retM
  refine ⟨add_nonneg (le_max_right _ _) (qp_nonneg _ _ _ _ _), ?_⟩
  have h1 : max (Geom.hz (Geom.onSet G Sst) d
      (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) W) 0 ≤ 1 :=
    max_le (Geom.hz_le_one hd1 _ W) zero_le_one
  have h2 := qp_le hd hdegH (pPiv P ρ c0 p) (pEnd P c0.st p) W
    (endV P (cstF P Sst σ c0.D j χ t) s γ)
  linarith

/-- **(J4) `hJW`** (weighted join, I7(b)), every window `W`. -/
theorem hJW_of_wcore {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 1 ≤ L₈) (hC : 1 ≤ C)
    (hw : JWProp d L₈ C Cβ K) {S Vb β L B : ℝ} {sbar : V → ℝ}
    (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹) (W : ℕ) :
    ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * retN P Sst σ ρ c0 W p j χ t s γ ≤
        calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
          ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
            ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W
              (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω +
        calK c0.b * C * (4 * (W : ℝ) + 15) * ((Fintype.card V : ℝ) + 2) ^ 2 *
          Real.exp (-(L ^ 2)) * nrm2 c0.ρw c0.s c0.u := by
  intro j χ t ht s γ
  have hd := h.hd
  have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [h.hρw]; exact rhoS_pos ρ
  have hnu := nrm2_nonneg hρ c0.s c0.u
  have hdegH := Geom.onSet_degree (degree_le_of_portNumbering P) Sst
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hL1 : 1 ≤ L := by linarith
  have hK0 := calK_nonneg c0.b
  have hLK : 0 ≤ L ^ K := by positivity
  have hC0 : (0 : ℝ) ≤ C := by linarith
  set g := gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ with hgdef
  set y := endV P (cstF P Sst σ c0.D j χ t) s γ with hydef
  have hF0 : 0 ≤ ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x y,
      ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W g ω :=
    sum_nonneg fun ω hω => mul_nonneg (by positivity) (Fret_nonneg_Wd P hd W ht γ ω hω)
  have hRHS0 : 0 ≤ calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
        ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x y,
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W g ω +
      calK c0.b * C * (4 * (W : ℝ) + 15) * ((Fintype.card V : ℝ) + 2) ^ 2 *
        Real.exp (-(L ^ 2)) * nrm2 c0.ρw c0.s c0.u := by positivity
  -- the degenerate cases: `retN = 0`
  have hzero : (¬ (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome ∨ wDart P (σ j) χ t = none ∨
      ¬ cutOK P σ ρ c0 j χ t s γ) →
      ∀ p, retN P Sst σ ρ c0 W p j χ t s γ = 0 := by
    intro hc p
    unfold retN
    split_ifs with hg
    · rcases hc with hc | hc | hc
      · have : liveI P Sst σ ρ c0 j χ t s γ = 0 := by simp [liveI, hc]
        simp [zN, this]
      · have hsite : (ctxOf σ ρ c0 p j).cSite P χ t γ s = none := by
          simp [Ctx.cSite, Ctx.cDart, ctxOf, hc, drt_none]
        have : (ctxOf σ ρ c0 p j).cZ P χ t γ s = 0 := by
          rw [Ctx.cZ, hsite, nodeW_none, lift_zero]
          simp [nrm, nrm2_zero_fn]
        simp [zN, this]
      · exact absurd (cutOK_of_goodP P hg) hc
    · rfl
  by_cases hdeg : ¬ (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome ∨
      wDart P (σ j) χ t = none ∨ ¬ cutOK P σ ρ c0 j χ t s γ
  · rw [sum_eq_zero fun p _ => by rw [hzero hdeg p, mul_zero]]
    exact hRHS0
  push Not at hdeg
  obtain ⟨hlive, hβne, hcut⟩ := hdeg
  obtain ⟨β', hβ⟩ := Option.ne_none_iff_exists'.1 hβne
  obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨hroot, hχ⟩ := rootOK_of_mem_Tt P Sst σ ρ c0.D ht
  have htl : t < ℓ j := mem_range.1 (Tt_subset P Sst σ ρ c0.D j χ ht)
  set D₀ := c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s with hD₀
  have hcost := cont_cost h hχ htl γ hcut
  -- the site is `y`
  have hsite : (drt P (wDart P (σ j) χ t) γ s).map Prod.fst = some y := by
    have hc : cstF P Sst σ c0.D j χ t = ⟨(Sst \ c0.D) \ emit P (σ j) χ t, β'.1, β'.2⟩ :=
      cst_of_wDart P hβ
    have hl2 := hlive
    rw [hc] at hl2
    have hLv := (runF_isSome_iff P _ β'.1 β'.2 γ).1 hl2
    have he := Wire9.Ctx'.endV_of_live P hLv
    rw [hydef, hc, hβ, show (some β' : Option (Dart V d)) = some (β'.1, β'.2) from rfl, he]
  obtain ⟨ι, u, hyu, huD⟩ := cont_pred h j χ t γ y hsite
  obtain ⟨u₀, hdir, hu₀⟩ := h.dir
  have hDsub : c0.D ⊆ D₀ := subset_union_left.trans subset_union_left
  have hgSP := gOf_mem_SP (c0 := c0) P ht hlive
  have hb := retM_bounds (P := P) (Sst := Sst) (σ := σ) (ρ := ρ) (c0 := c0) hd W
  have hdom : ∀ p ∈ prefTree P c0.st, goodP P σ ρ c0 p j χ t s γ →
      ∀ π ∈ Join.pathsIn G (Join.resSet P c0.st D₀ p) (Join.vx P c0.st p) y,
        retM P Sst σ ρ c0 W p j χ t s γ ≤
          phiR (H := Geom.onSet G Sst) (d := d) W g (Join.joinW P c0.st p π) :=
    fun p hp hg π hπ => dom_retM P hd hdir W ht hβ h₁ hp hg hπ
  have hmain := hw V G P h.inj Sst m ℓ σ q ρ c0.α S Vb β c0.s h.α0 h.α1 h.trial h.S0 c0.st u₀
    hdir D₀ (hDsub hu₀) (fun j => hDsub (h.qD j)) hcost y ι u hyu huD sbar h.sb0 h.cov h.small B
    h.hB h.mask L hL h.thr h.loc h.β0 hβL h.sl h.hm c0.sg c0.κ₀ c0.b h.κ0 h.κ1 h.b1 h.βb c0.u
    (fun p => goodP P σ ρ c0 p j χ t s γ) (fun p => retM P Sst σ ρ c0 W p j χ t s γ)
    (2 * (W : ℝ) + 3) (phiR (H := Geom.onSet G Sst) (d := d) W g)
    (fun p => (hb p j χ t s γ).1) (fun p => (hb p j χ t s γ).2) (phiR_nonneg W g)
    (phiR_le hd W g) hdom
  rw [← h.hρw, ← h.hDw] at hmain
  have hsum := sum_phiR_le hd hdegH W hgSP c0.st.x y
  have hlive1 : liveI P Sst σ ρ c0 j χ t s γ = 1 := by simp [liveI, hlive]
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (hmain.trans ?_)
  · congr 1
    unfold retN zN
    split_ifs with hg
    · rw [hlive1, one_mul, Ctx.cZ]
      have e1 : ∀ w, nrm (ctxOf σ ρ c0 p j).ρw (ctxOf σ ρ c0 p j).s w ^ 2 = nrm2 c0.ρw c0.s w :=
        fun w => nrm_sq hρ _ w
      rw [e1]
      congr 1
      have hcw := cwf_ctxOf_eq (σ := σ) (c0 := c0) P p j χ t γ s
      show nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
        ((ctxOf σ ρ c0 p j).cWf P χ t γ s) ((drt P (wDart P (σ j) χ t) γ s).map Prod.fst))
          c0.u) = _
      rw [hcw, hsite]
    · rfl
  · have h4 : 9 + 2 * (2 * (W : ℝ) + 3) = 4 * (W : ℝ) + 15 := by ring
    rw [h4]
    have hX : 0 ≤ calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u := by positivity
    have := mul_le_mul_of_nonneg_left hsum hX
    linarith

end CriticalCounting.Walks.Prop31.Final
