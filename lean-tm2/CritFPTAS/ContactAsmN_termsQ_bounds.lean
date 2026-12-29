import CritFPTAS.ContactAsmDefsNodes

/-!
# Node CA-KD (`termsQ_bounds`): the bounds of `I4.a5_term_decomp` for the listed Q-terms

Design: `formalization/reports/CONTACTASM-design.md` (DAG §4). Root analogue:
`I4.a5_term_decomp` (`IntegT4Nodes.lean:96`), proved by `a5_term_decomp_proof`
(`IntegT4KDF.lean:337`). May assume CA-I `tidxL_spec`, CA-TC `tabConst_jointQ`,
CA-TB `tabBound_jointQ`.

**REUSE FIRST** (recorded, see also the report): the shape lemma `termOfE_shape` below is a
verbatim copy of `I4.termOf_shape` (`IntegT4KDF.lean:110`) with `kTerm`/`termOf` replaced by
`kTermE`/`termOfE` (`ContactAsmDefs.lean`); `kTermE_size_le` is a verbatim copy of
`I4.kTerm_size_le` (`IntegT4KDF.lean:152`), since `JTerm.size` (`IntegT4Base.lean:166`) does not
read the `tab` field. The list/Finset conversion (`tidxL_spec` + `List.sum_toFinset` +
`List.toFinset_card_of_nodup`) is the pattern of `a5C_eq_termsQ_of`
(`ContactAsmDefsNodes.lean:214`). The numeric bounds reuse `I4.sum_abs_sigma_le`,
`I4.card_TIdx_le`, `I4.pow_bound_lin`, `I4.Kmax_pos`, `I4.KMix_adm`, `I4.KMix_size_le`,
`I4.comp_size_le_mix`, `I4.sizeQ_coef_le_mix`, `I4.sizeQ_mul_le` verbatim (all already in scope
via `ContactAsmDefs → IntegT4Nodes → IntegT4KDF/IntegT4KDB/IntegT4KD`). Negative search: no
existing lemma already states the `termsE`-indexed form of these bounds (`termsQ_bounds` is the
first Q-side statement of this shape).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace CritFPTAS.ContactAsm

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ sizeQ_mul_le)

variable {d : ℕ}

section Shape

variable {V : Type} [Fintype V] [DecidableEq V] {rt : ℕ} (tab : LocalTable d rt)

/-- **Every Q-term is a scheduled Q-term of a mixture component**, exactly as `I4.termOf_shape`
(`IntegT4KDF.lean:110`) but for `termOfE`/`kTermE` (`ContactAsmDefs.lean`): the only change from
the root proof is the table-construction primitive (`kTermE`, which uses `ballReadQ`, in place of
`kTerm`, which uses `ballRead`); every other ingredient (`gamA`, `gamB`, `Q0`, `Kmax`, `specA1`,
`specA2`, `specB0`, `specB1`, their bounds) is table-read-independent and reused verbatim. -/
theorem termOfE_shape (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (ℓ₀ : Letter d) (i : TIdx x t) :
    ∃ (s' sm h s₀ : ℕ) (c : Bool) (j : Fin (KMix x c sm).len) (ℓs : Letter d) (useStep : Bool)
      (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (γ κ : ℚ),
      termOfE tab P tabs sEs x t cmp ℓ₀ i = kTermE tab P tabs sEs t (tabs s') (sEs s') h
        ((KMix x c sm).comp j) s₀ ℓs useStep spec (γ * κ * (KMix x c sm).coef j) ∧
      t ≤ h ∧ h ≤ t + 1 ∧ (∀ key ℓ, |spec key ℓ| ≤ 1) ∧
      (∀ key ℓ, sizeQ (spec key ℓ) ≤ SB tab + 1) ∧
      |γ| ≤ 2 ∧ sizeQ γ ≤ SGam d ∧ |κ| ≤ Kmax tab ∧ sizeQ κ ≤ SKap tab := by
  have hd1 : 1 ≤ d := by omega
  rcases i with ⟨c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩
  · refine ⟨t, t, t, t, c, j, ℓ₀, false, fun _ _ => 0, gamA P cmp t, Q0 d cmp c, rfl, le_rfl,
      by omega, fun _ _ => by simp, fun _ _ => by rw [sizeQ_zero']; omega, abs_gamA_le P cmp t,
      sizeQ_gamA_le P cmp t, abs_Q0_le tab hd1 cmp c, sizeQ_Q0_le tab cmp c⟩
  · refine ⟨t, t, t + 1, t, c, j, ℓ₀, false, specA1 tab cmp c, gamA P cmp t, Kmax tab, rfl,
      by omega, le_rfl, fun key ℓ' => abs_specA1_le tab hd1 cmp c key ℓ', fun key ℓ' => ?_,
      abs_gamA_le P cmp t, sizeQ_gamA_le P cmp t, abs_Kmax_le tab hd1, sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ₀, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t + 1, t + 1, t + 1, t, c, j, ℓ, true, specA2 tab cmp ℓ c, gamA P cmp t, Kmax tab,
      rfl, by omega, le_rfl, fun key ℓ' => abs_specA2_le tab hd1 cmp ℓ c key ℓ',
      fun key ℓ' => ?_, abs_gamA_le P cmp t, sizeQ_gamA_le P cmp t, abs_Kmax_le tab hd1,
      sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t - 1, t - 1, t, t - 1, c, j, ℓ₀, false, specB0 tab cmp c, gamB P t, Kmax tab, rfl,
      le_rfl, by omega, fun key ℓ' => abs_specB0_le tab hd1 cmp c key ℓ', fun key ℓ' => ?_,
      abs_gamB_le P t, sizeQ_gamB_le P t, abs_Kmax_le tab hd1, sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ₀, key, ℓ')
    dsimp only at this
    omega
  · refine ⟨t - 1 + 1, t - 1 + 1, t, t - 1, c, j, ℓ, true, specB1 tab cmp ℓ c, gamB P t,
      Kmax tab, rfl, le_rfl, by omega, fun key ℓ' => abs_specB1_le tab hd1 cmp ℓ c key ℓ',
      fun key ℓ' => ?_, abs_gamB_le P t, sizeQ_gamB_le P t, abs_Kmax_le tab hd1,
      sizeQ_Kmax_le tab⟩
    have := sizeQ_le_SB tab (cmp, c, ℓ, key, ℓ')
    dsimp only at this
    omega

/-- **The size of a scheduled Q-term**, exactly `I4.kTerm_size_le` (`IntegT4KDF.lean:152`) for
`kTermE`: `JTerm.size` (`IntegT4Base.lean:166`) does not read the `tab` field, so the bound is
identical to the root one. -/
theorem kTermE_size_le (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (t : ℕ) (𝔗K : PublicTable V d) (sK : SuppEnum 𝔗K)
    (h : ℕ) (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (σ : ℚ) :
    (kTermE tab P tabs sEs t 𝔗K sK h cp s₀ ℓs useStep spec σ).τ.size ≤
      2 * cp.size + SB tab + 3 + h + (tabs t).k + sizeQ σ := by
  show cp.r + (cp.size + SB tab + 3) + h + (tabs t).k +
    ∑ i, (sizeQ (cp.u i) + sizeQ (cp.v i)) + sizeQ σ ≤ _
  have : cp.r + ∑ i, (sizeQ (cp.u i) + sizeQ (cp.v i)) ≤ cp.size := by
    unfold CPRepT.size; omega
  omega

/-- **Well-formedness of a scheduled Q-term**, exactly `I4.kTerm_contr`
(`IntegT4KDB.lean:117`) for `kTermE`: the contractivity data (`A`, `abits`, `uK`, `vK`, `hU`,
`h`) of `specTermQ`/`mkJ` does not read the `tab` field either, so the proof term is identical. -/
theorem kTermE_contr (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (t : ℕ) (𝔗K : PublicTable V d) (sK : SuppEnum 𝔗K)
    (h : ℕ) {cp : CPRepT V d} (hc : cp.Admissible) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    {spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ} (hs : ∀ key ℓ, |spec key ℓ| ≤ 1)
    (hsb : ∀ key ℓ, sizeQ (spec key ℓ) ≤ SB tab + 1) (σ : ℚ) (hh1 : t ≤ h) (hh2 : h ≤ t + 1) :
    (kTermE tab P tabs sEs t 𝔗K sK h cp s₀ ℓs useStep spec σ).τ.Contr := by
  refine ⟨fun κ => ?_, fun κ i j => ?_, hc.1, hc.2.1, hh1, hh2⟩
  · exact sched_contr P rt _ hc s₀ ℓs useStep hs _ _ _ _ _
  · have := sched_bits P rt (substTab 𝔗K s₀ ℓs).k cp s₀ ℓs useStep hsb κ.1 κ.2.1 κ.2.2.1
      κ.2.2.2.1 (κ.2.2.2.2.drop (tabs t).k) i j
    show sizeQ (sched P rt (substTab 𝔗K s₀ ℓs).k cp s₀ ℓs useStep spec κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1
      (κ.2.2.2.2.drop (tabs t).k) i j) ≤ cp.size + SB tab + 3
    omega

/-- The joint table of a scheduled Q-term, unfolded (`kTermE`/`specTermQ`/`mkJ`,
`ContactAsmDefs.lean`): the same shape consumed by CA-TC/CA-TB. -/
theorem kTermE_tab_eq (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (t : ℕ) (𝔗K : PublicTable V d) (sK : SuppEnum 𝔗K)
    (h : ℕ) (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (σ : ℚ) :
    (kTermE tab P tabs sEs t 𝔗K sK h cp s₀ ℓs useStep spec σ).τ.tab =
      (tabs t).append ((substTab 𝔗K s₀ ℓs).append (ballReadQ P (rt + 2))) := rfl

/-- The scale of a Q-term matches the scale of the corresponding root `I4.termOf` term (same
case match, same literal scale argument; only the joint table, built with `ballReadQ`, differs). -/
theorem termOfE_sigma_eq (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool)
    (ℓ₀ : Letter d) (i : TIdx x t) :
    (termOfE tab P tabs sEs x t cmp ℓ₀ i).τ.σ = (termOf tab P tabs x t cmp ℓ₀ i).σ := by
  rcases i with ⟨c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ | ⟨c, j⟩ | ⟨ℓ, c, j⟩ <;> rfl

end Shape

/-- **Node CA-KD (`termsQ_bounds`)**: proved from CA-I (`tidxL_spec`), CA-TC
(`tabConst_jointQ`), CA-TB (`tabBound_jointQ`). Mirrors `I4.a5_term_decomp_proof`
(`IntegT4KDF.lean:337`) at the same joint constants `(a, CJ + (CJ + CBc d a (rt + 2)),
k₀ + (k₀ + 1))` and the same exponent `C₁`, converting the root's `Fin m`/`TIdx x t` indexing to
list membership in `termsE` via `tidxL_spec` (`Nodup` + totality ⇒ `(tidxL x t).toFinset =
Finset.univ`, as in `a5C_eq_termsQ_of`, `ContactAsmDefsNodes.lean:214`), and replacing the root's
`tabConst_joint`/`tabBound_joint` (`ballRead`) by the assumed `tabConst_jointQ`/`tabBound_jointQ`
(`ballReadQ`) at exactly the same `(𝔗U, 𝔗K, s, ℓs) = (tabs t, tabs s', s₀, ℓs)` produced by
`termOfE_shape`. -/
theorem termsQ_bounds_proof (H_I : P_tidxL_spec (d := d)) (H_TC : P_tabConst_jointQ (d := d))
    (H_TB : P_tabBound_jointQ (d := d)) : P_termsQ_bounds (d := d) := by
  intro hd rt tab a CJ k₀ ha hCJ
  classical
  have hd1 : 1 ≤ d := by omega
  set NL := Fintype.card (Letter d) with hNL
  set Cσ : ℕ := ⌈2 * Kmax tab * (6 + 4 * (NL : ℚ))⌉₊ with hCσ
  set CL : ℕ := 6 + 4 * NL with hCL
  set Cc : ℕ := 28 + SB tab + k₀ + SGam d + SKap tab with hCc
  set CW : ℕ := (4 * k₀ + 2) + 1 + qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ (rt + 2)) with hCW
  set C₁ : ℕ := Cσ + (CL + 1) + (Cc + 4) + CW with hC₁
  refine ⟨C₁, ?_⟩
  intro V _ _ P tabs sEs Lv x t ρ cmp htc h1 h2 hg
  obtain ⟨hnd, hall⟩ := H_I x t
  have huniv : (tidxL x t).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hall i)
  have hmemQ : ∀ τE ∈ termsE tab hd P tabs sEs x t cmp,
      ∃ i : TIdx x t, termOfE tab P tabs sEs x t cmp (ell0 hd) i = τE := by
    intro τE hτE
    rw [termsE] at hτE
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hτE
    exact ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `sigTot` bound.
    have hsig : sigTot (termsE tab hd P tabs sEs x t cmp) =
        ((tidxL x t).map fun i => |(termOf tab P tabs x t cmp (ell0 hd) i).σ|).sum := by
      unfold sigTot termsE
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      show |(termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.σ| = _
      rw [termOfE_sigma_eq]
    rw [hsig, ← List.sum_toFinset _ hnd, huniv]
    have hsum := sum_abs_sigma_le tab hd P tabs x t cmp (ell0 hd) hg
    have hCσ' : 2 * Kmax tab * (6 + 4 * (NL : ℚ)) ≤ Cσ := Nat.le_ceil _
    have hρ : (0 : ℚ) ≤ ρ := Nat.cast_nonneg ρ
    have hle : (Cσ : ℚ) ≤ (C₁ : ℚ) := by exact_mod_cast (by omega : Cσ ≤ C₁)
    have hK0 : 0 ≤ 2 * Kmax tab * (6 + 4 * (NL : ℚ)) := by
      have := Kmax_pos tab hd1; positivity
    calc (Finset.univ : Finset (TIdx x t)).sum
            (fun i => |(termOf tab P tabs x t cmp (ell0 hd) i).σ|)
        ≤ 2 * Kmax tab * (6 + 4 * (NL : ℚ)) * ((ρ : ℚ) + 1) := hsum
      _ ≤ (C₁ : ℚ) * ((ρ : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (hCσ'.trans hle) (by linarith)
      _ = (ρ : ℚ) * (C₁ : ℚ) + (C₁ : ℚ) := by ring
  · -- `length` bound.
    have hlen : (termsE tab hd P tabs sEs x t cmp).length = Fintype.card (TIdx x t) := by
      unfold termsE
      rw [List.length_map, ← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ]
    rw [hlen]
    have hcard := card_TIdx_le x t
    set Y := Fintype.card V + x.1.size + x.2.size + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have h1' : Fintype.card (TIdx x t) ≤ CL * Y :=
      hcard.trans (Nat.mul_le_mul_left _ (by omega))
    exact (pow_bound_lin hY2 h1').trans (Nat.pow_le_pow_right (by omega) (by omega))
  · -- per-term bounds.
    intro τE hτE
    obtain ⟨i, hi⟩ := hmemQ τE hτE
    subst hi
    obtain ⟨s', sm, h, s₀, c, j, ℓs, useStep, spec, γ, κ, heq, hh1, hh2, hs, hsb, hγ, hγs, hκ,
      hκs⟩ := termOfE_shape tab hd P tabs sEs x t cmp (ell0 hd) i
    have hContrHU : (termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.Contr ∧
        (termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.hU = t := by
      rw [heq]
      exact ⟨kTermE_contr tab P tabs sEs t (tabs s') (sEs s') h (KMix_adm h1 h2 c sm j) s₀ ℓs
        useStep hs hsb _ hh1 hh2, rfl⟩
    have hTC : TabConst a (CJ + (CJ + CBc d a (rt + 2))) (k₀ + (k₀ + 1))
        (termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.tab := by
      rw [heq, kTermE_tab_eq]
      exact H_TC P (rt + 2) ha (htc t) (htc s') s₀ ℓs
    have hSize : (termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.size ≤
        (x.1.size + x.2.size + t + 2) ^ C₁ := by
      rw [heq]
      set Y := x.1.size + x.2.size + t + 2 with hY
      have hY2 : 2 ≤ Y := by omega
      have hsz := kTermE_size_le tab P tabs sEs t (tabs s') (sEs s') h ((KMix x c sm).comp j) s₀
        ℓs useStep spec (γ * κ * (KMix x c sm).coef j)
      have hcp := (comp_size_le_mix (KMix x c sm) j).trans (KMix_size_le x c sm)
      have hq := (sizeQ_coef_le_mix (KMix x c sm) j).trans (KMix_size_le x c sm)
      have hσ : sizeQ (γ * κ * (KMix x c sm).coef j) ≤
          sizeQ γ + sizeQ κ + sizeQ ((KMix x c sm).coef j) := by
        have := sizeQ_mul_le (γ * κ) ((KMix x c sm).coef j)
        have := sizeQ_mul_le γ κ
        omega
      have hk : (tabs t).k ≤ k₀ := (htc t).1
      have hA : (kTermE tab P tabs sEs t (tabs s') (sEs s') h ((KMix x c sm).comp j) s₀ ℓs
          useStep spec (γ * κ * (KMix x c sm).coef j)).τ.size ≤ (Cc + 3) * Y := by
        have hle1 : 2 * ((KMix x c sm).comp j).size + SB tab + 3 + h + (tabs t).k +
            sizeQ (γ * κ * (KMix x c sm).coef j) ≤ 3 * (x.1.size + x.2.size) + t + Cc := by
          rw [hCc]; omega
        have h3 : 3 * (x.1.size + x.2.size) + t + Cc ≤ (Cc + 3) * Y := by rw [hY]; nlinarith
        omega
      exact (pow_bound_lin hY2 hA).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hTB : ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        ∃ K' Ns' mm' B' : ℕ, TabBound (termOfE tab P tabs sEs x t cmp (ell0 hd) i).τ.tab
          K' Ns' mm' B' ∧ tabW d K' Ns' mm' B' ≤ (tabW d K Ns mm B + 2) ^ C₁ := by
      intro K Ns mm B hTBK
      rw [heq, kTermE_tab_eq]
      obtain ⟨K', Ns', mm', B', hb, hw⟩ := H_TB P (rt + 2) P.root (ell0 hd) (htc t).1 (htc s').1
        (hTBK t) (hTBK s') s₀ ℓs
      exact ⟨K', Ns', mm', B', hb, hw.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
    exact ⟨hContrHU.1, hContrHU.2, hTC, hSize, hTB⟩

end CritFPTAS.ContactAsm
