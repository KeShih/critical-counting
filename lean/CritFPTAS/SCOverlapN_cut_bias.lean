import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreN_p6_ext
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCTransportN_v_bundle_node

/-!
# SC-OVERLAP node `N.cut_bias`: proof of `CutBiasStmt` (`overlap.md:63–66`, `C3-overlap.md` §5.2)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS

/-- Structural non-bias fields of `TstOK` plus a quantitative `bPlus` tail witness (`cuts.md:73`). -/
structure CutRpFor {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℝ) (O : Finset V) (c3 C3 : ℝ) (Kt : ℕ) (t : Tst V d) :
    Prop where
  sc_pos : 1 ≤ t.sc
  cut : SCCutsPre.IsCut G d t.hd (some t.tl) t.br
  adj : G.Adj t.tl t.hd
  bal : SCCutsPre.IsBal d (some t.tl) Kt t.br
  dep_lo : ∀ k ∈ SCCutsPre.relDepths d (some t.tl) t.br [], c3 * (t.sc : ℝ) ≤ k
  dep_hi : ∀ k ∈ SCCutsPre.relDepths d (some t.tl) t.br [], (k : ℝ) ≤ C3 * t.sc
  crit : ∀ γ ∈ t.br.S, lam (t.br.lab γ) = lamc d
  tail : ∃ J : ℕ, 1 ≤ J ∧ (1 : ℝ) / Real.sqrt J ≤ (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) ∧
    SCCutsPre.bPlus G d O t.tl t.hd (J + 4) ≤ (d : ℝ) ^ (-(2 * c3 * (t.sc : ℝ)))

private theorem sqrt_rpow_neg_two_mul {d : ℝ} (hd : 0 ≤ d) (c3 sc : ℝ) :
    Real.sqrt (d ^ (-(2 * c3 * sc))) = d ^ (-(c3 * sc)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
  ring_nf

/-- Single-test bias bound from `P7Stmt` and a quantitative `bPlus` tail witness (`cuts.md:73–78`). -/
theorem tst_bias_of_tail {d : ℕ} (hP7 : SCCutsPre.P7Stmt d) (lamLo c3 C3 : ℝ) (Kt : ℕ)
    (hlamLo : 0 < lamLo) (hc3 : 0 < c3) (hd2 : 2 ≤ d) :
    ∃ Cbias : ℝ, 0 ≤ Cbias ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V),
        SCCutsPre.LamOK d lamLo lam → (∀ v, v ∉ O → lam v = lamc d) →
        ∀ t : Tst V d, CutRpFor G lam O c3 C3 Kt t →
          |SCClock.hcOcc G lam (univ.erase t.tl) t.hd - (d : ℝ)⁻¹| ≤
            Cbias * (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) := by
  obtain ⟨C, hC0, hP7'⟩ := hP7
  refine ⟨2 * C, by linarith, ?_⟩
  intro V _ _ G _ hdeg lam O hlamOK hcritO t ht
  have hlamc : 0 < lamc d := lamc_pos hd2
  have hlamBound : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
    rcases hlamOK v with h0 | ⟨_, h2⟩
    · exact ⟨le_of_eq h0.symm, h0 ▸ hlamc.le⟩
    · exact ⟨by linarith, h2⟩
  have hz : lam t.hd = lamc d := by
    have := ht.crit [] ht.cut.root_mem
    rwa [ht.cut.root_lab] at this
  obtain ⟨J, hJ1, hJterm, hJbplus⟩ := ht.tail
  have hbound := hP7' V G hdeg lam O hlamBound hcritO t.tl t.hd J ht.adj hz hJ1
  have hsqrt_le : Real.sqrt (SCCutsPre.bPlus G d O t.tl t.hd (J + 4)) ≤
      Real.sqrt ((d : ℝ) ^ (-(2 * c3 * (t.sc : ℝ)))) := Real.sqrt_le_sqrt hJbplus
  have hsqrt_eq : Real.sqrt ((d : ℝ) ^ (-(2 * c3 * (t.sc : ℝ)))) =
      (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) := sqrt_rpow_neg_two_mul (by positivity) c3 (t.sc : ℝ)
  have hsqrt_final : Real.sqrt (SCCutsPre.bPlus G d O t.tl t.hd (J + 4)) ≤
      (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) := hsqrt_eq ▸ hsqrt_le
  calc |SCClock.hcOcc G lam (univ.erase t.tl) t.hd - (d : ℝ)⁻¹|
      ≤ C * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O t.tl t.hd (J + 4))) := hbound
    _ ≤ C * ((d : ℝ) ^ (-(c3 * (t.sc : ℝ))) + (d : ℝ) ^ (-(c3 * (t.sc : ℝ)))) := by gcongr
    _ = 2 * C * (d : ℝ) ^ (-(c3 * (t.sc : ℝ))) := by ring

section cutBranchHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma mem_cutBranch_S {T : SCCutsPre.Cut V d} {v γ : List (Fin (d + 1))} :
    γ ∈ (cutBranch T v).S ↔ v ++ γ ∈ T.S := by
  simp only [cutBranch, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨δ, ⟨hδ, hpref⟩, rfl⟩
    obtain ⟨r, rfl⟩ := hpref
    simpa using hδ
  · intro h
    exact ⟨v ++ γ, ⟨h, List.prefix_append v γ⟩, by simp⟩

private lemma mem_cutBranch_P {T : SCCutsPre.Cut V d} {v γ : List (Fin (d + 1))} :
    γ ∈ (cutBranch T v).P ↔ v ++ γ ∈ T.P := by
  simp only [cutBranch, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨δ, ⟨hδ, hpref⟩, rfl⟩
    obtain ⟨r, rfl⟩ := hpref
    simpa using hδ
  · intro h
    exact ⟨v ++ γ, ⟨h, List.prefix_append v γ⟩, by simp⟩

private lemma mem_cutBranch_union {T : SCCutsPre.Cut V d} {v γ : List (Fin (d + 1))} :
    γ ∈ (cutBranch T v).S ∪ (cutBranch T v).P ↔ v ++ γ ∈ T.S ∪ T.P := by
  simp only [Finset.mem_union, mem_cutBranch_S, mem_cutBranch_P]

/-- `cutBranch` at an interior child `u ++ [c] ∈ T.S` is a forward cut (`overlap.md:66`). -/
private lemma isCut_cutBranch {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x pre T) {u : List (Fin (d + 1))}
    {c : Fin (d + 1)} (hvS : u ++ [c] ∈ T.S) :
    SCCutsPre.IsCut G d (T.lab (u ++ [c])) (some (T.lab u)) (cutBranch T (u ++ [c])) := by
  set v := u ++ [c] with hvdef
  have hvne : v ≠ [] := by simp [hvdef]
  have hvdl : v.dropLast = u := by simp [hvdef]
  have huS : u ∈ T.S := SCCutsPre.dropLast_mem_S hcut (Finset.mem_union_left _ hvS)
  refine
    { root_mem := mem_cutBranch_S.2 (by simpa using hvS)
      root_lab := by simp [cutBranch]
      disj := Finset.disjoint_left.2 fun γ hS hP =>
        Finset.disjoint_left.1 hcut.disj (mem_cutBranch_S.1 hS) (mem_cutBranch_P.1 hP)
      par_mem := fun γ hγ hne => by
        rw [mem_cutBranch_S]
        have h1 := hcut.par_mem (v ++ γ) (mem_cutBranch_union.1 hγ) (by simp [hvne])
        rwa [List.dropLast_append_of_ne_nil hne] at h1
      adj := fun γ hγ hne => by
        have h1 := hcut.adj (v ++ γ) (mem_cutBranch_union.1 hγ) (by simp [hvne])
        rw [List.dropLast_append_of_ne_nil hne] at h1
        exact h1
      inj := fun γ₁ h₁ γ₂ h₂ heq => by
        have h := hcut.inj (mem_cutBranch_S.1 h₁) (mem_cutBranch_S.1 h₂) heq
        exact List.append_cancel_left h
      bdry_out := fun γ hP γ' hS =>
        hcut.bdry_out (v ++ γ) (mem_cutBranch_P.1 hP) (v ++ γ') (mem_cutBranch_S.1 hS)
      kids_inj := fun γ i j hi hj heq => by
        have hi' : (v ++ γ) ++ [i] ∈ T.S ∪ T.P := by
          simpa [List.append_assoc] using mem_cutBranch_union.1 hi
        have hj' : (v ++ γ) ++ [j] ∈ T.S ∪ T.P := by
          simpa [List.append_assoc] using mem_cutBranch_union.1 hj
        have heq' : T.lab ((v ++ γ) ++ [i]) = T.lab ((v ++ γ) ++ [j]) := by
          simpa [cutBranch, List.append_assoc] using heq
        exact hcut.kids_inj (v ++ γ) i j hi' hj' heq'
      complete := fun γ hγ z hadj => by
        rcases hcut.complete (v ++ γ) (mem_cutBranch_S.1 hγ) z hadj with
          ⟨-, hpar⟩ | ⟨hnil, -⟩ | ⟨i, hi, hlab⟩
        · by_cases hγ0 : γ = []
          · subst hγ0
            right; left
            refine ⟨rfl, ?_⟩
            simpa [hvdl] using hpar.symm
          · left
            refine ⟨hγ0, ?_⟩
            rw [List.dropLast_append_of_ne_nil hγ0] at hpar
            exact hpar
        · exact absurd hnil (by simp [hvne])
        · right; right
          refine ⟨i, mem_cutBranch_union.2 (by simpa [List.append_assoc] using hi), ?_⟩
          simpa [cutBranch, List.append_assoc] using hlab
      no_back := fun γ i hi => by
        have hi' : (v ++ γ) ++ [i] ∈ T.S ∪ T.P := by
          simpa [List.append_assoc] using mem_cutBranch_union.1 hi
        have hnb := (hcut.no_back (v ++ γ) i hi').1 (by simp [hvne])
        refine ⟨fun hγ0 => ?_, fun hγ0 => ?_⟩
        · rw [List.dropLast_append_of_ne_nil hγ0] at hnb
          simpa [cutBranch, List.append_assoc] using hnb
        · subst hγ0
          simp only [List.append_nil, hvdl] at hnb
          intro hEq
          exact hnb (Option.some.inj hEq).symm
      pre_out := fun a' ha' γ hγ => by
        obtain rfl : a' = T.lab u := (Option.some.inj ha').symm
        intro heq
        have h := hcut.inj (mem_cutBranch_S.1 hγ) huS heq
        have hlen := congrArg List.length h
        simp [hvdef] at hlen }

private lemma missing_cutBranch {pre : Option V} {T : SCCutsPre.Cut V d} {u : List (Fin (d + 1))}
    {c : Fin (d + 1)} (w : List (Fin (d + 1))) :
    SCCutsPre.missing d (some (T.lab u)) (cutBranch T (u ++ [c])) w =
      SCCutsPre.missing d pre T ((u ++ [c]) ++ w) := by
  unfold SCCutsPre.missing SCCutsPre.slotCount SCCutsPre.kidCount
  have hslot : (if w = [] ∧ some (T.lab u) = none then d + 1 else d) =
      if (u ++ [c]) ++ w = [] ∧ pre = none then d + 1 else d := by
    simp
  rw [hslot]
  congr 1
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cutBranch_union, List.append_assoc]

/-- `relDepths` of `cutBranch` equals `relDepths` of `T` shifted by `v` (`overlap.md:66`). -/
private lemma relDepths_cutBranch {pre : Option V} {T : SCCutsPre.Cut V d} {u : List (Fin (d + 1))}
    {c : Fin (d + 1)} (w : List (Fin (d + 1))) :
    SCCutsPre.relDepths d (some (T.lab u)) (cutBranch T (u ++ [c])) w =
      SCCutsPre.relDepths d pre T ((u ++ [c]) ++ w) := by
  ext k
  simp only [SCCutsPre.relDepths, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    mem_cutBranch_P, mem_cutBranch_S]
  constructor
  · rintro (⟨γ, ⟨hP, hpref⟩, rfl⟩ | ⟨γ, ⟨hS, hpref, hmiss⟩, rfl⟩)
    · left
      obtain ⟨r, rfl⟩ := hpref
      refine ⟨(u ++ [c]) ++ (w ++ r), ⟨hP, ⟨r, by simp [List.append_assoc]⟩⟩, ?_⟩
      simp; omega
    · right
      obtain ⟨r, rfl⟩ := hpref
      rw [missing_cutBranch (pre := pre)] at hmiss
      refine ⟨(u ++ [c]) ++ (w ++ r), ⟨hS, ⟨r, by simp [List.append_assoc]⟩, hmiss⟩, ?_⟩
      simp; omega
  · rintro (⟨δ, ⟨hP, hpref⟩, rfl⟩ | ⟨δ, ⟨hS, hpref, hmiss⟩, rfl⟩)
    · left
      obtain ⟨r, rfl⟩ := hpref
      refine ⟨w ++ r, ⟨by simpa [List.append_assoc] using hP, List.prefix_append w r⟩, ?_⟩
      simp; omega
    · right
      obtain ⟨r, rfl⟩ := hpref
      refine ⟨w ++ r, ⟨by simpa [List.append_assoc] using hS, List.prefix_append w r, ?_⟩, ?_⟩
      · rw [missing_cutBranch (pre := pre)]
        simpa [List.append_assoc] using hmiss
      · simp; omega

/-- Balance passes from `T` to `cutBranch T (u ++ [c])` (`overlap.md:66`). -/
private lemma isBal_cutBranch {pre : Option V} {Kb : ℕ} {T : SCCutsPre.Cut V d}
    (hbal : SCCutsPre.IsBal d pre Kb T) {u : List (Fin (d + 1))} {c : Fin (d + 1)} :
    SCCutsPre.IsBal d (some (T.lab u)) Kb (cutBranch T (u ++ [c])) := by
  intro w hw a ha b hb
  rw [relDepths_cutBranch] at ha hb
  exact hbal ((u ++ [c]) ++ w) (mem_cutBranch_S.1 hw) a ha b hb

/-- Each leaf depth below `u ++ [c]` shifts by `+1` below `u` (`overlap.md:66`). -/
private lemma succ_mem_relDepths_parent {pre : Option V} {T : SCCutsPre.Cut V d}
    {u : List (Fin (d + 1))} {c : Fin (d + 1)} {k : ℕ}
    (hk : k ∈ SCCutsPre.relDepths d pre T (u ++ [c])) :
    k + 1 ∈ SCCutsPre.relDepths d pre T u := by
  simp only [SCCutsPre.relDepths, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hk ⊢
  rcases hk with ⟨δ, ⟨hP, hpref⟩, rfl⟩ | ⟨δ, ⟨hS, hpref, hmiss⟩, rfl⟩
  · left
    obtain ⟨r, rfl⟩ := hpref
    refine ⟨(u ++ [c]) ++ r, ⟨hP, ⟨[c] ++ r, by simp [List.append_assoc]⟩⟩, ?_⟩
    simp; omega
  · right
    obtain ⟨r, rfl⟩ := hpref
    refine ⟨(u ++ [c]) ++ r, ⟨hS, ⟨[c] ++ r, by simp [List.append_assoc]⟩, hmiss⟩, ?_⟩
    simp; omega

/-- Unpacking membership in `cutTstList` (`SCOverlapDefs.lean:321`). -/
private lemma mem_cutTstList {Kb : ℕ} {T : SCCutsPre.Cut V d} {lf : List (Fin (d + 1))}
    {t : Tst V d} (ht : t ∈ cutTstList Kb T lf) :
    ∃ j : ℕ, ∃ c : Fin (d + 1),
      1 ≤ j ∧ j < lf.length ∧ 2 * Kb ≤ lf.length - j ∧
      lf.take j ++ [c] ∈ T.S ∧
      t = ⟨T.lab (lf.take j), T.lab (lf.take j ++ [c]),
           cutBranch T (lf.take j ++ [c]), lf.length - j⟩ := by
  simp only [cutTstList, List.mem_flatMap, List.mem_range] at ht
  obtain ⟨j, hjlt, ht'⟩ := ht
  by_cases hcond : 1 ≤ j ∧ 2 * Kb ≤ lf.length - j
  · rw [if_pos hcond] at ht'
    simp only [List.mem_filterMap] at ht'
    obtain ⟨c, -, hfc⟩ := ht'
    by_cases hcS : lf.take j ++ [c] ∈ T.S
    · rw [if_pos hcS] at hfc
      exact ⟨j, c, hcond.1, hjlt, hcond.2, hcS, (Option.some.inj hfc).symm⟩
    · rw [if_neg hcS] at hfc
      simp at hfc
  · rw [if_neg hcond] at ht'
    simp at ht'

end cutBranchHelpers

section biasHelpers

private lemma V0c_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    0 ≤ SCCutsPre.V0c G d y := by
  unfold SCCutsPre.V0c SCTransport.V0
  refine le_min zero_le_one (SCTransport.vb_Sop_nonneg G d ?_ y)
  intro z
  exact add_nonneg (add_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
    (SCCutsPre.N.cutCharge_nonneg hd G hdeg z)

private lemma V0c_le_Vc {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (y : V) :
    SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y := by
  unfold SCCutsPre.Vc SCTransport.Vfun
  refine le_min (min_le_left _ _) ?_
  exact le_add_of_nonneg_right (SCTransport.vb_Sop_nonneg G d hW y)

/-- One-step `bPlus` transfer along a forward child dart via `P6Stmt` (`C3-overlap.md` §5.2). -/
private lemma bPlus_step_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (hP6 : SCCutsPre.P6Stmt d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V) {z_prev z0 z1 : V}
    (h0 : G.Adj z_prev z0) (h1 : G.Adj z0 z1) (hne : z1 ≠ z_prev) (hz1O : z1 ∉ O) (J : ℕ) :
    SCCutsPre.bPlus G d O z0 z1 J ≤ (d : ℝ) * SCCutsPre.bPlus G d O z_prev z0 (J + 1) := by
  obtain ⟨_, _, hP6'⟩ := hP6
  have hcmp := (hP6' V G hdeg).1 O z_prev z0 J 1 h0 le_rfl
  have hmem : [z0, z1] ∈ SCCutsPre.survivors G O z_prev z0 1 := by
    simp only [SCCutsPre.survivors, Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨rfl, ?_, ?_⟩, rfl, ?_, ?_⟩
    · simp [G.ne_of_adj h1]
    · simp [h1]
    · simp [G.ne_of_adj h0, hne.symm]
    · simp
  have hnn : ∀ l ∈ SCCutsPre.survivors G O z_prev z0 1,
      0 ≤ ((d : ℝ)⁻¹) ^ 1 *
        SCCutsPre.bDart G d O (l.dropLast.getLastD z0) (l.getLastD z0) J := by
    intro l hl
    simp only [SCCutsPre.survivors, Finset.mem_filter, Walks.mem_pfrom] at hl
    obtain ⟨⟨hhead, -, hch⟩, hlen, -, -⟩ := hl
    rcases l with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hadj : G.Adj y0 y1 := by simpa using hch
      refine mul_nonneg (by positivity) ?_
      have hdl : [y0, y1].dropLast.getLastD y0 = y0 := by simp
      have hgl : [y0, y1].getLastD y0 = y1 := by simp
      rw [hdl, hgl]
      unfold SCCutsPre.bDart
      split_ifs with hy1O
      · exact (zero_le_one : (0 : ℝ) ≤ 1)
      · exact SCCutsPre.N.p6_ext_aux.bPlus_nonneg (by omega) hdeg O hadj.symm J
    · simp at hlen
  have hsingle := Finset.single_le_sum hnn hmem
  have hstep : (d : ℝ)⁻¹ * SCCutsPre.bPlus G d O z0 z1 J ≤
      SCCutsPre.bPlus G d O z_prev z0 (J + 1) := by
    have hcalc := hsingle.trans hcmp
    simpa [SCCutsPre.bDart, hz1O] using hcalc
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmul := mul_le_mul_of_nonneg_left hstep hdpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul] at hmul

private lemma sqrt_rpow_eq {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    Real.sqrt (d ^ a) = d ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
  congr 1; ring

private lemma one_div_sqrt_rpow {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (1 : ℝ) / Real.sqrt (d ^ a) = d ^ (-(a / 2)) := by
  rw [sqrt_rpow_eq hd.le, one_div, ← Real.rpow_neg hd.le]

end biasHelpers

/-- **[CUT-BIAS]** (`N.cut_bias`, `overlap.md:63–66`, `C3-overlap.md` §5.2). -/
theorem N.cut_bias_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) : CutBiasStmt d := by
  obtain ⟨C4, _, hC4, hP4'⟩ := hP4
  obtain ⟨C6, hC6, hP6'⟩ := hP6
  obtain ⟨C7, hC7, hP7'⟩ := hP7
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlamc : 0 < lamc d := lamc_pos hd
  intro lamLo Cb δ Kb Ccut hlo hCb hδ hKb κ hκ
  set c3 : ℝ := min (1 / (2 * (Kb : ℝ))) (κ * δ / 14) with hc3def
  have hKbpos : (0 : ℝ) < (Kb : ℝ) := by exact_mod_cast (show 0 < Kb by omega)
  have hc3pos : 0 < c3 := lt_min (by positivity) (by positivity)
  have hc3_kb : c3 ≤ 1 / (2 * (Kb : ℝ)) := min_le_left _ _
  have hc3_kd : c3 ≤ κ * δ / 14 := min_le_right _ _
  set CA : ℝ := C6 * (12 : ℝ) ^ 6 * (32 * (d : ℝ) * C4) with hCAdef
  have hCA0 : 0 ≤ CA := by positivity
  set Cboth : ℝ := C7 * (1 + max (Real.sqrt CA) (Real.sqrt (d : ℝ))) with hCbothdef
  have hCboth0 : 0 ≤ Cboth := by positivity
  set Cbias : ℝ := Cboth * (d : ℝ) ^ (c3 * (Ccut : ℝ)) with hCbiasdef
  have hCbias0 : 0 ≤ Cbias := mul_nonneg hCboth0 (Real.rpow_nonneg hdpos.le _)
  refine ⟨c3, (Kb : ℝ), Cbias, Kb, hc3pos, hCbias0, hKb, ?_⟩
  intro V _ _ G _ hdeg lam O W Gm a x pre n Vi T hRow hTR hVac hNone lf hlf t ht
  have hlfP : lf ∈ T.P := (Finset.mem_sdiff.1 hlf).1
  have hnotbad : ¬ cutBadLeaf G d O W κ pre x T lf := by
    intro hbad
    apply (Finset.mem_sdiff.1 hlf).2
    classical
    unfold cutExc
    exact Finset.mem_filter.2 ⟨hlfP, hbad⟩
  obtain ⟨j, c, hj1, hjlt, hjKb, hvS, rfl⟩ := mem_cutTstList ht
  set u := lf.take j with hudef
  set v := u ++ [c] with hvdef
  set s := lf.length - j with hsdef
  set r := SCCutsPre.rx G d W x with hrdef
  have hcut := hTR.adm.cut
  have huS : u ∈ T.S := SCCutsPre.dropLast_mem_S hcut (Finset.mem_union_left _ hvS)
  have hulen : u.length = j := List.length_take_of_le (Nat.le_of_lt hjlt)
  have hune : u ≠ [] := by intro h; rw [h] at hulen; simp at hulen; omega
  have hvne : v ≠ [] := by simp [hvdef]
  have hadj01 : G.Adj (T.lab u) (T.lab v) := by
    simpa [hvdef] using hcut.adj v (Finset.mem_union_left _ hvS) hvne
  have hs_mem : s ∈ SCCutsPre.relDepths d pre T u := by
    simp only [SCCutsPre.relDepths, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    left
    refine ⟨lf, ⟨hlfP, List.take_prefix j lf⟩, ?_⟩
    rw [hulen]
  have hlamBound : ∀ y, 0 ≤ lam y ∧ lam y ≤ lamc d := fun y => by
    rcases hRow.lam_ok y with h0 | ⟨h1, h2⟩
    · exact ⟨le_of_eq h0.symm, h0 ▸ hlamc.le⟩
    · exact ⟨by linarith, h2⟩
  have hz1_notO : T.lab v ∉ O := hTR.int_out v hvS hvne
  have hz1_crit : lam (T.lab v) = lamc d := hRow.crit (T.lab v) hz1_notO
  -- Bias bound in terms of `r = rx G d W x`, split on `pre = none` ((P2)) vs `pre = some b` ((P3)).
  have hbias_r : |SCClock.hcOcc G lam (univ.erase (T.lab u)) (T.lab v) - (d : ℝ)⁻¹| ≤
      Cboth * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
    cases pre with
    | none =>
      have hO : O = ∅ := hNone rfl
      have hVu : SCCutsPre.Vc G d W (T.lab u) ≤ (d : ℝ) ^ (-(κ * (r : ℝ))) :=
        le_of_not_gt fun hlt => hnotbad ⟨j, hj1, hjlt, hlt⟩
      -- Neighbor comparison for `Vc` via `P4Stmt` at `j = 1`.
      have hVnn : ∀ y, 0 ≤ SCCutsPre.Vc G d W y := fun y =>
        (V0c_nonneg hd G hdeg y).trans (V0c_le_Vc G hRow.W_nn y)
      have hG1 := (hP4' V G hdeg).2.1 W hRow.W_nn 1 (T.lab u)
      have hsingle : (d : ℝ)⁻¹ * SCCutsPre.Vc G d W (T.lab v) ≤
          ∑ y, Walks.greenLen G d 1 (T.lab u) y * SCCutsPre.Vc G d W y := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (SCTransport.vb_inv_le_greenLen_one G d hadj01) (hVnn (T.lab v))) ?_
        exact Finset.single_le_sum
          (fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d 1 (T.lab u) y) (hVnn y))
          (Finset.mem_univ (T.lab v))
      have hVv : SCCutsPre.Vc G d W (T.lab v) ≤
          32 * (d : ℝ) * C4 * (d : ℝ) ^ (-(κ * (r : ℝ))) := by
        have hstep : (d : ℝ)⁻¹ * SCCutsPre.Vc G d W (T.lab v) ≤
            32 * C4 * SCCutsPre.Vc G d W (T.lab u) := by
          have h := hsingle.trans hG1
          norm_num at h
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep hdpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul] at hmul
        calc SCCutsPre.Vc G d W (T.lab v)
            ≤ (d : ℝ) * (32 * C4 * SCCutsPre.Vc G d W (T.lab u)) := hmul
          _ ≤ (d : ℝ) * (32 * C4 * (d : ℝ) ^ (-(κ * (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVu (by positivity)) hdpos.le
          _ = 32 * (d : ℝ) * C4 * (d : ℝ) ^ (-(κ * (r : ℝ))) := by ring
      -- Apply `P6Stmt` (original law) and `P7Stmt` at `J = ⌈d^{κr/7}⌉₊`.
      set e : ℝ := κ * (r : ℝ) / 7 with hedef
      have he0 : 0 ≤ e := by positivity
      have hde1 : (1 : ℝ) ≤ (d : ℝ) ^ e := Real.one_le_rpow hd1 he0
      set J : ℕ := ⌈(d : ℝ) ^ e⌉₊ with hJdef
      have hJge : (d : ℝ) ^ e ≤ (J : ℝ) := Nat.le_ceil _
      have hJ1 : 1 ≤ J := by
        have : (1 : ℝ) ≤ (J : ℝ) := hde1.trans hJge
        exact_mod_cast this
      have hJlt : (J : ℝ) ≤ 2 * (d : ℝ) ^ e := by
        have := Nat.ceil_lt_add_one (a := (d : ℝ) ^ e) (Real.rpow_nonneg hdpos.le e)
        linarith
      have hJ5 : 1 + ((J + 4 : ℕ) : ℝ) ≤ 12 * (d : ℝ) ^ e := by
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        push_cast
        linarith
      have hJ5pow : (1 + ((J + 4 : ℕ) : ℝ)) ^ 6 ≤ (12 : ℝ) ^ 6 * (d : ℝ) ^ (6 * e) := by
        calc (1 + ((J + 4 : ℕ) : ℝ)) ^ 6
            ≤ (12 * (d : ℝ) ^ e) ^ 6 := pow_le_pow_left₀ (by positivity) hJ5 6
          _ = (12 : ℝ) ^ 6 * ((d : ℝ) ^ e) ^ (6 : ℕ) := by rw [mul_pow]
          _ = (12 : ℝ) ^ 6 * (d : ℝ) ^ (6 * e) := by
              congr 1
              rw [← Real.rpow_natCast ((d : ℝ) ^ e) 6, ← Real.rpow_mul hdpos.le]
              congr 1; push_cast; ring
      have hbplus : SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4) ≤
          CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 7)) := by
        rw [hO]
        have h6 := (hP6' V G hdeg).2.1 (T.lab u) (T.lab v) (J + 4) hadj01
        have hV0v : SCCutsPre.V0c G d (T.lab v) ≤
            32 * (d : ℝ) * C4 * (d : ℝ) ^ (-(κ * (r : ℝ))) :=
          (V0c_le_Vc G hRow.W_nn (T.lab v)).trans hVv
        have hpow_comb : (d : ℝ) ^ (6 * e) * (d : ℝ) ^ (-(κ * (r : ℝ))) =
            (d : ℝ) ^ (-(κ * (r : ℝ) / 7)) := by
          rw [← Real.rpow_add hdpos, hedef]; congr 1; ring
        calc SCCutsPre.bPlus G d ∅ (T.lab u) (T.lab v) (J + 4)
            ≤ C6 * (1 + ((J + 4 : ℕ) : ℝ)) ^ 6 * SCCutsPre.V0c G d (T.lab v) := h6
          _ ≤ C6 * ((12 : ℝ) ^ 6 * (d : ℝ) ^ (6 * e)) *
                (32 * (d : ℝ) * C4 * (d : ℝ) ^ (-(κ * (r : ℝ)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hJ5pow hC6) hV0v
                (V0c_nonneg hd G hdeg _) (by positivity)
          _ = CA * ((d : ℝ) ^ (6 * e) * (d : ℝ) ^ (-(κ * (r : ℝ)))) := by rw [hCAdef]; ring
          _ = CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 7)) := by rw [hpow_comb]
      have h7 := hP7' V G hdeg lam O hlamBound hRow.crit (T.lab u) (T.lab v) J
        hadj01 hz1_crit hJ1
      have hterm1 : (1 : ℝ) / Real.sqrt (J : ℝ) ≤ (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
        calc (1 : ℝ) / Real.sqrt (J : ℝ)
            ≤ (1 : ℝ) / Real.sqrt ((d : ℝ) ^ e) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hdpos e))
                (Real.sqrt_le_sqrt hJge)
          _ = (d : ℝ) ^ (-(e / 2)) := one_div_sqrt_rpow hdpos e
          _ = (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by rw [hedef]; congr 1; ring
      have hterm2 : Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4)) ≤
          Real.sqrt CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
        calc Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4))
            ≤ Real.sqrt (CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 7))) := Real.sqrt_le_sqrt hbplus
          _ = Real.sqrt CA * Real.sqrt ((d : ℝ) ^ (-(κ * (r : ℝ) / 7))) := Real.sqrt_mul hCA0 _
          _ = Real.sqrt CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
              rw [sqrt_rpow_eq hdpos.le]; congr 2; ring
      calc |SCClock.hcOcc G lam (univ.erase (T.lab u)) (T.lab v) - (d : ℝ)⁻¹|
          ≤ C7 * (1 / Real.sqrt (J : ℝ) +
              Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4))) := h7
        _ ≤ C7 * ((d : ℝ) ^ (-(κ * (r : ℝ) / 14)) +
              Real.sqrt CA * (d : ℝ) ^ (-(κ * (r : ℝ) / 14))) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC7
        _ = C7 * (1 + Real.sqrt CA) * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by ring
        _ ≤ Cboth * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hdpos.le _)
            rw [hCbothdef]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (le_max_left _ _)) hC7
    | some b =>
      set J0 : ℕ := ⌈(d : ℝ) ^ (κ * (r : ℝ))⌉₊ with hJ0def
      have hbdart : SCCutsPre.bDart G d O (T.lab (lf.take (j - 1))) (T.lab u) (J0 + 10) ≤
          (d : ℝ) ^ (-(κ * (r : ℝ))) :=
        le_of_not_gt fun hlt => hnotbad ⟨j, hj1, hjlt, hlt⟩
      have hu_notO : T.lab u ∉ O := hTR.int_out u huS hune
      have hbplus_prev : SCCutsPre.bPlus G d O (T.lab (lf.take (j - 1))) (T.lab u) (J0 + 10) ≤
          (d : ℝ) ^ (-(κ * (r : ℝ))) := by
        simpa [SCCutsPre.bDart, hu_notO] using hbdart
      have hudl : u.dropLast = lf.take (j - 1) := by
        rw [List.dropLast_eq_take, hulen, hudef, List.take_take, Nat.min_eq_left (Nat.sub_le j 1)]
      have hadj_prev : G.Adj (T.lab (lf.take (j - 1))) (T.lab u) := by
        rw [← hudl]
        exact hcut.adj u (Finset.mem_union_left _ huS) hune
      have hne_prev : T.lab v ≠ T.lab (lf.take (j - 1)) := by
        rw [← hudl]
        exact (hcut.no_back u c (Finset.mem_union_left _ hvS)).1 hune
      have hbplus_cur : SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J0 + 9) ≤
          (d : ℝ) * (d : ℝ) ^ (-(κ * (r : ℝ))) :=
        (bPlus_step_le hd ⟨C6, hC6, hP6'⟩ G hdeg O hadj_prev hadj01 hne_prev hz1_notO (J0 + 9)).trans
          (mul_le_mul_of_nonneg_left hbplus_prev hdpos.le)
      set J : ℕ := J0 + 5 with hJdef
      have hJ1 : 1 ≤ J := by omega
      have hJge : (d : ℝ) ^ (κ * (r : ℝ)) ≤ (J : ℝ) := by
        have h1 : (d : ℝ) ^ (κ * (r : ℝ)) ≤ (J0 : ℝ) := Nat.le_ceil _
        have h2 : (J0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show J0 ≤ J by omega)
        exact h1.trans h2
      have h7 := hP7' V G hdeg lam O hlamBound hRow.crit (T.lab u) (T.lab v) J
        hadj01 hz1_crit hJ1
      have hterm1 : (1 : ℝ) / Real.sqrt (J : ℝ) ≤ (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) := by
        calc (1 : ℝ) / Real.sqrt (J : ℝ)
            ≤ (1 : ℝ) / Real.sqrt ((d : ℝ) ^ (κ * (r : ℝ))) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hdpos _))
                (Real.sqrt_le_sqrt hJge)
          _ = (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) := one_div_sqrt_rpow hdpos _
      have hterm2 : Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4)) ≤
          Real.sqrt (d : ℝ) * (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) := by
        have hJ4 : J + 4 = J0 + 9 := by omega
        rw [hJ4]
        calc Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J0 + 9))
            ≤ Real.sqrt ((d : ℝ) * (d : ℝ) ^ (-(κ * (r : ℝ)))) := Real.sqrt_le_sqrt hbplus_cur
          _ = Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) ^ (-(κ * (r : ℝ)))) :=
              Real.sqrt_mul hdpos.le _
          _ = Real.sqrt (d : ℝ) * (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) := by
              rw [sqrt_rpow_eq hdpos.le]; congr 2; ring
      have hexp_le : (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) ≤ (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by
          have : 0 ≤ κ * (r : ℝ) := by positivity
          linarith)
      calc |SCClock.hcOcc G lam (univ.erase (T.lab u)) (T.lab v) - (d : ℝ)⁻¹|
          ≤ C7 * (1 / Real.sqrt (J : ℝ) +
              Real.sqrt (SCCutsPre.bPlus G d O (T.lab u) (T.lab v) (J + 4))) := h7
        _ ≤ C7 * ((d : ℝ) ^ (-(κ * (r : ℝ) / 2)) +
              Real.sqrt (d : ℝ) * (d : ℝ) ^ (-(κ * (r : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC7
        _ = C7 * (1 + Real.sqrt (d : ℝ)) * (d : ℝ) ^ (-(κ * (r : ℝ) / 2)) := by ring
        _ ≤ Cboth * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := by
            refine mul_le_mul ?_ hexp_le (Real.rpow_nonneg hdpos.le _) hCboth0
            rw [hCbothdef]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_right _ _)) hC7
  -- Convert `d^{-(κr/14)}` to `d^{c3*Ccut} * d^{-(c3*s)}` via `s ≤ lf.length ≤ n + Ccut ≤ r/δ + Ccut`.
  have hbias_s : |SCClock.hcOcc G lam (univ.erase (T.lab u)) (T.lab v) - (d : ℝ)⁻¹| ≤
      Cbias * (d : ℝ) ^ (-(c3 * (s : ℝ))) := by
    have hs_le_nc : s ≤ n + Ccut := (Nat.sub_le lf.length j).trans (hTR.adm.depth.1 lf hlfP)
    have hcomp : δ * (n : ℝ) ≤ (r : ℝ) := hTR.comp
    have hs_le_r : (s : ℝ) ≤ (r : ℝ) / δ + (Ccut : ℝ) := by
      have h1 : (s : ℝ) ≤ (n : ℝ) + (Ccut : ℝ) := by exact_mod_cast hs_le_nc
      have h2 : (n : ℝ) ≤ (r : ℝ) / δ := (le_div_iff₀ hδ).2 (by linarith)
      linarith
    have hc3_div : c3 / δ ≤ κ / 14 := (div_le_iff₀ hδ).2 (by linarith [hc3_kd])
    have hexp : -(κ * (r : ℝ) / 14) ≤ c3 * (Ccut : ℝ) + -(c3 * (s : ℝ)) := by
      have h1 : c3 * (s : ℝ) ≤ c3 * ((r : ℝ) / δ + (Ccut : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_le_r hc3pos.le
      have h2 : c3 * ((r : ℝ) / δ) ≤ (κ / 14) * (r : ℝ) := by
        rw [show c3 * ((r : ℝ) / δ) = (c3 / δ) * (r : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc3_div (Nat.cast_nonneg r)
      linarith
    have hrpow : (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) ≤
        (d : ℝ) ^ (c3 * (Ccut : ℝ)) * (d : ℝ) ^ (-(c3 * (s : ℝ))) := by
      rw [← Real.rpow_add hdpos]
      exact Real.rpow_le_rpow_of_exponent_le hd1 hexp
    calc |SCClock.hcOcc G lam (univ.erase (T.lab u)) (T.lab v) - (d : ℝ)⁻¹|
        ≤ Cboth * (d : ℝ) ^ (-(κ * (r : ℝ) / 14)) := hbias_r
      _ ≤ Cboth * ((d : ℝ) ^ (c3 * (Ccut : ℝ)) * (d : ℝ) ^ (-(c3 * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrpow hCboth0
      _ = Cbias * (d : ℝ) ^ (-(c3 * (s : ℝ))) := by rw [hCbiasdef]; ring
  -- Assemble all fields of `TstOK` plus `t.sc ≤ lf.length`.
  refine ⟨?_, Nat.sub_le lf.length j⟩
  refine
    { sc_pos := by dsimp; omega
      cut := isCut_cutBranch hcut hvS
      bal := isBal_cutBranch hTR.adm.bal
      dep_lo := fun k hk => by
        dsimp at hk ⊢
        rw [relDepths_cutBranch, List.append_nil] at hk
        have hk1 : k + 1 ∈ SCCutsPre.relDepths d pre T u := succ_mem_relDepths_parent hk
        have hsle : s ≤ Kb * (k + 1) := hTR.adm.bal u huS s hs_mem (k + 1) hk1
        have hkpos : 1 ≤ k := by nlinarith
        have h2k : s ≤ 2 * Kb * k := by nlinarith
        have h2kr : (s : ℝ) ≤ 2 * (Kb : ℝ) * (k : ℝ) := by exact_mod_cast h2k
        have h1 : (1 / (2 * (Kb : ℝ))) * (s : ℝ) ≤ (k : ℝ) := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]
          linarith
        exact (mul_le_mul_of_nonneg_right hc3_kb (Nat.cast_nonneg s)).trans h1
      dep_hi := fun k hk => by
        dsimp at hk ⊢
        rw [relDepths_cutBranch, List.append_nil] at hk
        have hk1 : k + 1 ∈ SCCutsPre.relDepths d pre T u := succ_mem_relDepths_parent hk
        have hkle : k + 1 ≤ Kb * s := hTR.adm.bal u huS (k + 1) hk1 s hs_mem
        have : k ≤ Kb * s := by omega
        exact_mod_cast this
      crit := fun γ hγ => by
        dsimp at hγ ⊢
        have hvγS : v ++ γ ∈ T.S := mem_cutBranch_S.1 hγ
        exact hRow.crit (T.lab (v ++ γ)) (hTR.int_out (v ++ γ) hvγS (by simp [hvne]))
      bias := hbias_s }

end CritFPTAS.SCOverlap
