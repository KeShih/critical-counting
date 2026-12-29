import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteEU4N_kl_lift_jointLaw2
import CritFPTAS.ConcreteD4N_n17_rows4
import CritFPTAS.ConcreteDN_bb_backbone
import CritFPTAS.SCB26Final
import CritFPTAS.SCStopsLib
import CritFPTAS.SCPathCountBasic

/-! # ConcreteEU4 node proof: `n17_of_lvn17` (`LVN17Stmt` → `SCStops.Sys.N17Iface` on `jointLaw2`) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsSrc bbOf bv sysOf)
open CritFPTAS.SC.Phi
open CritFPTAS.AH

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma WtB_pos_eu {δ' : ℝ} (hδ : 0 < δ') (c0 : ℕ) : 0 < SCStops.WtB δ' c0 := by
  have hq0 : 0 < Real.exp (-δ') := Real.exp_pos _
  have hq1 : Real.exp (-δ') < 1 := by
    simpa using Real.exp_lt_exp.2 (show -δ' < 0 by linarith)
  have h1q : 0 < 1 - Real.exp (-δ') := by linarith
  have hc0 : (0 : ℝ) ≤ (c0 : ℝ) := Nat.cast_nonneg c0
  unfold SCStops.WtB
  have h1 : 0 < Real.exp (-δ') / (1 - Real.exp (-δ')) ^ 2 := by positivity
  have h2 : 0 ≤ (c0 : ℝ) / (1 - Real.exp (-δ')) := by positivity
  linarith

private lemma zN5_nonneg_n17 (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (L : List V) : 0 ≤ SCLevels.zN5 G d L := by
  unfold SCLevels.zN5
  refine add_nonneg ?_ (sum_nonneg fun x _ => (SCCutsPre.V0c_pos hd V G hdeg x).le)
  unfold SCPathCount.pcN1a
  have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
  have hsup : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
      (fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) :=
    le_trans (div_nonneg (SCPathCount.pairLen_nonneg L 0) (by positivity))
      (le_sup' (f := fun l => SCPathCount.pairLen G d L l / ((1 : ℝ) + l) ^ 2) h0)
  exact add_nonneg zero_le_one hsup

/-- Lower vacancy bound under `muC P.GS d`: `1 / (1 + λ_c) ≤ 1 - E[σ_a]` (`levels.md:255`). -/
private lemma one_sub_ex_occB_ge_eu (hd : 2 ≤ d) (P : DirectedProblem V d) (a : V) :
    1 / (1 + lamc d) ≤ 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hwt0 : ∀ τ : V → Bool, 0 ≤ SCProb.hcWeight P.GS (fun _ => lamc d) τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact prod_nonneg fun _ _ => hlam.le
    · exact le_rfl
  have hZpos : 0 < ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
    have h0 : 0 < SCProb.hcWeight P.GS (fun _ => lamc d) (fun _ => false) := by
      unfold SCProb.hcWeight
      have hemp : SCProb.occSet (fun _ : V => false) = ∅ := by ext x; simp [SCProb.occSet]
      rw [hemp, if_pos (by simp [IsIndep]), prod_empty]
      exact one_pos
    exact lt_of_lt_of_le h0 (single_le_sum (fun τ _ => hwt0 τ) (mem_univ _))
  set S1 : Finset (V → Bool) := univ.filter (fun σ => σ a = true)
  set S0 : Finset (V → Bool) := univ.filter (fun σ => σ a = false)
  have hratio : ∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ ≤
      lamc d * ∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ := by
    rw [mul_sum]
    have hbij : ∑ σ ∈ S1, lamc d * SCProb.hcWeight P.GS (fun _ => lamc d) (Function.update σ a false) =
        ∑ τ ∈ S0, lamc d * SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
      refine Finset.sum_bij' (fun σ _ => Function.update σ a false)
        (fun τ _ => Function.update τ a true) ?_ ?_ ?_ ?_ ?_
      · intro σ _; simp [S0]
      · intro τ _; simp [S1]
      · intro σ hσ; funext x
        by_cases hxa : x = a
        · subst hxa; simp [(mem_filter.1 hσ).2]
        · simp [Function.update, hxa]
      · intro τ hτ; funext x
        by_cases hxa : x = a
        · subst hxa; simp [(mem_filter.1 hτ).2]
        · simp [Function.update, hxa]
      · intro _ _; rfl
    rw [← hbij]
    refine sum_le_sum fun σ hσ => ?_
    have hσa : σ a = true := (mem_filter.1 hσ).2
    have ha_mem : a ∈ SCProb.occSet σ := by simp [SCProb.occSet, hσa]
    have hocc : SCProb.occSet (Function.update σ a false) = (SCProb.occSet σ).erase a := by
      ext x; by_cases hxa : x = a
      · subst hxa; simp [SCProb.occSet]
      · simp [SCProb.occSet, Function.update, hxa]
    unfold SCProb.hcWeight
    split_ifs with h1 h2
    · rw [hocc]
      exact le_of_eq (Finset.mul_prod_erase (SCProb.occSet σ) (fun _ => lamc d) ha_mem).symm
    · exfalso; apply h2; rw [hocc]
      intro u hu v hv; exact h1 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
    · exact mul_nonneg hlam.le (prod_nonneg fun _ _ => hlam.le)
    · simp
  have hpart : (∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ) +
      (∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ) =
      ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ := by
    have hdisj : Disjoint S1 S0 := disjoint_left.2 fun σ h1 h0 => by
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h0).2; simp_all
    have hunion : S1 ∪ S0 = univ := by
      ext σ; simp only [S1, S0, mem_union, mem_filter, mem_univ, true_and]
      cases σ a <;> simp
    rw [← sum_union hdisj, hunion]
  have hex : SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) =
      (∑ σ ∈ S1, SCProb.hcWeight P.GS (fun _ => lamc d) σ) /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) := by
    unfold SCCutsPre.Ex SCCutsPre.muC SCProb.hcMu SCCutsPre.occB
    rw [sum_div]
    have h1 : ∀ σ : V → Bool,
        SCProb.hcWeight P.GS (fun _ => lamc d) σ /
          (∑ τ, SCProb.hcWeight P.GS (fun _ => lamc d) τ) * (if σ a = true then 1 else 0) =
        if σ a = true then
          SCProb.hcWeight P.GS (fun _ => lamc d) σ /
            (∑ τ, SCProb.hcWeight P.GS (fun _ => lamc d) τ) else 0 := fun σ => by
      split_ifs <;> ring
    simp_rw [h1, ← sum_filter]; rfl
  have hone_sub : 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) =
      (∑ σ ∈ S0, SCProb.hcWeight P.GS (fun _ => lamc d) σ) /
        (∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ) := by
    rw [hex, one_sub_div hZpos.ne', ← hpart]; congr 1; ring
  rw [hone_sub, div_le_div_iff₀ (by linarith) hZpos]; nlinarith

private lemma sRow_sub_inv_d_sq_le_one_eu (hd : 2 ≤ d) (P : DirectedProblem V d) {a x : V}
    (hadj : P.GS.Adj a x) :
    (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)) ^ 2 ≤ 1 := by
  have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hden : 0 < 1 - SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) (one_sub_ex_occB_ge_eu hd P a)
  have hnum0 : 0 ≤ SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB x) :=
    sum_nonneg fun σ _ => mul_nonneg (hprob.1 σ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
  have hsum : SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB a) +
      SCCutsPre.Ex (SCCutsPre.muC P.GS d) (SCCutsPre.occB x) ≤ 1 := by
    unfold SCCutsPre.Ex; rw [← sum_add_distrib]
    calc ∑ σ, (SCCutsPre.muC P.GS d σ * SCCutsPre.occB a σ +
            SCCutsPre.muC P.GS d σ * SCCutsPre.occB x σ)
        ≤ ∑ σ, SCCutsPre.muC P.GS d σ := by
          refine sum_le_sum fun σ _ => ?_
          by_cases hμ0 : SCCutsPre.muC P.GS d σ = 0
          · simp [hμ0]
          · have hpos : 0 < SCCutsPre.muC P.GS d σ := lt_of_le_of_ne (hprob.1 σ) (Ne.symm hμ0)
            have hind : IsIndep P.GS (SCProb.occSet σ) := by
              unfold SCCutsPre.muC SCProb.hcMu SCProb.hcWeight at hpos
              by_contra hni; rw [if_neg hni, zero_div] at hpos; exact lt_irrefl 0 hpos
            unfold SCCutsPre.occB
            cases ha : σ a <;> cases hx : σ x
            · simp; exact hprob.1 σ
            · simp
            · simp
            · exfalso; exact hind a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hadj
      _ = 1 := hprob.2
  have hs0 : 0 ≤ SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x := div_nonneg hnum0 hden.le
  have hs1 : SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x ≤ 1 := (div_le_one hden).2 (by linarith)
  have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hd1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
  have habs : |SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [sq_abs (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ))]

private lemma sRow_sub_inv_d_sq_le_vertexCost_eu (hd : 2 ≤ d) (P : DirectedProblem V d) {a x : V}
    (hadj : P.GS.Adj a x) :
    (SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ)) ^ 2 ≤
      2 * (1 + lamc d) ^ 2 * AH.vertexCost P a := by
  have hma := ConcreteD4.N17.ex_muC_occB_eq_gibbsMarg hd P hadj.2.1
  have hmx := ConcreteD4.N17.ex_muC_occB_eq_gibbsMarg hd P hadj.2.2
  have hlb : 1 / (1 + lamc d) ≤ 1 - AH.gibbsMarg P a := hma ▸ one_sub_ex_occB_ge_eu hd P a
  have hden : 0 < 1 - AH.gibbsMarg P a :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) hlb
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd1' : (d : ℝ) + 1 ≠ 0 := by linarith
  have hp0_ne : (1 : ℝ) - AH.p0 d ≠ 0 := sub_ne_zero.2 (AH.p0_lt_one (by omega)).ne'
  have hp_id : AH.p0 d / (1 - AH.p0 d) = 1 / (d : ℝ) := by
    unfold AH.p0; field_simp [hd0.ne', hd1']; ring
  have hdiff : SCCutsPre.sRow (SCCutsPre.muC P.GS d) a x - 1 / (d : ℝ) =
      (AH.biasAt P x + (1 / (d : ℝ)) * AH.biasAt P a) / (1 - AH.gibbsMarg P a) := by
    unfold SCCutsPre.sRow AH.biasAt; rw [hma, hmx, ← hp_id]
    field_simp [hden.ne', hp0_ne]; ring
  have hinv_le : (1 - AH.gibbsMarg P a)⁻¹ ≤ 1 + lamc d := by
    rw [inv_le_comm₀ hden (by linarith [lamc_pos hd])]; simpa [one_div] using hlb
  have hinv_sq : ((1 - AH.gibbsMarg P a)⁻¹) ^ 2 ≤ (1 + lamc d) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 hden.le) hinv_le 2
  have hinv_d_sq : (1 / (d : ℝ)) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hpair : AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2 ≤ AH.vertexCost P a := by
    unfold AH.vertexCost
    have hne : x ≠ a := (P.GS.ne_of_adj hadj).symm
    have hxN : x ∈ P.GS.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj
    have hsub : ({a, x} : Finset V) ⊆ insert a (P.GS.neighborFinset a) := by
      intro z hz; rcases mem_insert.1 hz with hza | hzx
      · rw [hza]; exact mem_insert_self a _
      · exact mem_insert_of_mem (mem_singleton.1 hzx ▸ hxN)
    have hsum2 : ∑ z ∈ ({a, x} : Finset V), AH.biasAt P z ^ 2 =
        AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2 := sum_pair hne.symm
    rw [← hsum2]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [hdiff, div_eq_mul_inv, mul_pow]
  have hsq : (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤
      2 * (AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2) := by
    have h1 : (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤
        2 * AH.biasAt P x ^ 2 + 2 * (1 / (d : ℝ) * AH.biasAt P a) ^ 2 := by
      nlinarith [sq_nonneg (AH.biasAt P x - 1 / (d : ℝ) * AH.biasAt P a)]
    have h2 : (1 / (d : ℝ) * AH.biasAt P a) ^ 2 ≤ AH.biasAt P a ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hinv_d_sq
    linarith
  calc (AH.biasAt P x + 1 / (d : ℝ) * AH.biasAt P a) ^ 2 * ((1 - AH.gibbsMarg P a)⁻¹) ^ 2
      ≤ (2 * (AH.biasAt P a ^ 2 + AH.biasAt P x ^ 2)) * (1 + lamc d) ^ 2 :=
        mul_le_mul hsq hinv_sq (sq_nonneg _) (by positivity)
    _ ≤ (2 * AH.vertexCost P a) * (1 + lamc d) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 2 * (1 + lamc d) ^ 2 * AH.vertexCost P a := by ring

private lemma bareAt_eq_barePath_eu (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t), (P.bareRun w).isSome → ∀ k : Fin t,
      ∃ bsk : BareState V,
        AH.bareAt P w k = some bsk ∧ (SCGreen.barePath P w)[t - k.1]? = some bsk.cur
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, -⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : (P.bareRun (Fin.tail w)).isSome := by rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨-, -, hhead0, -, -, -⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], ?_⟩
      rw [hbp, show t + 1 - (Fin.last t).1 = 1 by simp]
      cases hl : SCGreen.barePath P (Fin.tail w) with
      | nil => simp [hl] at hhead0
      | cons a rest => simp only [hl, List.head?_cons] at hhead0; simpa using hhead0
    · obtain ⟨bsk, hbak, hget⟩ := bareAt_eq_barePath_eu P (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], ?_⟩
      rw [hbp, show t + 1 - k'.castSucc.1 = (t - k'.1) + 1 by simp only [Fin.val_castSucc]; omega,
        List.getElem?_cons_succ]
      exact hget

private lemma bbOf_eq_pivAt_eu (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (hw : (P.bareRun w).isSome) (k : Fin t) :
    bbOf P w k.1 = AH.pivAt P w k := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨-, hlen, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  obtain ⟨bsk, hbak, hget⟩ := bareAt_eq_barePath_eu P w hw k
  have hrev : (SCGreen.barePath P w).reverse.length = t + 1 := by simp [hlen]
  have hget_rev : ((SCGreen.barePath P w).reverse)[k.1]'(by omega) = bsk.cur := by
    rw [List.getElem_reverse]
    have hidx : (SCGreen.barePath P w).length - 1 - k.1 = t - k.1 := by omega
    have hlt : t - k.1 < (SCGreen.barePath P w).length := by omega
    rw [List.getElem?_eq_getElem hlt] at hget
    simpa [hidx] using Option.some.inj hget
  unfold bbOf AH.pivAt
  rw [List.getD_eq_getElem _ _ (by omega), hget_rev, hbak]

end Helpers

/-- **Node 9 (`n17_of_lvn17`)**: discharges `SCStops.Sys.N17Iface` on `SCB26.jointLaw2` from
`SCLevels.LVN17Stmt`, `SCB26.N.jointLaw2_facts`, `ConcreteD4.N17` A-LAW/A-BIAS, `SCStops.fam_weight_le`
and `SCStops.exp_wsum_le`. -/
theorem n17_of_lvn17_proof {d : ℕ} (hd : 2 ≤ d) : N17OfLVN17Stmt d := by
  intro hN17 K Cadm A0 CB c0 Cm Cp K₂ C₂ m0 Z₃ C₃ C15r κr hA0 hCm hCp hZ3 hC3nn hC15r hκr
  obtain ⟨Zlv, hZlv_pc, hZlv_ge, hLV⟩ :=
    hN17 K Cadm A0 CB 1 hA0 Cm Cp hCm hCp K₂ C₂ Z₃ hZ3 C₃ C15r κr (m0 : ℝ) hC15r hκr
      (Nat.cast_nonneg m0)
  have hZlv_dom : ZDom d Zlv := fun V _ _ G _ hdeg L => hZlv_ge V G hdeg L
  have ⟨_, _, _, hZlv_at⟩ := hZlv_pc
  have ⟨_, _, _, hZ3_at⟩ := hZ3
  refine ⟨Zlv, hZlv_pc, hZlv_dom, ?_⟩
  intro ε' κ' hε' hκ'pos hκ'lt
  obtain ⟨cLV, CLV, hcLV, hCLV, hLV_inst⟩ := hLV (ε' / 2) (by linarith) κ' hκ'pos hκ'lt
  let W : ℝ := SCStops.WtB (ε' / 2) c0
  have hWpos : 0 < W := WtB_pos_eu (by linarith) c0
  let K_bias : ℝ := (m0 : ℝ) * (2 * (1 + lamc d) ^ 2 + 1)
  have hK_bias : 0 ≤ K_bias := by positivity
  let c17 : ℝ := cLV / W
  let C17 : ℝ := CLV * (1 + K_bias)
  refine ⟨c17, C17, div_pos hcLV hWpos, mul_nonneg hCLV (by linarith), ?_⟩
  intro V _ _ t P w hw K2 X τ M Nst src Zfam hZle hRowOK hYnil hMult hSpanGe hEllS hOff hRows17
  classical
  set S := sysOf P.GS (bbOf P w) t Cm Cp M Nst src
  obtain ⟨hbb, hbbList⟩ := ConcreteD.N.bb_backbone_proof P w hw
  have hZlv1 : 1 ≤ Zlv V P.GS (SCLevels.bbList (bbOf P w) t) :=
    (hZlv_at V P.GS P.GS_degree_le).1 _
  have hZ31 : 1 ≤ Z₃ V P.GS (SCLevels.bbList (bbOf P w) t) :=
    (hZ3_at V P.GS P.GS_degree_le).1 _
  have hZlv_le_w : Zlv V P.GS (SCLevels.bbList (bbOf P w) t) ≤ Probe2A5.zWord P Zfam w := by
    rw [hbbList]; exact hZle V P.GS P.GS_degree_le (SCGreen.barePath P w).reverse
  have hKL := kl_lift_jointLaw2_proof hd
  -- Marginalize `jointLaw2` to `spinLaw P` (since `n17score` reads only `σp.2`)
  have hmarg : ∑ σp, SCB26.jointLaw2 K2 P X τ σp * Real.exp (c17 * S.n17score d ε' κ' σp) =
      ∑ σ : Finset V, Hid2.spinLaw P σ * Real.exp (c17 * S.n17score d ε' κ' (∅, σ)) := by
    obtain ⟨_, hcol, _⟩ := SCB26.N.jointLaw2_facts hd V K2 P X τ
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    have hdep : ∀ σ₁ : Finset V, S.n17score d ε' κ' (σ₁, σ) = S.n17score d ε' κ' (∅, σ) :=
      fun _ => rfl
    simp_rw [hdep, ← sum_mul, hcol σ]
  -- Per-family exponential moment bound under `spinLaw P`
  let Ik : src.Kw → Finset src.ι := fun k => univ.filter (fun i => src.win i = k)
  let Fk : src.Kw → (V → Bool) → ℝ := fun k σb =>
    ∑ i ∈ Ik k, Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) *
      (if src.short i then
        ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
          (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i)) σb) ^ 2
      else
        ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
          (min (src.ellRRaw i σb) (src.rows.R i)) σb) ^ 2 +
        ∑ r ∈ range (src.rows.R i), Real.exp (κ' * r) *
          (SCLevels.rowA P.GS (bbOf P w) Cm src.rows r (fun j s => min (src.ellRRaw j s) (src.rows.R j)) i σb ^ 2 +
            |SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i σb|))
  let B : ℝ := Real.exp (C17 * (Probe2A5.zWord P Zfam w + Probe2A5.biasBare P w))
  have hB1 : 1 ≤ B := Real.one_le_exp (mul_nonneg (mul_nonneg hCLV (by linarith))
    (add_nonneg (by linarith) (Probe2A5.biasBare_nonneg P w)))
  have hFk_mom : ∀ k : src.Kw,
      ∑ σ : Finset V, Hid2.spinLaw P σ * Real.exp (cLV * Fk k (bv σ)) ≤ B := by
    intro k
    let ιk := {i : src.ι // i ∈ Ik k}
    let Fsk : SCLevels.LvRows V d ιk :=
      { pos := fun i => src.rows.pos i.1
        T := fun i => src.rows.T i.1
        y := fun i => src.rows.y i.1
        W := fun i => src.rows.W i.1
        pm := fun i => src.rows.pm i.1 }
    let msk : ιk → ℕ := fun _ => src.spanK k
    let osk : ιk → ℕ := fun _ => 0
    let shk : ιk → Bool := fun i => src.short i.1
    let elk : ιk → (V → Bool) → ℕ := fun i σb => min (src.ellRRaw i.1 σb) (src.rows.R i.1)
    have hlv := hLV_inst V P.GS P.GS_degree_le (bbOf P w) t hbb Fsk msk osk shk elk
      (fun i => let h := hRowOK i.1; ⟨h.pos_le, h.adj, h.fwd, h.wlo, h.whi, h.adm, h.ymem, h.ylen⟩)
      (fun i => hYnil i.1)
      (fun _ => Nat.succ_pos _)
      (fun m₁ o₁ p => by
        by_cases hmo : src.spanK k = m₁ ∧ 0 = o₁
        · rcases hmo with ⟨rfl, rfl⟩
          have hfil : (univ : Finset ιk).filter (fun i => msk i = src.spanK k ∧ osk i = 0) = univ := by
            ext i; simp [msk, osk]
          rw [hfil]
          have hcard_eq : ∑ i : ιk, Probe3LEVELS.ind (Fsk.pos i = p) =
              (((Ik k).filter fun i => src.rows.pos i = p).card : ℝ) := by
            unfold Probe3LEVELS.ind
            trans ∑ i : ιk, if Fsk.pos i = p then (1 : ℝ) else 0
            · exact sum_congr rfl fun i _ => by split_ifs <;> rfl
            · simp only [Finset.sum_boole, Nat.cast_inj]
              refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
              · intro i hi; exact mem_filter.2 ⟨i.2, (mem_filter.1 hi).2⟩
              · intro _ _ _ _ h1; exact Subtype.ext h1
              · intro i hi
                have hi' := mem_filter.1 hi
                exact ⟨⟨i, hi'.1⟩, mem_filter.2 ⟨mem_univ _, hi'.2⟩, rfl⟩
          rw [hcard_eq]; exact_mod_cast hMult k p
        · have hfil : (univ : Finset ιk).filter (fun i => msk i = m₁ ∧ osk i = o₁) = ∅ := by
            ext i; simp [msk, osk, hmo]
          rw [hfil, sum_empty]; exact Nat.cast_nonneg m0)
      (fun i σb => min_le_right _ _)
      (fun η hη m₁ o₁ => by
        by_cases hmo : src.spanK k = m₁ ∧ 0 = o₁
        · rcases hmo with ⟨rfl, rfl⟩
          have hfil : (univ : Finset ιk).filter (fun i => msk i = src.spanK k ∧ osk i = 0) = univ := by
            ext i; simp [msk, osk]
          rw [hfil, Finset.sum_coe_sort (Ik k) (fun i => src.rows.W i)]
          exact hRows17.1 k η hη
        · have hfil : (univ : Finset ιk).filter (fun i => msk i = m₁ ∧ osk i = o₁) = ∅ := by
            ext i; simp [msk, osk, hmo]
          rw [hfil, sum_empty]
          exact mul_nonneg (mul_nonneg (hC3nn η hη) (Real.exp_pos _).le) (by linarith))
      (fun i hnil => hRows17.2.1 i.1 hnil)
      (fun ν hν0 hν1 hνac m₁ o₁ r => by
        by_cases hmo : src.spanK k = m₁ ∧ 0 = o₁
        · rcases hmo with ⟨rfl, rfl⟩
          have heq : ∀ σb,
              ∑ i ∈ (univ : Finset ιk).filter (fun i => msk i = src.spanK k ∧ osk i = 0 ∧ shk i = false),
                (SCLevels.rowA P.GS (bbOf P w) Cm Fsk r elk i σb ^ 2 +
                  |SCLevels.rowE P.GS (bbOf P w) t Cm Cp Fsk r i σb|) =
              ∑ i ∈ univ.filter (fun i : src.ι => src.win i = k ∧ src.short i = false),
                (SCLevels.rowA P.GS (bbOf P w) Cm src.rows r (fun j s => min (src.ellRRaw j s) (src.rows.R j)) i σb ^ 2 +
                  |SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i σb|) := by
            intro σb
            refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
            · intro i hi
              exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 i.2).2, (mem_filter.1 hi).2.2.2⟩
            · intro _ _ _ _ h1; exact Subtype.ext h1
            · intro i hi
              have hi' := (mem_filter.1 hi).2
              exact ⟨⟨i, mem_filter.2 ⟨mem_univ _, hi'.1⟩⟩,
                mem_filter.2 ⟨mem_univ _, rfl, rfl, hi'.2⟩, rfl⟩
            · intro _ _; rfl
          simp_rw [heq]
          exact hRows17.2.2 k ν hν0 hν1 hνac r
        · have hfil : (univ : Finset ιk).filter
              (fun i => msk i = m₁ ∧ osk i = o₁ ∧ shk i = false) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            intro h; exact hmo ⟨h.1, h.2.1⟩
          simp only [hfil, sum_empty, mul_zero, sum_const_zero]
          have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
          have hkl0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC P.GS d) :=
            SCProb.kl_nonneg_of_le ν _ hν0 hprob.1 hνac
              (by change ∑ σ, SCProb.hcMu P.GS _ σ ≤ _; rw [hprob.2, hν1])
          exact mul_nonneg (mul_nonneg hC15r.le (Real.exp_pos _).le)
            (add_nonneg (zN5_nonneg_n17 hd P.GS P.GS_degree_le _) hkl0))
    have hscore_eq : ∀ σb,
        SCLevels.n17Score P.GS (bbOf P w) t Cm Cp Fsk msk shk elk (ε' / 2) κ' σb = Fk k σb := by
      intro σb
      unfold SCLevels.n17Score
      exact Finset.sum_coe_sort (Ik k) fun i => Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) *
        (if src.short i then
          ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
            (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i)) σb) ^ 2
        else
          ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
            (min (src.ellRRaw i σb) (src.rows.R i)) σb) ^ 2 +
          ∑ r ∈ range (src.rows.R i), Real.exp (κ' * r) *
            (SCLevels.rowA P.GS (bbOf P w) Cm src.rows r
                (fun j s => min (src.ellRRaw j s) (src.rows.R j)) i σb ^ 2 +
              |SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i σb|))
    have hrowT_loc : ∀ i : src.ι, ∀ r σb,
        SCLevels.rowT P.GS (bbOf P w) src.rows i r σb =
          SCLevels.rowT P.GS (bbOf P w) src.rows i r (ConcreteD4.N17.restrictS P.S σb) := by
      intro i r σb
      unfold SCLevels.rowT
      have hnil : src.rows.y i = [] := hYnil i
      have hmem : ([] : SCLevels.Wd d) ∈ (src.rows.T i).S := hnil ▸ (hRowOK i).ymem
      have hap : src.rows.apre (bbOf P w) i = ConcreteD.apreY (bbOf P w) src.rows i [] := by
        simp [SCLevels.LvRows.apre, ConcreteD.apreY, hnil]
      rw [hnil, hap]
      exact hKL.2 P w src.rows i (hRowOK i) [] hmem r σb
    have hDlev_loc : ∀ i : src.ι, ∀ r σb,
        Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) src.rows r) i σb =
          Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) src.rows r) i (ConcreteD4.N17.restrictS P.S σb) := by
      intro i r σb
      unfold Probe3LEVELS.Dlev SCLevels.rowS
      dsimp only
      rw [SCLevels.chg3_sum, SCLevels.chg3_sum]
      exact congrArg₂ (· - ·) (hrowT_loc i r σb) (hrowT_loc i (r + 1) σb)
    have hFk_loc : ∀ σb, Real.exp (cLV * Fk k σb) =
        Real.exp (cLV * Fk k (ConcreteD4.N17.restrictS P.S σb)) := by
      intro σb
      apply congrArg Real.exp
      apply congrArg (cLV * ·)
      refine sum_congr rfl fun i _ => ?_
      apply congrArg (Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) * ·)
      cases hsh : src.short i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hell : min (src.ellRRaw i σb) (src.rows.R i) =
            min (src.ellRRaw i (ConcreteD4.N17.restrictS P.S σb)) (src.rows.R i) := hEllS i σb
        refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun r _ => ?_)
        · rw [hell, ← hrowT_loc i]
        · apply congrArg (Real.exp (κ' * (r : ℝ)) * ·)
          refine congrArg₂ (· + ·) ?_ ?_
          · apply congrArg (· ^ 2)
            unfold SCLevels.rowA Probe3LEVELS.Aval
            dsimp only
            rw [hell, hDlev_loc i r σb]
          · apply congrArg abs
            unfold SCLevels.rowE Probe3LEVELS.Eval
            rw [hDlev_loc i r σb]
      · simp only [↓reduceIte]
        rw [← hrowT_loc i]
    have hlaw_eq : ∑ σ : Finset V, Hid2.spinLaw P σ * Real.exp (cLV * Fk k (bv σ)) =
        ∑ σb : V → Bool, SCCutsPre.muC P.GS d σb *
          Real.exp (cLV * SCLevels.n17Score P.GS (bbOf P w) t Cm Cp Fsk msk shk elk (ε' / 2) κ' σb) := by
      have h1 := (ConcreteD4.N17.sum_muC_eq_sum_spinLaw hd P (fun σb => Real.exp (cLV * Fk k σb)) hFk_loc).symm
      unfold ConcreteD.μ13 at h1
      rw [h1]
      exact sum_congr rfl fun σb _ => by rw [hscore_eq σb]
    have hyBias_le : SCLevels.yBias P.GS (bbOf P w) Fsk ≤
        K_bias * (Zlv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by
      let gPos : ℕ → ℝ := fun q =>
        if h : q < t then 2 * (1 + lamc d) ^ 2 * AH.vertexCost P (AH.pivAt P w ⟨q, h⟩) else 1
      have hgPos0 : ∀ q, 0 ≤ gPos q := fun q => by
        dsimp [gPos]; split_ifs
        · exact mul_nonneg (by positivity) (AH.vertexCost_nonneg P _)
        · exact zero_le_one
      have hrow_le : ∀ i ∈ Ik k,
          (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (src.rows.pos i)) (src.rows.x i) - 1 / d) ^ 2 ≤
            gPos (src.rows.pos i) := by
        intro i _
        have hrow := hRowOK i
        dsimp [gPos]
        split_ifs with hlt
        · rw [← bbOf_eq_pivAt_eu P w hw ⟨src.rows.pos i, hlt⟩]
          exact sRow_sub_inv_d_sq_le_vertexCost_eu hd P hrow.adj
        · exact sRow_sub_inv_d_sq_le_one_eu hd P hrow.adj
      have hy_coe : SCLevels.yBias P.GS (bbOf P w) Fsk =
          ∑ i ∈ Ik k,
            (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (src.rows.pos i)) (src.rows.x i) - 1 / d) ^ 2 :=
        Finset.sum_coe_sort (Ik k) fun i =>
          (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (src.rows.pos i)) (src.rows.x i) - 1 / d) ^ 2
      have hy_fib : SCLevels.yBias P.GS (bbOf P w) Fsk ≤ ∑ q ∈ range (t + 1), (m0 : ℝ) * gPos q := by
        rw [hy_coe]
        calc ∑ i ∈ Ik k,
                (SCCutsPre.sRow (SCCutsPre.muC P.GS d) (bbOf P w (src.rows.pos i)) (src.rows.x i) - 1 / d) ^ 2
            ≤ ∑ i ∈ Ik k, gPos (src.rows.pos i) := sum_le_sum hrow_le
          _ = ∑ q ∈ range (t + 1), ∑ i ∈ (Ik k).filter (fun i => src.rows.pos i = q), gPos (src.rows.pos i) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := src.rows.pos) fun i _ =>
                mem_range.2 (Nat.lt_succ_of_le (hRowOK i).pos_le)]
          _ = ∑ q ∈ range (t + 1), (((Ik k).filter (fun i => src.rows.pos i = q)).card : ℝ) * gPos q := by
              refine sum_congr rfl fun q _ => ?_
              have h1 : ∑ i ∈ (Ik k).filter (fun i => src.rows.pos i = q), gPos (src.rows.pos i) =
                  ∑ _i ∈ (Ik k).filter (fun i => src.rows.pos i = q), gPos q :=
                sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
              rw [h1, sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ range (t + 1), (m0 : ℝ) * gPos q :=
              sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hMult k q) (hgPos0 q)
      have hsum_g : ∑ q ∈ range (t + 1), gPos q =
          2 * (1 + lamc d) ^ 2 * Probe2A5.biasBare P w + 1 := by
        rw [Finset.sum_range_succ]
        have ht : gPos t = 1 := by simp [gPos]
        rw [ht]
        congr 1
        unfold Probe2A5.biasBare
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun q => if h : q < t then
          2 * (1 + lamc d) ^ 2 * AH.vertexCost P (AH.pivAt P w ⟨q, h⟩) else 1) t]
        refine sum_congr rfl fun j _ => by simp
      rw [← mul_sum, hsum_g] at hy_fib
      calc SCLevels.yBias P.GS (bbOf P w) Fsk
          ≤ (m0 : ℝ) * (2 * (1 + lamc d) ^ 2 * Probe2A5.biasBare P w + 1) := hy_fib
        _ ≤ K_bias * (Zlv V P.GS (SCLevels.bbList (bbOf P w) t) + Probe2A5.biasBare P w) := by
            dsimp [K_bias]
            have hbb0 := Probe2A5.biasBare_nonneg P w
            have hlam_sq : 0 ≤ (1 + lamc d) ^ 2 := sq_nonneg _
            nlinarith [Nat.cast_nonneg (α := ℝ) m0]
    rw [hlaw_eq]
    refine hlv.trans (Real.exp_le_exp.2 ?_)
    have hbb0 := Probe2A5.biasBare_nonneg P w
    have hZbb : Zlv V P.GS (SCLevels.bbList (bbOf P w) t) + SCLevels.yBias P.GS (bbOf P w) Fsk ≤
        (1 + K_bias) * (Probe2A5.zWord P Zfam w + Probe2A5.biasBare P w) := by
      nlinarith
    calc CLV * (Zlv V P.GS (SCLevels.bbList (bbOf P w) t) + SCLevels.yBias P.GS (bbOf P w) Fsk)
        ≤ CLV * ((1 + K_bias) * (Probe2A5.zWord P Zfam w + Probe2A5.biasBare P w)) :=
          mul_le_mul_of_nonneg_left hZbb hCLV
      _ = C17 * (Probe2A5.zWord P Zfam w + Probe2A5.biasBare P w) := by dsimp [C17]; ring
  -- Combine all window families `k : src.Kw` via `SCStops.fam_weight_le` + `SCStops.exp_wsum_le`
  let θ : src.Kw → ℝ := fun k => Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) / W
  have hθ0 : ∀ k ∈ (univ : Finset src.Kw), 0 ≤ θ k := fun _ _ => div_nonneg (Real.exp_pos _).le hWpos.le
  have hθ1 : ∑ k ∈ (univ : Finset src.Kw), θ k ≤ 1 := by
    dsimp [θ]
    rw [← sum_div, div_le_one hWpos]
    exact SCStops.fam_weight_le src.spanK c0 hOff (show 0 < ε' / 2 by linarith)
  have hscore_le : ∀ σ : Finset V,
      c17 * S.n17score d ε' κ' (∅, σ) ≤ ∑ k : src.Kw, θ k * (cLV * Fk k (bv σ)) := by
    intro σ
    have hsplit : S.n17score d ε' κ' (∅, σ) =
        ∑ k : src.Kw, ∑ i ∈ Ik k, Real.exp (-(ε' * (src.mW i : ℝ))) *
          (S.Bn d i (∅, σ) ^ 2 + S.Jn d i (∅, σ) ^ 2 +
            ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|)) := by
      unfold SCStops.Sys.n17score
      exact (Finset.sum_fiberwise_of_maps_to (g := src.win) (fun _ _ => mem_univ _) _).symm
    have hrow_eq : ∀ i : src.ι,
        S.Bn d i (∅, σ) ^ 2 + S.Jn d i (∅, σ) ^ 2 +
            ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|) =
          if src.short i then
            ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
              (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i)) (bv σ)) ^ 2
          else
            ((1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
              (min (src.ellRRaw i (bv σ)) (src.rows.R i)) (bv σ)) ^ 2 +
            ∑ r ∈ range (src.rows.R i), Real.exp (κ' * r) *
              (SCLevels.rowA P.GS (bbOf P w) Cm src.rows r
                  (fun j s => min (src.ellRRaw j s) (src.rows.R j)) i (bv σ) ^ 2 +
                |SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i (bv σ)|) := by
      intro i
      cases hsh : src.short i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hBn : S.Bn d i (∅, σ) = (1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
            (min (src.ellRRaw i (bv σ)) (src.rows.R i)) (bv σ) := by
          simp [SCStops.Sys.Bn, SCStops.pD, S, sysOf, hsh]
        have hJn : S.Jn d i (∅, σ) = 0 := by simp [SCStops.Sys.Jn, S, sysOf, hsh]
        rw [hBn, hJn, zero_pow (by norm_num), add_zero]
        congr 1
        refine sum_congr rfl fun r hr => ?_
        have hrl : r < src.rows.R i := mem_range.1 hr
        have hdtr : S.dtr i r (∅, σ) =
            Probe3LEVELS.Dlev (SCLevels.rowS P.GS (bbOf P w) src.rows r) i (bv σ) := by
          unfold Probe3LEVELS.Dlev SCLevels.rowS
          dsimp only
          rw [SCLevels.chg3_sum]
          rfl
        have hAn : S.An i r (∅, σ) = SCLevels.rowA P.GS (bbOf P w) Cm src.rows r
            (fun j s => min (src.ellRRaw j s) (src.rows.R j)) i (bv σ) := by
          unfold SCStops.Sys.An SCLevels.rowA Probe3LEVELS.Aval Probe3LEVELS.ind
          rw [hdtr]
          have hsh' : S.short i = false := hsh
          simp only [hsh', Bool.false_eq_true, ↓reduceIte, hrl, one_mul]
          rfl
        have hEn : S.En i r (∅, σ) = SCLevels.rowE P.GS (bbOf P w) t Cm Cp src.rows r i (bv σ) := by
          unfold SCStops.Sys.En SCLevels.rowE Probe3LEVELS.Eval Probe3LEVELS.ind
          rw [hdtr]
          have hsh' : S.short i = false := hsh
          simp only [hsh', Bool.false_eq_true, ↓reduceIte, hrl, one_mul, neg_mul]
          rfl
        rw [hAn, hEn]
      · simp only [↓reduceIte]
        have hBn : S.Bn d i (∅, σ) = 0 := by simp [SCStops.Sys.Bn, S, sysOf, hsh]
        have hJn : S.Jn d i (∅, σ) = (1 : ℝ) / d - SCLevels.rowT P.GS (bbOf P w) src.rows i
            (Geo3.rhoN4 P.GS (bbOf P w) (src.rows.R i) Cm Cp t (src.rows.pos i)) (bv σ) := by
          simp [SCStops.Sys.Jn, SCStops.pD, SCStops.Sys.rho, Geo3.rhoN4, S, sysOf, hsh]
        have hAE0 : ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|) = 0 :=
          sum_eq_zero fun r _ => by simp [SCStops.Sys.An, SCStops.Sys.En, S, sysOf, hsh]
        rw [hBn, hJn, hAE0, zero_pow (by norm_num), zero_add, add_zero]
    rw [hsplit, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk_le : ∑ i ∈ Ik k, Real.exp (-(ε' * (src.mW i : ℝ))) *
          (S.Bn d i (∅, σ) ^ 2 + S.Jn d i (∅, σ) ^ 2 +
            ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|)) ≤
        Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) * Fk k (bv σ) := by
      dsimp only [Fk]
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hwin : src.win i = k := (mem_filter.1 hi).2
      have hsp : (src.spanK k : ℝ) ≤ (src.mW i : ℝ) := by
        exact_mod_cast hwin ▸ hSpanGe i
      have hexp : Real.exp (-(ε' * (src.mW i : ℝ))) ≤
          Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) * Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hnn : 0 ≤ S.Bn d i (∅, σ) ^ 2 + S.Jn d i (∅, σ) ^ 2 +
          ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|) :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _)))
      rw [← mul_assoc, ← hrow_eq i]
      exact mul_le_mul_of_nonneg_right hexp hnn
    calc c17 * ∑ i ∈ Ik k, Real.exp (-(ε' * (src.mW i : ℝ))) *
            (S.Bn d i (∅, σ) ^ 2 + S.Jn d i (∅, σ) ^ 2 +
              ∑ r ∈ range (S.R i), Real.exp (κ' * r) * (S.An i r (∅, σ) ^ 2 + |S.En i r (∅, σ)|))
        ≤ c17 * (Real.exp (-(ε' / 2 * (src.spanK k : ℝ))) * Fk k (bv σ)) :=
          mul_le_mul_of_nonneg_left hk_le (div_pos hcLV hWpos).le
      _ = θ k * (cLV * Fk k (bv σ)) := by dsimp [c17, θ]; ring
  have hspin_nonneg : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
    unfold Hid2.spinLaw AH.gibbsW
    split_ifs
    · exact div_nonneg (pow_nonneg (lamc_pos hd).le _) (Z_pos (lamc_pos hd).le P.S).le
    · exact le_rfl
  have hspin_sum : ∑ σ : Finset V, Hid2.spinLaw P σ = 1 := by
    unfold Hid2.spinLaw
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact AH.sum_gibbsW P hd
  unfold SCStops.Sys.N17Iface
  rw [hmarg]
  calc ∑ σ : Finset V, Hid2.spinLaw P σ * Real.exp (c17 * S.n17score d ε' κ' (∅, σ))
      ≤ ∑ σ : Finset V, Hid2.spinLaw P σ *
          (∑ k : src.Kw, θ k * Real.exp (cLV * Fk k (bv σ)) + (1 - ∑ k : src.Kw, θ k)) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hspin_nonneg σ)
        exact (Real.exp_le_exp.2 (hscore_le σ)).trans
          (SCStops.exp_wsum_le univ θ (fun k => cLV * Fk k (bv σ)) hθ0 hθ1)
    _ = ∑ k : src.Kw, θ k * (∑ σ : Finset V, Hid2.spinLaw P σ * Real.exp (cLV * Fk k (bv σ))) +
          (1 - ∑ k : src.Kw, θ k) * ∑ σ : Finset V, Hid2.spinLaw P σ := by
        have h1 : ∀ σ : Finset V, Hid2.spinLaw P σ *
            (∑ k : src.Kw, θ k * Real.exp (cLV * Fk k (bv σ)) + (1 - ∑ k : src.Kw, θ k)) =
            (∑ k : src.Kw, θ k * (Hid2.spinLaw P σ * Real.exp (cLV * Fk k (bv σ)))) +
              (1 - ∑ k : src.Kw, θ k) * Hid2.spinLaw P σ := fun σ => by
          rw [mul_add, mul_sum]; congr 1
          · exact sum_congr rfl fun k _ => by ring
          · ring
        simp_rw [h1, sum_add_distrib, ← mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [← mul_sum]
    _ ≤ ∑ k : src.Kw, θ k * B + (1 - ∑ k : src.Kw, θ k) * 1 := by
        rw [hspin_sum]
        gcongr with k
        exact hFk_mom k
    _ = (∑ k : src.Kw, θ k) * B + (1 - ∑ k : src.Kw, θ k) := by rw [← sum_mul, mul_one]
    _ ≤ (∑ k : src.Kw, θ k) * B + (1 - ∑ k : src.Kw, θ k) * B := by
        have : 1 - ∑ k : src.Kw, θ k ≤ (1 - ∑ k : src.Kw, θ k) * B := by nlinarith
        linarith
    _ = B := by ring

end CritFPTAS.ConcreteEU4.N
