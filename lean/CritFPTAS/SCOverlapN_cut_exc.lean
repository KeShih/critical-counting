import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreN_cut_bal
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.SCCutsPreN_p6_ext

/-!
# SC-OVERLAP node `N.cut_exc`: proof of frozen `CutExcStmt` (`overlap.md:60–64`, `C3-overlap.md` §5.3)

Proves `N.cut_exc_proof` from `SCCutsPre.P4Stmt` and `SCCutsPre.P6Stmt`. Preserves
`lin_mass_le_sq_mass_mul_pow`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS

/-- Linear leaf mass on `S` is at most `d^m` times squared leaf mass when depths `≤ m`. -/
theorem lin_mass_le_sq_mass_mul_pow {V : Type} {d : ℕ} (S : Finset (List (Fin (d + 1)))) (m : ℕ)
    (hd : 1 ≤ d) (hm : ∀ γ ∈ S, γ.length ≤ m) :
    ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length ≤
      (d : ℝ) ^ m * ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro γ hγ
  have hrw : ((d : ℝ)⁻¹) ^ γ.length = (d : ℝ) ^ γ.length * ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
    rw [two_mul, pow_add, ← mul_assoc]
    rw [show (d : ℝ) ^ γ.length * ((d : ℝ)⁻¹) ^ γ.length = 1 by
      rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hdpos), one_pow]]
    ring
  rw [hrw]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (hm γ hγ)) (by positivity)

section helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `Vc ≥ 0` for nonnegative `W` (`SCCutsPreN_p11_r_le_n.lean:77`). -/
private lemma Vc_nonneg {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (y : V) :
    0 ≤ SCCutsPre.Vc G d W y := by
  unfold SCCutsPre.Vc SCTransport.Vfun
  refine le_min zero_le_one (add_nonneg ?_ (SCCutsPre.N.sop_nonneg G d hW y))
  unfold SCTransport.V0
  refine le_min zero_le_one (SCCutsPre.N.sop_nonneg G d (fun z =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
      (SCCutsPre.N.cutCharge_nonneg hd G hdeg z)) y)

/-- Extracting `getLastD` from `getLast?`. -/
private lemma getLastD_of_getLast?_eq_some {α : Type*} {l : List α} {x v : α}
    (h : l.getLast? = some v) : l.getLastD x = v := by
  induction l generalizing x with
  | nil => simp at h
  | cons a t ih =>
    rw [List.getLastD_cons]
    cases t with
    | nil => simpa using h
    | cons b t' =>
      rw [List.getLast?_cons_cons] at h
      exact ih h

/-- Last vertex of `route d T w` is `T.lab w` (`SCCutsPreLemmas.lean:83`). -/
private lemma route_getLastD {d : ℕ} (T : SCCutsPre.Cut V d) (x : V)
    (w : List (Fin (d + 1))) : (SCCutsPre.route d T w).getLastD x = T.lab w :=
  getLastD_of_getLast?_eq_some (SCCutsPre.route_getLast? T w)

/-- Predecessor vertex along `route d T w` for `w ≠ []` (`SCCutsPreLemmas.lean:79`). -/
private lemma route_dropLast_getLastD {d : ℕ} (T : SCCutsPre.Cut V d) (x : V)
    {w : List (Fin (d + 1))} (hne : w ≠ []) :
    (SCCutsPre.route d T w).dropLast.getLastD x = T.lab w.dropLast := by
  have heq : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
  conv_lhs => rw [heq, SCCutsPre.route_concat, List.dropLast_concat]
  exact route_getLastD T x w.dropLast

/-- Tail of `route d T u` avoids `O` when strict interior labels avoid `O` (`cuts.md:62`). -/
private lemma route_tail_not_mem_O {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {pre : Option V} {T : SCCutsPre.Cut V d} (hcut : SCCutsPre.IsCut G d x pre T)
    {O : Finset V} (hint : ∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ O) :
    ∀ u ∈ T.S, ∀ v ∈ (SCCutsPre.route d T u).tail, v ∉ O := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _ v hv
    rw [SCCutsPre.route_nil] at hv
    simp at hv
  | append_singleton u' i ih =>
    intro hu v hv
    have hu' : u' ∈ T.S := SCCutsPre.dropLast_mem_S hcut (Finset.mem_union_left _ hu)
    have hne : SCCutsPre.route d T u' ≠ [] := by
      intro h; have hl := SCCutsPre.length_route T u'; rw [h] at hl; simp at hl
    rw [SCCutsPre.route_concat, List.tail_append_of_ne_nil hne] at hv
    rcases List.mem_append.1 hv with hv' | hv'
    · exact ih hu' v hv'
    · rw [List.mem_singleton] at hv'
      subst hv'
      exact hint (u' ++ [i]) hu (by simp)

/-- Last two vertices of a simple path of length `≥ 2` are adjacent. -/
private lemma adj_dropLast_getLastD_of_pfrom {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {l : List V} (hl : l ∈ Walks.pfrom G x) (hlen : 2 ≤ l.length) :
    G.Adj (l.dropLast.getLastD x) (l.getLastD x) := by
  have hch : l.IsChain G.Adj := (Walks.mem_pfrom.1 hl).2.2
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hdlne : l.dropLast ≠ [] := by
    intro h
    have hlen_dl : l.dropLast.length = l.length - 1 := List.length_dropLast
    rw [h] at hlen_dl
    simp at hlen_dl
    omega
  have hsplit : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hsplit] at hch
  have hadj := (List.isChain_append.1 hch).2.2 (l.dropLast.getLast hdlne)
    (List.getLast?_eq_some_getLast hdlne) (l.getLast hne) rfl
  have h1 : l.dropLast.getLastD x = l.dropLast.getLast hdlne :=
    getLastD_of_getLast?_eq_some (List.getLast?_eq_some_getLast hdlne)
  have h2 : l.getLastD x = l.getLast hne :=
    getLastD_of_getLast?_eq_some (List.getLast?_eq_some_getLast hne)
  rwa [h1, h2]

/-- `bDart ≥ 0` on every survivor prefix of length `j ≥ 1` (`cuts.md:66`). -/
private lemma bDart_nonneg_of_mem_survivors {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V) (a x : V)
    {j : ℕ} (hj : 1 ≤ j) (J : ℕ) {l : List V} (hl : l ∈ SCCutsPre.survivors G O a x j) :
    0 ≤ SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J := by
  unfold SCCutsPre.bDart
  split_ifs
  · norm_num
  · obtain ⟨hp, hlen, -, -⟩ := Finset.mem_filter.1 hl
    have hadj := adj_dropLast_getLastD_of_pfrom hp (by omega)
    exact SCCutsPre.N.p6_ext_aux.bPlus_nonneg hd hdeg O hadj.symm J

/-- Kraft inequality on a cut: total leaf mass below any non-root word `w` is `≤ d^{-|w|}`
(`overlap.md:63`, `C3-overlap.md` §5.3). -/
private lemma cut_desc_mass_le {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x pre T) (D : ℕ) (hD : ∀ lf ∈ T.P, lf.length ≤ D) :
    ∀ (k : ℕ) (w : List (Fin (d + 1))), w ∈ T.S ∪ T.P → w ≠ [] → D - w.length ≤ k →
      ∑ lf ∈ T.P.filter (fun lf => w <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤
        ((d : ℝ)⁻¹) ^ w.length := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  intro k
  induction k with
  | zero =>
    intro w hw hwne hk
    have hwD : D ≤ w.length := by omega
    by_cases hwP : w ∈ T.P
    · have hfilt : T.P.filter (fun lf => w <+: lf) = {w} := by
        ext lf
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hlfP, hpre⟩
          have hle := hD lf hlfP
          obtain ⟨t, rfl⟩ := hpre
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp at hle; omega)
          simp [ht]
        · rintro rfl; exact ⟨hwP, List.prefix_rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : T.P.filter (fun lf => w <+: lf) = ∅ := by
        ext lf
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hlfP hpre
        have hle := hD lf hlfP
        obtain ⟨t, rfl⟩ := hpre
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp at hle; omega)
        rw [ht, List.append_nil] at hlfP
        exact hwP hlfP
      rw [hfilt, Finset.sum_empty]
      positivity
  | succ k ih =>
    intro w hw hwne hk
    by_cases hwP : w ∈ T.P
    · have hfilt : T.P.filter (fun lf => w <+: lf) = {w} := by
        ext lf
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hlfP, hpre⟩
          by_contra hne
          have hlfne : lf ≠ [] := by
            intro h; subst h; exact hwne (List.prefix_nil.1 hpre)
          have hdl : w <+: lf.dropLast :=
            SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre (Ne.symm hne)
          have hdlS : lf.dropLast ∈ T.S := hcut.par_mem lf (Finset.mem_union_right _ hlfP) hlfne
          have hwS : w ∈ T.S := SCCutsPre.prefix_mem_S hcut lf.dropLast hdlS w hdl
          exact Finset.disjoint_left.1 hcut.disj hwS hwP
        · rintro rfl; exact ⟨hwP, List.prefix_rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · have hwS : w ∈ T.S := (Finset.mem_union.1 hw).resolve_right hwP
      set kids : Finset (Fin (d + 1)) :=
        univ.filter (fun i : Fin (d + 1) => w ++ [i] ∈ T.S ∪ T.P) with hkids
      have hsub : T.P.filter (fun lf => w <+: lf) ⊆
          kids.biUnion (fun i => T.P.filter (fun lf => w ++ [i] <+: lf)) := by
        intro lf hlf
        obtain ⟨hlfP, hpre⟩ := Finset.mem_filter.1 hlf
        obtain ⟨t, rfl⟩ := hpre
        cases t with
        | nil =>
          rw [List.append_nil] at hlfP
          exact absurd hlfP hwP
        | cons i t' =>
          have hwi_pre : w ++ [i] <+: w ++ i :: t' := ⟨t', by simp [List.append_assoc]⟩
          have hwi_mem : w ++ [i] ∈ T.S ∪ T.P := by
            cases t' with
            | nil => exact Finset.mem_union_right _ hlfP
            | cons j t'' =>
              have hne' : w ++ i :: j :: t'' ≠ [] := by simp
              have hdlS : (w ++ i :: j :: t'').dropLast ∈ T.S :=
                hcut.par_mem _ (Finset.mem_union_right _ hlfP) hne'
              have hwi_ne : w ++ [i] ≠ w ++ i :: j :: t'' := by
                intro h
                have := congrArg List.length h
                simp at this
              have hwi_dl : w ++ [i] <+: (w ++ i :: j :: t'').dropLast :=
                SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hwi_pre hwi_ne
              exact Finset.mem_union_left _ (SCCutsPre.prefix_mem_S hcut _ hdlS _ hwi_dl)
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hwi_mem⟩,
            Finset.mem_filter.2 ⟨hlfP, hwi_pre⟩⟩
      have hkid_le : kids.card ≤ d :=
        SCCutsPre.N.cut_bal_aux.kidCount_le_of_ne_nil hdeg hcut hwS hwne
      have hstep : ∀ i ∈ kids,
          ∑ lf ∈ T.P.filter (fun lf => w ++ [i] <+: lf), ((d : ℝ)⁻¹) ^ lf.length ≤
            ((d : ℝ)⁻¹) ^ (w.length + 1) := by
        intro i hi
        have hmem : w ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
        have hlen : (w ++ [i]).length = w.length + 1 := by simp
        have := ih (w ++ [i]) hmem (by simp) (by rw [hlen]; omega)
        rwa [hlen] at this
      calc ∑ lf ∈ T.P.filter (fun lf => w <+: lf), ((d : ℝ)⁻¹) ^ lf.length
          ≤ ∑ lf ∈ kids.biUnion (fun i => T.P.filter (fun lf => w ++ [i] <+: lf)),
              ((d : ℝ)⁻¹) ^ lf.length :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ i ∈ kids, ∑ lf ∈ T.P.filter (fun lf => w ++ [i] <+: lf),
              ((d : ℝ)⁻¹) ^ lf.length :=
            SCCutsPre.N.cut_bal_aux.sum_biUnion_le kids _ _ (fun _ => by positivity)
        _ ≤ ∑ _i ∈ kids, ((d : ℝ)⁻¹) ^ (w.length + 1) := Finset.sum_le_sum hstep
        _ = (kids.card : ℝ) * ((d : ℝ)⁻¹) ^ (w.length + 1) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (w.length + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkid_le) (by positivity)
        _ = ((d : ℝ)⁻¹) ^ w.length := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]

/-- Bound the leaf mass of any subset of `T.P` covered by bad interior prefixes (`C3-overlap.md` §5.3). -/
private lemma cutExc_mass_le_sum_bad {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hcut : SCCutsPre.IsCut G d x pre T) (M : ℕ) (hM : ∀ lf ∈ T.P, lf.length ≤ M)
    (E : Finset (List (Fin (d + 1)))) (hEP : E ⊆ T.P)
    (Pbad : List (Fin (d + 1)) → Prop) [DecidablePred Pbad]
    (hcov : ∀ lf ∈ E, ∃ j, 1 ≤ j ∧ j < lf.length ∧ Pbad (lf.take j)) :
    ∑ lf ∈ E, ((d : ℝ)⁻¹) ^ lf.length ≤
      ∑ j ∈ Ico 1 M, ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u), ((d : ℝ)⁻¹) ^ j := by
  have hsub : E ⊆ (Ico 1 M).biUnion (fun j =>
      (T.S.filter (fun u => u.length = j ∧ Pbad u)).biUnion
        (fun u => T.P.filter (fun lf => u <+: lf))) := by
    intro lf hlf
    have hlfP : lf ∈ T.P := hEP hlf
    obtain ⟨j, hj1, hjlt, hbad⟩ := hcov lf hlf
    have hjM : j < M := lt_of_lt_of_le hjlt (hM lf hlfP)
    have hlfne : lf ≠ [] := by intro h; rw [h] at hjlt; simp at hjlt
    have hdlS : lf.dropLast ∈ T.S := hcut.par_mem lf (Finset.mem_union_right _ hlfP) hlfne
    have htake_dl : lf.take j <+: lf.dropLast := by
      rw [List.dropLast_eq_take]
      have hle : j ≤ lf.length - 1 := by omega
      have htake_eq : (lf.take (lf.length - 1)).take j = lf.take j := by
        rw [List.take_take, min_eq_left hle]
      rw [← htake_eq]
      exact List.take_prefix j _
    have huS : lf.take j ∈ T.S := SCCutsPre.prefix_mem_S hcut lf.dropLast hdlS (lf.take j) htake_dl
    have hulen : (lf.take j).length = j := List.length_take_of_le (le_of_lt hjlt)
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hjM⟩, ?_⟩
    refine Finset.mem_biUnion.2 ⟨lf.take j, Finset.mem_filter.2 ⟨huS, hulen, hbad⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hlfP, List.take_prefix j lf⟩
  calc ∑ lf ∈ E, ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ lf ∈ (Ico 1 M).biUnion (fun j =>
            (T.S.filter (fun u => u.length = j ∧ Pbad u)).biUnion
              (fun u => T.P.filter (fun lf => u <+: lf))),
          ((d : ℝ)⁻¹) ^ lf.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Ico 1 M, ∑ lf ∈ (T.S.filter (fun u => u.length = j ∧ Pbad u)).biUnion
          (fun u => T.P.filter (fun lf => u <+: lf)), ((d : ℝ)⁻¹) ^ lf.length :=
        SCCutsPre.N.cut_bal_aux.sum_biUnion_le (Ico 1 M) _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Ico 1 M, ∑ u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u),
          ∑ lf ∈ T.P.filter (fun lf => u <+: lf), ((d : ℝ)⁻¹) ^ lf.length :=
        Finset.sum_le_sum fun j _ =>
          SCCutsPre.N.cut_bal_aux.sum_biUnion_le _ _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Ico 1 M, ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u),
          ((d : ℝ)⁻¹) ^ j := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun u hu => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
        obtain ⟨huS, hulen, -⟩ := Finset.mem_filter.1 hu
        have hune : u ≠ [] := by intro h; rw [h] at hulen; simp at hulen; omega
        have hk := cut_desc_mass_le hd hdeg hcut M hM (M - u.length) u
          (Finset.mem_union_left _ huS) hune le_rfl
        rwa [hulen] at hk

/-- `(P2)` excluded-mass bound (`pre = none`, `overlap.md:63`, `C3-overlap.md` §5.3). -/
private lemma cut_exc_none {d : ℕ} (hd : 2 ≤ d) {C4 Cb δ κ : ℝ} {Kb Ccut : ℕ}
    (hC4 : 0 ≤ C4) (hCb : 0 ≤ Cb) (hδ : 0 < δ) (hκ : 0 < κ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (a x : V) (n : ℕ) (Vi : ℝ)
    (T : SCCutsPre.Cut V d) (hW : ∀ z, 0 ≤ W z)
    (hP4G : ∀ (j : ℕ) (y : V),
      ∑ z, Walks.greenLen G d j y z * SCCutsPre.Vc G d W z ≤
        C4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W y)
    (hTR : TRow G d Kb Ccut δ O W Gm a x none n Vi T) :
    ∑ lf ∈ cutExc G d O W κ none x T, ((d : ℝ)⁻¹) ^ lf.length ≤
      (max C4 Cb * (1 / δ + (Ccut : ℝ)) * (13 + (1 / δ + (Ccut : ℝ))) ^ 6) *
        (1 + (SCCutsPre.rx G d W x : ℝ)) ^ 7 *
        (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W x : ℝ)) * SCCutsPre.Vc G d W x := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set r : ℕ := SCCutsPre.rx G d W x with hrdef
  set M : ℕ := n + Ccut with hMdef
  set B : ℝ := 1 / δ + (Ccut : ℝ) with hBdef
  set C : ℝ := max C4 Cb * B * (13 + B) ^ 6 with hCdef
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (le_max_of_le_left hC4) hB0) (by positivity)
  have hcut : SCCutsPre.IsCut G d x none T := hTR.adm.cut
  have hMdep : ∀ lf ∈ T.P, lf.length ≤ M := hTR.adm.depth.1
  have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hkr0 : (0 : ℝ) ≤ κ * (r : ℝ) := mul_nonneg hκ.le (Nat.cast_nonneg r)
  have hdkr1 : (1 : ℝ) ≤ (d : ℝ) ^ (κ * (r : ℝ)) := Real.one_le_rpow hd1.le hkr0
  have hdkr_pos : (0 : ℝ) < (d : ℝ) ^ (κ * (r : ℝ)) := by linarith
  have hVx0 : 0 ≤ SCCutsPre.Vc G d W x := (lt_of_lt_of_le hTR.vi_pos hTR.vi_le).le
  have hM_le : (M : ℝ) ≤ B * (1 + (r : ℝ)) := by
    have hn_le : (n : ℝ) ≤ (r : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      have := hTR.comp
      unfold SCCutsPre.Comparable at this
      linarith
    have hr_le : (r : ℝ) / δ ≤ (1 / δ) * (1 + (r : ℝ)) := by
      rw [div_eq_mul_inv, one_div, mul_comm (r : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hδ.le)
    have hCcut_le : (Ccut : ℝ) ≤ (Ccut : ℝ) * (1 + (r : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg Ccut) h1r
    rw [hMdef, Nat.cast_add, hBdef]
    linarith
  have hcard_Ico : ((Ico 1 M).card : ℝ) ≤ B * (1 + (r : ℝ)) := by
    have h1 : (Ico 1 M).card ≤ M := by rw [Nat.card_Ico]; omega
    exact le_trans (by exact_mod_cast h1) hM_le
  let Pbad : List (Fin (d + 1)) → Prop :=
    fun u => (d : ℝ) ^ (-(κ * (r : ℝ))) < SCCutsPre.Vc G d W (T.lab u)
  have hExcP : cutExc G d O W κ none x T ⊆ T.P := fun lf hlf => (Finset.mem_filter.1 hlf).1
  have hcov : ∀ lf ∈ cutExc G d O W κ none x T,
      ∃ j, 1 ≤ j ∧ j < lf.length ∧ Pbad (lf.take j) := by
    intro lf hlf
    have hbl : cutBadLeaf G d O W κ none x T lf := (Finset.mem_filter.1 hlf).2
    simpa [cutBadLeaf, Pbad, hrdef] using hbl
  have hstep1 := cutExc_mass_le_sum_bad (by omega) hdeg hcut M hMdep
    (cutExc G d O W κ none x T) hExcP Pbad hcov
  have hlevel : ∀ j ∈ Ico 1 M,
      ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u), ((d : ℝ)⁻¹) ^ j ≤
        C4 * (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (κ * (r : ℝ)) *
          SCCutsPre.Vc G d W x := by
    intro j hj
    set Uj := T.S.filter (fun u => u.length = j ∧ Pbad u) with hUj
    have hterm : ∀ u ∈ Uj, ((d : ℝ)⁻¹) ^ j ≤
        (d : ℝ) ^ (κ * (r : ℝ)) *
          (Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u)) := by
      intro u hu
      obtain ⟨huS, hulen, hbad⟩ := Finset.mem_filter.1 hu
      have hgl : ((d : ℝ)⁻¹) ^ j ≤ Walks.greenLen G d j x (T.lab u) := by
        rw [SCCutsPre.N.cut_raw_aux.greenLen_eq_pl]
        have hr_mem : SCCutsPre.route d T u ∈
            (Walks.pl G x (T.lab u)).filter (fun p => p.length - 1 = j) := by
          rw [Finset.mem_filter, Walks.pl_eq_filter, Finset.mem_filter]
          refine ⟨⟨SCCutsPre.route_mem_pfrom hcut u (Finset.mem_union_left _ huS),
            route_getLastD T x u⟩, ?_⟩
          rw [SCCutsPre.length_route, hulen]; omega
        have hwd : Walks.wd d (SCCutsPre.route d T u) = ((d : ℝ)⁻¹) ^ j := by
          unfold Walks.wd
          rw [SCCutsPre.length_route, hulen]
          simp
        rw [← hwd]
        exact Finset.single_le_sum (fun p _ => by unfold Walks.wd; positivity) hr_mem
      have h1V : (1 : ℝ) ≤ (d : ℝ) ^ (κ * (r : ℝ)) * SCCutsPre.Vc G d W (T.lab u) := by
        have hmul := mul_le_mul_of_nonneg_left hbad.le hdkr_pos.le
        have hcan : (d : ℝ) ^ (κ * (r : ℝ)) * (d : ℝ) ^ (-(κ * (r : ℝ))) = 1 := by
          rw [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero]
        linarith
      calc ((d : ℝ)⁻¹) ^ j
          = ((d : ℝ)⁻¹) ^ j * 1 := (mul_one _).symm
        _ ≤ Walks.greenLen G d j x (T.lab u) *
              ((d : ℝ) ^ (κ * (r : ℝ)) * SCCutsPre.Vc G d W (T.lab u)) :=
            mul_le_mul hgl h1V zero_le_one (SCPos0.greenLen_nonneg G d j x (T.lab u))
        _ = (d : ℝ) ^ (κ * (r : ℝ)) *
              (Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u)) := by ring
    have hinj : Set.InjOn T.lab (Uj : Set (List (Fin (d + 1)))) :=
      hcut.inj.mono (fun u hu => (Finset.mem_filter.1 hu).1)
    have hsum_img : ∑ u ∈ Uj,
        Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u) ≤
        ∑ y : V, Walks.greenLen G d j x y * SCCutsPre.Vc G d W y := by
      have heq : ∑ u ∈ Uj, Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u) =
          ∑ y ∈ Uj.image T.lab, Walks.greenLen G d j x y * SCCutsPre.Vc G d W y :=
        (Finset.sum_image (f := fun y => Walks.greenLen G d j x y * SCCutsPre.Vc G d W y)
          (fun u₁ h₁ u₂ h₂ h => hinj h₁ h₂ h)).symm
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun y =>
        mul_nonneg (SCPos0.greenLen_nonneg G d j x y) (Vc_nonneg hd G hdeg hW y)
    have hj_le : 1 + (j : ℝ) ≤ (1 + B) * (1 + (r : ℝ)) := by
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hj).2.le
      have hjB : (j : ℝ) ≤ B * (1 + (r : ℝ)) := hjM.trans hM_le
      linarith [h1r]
    have hj5 : (1 + (j : ℝ)) ^ 5 ≤ (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hj_le 5
    calc ∑ _u ∈ Uj, ((d : ℝ)⁻¹) ^ j
        ≤ ∑ u ∈ Uj, (d : ℝ) ^ (κ * (r : ℝ)) *
            (Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u)) :=
          Finset.sum_le_sum hterm
      _ = (d : ℝ) ^ (κ * (r : ℝ)) *
            ∑ u ∈ Uj, Walks.greenLen G d j x (T.lab u) * SCCutsPre.Vc G d W (T.lab u) := by
          rw [← Finset.mul_sum]
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) *
            ∑ y : V, Walks.greenLen G d j x y * SCCutsPre.Vc G d W y :=
          mul_le_mul_of_nonneg_left hsum_img hdkr_pos.le
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) * (C4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W x) :=
          mul_le_mul_of_nonneg_left (hP4G j x) hdkr_pos.le
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) *
            (C4 * ((1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5) * SCCutsPre.Vc G d W x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj5 hC4) hVx0) hdkr_pos.le
      _ = C4 * (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x := by ring
  have hdkr_le7 : (d : ℝ) ^ (κ * (r : ℝ)) ≤ (d : ℝ) ^ (7 * κ * (r : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
  have h1B5 : (1 + B) ^ 5 ≤ (13 + B) ^ 6 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 5).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h1r6 : (1 + (r : ℝ)) ^ 6 ≤ (1 + (r : ℝ)) ^ 7 := pow_le_pow_right₀ h1r (by omega)
  calc ∑ lf ∈ cutExc G d O W κ none x T, ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ j ∈ Ico 1 M, ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u),
          ((d : ℝ)⁻¹) ^ j := hstep1
    _ ≤ ∑ _j ∈ Ico 1 M,
          (C4 * (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) := Finset.sum_le_sum hlevel
    _ = ((Ico 1 M).card : ℝ) *
          (C4 * (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) := by simp
    _ ≤ (B * (1 + (r : ℝ))) *
          (C4 * (1 + B) ^ 5 * (1 + (r : ℝ)) ^ 5 * (d : ℝ) ^ (κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) :=
        mul_le_mul_of_nonneg_right hcard_Ico (by positivity)
    _ = (C4 * B * (1 + B) ^ 5) * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (κ * (r : ℝ)) *
          SCCutsPre.Vc G d W x := by ring
    _ ≤ C * (1 + (r : ℝ)) ^ 7 * (d : ℝ) ^ (7 * κ * (r : ℝ)) * SCCutsPre.Vc G d W x := by
        have hC_le : C4 * B * (1 + B) ^ 5 ≤ C := by
          rw [hCdef]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C4 Cb) hB0) h1B5
            (by positivity) (mul_nonneg (le_max_of_le_left hC4) hB0)
        refine mul_le_mul_of_nonneg_right ?_ hVx0
        refine mul_le_mul ?_ hdkr_le7 hdkr_pos.le (mul_nonneg hC0 (by positivity))
        exact mul_le_mul hC_le h1r6 (by positivity) hC0

/-- `(P3)` excluded-mass bound (`pre = some a`, `overlap.md:64`, `C3-overlap.md` §5.3). -/
private lemma cut_exc_some {d : ℕ} (hd : 2 ≤ d) {C4 Cb δ κ : ℝ} {Kb Ccut : ℕ}
    (hC4 : 0 ≤ C4) (hCb : 0 ≤ Cb) (hδ : 0 < δ) (hκ : 0 < κ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (a x : V) (n : ℕ) (Vi : ℝ)
    (T : SCCutsPre.Cut V d) (hdart : G.Adj a x)
    (hbplus : ∀ J : ℕ, SCCutsPre.bPlus G d O a x J ≤ Cb * (1 + (J : ℝ)) ^ 6 * SCCutsPre.Vc G d W x)
    (hP6cmp : ∀ (O' : Finset V) (a' x' : V) (J j : ℕ), G.Adj a' x' → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O' a' x' j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O' (l.dropLast.getLastD x') (l.getLastD x') J ≤
        SCCutsPre.bPlus G d O' a' x' (J + j))
    (hTR : TRow G d Kb Ccut δ O W Gm a x (some a) n Vi T) :
    ∑ lf ∈ cutExc G d O W κ (some a) x T, ((d : ℝ)⁻¹) ^ lf.length ≤
      (max C4 Cb * (1 / δ + (Ccut : ℝ)) * (13 + (1 / δ + (Ccut : ℝ))) ^ 6) *
        (1 + (SCCutsPre.rx G d W x : ℝ)) ^ 7 *
        (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W x : ℝ)) * SCCutsPre.Vc G d W x := by
  classical
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set r : ℕ := SCCutsPre.rx G d W x with hrdef
  set M : ℕ := n + Ccut with hMdef
  set B : ℝ := 1 / δ + (Ccut : ℝ) with hBdef
  set C : ℝ := max C4 Cb * B * (13 + B) ^ 6 with hCdef
  set J0 : ℕ := ⌈(d : ℝ) ^ (κ * (r : ℝ))⌉₊ + 10 with hJ0def
  have hB0 : 0 ≤ B := by positivity
  have hcut : SCCutsPre.IsCut G d x (some a) T := hTR.adm.cut
  have hMdep : ∀ lf ∈ T.P, lf.length ≤ M := hTR.adm.depth.1
  have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hkr0 : (0 : ℝ) ≤ κ * (r : ℝ) := mul_nonneg hκ.le (Nat.cast_nonneg r)
  have hdkr1 : (1 : ℝ) ≤ (d : ℝ) ^ (κ * (r : ℝ)) := Real.one_le_rpow hd1.le hkr0
  have hdkr_pos : (0 : ℝ) < (d : ℝ) ^ (κ * (r : ℝ)) := by linarith
  have hVx0 : 0 ≤ SCCutsPre.Vc G d W x := (lt_of_lt_of_le hTR.vi_pos hTR.vi_le).le
  have hM_le : (M : ℝ) ≤ B * (1 + (r : ℝ)) := by
    have hn_le : (n : ℝ) ≤ (r : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      have := hTR.comp
      unfold SCCutsPre.Comparable at this
      linarith
    have hr_le : (r : ℝ) / δ ≤ (1 / δ) * (1 + (r : ℝ)) := by
      rw [div_eq_mul_inv, one_div, mul_comm (r : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hδ.le)
    have hCcut_le : (Ccut : ℝ) ≤ (Ccut : ℝ) * (1 + (r : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg Ccut) h1r
    rw [hMdef, Nat.cast_add, hBdef]
    linarith
  have hcard_Ico : ((Ico 1 M).card : ℝ) ≤ B * (1 + (r : ℝ)) := by
    have h1 : (Ico 1 M).card ≤ M := by rw [Nat.card_Ico]; omega
    exact le_trans (by exact_mod_cast h1) hM_le
  have hJ0_le : (J0 : ℝ) ≤ 12 * (d : ℝ) ^ (κ * (r : ℝ)) := by
    have hceil : ((⌈(d : ℝ) ^ (κ * (r : ℝ))⌉₊ : ℕ) : ℝ) ≤ (d : ℝ) ^ (κ * (r : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one hdkr_pos.le).le
    rw [hJ0def, Nat.cast_add]
    push_cast
    linarith [hdkr1]
  let Pbad : List (Fin (d + 1)) → Prop :=
    fun u => (d : ℝ) ^ (-(κ * (r : ℝ))) <
      SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0
  have hExcP : cutExc G d O W κ (some a) x T ⊆ T.P := fun lf hlf => (Finset.mem_filter.1 hlf).1
  have hcov : ∀ lf ∈ cutExc G d O W κ (some a) x T,
      ∃ j, 1 ≤ j ∧ j < lf.length ∧ Pbad (lf.take j) := by
    intro lf hlf
    have hbl : cutBadLeaf G d O W κ (some a) x T lf := (Finset.mem_filter.1 hlf).2
    rcases hbl with ⟨j, hj1, hjlt, hbd⟩
    refine ⟨j, hj1, hjlt, ?_⟩
    have hdl : (lf.take j).dropLast = lf.take (j - 1) := by
      rw [List.dropLast_eq_take, List.take_take, List.length_take, min_eq_left (le_of_lt hjlt),
        min_eq_left (Nat.sub_le j 1)]
    simpa [Pbad, hdl, hJ0def, hrdef] using hbd
  have hstep1 := cutExc_mass_le_sum_bad (by omega) hdeg hcut M hMdep
    (cutExc G d O W κ (some a) x T) hExcP Pbad hcov
  have hlevel : ∀ j ∈ Ico 1 M,
      ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u), ((d : ℝ)⁻¹) ^ j ≤
        Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
          SCCutsPre.Vc G d W x := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
    set Uj := T.S.filter (fun u => u.length = j ∧ Pbad u) with hUj
    have hterm : ∀ u ∈ Uj, ((d : ℝ)⁻¹) ^ j ≤
        (d : ℝ) ^ (κ * (r : ℝ)) *
          (((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0) := by
      intro u hu
      have hbad : (d : ℝ) ^ (-(κ * (r : ℝ))) <
          SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0 :=
        (Finset.mem_filter.1 hu).2.2
      have h1b : (1 : ℝ) ≤ (d : ℝ) ^ (κ * (r : ℝ)) *
          SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0 := by
        have hmul := mul_le_mul_of_nonneg_left hbad.le hdkr_pos.le
        have hcan : (d : ℝ) ^ (κ * (r : ℝ)) * (d : ℝ) ^ (-(κ * (r : ℝ))) = 1 := by
          rw [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero]
        linarith
      calc ((d : ℝ)⁻¹) ^ j = ((d : ℝ)⁻¹) ^ j * 1 := (mul_one _).symm
        _ ≤ ((d : ℝ)⁻¹) ^ j * ((d : ℝ) ^ (κ * (r : ℝ)) *
              SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0) :=
            mul_le_mul_of_nonneg_left h1b (by positivity)
        _ = (d : ℝ) ^ (κ * (r : ℝ)) *
              (((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0) := by ring
    have himg_sub : Uj.image (SCCutsPre.route d T) ⊆ SCCutsPre.survivors G O a x j := by
      intro l hl
      rcases Finset.mem_image.1 hl with ⟨u, hu, rfl⟩
      obtain ⟨huS, hulen, -⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_filter.2 ⟨SCCutsPre.route_mem_pfrom hcut u (Finset.mem_union_left _ huS),
        ?_, ?_, ?_⟩
      · rw [SCCutsPre.length_route, hulen]
      · intro ha
        obtain ⟨δ, hδ, hlab⟩ := SCCutsPre.mem_route.1 ha
        have hδS : δ ∈ T.S := SCCutsPre.prefix_mem_S hcut u huS δ hδ
        exact hcut.pre_out a rfl δ hδS hlab
      · intro v hv
        exact route_tail_not_mem_O hcut hTR.int_out u huS v (List.mem_of_mem_dropLast hv)
    have hinj : Set.InjOn (SCCutsPre.route d T) (Uj : Set (List (Fin (d + 1)))) :=
      (SCCutsPre.N.cut_raw_aux.route_injOn hcut).mono
        (fun u hu => Finset.mem_union_left _ (Finset.mem_filter.1 hu).1)
    have hsum_eq : ∑ u ∈ Uj,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0 =
        ∑ l ∈ Uj.image (SCCutsPre.route d T),
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0 := by
      rw [Finset.sum_image (f := fun l =>
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0)
        (fun u₁ h₁ u₂ h₂ h => hinj h₁ h₂ h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hulen : u.length = j := (Finset.mem_filter.1 hu).2.1
      have hune : u ≠ [] := by intro h; rw [h] at hulen; simp at hulen; omega
      rw [route_dropLast_getLastD T x hune, route_getLastD T x u]
    have hsum_surv : ∑ l ∈ Uj.image (SCCutsPre.route d T),
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0 ≤
        ∑ l ∈ SCCutsPre.survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0 :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun l hl _ =>
        mul_nonneg (by positivity) (bDart_nonneg_of_mem_survivors (by omega) hdeg O a x hj1 J0 hl)
    have hbase_le : 1 + ((J0 + j : ℕ) : ℝ) ≤
        (13 + B) * (1 + (r : ℝ)) * (d : ℝ) ^ (κ * (r : ℝ)) := by
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hj).2.le
      have hj_le : (j : ℝ) ≤ B * (1 + (r : ℝ)) := hjM.trans hM_le
      have h1_le : (1 : ℝ) ≤ (1 + (r : ℝ)) * (d : ℝ) ^ (κ * (r : ℝ)) :=
        one_le_mul_of_one_le_of_one_le h1r hdkr1
      have h12_le : 12 * (d : ℝ) ^ (κ * (r : ℝ)) ≤
          12 * (1 + (r : ℝ)) * (d : ℝ) ^ (κ * (r : ℝ)) := by
        have h12 : 12 * (d : ℝ) ^ (κ * (r : ℝ)) = 12 * 1 * (d : ℝ) ^ (κ * (r : ℝ)) := by ring
        rw [h12]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r (by norm_num)) hdkr_pos.le
      have hB_le : B * (1 + (r : ℝ)) ≤ B * (1 + (r : ℝ)) * (d : ℝ) ^ (κ * (r : ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg hB0 (by positivity)) hdkr1
      rw [Nat.cast_add]
      linarith [hJ0_le, hj_le, h1_le, h12_le, hB_le]
    have hpow6 : (1 + ((J0 + j : ℕ) : ℝ)) ^ 6 ≤
        (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (6 * κ * (r : ℝ)) := by
      have h6 := pow_le_pow_left₀ (by positivity) hbase_le 6
      have hd6 : ((d : ℝ) ^ (κ * (r : ℝ))) ^ 6 = (d : ℝ) ^ (6 * κ * (r : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hd6] at h6
      exact h6
    have hdkr7 : (d : ℝ) ^ (κ * (r : ℝ)) * (d : ℝ) ^ (6 * κ * (r : ℝ)) =
        (d : ℝ) ^ (7 * κ * (r : ℝ)) := by
      rw [← Real.rpow_add hd0]; congr 1; ring
    calc ∑ _u ∈ Uj, ((d : ℝ)⁻¹) ^ j
        ≤ ∑ u ∈ Uj, (d : ℝ) ^ (κ * (r : ℝ)) *
            (((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0) :=
          Finset.sum_le_sum hterm
      _ = (d : ℝ) ^ (κ * (r : ℝ)) * ∑ u ∈ Uj,
            ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (T.lab u.dropLast) (T.lab u) J0 := by
          rw [← Finset.mul_sum]
      _ = (d : ℝ) ^ (κ * (r : ℝ)) * ∑ l ∈ Uj.image (SCCutsPre.route d T),
            ((d : ℝ)⁻¹) ^ j *
              SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0 := by
          rw [hsum_eq]
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) * ∑ l ∈ SCCutsPre.survivors G O a x j,
            ((d : ℝ)⁻¹) ^ j *
              SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J0 :=
          mul_le_mul_of_nonneg_left hsum_surv hdkr_pos.le
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) * SCCutsPre.bPlus G d O a x (J0 + j) :=
          mul_le_mul_of_nonneg_left (hP6cmp O a x J0 j hdart hj1) hdkr_pos.le
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) *
            (Cb * (1 + ((J0 + j : ℕ) : ℝ)) ^ 6 * SCCutsPre.Vc G d W x) :=
          mul_le_mul_of_nonneg_left (hbplus (J0 + j)) hdkr_pos.le
      _ ≤ (d : ℝ) ^ (κ * (r : ℝ)) *
            (Cb * ((13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (6 * κ * (r : ℝ))) *
              SCCutsPre.Vc G d W x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow6 hCb) hVx0) hdkr_pos.le
      _ = Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 *
            ((d : ℝ) ^ (κ * (r : ℝ)) * (d : ℝ) ^ (6 * κ * (r : ℝ))) *
            SCCutsPre.Vc G d W x := by ring
      _ = Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x := by rw [hdkr7]
  calc ∑ lf ∈ cutExc G d O W κ (some a) x T, ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ j ∈ Ico 1 M, ∑ _u ∈ T.S.filter (fun u => u.length = j ∧ Pbad u),
          ((d : ℝ)⁻¹) ^ j := hstep1
    _ ≤ ∑ _j ∈ Ico 1 M,
          (Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) := Finset.sum_le_sum hlevel
    _ = ((Ico 1 M).card : ℝ) *
          (Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) := by simp
    _ ≤ (B * (1 + (r : ℝ))) *
          (Cb * (13 + B) ^ 6 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
            SCCutsPre.Vc G d W x) :=
        mul_le_mul_of_nonneg_right hcard_Ico (by positivity)
    _ = (Cb * B * (13 + B) ^ 6) * (1 + (r : ℝ)) ^ 7 * (d : ℝ) ^ (7 * κ * (r : ℝ)) *
          SCCutsPre.Vc G d W x := by ring
    _ ≤ C * (1 + (r : ℝ)) ^ 7 * (d : ℝ) ^ (7 * κ * (r : ℝ)) * SCCutsPre.Vc G d W x := by
        have hC_le : Cb * B * (13 + B) ^ 6 ≤ C := by
          rw [hCdef]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C4 Cb) hB0) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity))
            (Real.rpow_nonneg hd0.le _)) hVx0

end helpers

/-- **[CUT-EXC]** (`N.cut_exc`, `overlap.md:60–64`). -/
theorem N.cut_exc_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d)
    (hP6 : SCCutsPre.P6Stmt d) : CutExcStmt d := by
  obtain ⟨C4, _h0, hC4, HP4⟩ := hP4
  obtain ⟨_C6, _hC6, HP6⟩ := hP6
  intro lamLo Cb δ Kb Ccut hlo hCb hδ hKb κ hκ
  set B : ℝ := 1 / δ + (Ccut : ℝ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max C4 Cb * B * (13 + B) ^ 6, 7,
    mul_nonneg (mul_nonneg (le_max_of_le_left hC4) hB0) (by positivity), ?_⟩
  intro V _ _ G _ hdeg lam O W Gm a x pre n Vi T hRow hTR _hVac _hNone
  rcases hTR.pre_ok with rfl | rfl
  · exact cut_exc_none hd hC4 hCb hδ hκ G hdeg O W Gm a x n Vi T hRow.W_nn
      ((HP4 V G hdeg).2.1 W hRow.W_nn) hTR
  · exact cut_exc_some hd hC4 hCb hδ hκ G hdeg O W Gm a x n Vi T hRow.dart hRow.bplus
      (HP6 V G hdeg).1 hTR

end CritFPTAS.SCOverlap
