import CritFPTAS.GeomG2Defs
import CritFPTAS.SCShortN_cancel_join
import CritFPTAS.WalksPaths
import CritFPTAS.w15bN_ext21
import CritFPTAS.SCCutsPreN_p5

/-!
# GEOM-G2: proof of the node `first_simple` (`GeomG2N_first_simple`, sorry-free)

Source `proof/geometry.md:25`; design plan `formalization/reports/COMP-T12.md` §4.3.
Reused: `SCShort.cancel_join_proof`, `SC.Hrel.N.{cntRS, cntRS_tlen}`,
`SCPathCount.{n1a_path, Tlen_nonneg}`, `SCCutsPre.N.p5_aux.corePairLen_le_pairLen`,
`Walks.{mem_pl, mem_pfrom, mem_liveSet, sum_ext_len_le}`,
`Walks.W15b.{w15bE21_pfrom_rev_live, w15bE21_live_rev_pfrom}`,
`SCLarge.V0_nonneg'`, `SCCutsPre.N.cutCharge_nonneg`, `GeomG2.{mem_witArms, zG_nonneg}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-- Indexing into `SCLevels.bbList` (`SCLevelsDefs.lean:81`). -/
private lemma bbList_getElem? {V : Type} (v : ℕ → V) (N k : ℕ) (hk : k ≤ N) :
    (SCLevels.bbList v N)[k]? = some (v k) := by
  unfold SCLevels.bbList
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- Core natural route on `bbList` agrees with `SCShort.bbSeg` (`SCShortDefs.lean:82`). -/
private lemma natRoute_bbList_eq_bbSeg {V : Type} (v : ℕ → V) (N i o : ℕ)
    (hi : i ≤ N) (ho : o ≤ N) :
    SCPathCount.natRoute (SCLevels.bbList v N) (i, none) (o, none) = bbSeg v i o := by
  unfold SCPathCount.natRoute SCPathCount.seg bbSeg
  simp only [Option.toList_none, List.nil_append, List.append_nil]
  split_ifs with hio
  · apply List.ext_getElem?
    intro k
    rw [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    by_cases hk : k < o + 1 - i
    · rw [if_pos hk, List.getElem?_range (by omega), bbList_getElem? v N (i + k) (by omega)]
      rfl
    · rw [if_neg hk, List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl
  · apply List.ext_getElem?
    intro k
    set L := ((SCLevels.bbList v N).drop o).take (i + 1 - o)
    have hLlen : L.length = i - o + 1 := by
      simp only [L, SCLevels.bbList, List.length_take, List.length_drop, List.length_map,
        List.length_range]
      omega
    by_cases hk : k < i - o + 1
    · have hkL : k < L.reverse.length := by rw [List.length_reverse, hLlen]; exact hk
      have hkR : k < ((List.range (i - o + 1)).map (fun k => v (i - k))).length := by
        simp [hk]
      rw [List.getElem?_eq_getElem hkL, List.getElem?_eq_getElem hkR, List.getElem_reverse]
      have hidx : L.length - 1 - k < L.length := by omega
      have hLel : L[L.length - 1 - k]? = some (v (i - k)) := by
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop,
          bbList_getElem? v N (o + (L.length - 1 - k)) (by omega)]
        congr 2
        omega
      have hLel' : some L[L.length - 1 - k] = some (v (i - k)) := by
        rw [← List.getElem?_eq_getElem hidx]; exact hLel
      rw [Option.some.inj hLel']
      simp [List.getElem_map, List.getElem_range]
    · rw [List.getElem?_eq_none (by rw [List.length_reverse, hLlen]; omega),
        List.getElem?_eq_none (by simp; omega)]

/-- At most `2 d^j` simple paths of length `r` extend a simple prefix of length `r - j` (`WalksPaths.lean:78`). -/
private lemma card_pfrom_ext_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (x : V)
    {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) {pref : List V} (hp : pref ∈ Walks.pfrom G x)
    (hplen : pref.length = r + 1 - j) :
    (((Walks.pfrom G x).filter (fun A => pref <+: A ∧ A.length = r + 1)).card : ℝ) ≤
      2 * (d : ℝ) ^ j := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set E := (Walks.pfrom G x).filter (fun A => pref <+: A ∧ A.length = r + 1)
  set ER := (Walks.liveSet G x).filter (fun l => pref.reverse <:+ l ∧ l.length = r + 1)
  have hcard : E.card = ER.card := by
    refine Finset.card_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_
    · intro A hA
      dsimp only [E, ER] at hA ⊢
      rw [mem_coe, mem_filter] at hA ⊢
      exact ⟨Walks.W15b.w15bE21_pfrom_rev_live hA.1, List.reverse_suffix.mpr hA.2.1,
        by rw [List.length_reverse]; exact hA.2.2⟩
    · intro l hl
      dsimp only [E, ER] at hl ⊢
      rw [mem_coe, mem_filter] at hl ⊢
      exact ⟨Walks.W15b.w15bE21_live_rev_pfrom hl.1,
        by simpa only [List.reverse_reverse] using List.reverse_prefix.mpr hl.2.1,
        by rw [List.length_reverse]; exact hl.2.2⟩
    · intro A _; exact List.reverse_reverse A
    · intro l _; exact List.reverse_reverse l
  rw [hcard]
  have hpref_live : Walks.IsLive G x pref.reverse :=
    (Walks.mem_liveSet G).mp (Walks.W15b.w15bE21_pfrom_rev_live hp)
  have hkraft := Walks.sum_ext_len_le hd hdeg x (r + 1) pref.reverse hpref_live
  have hwt : ∀ l ∈ ER, Walks.liveWt d l = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1) := by
    intro l hl
    have hlen : l.length = r + 1 := (mem_filter.mp hl).2.2
    unfold Walks.liveWt
    rw [if_neg (by omega), show l.length - 2 = r - 1 by omega]
  have hsum_eq : ∑ l ∈ ER, Walks.liveWt d l =
      (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1)) := by
    rw [sum_congr rfl hwt, sum_const, nsmul_eq_mul]
  have hle : (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1)) ≤
      Walks.liveWt d pref.reverse := by
    rw [← hsum_eq]
    exact hkraft
  have hpos : (0 : ℝ) < ((d : ℝ) + 1) * (d : ℝ) ^ (r - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  have hlhs : (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1)) *
      (((d : ℝ) + 1) * (d : ℝ) ^ (r - 1)) = (ER.card : ℝ) := by
    have h1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((d : ℝ) ^ (r - 1)) ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
  rw [hlhs] at hmul
  by_cases hjr : j = r
  · subst j
    have hpre1 : pref.reverse.length ≤ 1 := by rw [List.length_reverse, hplen]; omega
    have hwp : Walks.liveWt d pref.reverse = 1 := by unfold Walks.liveWt; rw [if_pos hpre1]
    rw [hwp, one_mul] at hmul
    refine hmul.trans ?_
    have hr1 : r = (r - 1) + 1 := by omega
    calc ((d : ℝ) + 1) * (d : ℝ) ^ (r - 1)
        ≤ (2 * (d : ℝ)) * (d : ℝ) ^ (r - 1) := by gcongr; linarith
      _ = 2 * ((d : ℝ) ^ (r - 1) * (d : ℝ)) := by ring
      _ = 2 * (d : ℝ) ^ r := by rw [← pow_succ, ← hr1]
  · have hpre2 : ¬ pref.reverse.length ≤ 1 := by rw [List.length_reverse, hplen]; omega
    have hwp : Walks.liveWt d pref.reverse = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1 - j) := by
      unfold Walks.liveWt
      rw [if_neg hpre2, List.length_reverse, hplen, show r + 1 - j - 2 = r - 1 - j by omega]
    rw [hwp] at hmul
    have hrhs : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (r - 1 - j) *
        (((d : ℝ) + 1) * (d : ℝ) ^ (r - 1)) = (d : ℝ) ^ j := by
      have hpow : (d : ℝ) ^ (r - 1) = (d : ℝ) ^ (r - 1 - j) * (d : ℝ) ^ j := by
        rw [← pow_add, show r - 1 - j + j = r - 1 by omega]
      have h1 : ((d : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((d : ℝ) ^ (r - 1 - j)) ≠ 0 := by positivity
      rw [hpow, inv_pow]
      field_simp
    rw [hrhs] at hmul
    have : (0 : ℝ) ≤ (d : ℝ) ^ j := by positivity
    linarith

/-- Core pair sum over `range (N + 1)` equals `SCPathCount.corePairLen` (`SCPathCountDefs.lean:117`). -/
private lemma corePairLen_eq_sum_range {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : ℕ → V) (N l : ℕ) :
    ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
        SCPathCount.Tlen G d (SCLevels.bbList v N) (i, none) (o, none) l =
      SCPathCount.corePairLen G d (SCLevels.bbList v N) l := by
  classical
  have hinj : Function.Injective (fun i : ℕ => ((i, none) : SCPathCount.Label V)) := by
    intro a b h
    exact congrArg Prod.fst h
  have hlen : (SCLevels.bbList v N).length = N + 1 := by simp [SCLevels.bbList]
  unfold SCPathCount.corePairLen SCPathCount.pairLenOn SCPathCount.coreLabels
  rw [hlen, Finset.sum_image (fun a _ b _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.image_erase hinj, Finset.sum_image (fun a _ b _ h => hinj h)]

/-- `pcN1a ≤ zG` (`GeomG2Defs.lean:71, 157`). -/
private lemma pcN1a_le_zG {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1)
    (v : ℕ → V) (N : ℕ) :
    SCPathCount.pcN1a d V G (SCLevels.bbList v N) ≤ zG G d v N := by
  unfold zG SCLevels.zN5
  have h0 : 0 ≤ ∑ x ∈ (SCLevels.bbList v N).toFinset, SCCutsPre.V0c G d x :=
    sum_nonneg fun x _ => SCLarge.V0_nonneg' G d (SCCutsPre.N.cutCharge_nonneg hd G hdeg) x
  linarith

/-- Per-pair bound for witnesses with simple reduced walk (`proof/geometry.md:25`). -/
private lemma simple_pair_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1)
    (v : ℕ → V) (N C0 : ℕ) (geo : V → V → List V) (hgeo : IsGeoMap G geo)
    (δ : ℝ) (r : ℕ) (hr : 1 ≤ r) {i o : ℕ} (hi : i ≤ N) (ho : o ≤ N) :
    let D := ⌊δ * r + C0⌋₊
    let I := (range (D + 1) ×ˢ range (D + 1)).filter (fun p => p.2 ≤ p.1 ∧ p.2 ≤ r)
    ((d : ℝ)⁻¹) ^ r *
        (((witArms G v geo δ C0 i o r).filter (fun A => (redWalk v geo o A).Nodup)).card : ℝ) ≤
      2 * (d : ℝ) ^ D * ∑ p ∈ I,
        SCPathCount.Tlen G d (SCLevels.bbList v N) (i, none) (o, none) (r + p.1 - 2 * p.2) := by
  classical
  intro D I
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set P := SCLevels.bbList v N
  set S := (witArms G v geo δ C0 i o r).filter (fun A => (redWalk v geo o A).Nodup)
  have hsub : S ⊆ I.biUnion (fun p =>
      (SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2)).biUnion (fun W =>
        (Walks.pfrom G (v i)).filter (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1))) := by
    intro A hA
    obtain ⟨hAwit, hWnd_raw⟩ := mem_filter.mp hA
    obtain ⟨hAlen, hnn⟩ := (mem_witArms G).mp hAwit
    obtain ⟨hoi, hAwk, hAnd, hAhd, _, _, w, dg, hAlast, hdg_edist, hdg_le, hWne⟩ := hnn
    have hreach : G.Reachable w (v o) :=
      SimpleGraph.reachable_of_edist_ne_top (by rw [hdg_edist]; exact ENat.natCast_ne_top dg)
    obtain ⟨hKwk, hKhd, hKlt, hKlen_edist, hKnd⟩ := hgeo w (v o) hreach
    have hKlen : (geo w (v o)).length = dg + 1 := by
      rw [hdg_edist] at hKlen_edist
      have h1 : (geo w (v o)).length - 1 = dg := by exact_mod_cast hKlen_edist
      have h2 : 1 ≤ (geo w (v o)).length := List.length_pos_iff.mpr hKwk.1
      omega
    have hdgD : dg ≤ D := by
      apply Nat.le_floor
      rw [hAlen] at hdg_le
      simpa using hdg_le
    set j := (cancelJoin A (geo w (v o))).1
    set W := (cancelJoin A (geo w (v o))).2
    have hcj := SCShort.cancel_join_proof G A (geo w (v o)) (v i) w (v o)
      hAwk hAnd hAhd hAlast hKwk hKnd hKhd hKlt
    obtain ⟨hjA, hjK, hWlen_eq, hWwk, hWhd, hWlt, hWpref, _, _⟩ := hcj
    change j ≤ A.length - 1 at hjA
    change j ≤ (geo w (v o)).length - 1 at hjK
    change W.length + 2 * j = A.length + (geo w (v o)).length - 1 at hWlen_eq
    have hjr : j ≤ r := by omega
    have hjdg : j ≤ dg := by omega
    have hWlen : W.length = (r + dg - 2 * j) + 1 := by omega
    have hred : redWalk v geo o A = W := by unfold redWalk; rw [hAlast]
    have hWnd : W.Nodup := by rwa [hred] at hWnd_raw
    refine mem_biUnion.mpr ⟨(dg, j), ?_, mem_biUnion.mpr ⟨W, ?_, ?_⟩⟩
    · simp only [I, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, hjdg, hjr⟩
    · unfold SC.Hrel.N.cntRS SCPathCount.img
      dsimp only
      rw [bbList_getElem? v N i hi, bbList_getElem? v N o ho, mem_filter]
      refine ⟨Walks.mem_pl.mpr ⟨hWhd, hWlt, hWnd, hWwk.2⟩, hWlen, ?_⟩
      rw [natRoute_bbList_eq_bbSeg v N i o hi ho]
      exact hWne
    · rw [mem_filter]
      refine ⟨Walks.mem_pfrom.mpr ⟨hAhd, hAnd, hAwk.2⟩, ?_, hAlen⟩
      have htake : W.take (r + 1 - j) = A.take (r + 1 - j) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_take, List.getElem?_take]
        by_cases hk : k < r + 1 - j
        · rw [if_pos hk, if_pos hk]
          exact hWpref k (by omega)
        · rw [if_neg hk, if_neg hk]
      rw [htake]
      exact List.take_prefix (r + 1 - j) A
  have hcard_le : (S.card : ℝ) ≤ ∑ p ∈ I,
      ∑ W ∈ SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2),
        (((Walks.pfrom G (v i)).filter
          (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1)).card : ℝ) := by
    have hnat : S.card ≤ ∑ p ∈ I,
        ∑ W ∈ SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2),
          ((Walks.pfrom G (v i)).filter
            (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1)).card := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      exact sum_le_sum fun p _ => card_biUnion_le
    exact_mod_cast hnat
  calc ((d : ℝ)⁻¹) ^ r * (S.card : ℝ)
      ≤ ((d : ℝ)⁻¹) ^ r * ∑ p ∈ I,
          ∑ W ∈ SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2),
            (((Walks.pfrom G (v i)).filter
              (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = ∑ p ∈ I, ∑ W ∈ SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2),
          ((d : ℝ)⁻¹) ^ r * (((Walks.pfrom G (v i)).filter
            (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1)).card : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => mul_sum _ _ _
    _ ≤ ∑ p ∈ I, ∑ W ∈ SC.Hrel.N.cntRS G P (i, none) (o, none) (r + p.1 - 2 * p.2),
          2 * (d : ℝ) ^ D * Walks.wd d W := by
        refine sum_le_sum fun p hp => sum_le_sum fun W hW => ?_
        simp only [I, mem_filter, mem_product, mem_range] at hp
        obtain ⟨⟨hp1D, _⟩, hp21, hp2r⟩ := hp
        unfold SC.Hrel.N.cntRS SCPathCount.img at hW
        dsimp only at hW
        rw [bbList_getElem? v N i hi, bbList_getElem? v N o ho, mem_filter] at hW
        obtain ⟨hWpl, hWlen, _⟩ := hW
        obtain ⟨hWhd, _, hWnd, hWch⟩ := Walks.mem_pl.mp hWpl
        have hpref_mem : W.take (r + 1 - p.2) ∈ Walks.pfrom G (v i) := by
          rw [Walks.mem_pfrom]
          refine ⟨?_, hWnd.sublist (List.take_sublist _ _), hWch.prefix (List.take_prefix _ _)⟩
          rw [List.head?_take, if_neg (by omega)]
          exact hWhd
        have hpref_len : (W.take (r + 1 - p.2)).length = r + 1 - p.2 := by
          rw [List.length_take, hWlen]
          omega
        have hext := card_pfrom_ext_le G hd1 hdeg (v i) hr hp2r hpref_mem hpref_len
        have hmul : ((d : ℝ)⁻¹) ^ r *
            (((Walks.pfrom G (v i)).filter
              (fun A => W.take (r + 1 - p.2) <+: A ∧ A.length = r + 1)).card : ℝ) ≤
            ((d : ℝ)⁻¹) ^ r * (2 * (d : ℝ) ^ p.2) :=
          mul_le_mul_of_nonneg_left hext (by positivity)
        refine hmul.trans ?_
        have hwd : Walks.wd d W = ((d : ℝ)⁻¹) ^ (r + p.1 - 2 * p.2) := by
          unfold Walks.wd
          rw [hWlen]
          simp
        rw [hwd]
        have heq : ((d : ℝ)⁻¹) ^ r * (2 * (d : ℝ) ^ p.2) =
            2 * (d : ℝ) ^ (p.1 - p.2) * ((d : ℝ)⁻¹) ^ (r + p.1 - 2 * p.2) := by
          have h1 : ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ p.2 * ((d : ℝ)⁻¹) ^ (r - p.2) := by
            rw [← pow_add, show p.2 + (r - p.2) = r by omega]
          have h2 : ((d : ℝ)⁻¹) ^ (r + p.1 - 2 * p.2) =
              ((d : ℝ)⁻¹) ^ (p.1 - p.2) * ((d : ℝ)⁻¹) ^ (r - p.2) := by
            rw [← pow_add, show p.1 - p.2 + (r - p.2) = r + p.1 - 2 * p.2 by omega]
          rw [h1, h2]
          calc ((d : ℝ)⁻¹) ^ p.2 * ((d : ℝ)⁻¹) ^ (r - p.2) * (2 * (d : ℝ) ^ p.2)
              = 2 * (((d : ℝ)⁻¹) ^ p.2 * (d : ℝ) ^ p.2) * ((d : ℝ)⁻¹) ^ (r - p.2) := by ring
            _ = 2 * 1 * ((d : ℝ)⁻¹) ^ (r - p.2) := by
                rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
            _ = 2 * ((d : ℝ) ^ (p.1 - p.2) * ((d : ℝ)⁻¹) ^ (p.1 - p.2)) *
                  ((d : ℝ)⁻¹) ^ (r - p.2) := by
                rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
            _ = 2 * (d : ℝ) ^ (p.1 - p.2) *
                  (((d : ℝ)⁻¹) ^ (p.1 - p.2) * ((d : ℝ)⁻¹) ^ (r - p.2)) := by ring
        rw [heq]
        have hpow : (d : ℝ) ^ (p.1 - p.2) ≤ (d : ℝ) ^ D :=
          pow_le_pow_right₀ hd1R (by omega)
        gcongr
    _ = 2 * (d : ℝ) ^ D * ∑ p ∈ I,
          SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← mul_sum, SC.Hrel.N.cntRS_tlen]

/-- Proof of the node `first_simple` (`proof/geometry.md:25`). -/
theorem first_simple_proof {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (r : ℕ), 1 ≤ r →
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨2 * (d : ℝ) ^ C0 * ((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2, by positivity,
    fun V _ _ G _ hdeg v N hbb geo hgeo δ hδ0 hδ1 r hr => ?_⟩
  set D := ⌊δ * r + C0⌋₊ with hD_def
  set I := (range (D + 1) ×ˢ range (D + 1)).filter (fun p => p.2 ≤ p.1 ∧ p.2 ≤ r)
  set P := SCLevels.bbList v N
  have hD_le_nat : D ≤ r + C0 := by
    apply Nat.floor_le_of_le
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hD_pow : (d : ℝ) ^ D ≤ (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) C0, ← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have h0 : (0 : ℝ) ≤ δ * r + C0 := by positivity
    have hfl := Nat.floor_le h0
    rw [← hD_def] at hfl
    linarith
  have hdiag : ∀ i ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i i r = 0 := by
    intro i _
    unfold witMassS
    split_ifs
    · have hempty : (witArms G v geo δ C0 i i r).filter (fun A => (redWalk v geo i A).Nodup) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have hnn := ((mem_witArms G).mp (mem_filter.mp hA).1).2
        exact hnn.1 rfl
      rw [hempty, card_empty, Nat.cast_zero, mul_zero]
    · rfl
  have hterm : ∀ i ∈ range (N + 1), ∀ o ∈ (range (N + 1)).erase i,
      witMassS G v N d Cm Cdisp C0 geo δ i o r ≤
        2 * (d : ℝ) ^ D * ∑ p ∈ I,
          SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) := by
    intro i hi o ho
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hoN : o ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp ho).2)
    have hle1 : witMassS G v N d Cm Cdisp C0 geo δ i o r ≤
        ((d : ℝ)⁻¹) ^ r *
          (((witArms G v geo δ C0 i o r).filter (fun A => (redWalk v geo o A).Nodup)).card : ℝ) := by
      unfold witMassS
      split_ifs
      · exact le_rfl
      · positivity
    exact hle1.trans (simple_pair_le G hd hdeg v N C0 geo hgeo δ r hr hiN hoN)
  have hZ0 : 0 ≤ zG G d v N := zG_nonneg G hd hdeg v N
  have hpc_le : SCPathCount.pcN1a d V G P ≤ zG G d v N := pcN1a_le_zG G hd hdeg v N
  have hswap : ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
      ∑ p ∈ I, SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) =
      ∑ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) := by
    calc ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
            ∑ p ∈ I, SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2)
        = ∑ i ∈ range (N + 1), ∑ p ∈ I, ∑ o ∈ (range (N + 1)).erase i,
            SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ p ∈ I, ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
            SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) := sum_comm
      _ = ∑ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) :=
          sum_congr rfl fun p _ => corePairLen_eq_sum_range G d v N _
  have hcore_sum : ∑ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) ≤
      ((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 * (1 + (r : ℝ)) ^ 6 * zG G d v N := by
    have hstep : ∀ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) ≤
        (1 + (r : ℝ) + (D : ℝ)) ^ 2 * zG G d v N := by
      intro p hp
      have hp1D : p.1 ≤ D := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)
      have h1 : SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) ≤
          SCPathCount.pairLen G d P (r + p.1 - 2 * p.2) :=
        SCCutsPre.N.p5_aux.corePairLen_le_pairLen G d P _
      have h2 : SCPathCount.pairLen G d P (r + p.1 - 2 * p.2) ≤
          (1 + ((r + p.1 - 2 * p.2 : ℕ) : ℝ)) ^ 2 * SCPathCount.pcN1a d V G P :=
        (SCPathCount.n1a_path hd).2 V G P _
      have hlen_le : (1 + ((r + p.1 - 2 * p.2 : ℕ) : ℝ)) ≤ 1 + (r : ℝ) + (D : ℝ) := by
        have : r + p.1 - 2 * p.2 ≤ r + D := by omega
        have hR : ((r + p.1 - 2 * p.2 : ℕ) : ℝ) ≤ (r : ℝ) + (D : ℝ) := by exact_mod_cast this
        linarith
      have hsq : (1 + ((r + p.1 - 2 * p.2 : ℕ) : ℝ)) ^ 2 ≤ (1 + (r : ℝ) + (D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlen_le 2
      have hpc0 : 0 ≤ SCPathCount.pcN1a d V G P := SC.Hrel.N.pcN1a_nonneg hd G P
      calc SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2)
          ≤ (1 + ((r + p.1 - 2 * p.2 : ℕ) : ℝ)) ^ 2 * SCPathCount.pcN1a d V G P := h1.trans h2
        _ ≤ (1 + (r : ℝ) + (D : ℝ)) ^ 2 * zG G d v N :=
            mul_le_mul hsq hpc_le hpc0 (by positivity)
    have hIcard : (I.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      have h1 : I.card ≤ (range (D + 1) ×ˢ range (D + 1)).card := card_le_card (filter_subset _ _)
      rw [card_product, card_range, ← sq] at h1
      exact_mod_cast h1
    have hDR : (D : ℝ) ≤ (r : ℝ) + (C0 : ℝ) := by exact_mod_cast hD_le_nat
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hC0 : (0 : ℝ) ≤ C0 := Nat.cast_nonneg C0
    have hD1_le : (D : ℝ) + 1 ≤ ((C0 : ℝ) + 1) * (1 + (r : ℝ)) := by nlinarith
    have hD2_le : 1 + (r : ℝ) + (D : ℝ) ≤ ((C0 : ℝ) + 2) * (1 + (r : ℝ)) := by nlinarith
    have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith
    have hpow46 : (1 + (r : ℝ)) ^ 4 ≤ (1 + (r : ℝ)) ^ 6 :=
      pow_le_pow_right₀ h1r (by norm_num)
    calc ∑ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2)
        ≤ ∑ _p ∈ I, (1 + (r : ℝ) + (D : ℝ)) ^ 2 * zG G d v N := sum_le_sum hstep
      _ = (I.card : ℝ) * ((1 + (r : ℝ) + (D : ℝ)) ^ 2 * zG G d v N) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((D : ℝ) + 1) ^ 2 * ((1 + (r : ℝ) + (D : ℝ)) ^ 2 * zG G d v N) := by gcongr
      _ ≤ (((C0 : ℝ) + 1) * (1 + (r : ℝ))) ^ 2 *
            ((((C0 : ℝ) + 2) * (1 + (r : ℝ))) ^ 2 * zG G d v N) := by gcongr
      _ = ((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 * (1 + (r : ℝ)) ^ 4 * zG G d v N := by ring
      _ ≤ ((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 * (1 + (r : ℝ)) ^ 6 * zG G d v N := by gcongr
  calc ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassS G v N d Cm Cdisp C0 geo δ i o r
      = ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
          witMassS G v N d Cm Cdisp C0 geo δ i o r := by
        refine sum_congr rfl fun i hi => ?_
        rw [← Finset.add_sum_erase _ _ hi, hdiag i hi, zero_add]
    _ ≤ ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
          2 * (d : ℝ) ^ D * ∑ p ∈ I,
            SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) :=
        sum_le_sum fun i hi => sum_le_sum fun o ho => hterm i hi o ho
    _ = 2 * (d : ℝ) ^ D * ∑ i ∈ range (N + 1), ∑ o ∈ (range (N + 1)).erase i,
          ∑ p ∈ I, SCPathCount.Tlen G d P (i, none) (o, none) (r + p.1 - 2 * p.2) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ = 2 * (d : ℝ) ^ D * ∑ p ∈ I, SCPathCount.corePairLen G d P (r + p.1 - 2 * p.2) := by
        rw [hswap]
    _ ≤ 2 * (d : ℝ) ^ D *
          (((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 * (1 + (r : ℝ)) ^ 6 * zG G d v N) := by
        gcongr
    _ ≤ 2 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r)) *
          (((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 * (1 + (r : ℝ)) ^ 6 * zG G d v N) := by
        gcongr
    _ = 2 * (d : ℝ) ^ C0 * ((C0 : ℝ) + 1) ^ 2 * ((C0 : ℝ) + 2) ^ 2 *
          (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by ring

end CritFPTAS.GeomG2.N
