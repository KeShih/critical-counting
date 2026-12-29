import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p11_r_le_n
import Mathlib.Analysis.PSeries

/-!
CUTS-PRE node `p6_ext` (proof/cuts.md:52-62,66-68): proof of `P6ExtStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p6_ext_aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `bPlus ≤ 1` (cuts.md:52). -/
lemma bPlus_le_one (d : ℕ) (O : Finset V) (a z : V) (J : ℕ) :
    bPlus G d O a z J ≤ 1 := by
  unfold bPlus
  have h : 0 ≤ ∑ _l ∈ (Walks.pfrom G z).filter
      (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O), ((d : ℝ)⁻¹) ^ J :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

/-- `bPlus` vanishes at horizon `0` when `z ∼ a` (cuts.md:52). -/
lemma bPlus_zero (d : ℕ) (O : Finset V) {a z : V} (haz : G.Adj z a) :
    bPlus G d O a z 0 = 0 := by
  unfold bPlus
  have hne : a ≠ z := (G.ne_of_adj haz).symm
  have hfilt : (Walks.pfrom G z).filter
      (fun l => l.length = 0 + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O) = {[z]} := by
    ext l
    simp only [Finset.mem_filter, Walks.mem_pfrom, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hhead, -, -⟩, hlen, -, -⟩
      match l, hhead, hlen with
      | [y], hhead, _ => simpa using hhead
    · rintro rfl
      exact ⟨⟨rfl, List.nodup_singleton z, List.isChain_singleton z⟩, rfl, by simpa using hne,
        by simp⟩
  rw [hfilt, Finset.sum_singleton, pow_zero, sub_self]

/-- `bPlus ≥ 0` when `z ∼ a`, via `Walks.sum_ext_len_le` at `[z, a]` (cuts.md:52). -/
lemma bPlus_nonneg {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    {a z : V} (haz : G.Adj z a) (J : ℕ) : 0 ≤ bPlus G d O a z J := by
  unfold bPlus
  set S := (Walks.pfrom G z).filter
    (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O) with hS
  set T := (Walks.liveSet G a).filter (fun l' => [z, a] <:+ l' ∧ l'.length = J + 2) with hT
  have hza : Walks.IsLive G a [z, a] := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [G.ne_of_adj haz]
    · simp [haz]
  have hkraft : ∑ l' ∈ T, Walks.liveWt d l' ≤ Walks.liveWt d [z, a] :=
    Walks.sum_ext_len_le hd hdeg a (J + 2) [z, a] hza
  have hwt_za : Walks.liveWt d [z, a] = ((d : ℝ) + 1)⁻¹ := by
    unfold Walks.liveWt; simp
  have hmap : ∀ l ∈ S, l.reverse ++ [a] ∈ T := by
    intro l hl
    rw [hS, Finset.mem_filter, Walks.mem_pfrom] at hl
    obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha, -⟩ := hl
    cases l with
    | nil => simp at hhead
    | cons u rest =>
      obtain rfl : u = z := by simpa using hhead
      rw [hT, Finset.mem_filter, Walks.mem_liveSet]
      have hrev : (u :: rest).reverse ++ [a] = rest.reverse ++ [u, a] := by simp
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hrev]; simp
      · refine List.nodup_append.2 ⟨List.nodup_reverse.2 hnd, List.nodup_singleton a, ?_⟩
        intro v hv w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact fun h => ha (h ▸ List.mem_reverse.1 hv)
      · refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm),
          List.isChain_singleton a, ?_⟩
        intro v hv w hw
        rw [List.getLast?_reverse] at hv
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv hw
        subst hv; subst hw
        exact haz
      · rw [hrev]; exact List.suffix_append _ _
      · simp only [List.length_append, List.length_reverse, List.length_singleton, hlen]
  have hinj : Set.InjOn (fun l : List V => l.reverse ++ [a]) (S : Set (List V)) := by
    intro l₁ _ l₂ _ h
    exact List.reverse_injective (List.append_cancel_right h)
  have hwt_l : ∀ l ∈ S, Walks.liveWt d (l.reverse ++ [a]) = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ J := by
    intro l hl
    have hlen : l.length = J + 1 := (Finset.mem_filter.1 hl).2.1
    unfold Walks.liveWt
    have hlen' : (l.reverse ++ [a]).length = J + 2 := by simp [hlen]
    rw [hlen', if_neg (by omega), show J + 2 - 2 = J by omega]
  have hsum_le : ((d : ℝ) + 1)⁻¹ * ∑ _l ∈ S, ((d : ℝ)⁻¹) ^ J ≤ ((d : ℝ) + 1)⁻¹ := by
    calc ((d : ℝ) + 1)⁻¹ * ∑ _l ∈ S, ((d : ℝ)⁻¹) ^ J
        = ∑ l ∈ S, ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ J := by rw [Finset.mul_sum]
      _ = ∑ l ∈ S, Walks.liveWt d (l.reverse ++ [a]) :=
          Finset.sum_congr rfl fun l hl => (hwt_l l hl).symm
      _ = ∑ l' ∈ S.image (fun l => l.reverse ++ [a]), Walks.liveWt d l' :=
          (Finset.sum_image (fun l₁ h₁ l₂ h₂ h => hinj h₁ h₂ h)).symm
      _ ≤ ∑ l' ∈ T, Walks.liveWt d l' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmap)
            (fun l' _ _ => Walks.liveWt_nonneg d l')
      _ ≤ Walks.liveWt d [z, a] := hkraft
      _ = ((d : ℝ) + 1)⁻¹ := hwt_za
  have hd1pos : (0 : ℝ) < ((d : ℝ) + 1)⁻¹ := by positivity
  have hle1 : ∑ _l ∈ S, ((d : ℝ)⁻¹) ^ J ≤ 1 := by
    have : ((d : ℝ) + 1)⁻¹ * ∑ _l ∈ S, ((d : ℝ)⁻¹) ^ J ≤ ((d : ℝ) + 1)⁻¹ * 1 := by
      simpa using hsum_le
    exact le_of_mul_le_mul_left this hd1pos
  linarith

/-- `0 ≤ bExt` for every horizon `J` (cuts.md:52). -/
lemma bExt_nonneg {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (x : V) (J : ℕ) : 0 ≤ bExt G d P x J := by
  unfold bExt
  split_ifs
  · exact zero_le_one
  · exact Finset.sum_nonneg fun a ha =>
      bPlus_nonneg hd hdeg (P.toFinset ∪ exRoots G P) (Finset.mem_filter.1 ha).2 J

/-- `bExt ≤ 1` for every horizon `J` (cuts.md:52). -/
lemma bExt_le_one (d : ℕ) (P : List V) (x : V) (J : ℕ) : bExt G d P x J ≤ 1 := by
  unfold bExt
  split_ifs with h
  · exact le_rfl
  · calc ∑ a ∈ pivots G P x, bPlus G d (P.toFinset ∪ exRoots G P) a x J
        ≤ ∑ _a ∈ pivots G P x, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => bPlus_le_one d _ a x J
      _ = ((pivots G P x).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast (show (pivots G P x).card ≤ 1 by omega)

/-- `bExt = 0` at `J = 0` for singly attached roots (cuts.md:52). -/
lemma bExt_zero_of_lt (d : ℕ) (P : List V) (x : V) (h : ¬ 2 ≤ (pivots G P x).card) :
    bExt G d P x 0 = 0 := by
  unfold bExt
  rw [if_neg h]
  exact Finset.sum_eq_zero fun a ha =>
    bPlus_zero d (P.toFinset ∪ exRoots G P) (Finset.mem_filter.1 ha).2

/-- `0 ≤ hitMass` (cuts.md:55). -/
lemma hitMass_nonneg (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (x : V) :
    0 ≤ hitMass d H S x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Each summand of `Wext` is bounded by `Wext` (cuts.md:55). -/
lemma term_le_Wext {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (par : V → Option V) (L : ℕ) {x : V} (hx : x ∈ exRoots G P) (k : ℕ) :
    ((2 + (k : ℝ)) ^ 6)⁻¹ * bExt G d P x (k + 1) ≤ Wext G d P par L x := by
  unfold Wext
  rw [if_pos hx]
  set f : ℕ → ℝ := fun m => ((2 + (m : ℝ)) ^ 6)⁻¹ * bExt G d P x (m + 1)
  have hf_nn : ∀ m, 0 ≤ f m := fun m =>
    mul_nonneg (by positivity) (bExt_nonneg hd hdeg P x (m + 1))
  have hsum_maj : Summable (fun m : ℕ => ((2 + (m : ℝ)) ^ 6)⁻¹) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
      Real.summable_nat_pow_inv.2 (by norm_num)
    have h1 := (summable_nat_add_iff 2).2 h0
    refine h1.congr fun m => ?_
    push_cast
    ring
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le hf_nn (fun m => by
      have hb := bExt_le_one (G := G) d P x (m + 1)
      calc f m = ((2 + (m : ℝ)) ^ 6)⁻¹ * bExt G d P x (m + 1) := rfl
        _ ≤ ((2 + (m : ℝ)) ^ 6)⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((2 + (m : ℝ)) ^ 6)⁻¹ := mul_one _) hsum_maj
  have hle : f k ≤ ∑' m : ℕ, f m :=
    hsum_f.hasSum.tsum_eq ▸ le_hasSum hsum_f.hasSum k (fun m _ => hf_nn m)
  have hhit : 0 ≤ hitMass d (Walks.exG G P.toFinset)
      (crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L) x :=
    hitMass_nonneg d _ _ x
  linarith

/-- `min 1 (W x) ≤ V(x)` from `V₀ ≥ 0` and `W ≤ 𝒮W` (cuts.md:62). -/
lemma min_one_le_Vc {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    min 1 (W x) ≤ Vc G d W x := by
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + cutCharge G d y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg hd G hdeg y)
  have hV0 : 0 ≤ V0c G d x := le_min zero_le_one (sop_nonneg G d hg x)
  have hSop : W x ≤ SCTransport.Sop G d W x := self_le_sop G d hW x
  unfold Vc SCTransport.Vfun
  refine min_le_min_left 1 ?_
  change W x ≤ V0c G d x + SCTransport.Sop G d W x
  linarith

end p6_ext_aux

/-- Node `p6_ext` = `P6ExtStmt` (proof/cuts.md:62,68). -/
theorem p6_ext_proof {d : ℕ} (hd : 2 ≤ d) : P6ExtStmt d := by
  refine ⟨64, by norm_num, fun V _ _ G _ hdeg P par L W hW hWW x hx J => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hV : min 1 (W x) ≤ Vc G d W x := p6_ext_aux.min_one_le_Vc hd G hdeg hW x
  have hV_nn : 0 ≤ Vc G d W x := le_trans (le_min zero_le_one (hW x)) hV
  have hJ1 : (1 : ℝ) ≤ (1 + (J : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) J])
  by_cases h2 : 2 ≤ (pivots G P x).card
  · have hbJ : bExt G d P x J = 1 := by simp [bExt, h2]
    have hb1 : bExt G d P x 1 = 1 := by simp [bExt, h2]
    have ht0 := p6_ext_aux.term_le_Wext hd1 hdeg P par L hx 0
    rw [hb1] at ht0
    have hW64 : (64 : ℝ)⁻¹ ≤ W x := by
      have : ((2 + ((0 : ℕ) : ℝ)) ^ 6)⁻¹ * 1 = (64 : ℝ)⁻¹ := by norm_num
      linarith [hWW x]
    have hV64 : (64 : ℝ)⁻¹ ≤ Vc G d W x := le_trans (le_min (by norm_num) hW64) hV
    rw [hbJ]
    calc (1 : ℝ) = 64 * 1 * (64 : ℝ)⁻¹ := by norm_num
      _ ≤ 64 * (1 + (J : ℝ)) ^ 6 * Vc G d W x :=
          mul_le_mul (by linarith) hV64 (by norm_num) (by positivity)
  · cases J with
    | zero =>
      rw [p6_ext_aux.bExt_zero_of_lt d P x h2]
      positivity
    | succ k =>
      have htk := p6_ext_aux.term_le_Wext hd1 hdeg P par L hx k
      have hW_le := hWW x
      have heq : 2 + (k : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq] at htk
      set a : ℝ := (1 + ((k + 1 : ℕ) : ℝ)) ^ 6
      have ha1 : 1 ≤ a := hJ1
      have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha1
      have hbW : bExt G d P x (k + 1) ≤ a * W x := by
        have h1 : a⁻¹ * bExt G d P x (k + 1) ≤ W x := le_trans htk hW_le
        have h2' := mul_le_mul_of_nonneg_left h1 ha_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul] at h2'
      have hb1 : bExt G d P x (k + 1) ≤ a * 1 := by
        linarith [p6_ext_aux.bExt_le_one (G := G) d P x (k + 1)]
      have hb_min : bExt G d P x (k + 1) ≤ a * min 1 (W x) := by
        rw [mul_min_of_nonneg _ _ ha_pos.le]
        exact le_min hb1 hbW
      have hbV : bExt G d P x (k + 1) ≤ a * Vc G d W x :=
        le_trans hb_min (mul_le_mul_of_nonneg_left hV ha_pos.le)
      nlinarith [mul_nonneg ha_pos.le hV_nn]

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p6_ext_proof
