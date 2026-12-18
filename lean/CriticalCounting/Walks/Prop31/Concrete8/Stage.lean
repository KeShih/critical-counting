import CriticalCounting.Walks.Prop31.Concrete8.Part
import CriticalCounting.Walks.Prop31.Concrete8.Hitting

/-!
# Concrete8/Stage: the stage model of Lemma 8.1 on the query tree (B3 S8.13, S8.22)

Lane L15. Paper (§8, proof of Lemma 8.1, tex 646–676):

> Let `s_j(p)` be the probability from `p` of reaching `z_j` before any vertex of its fixed
> deletions … `s(I)(p)` the probability of reaching `N_I`; both are martingales, `s_j ≤ s(I)` for
> `j ∈ I`. … An interval stage ends at its crossing `s(I') ≥ a`; at the crossing let `x'` be the
> current site, `J' = J(I, x') ∩ I'`; each `j ∈ J'` starts an individual stage, the remainders
> restart. Restarted intervals start below `ε₀` since `G(x', N_{I'∖J'}) ≤ ε₀`.

## Objects
`stageC …` : L8's `Sec8.StageData` with
* `ostop = hstop (baseO …)` (death, auxiliary cutoff `2S`, depth `n`);
* `sI K = cp n (Hit (N_K) ∅)` (reach `N_K`, past included), `sj j = cp n (Hit {z_j} D^{(j)})`;
* `spl I ρ = splV … (v_ρ)` (the Lemma 5.2 window around the centre of `v_ρ`), `piece0 = piece0C`;
* references `YI I = Y^{D_0 ∪ E_{<min I}}`, `Yj j = Y^{D^{(j)}}` (angle families on the kept rows).

## Main statement
**`stageHyp_C`**: L8's `StageHyp (stageC …) n ε₀ (2b+1) (PcC pd X) J` from a valid partition
(`PartData.OK`, L3's (eq:partition)), an emission rule (`Join.EmitOK`), `PortInj`, `0 < a ≤ 1`,
`ε₀ < a`. Also `card_pieces_C` (`#pieces ≤ K`).

## Deviations
`s(K)` and `s_j` are conditional probabilities of path events *with the past included* (Doob
martingales on the full `d`-ary tree up to the horizon `n`): before the first visit they equal the
hitting probabilities of the blueprint; after it they are `1` (resp. `0` after a fixed deletion).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Transport Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

section Def

variable (P : PortNumbering G d) (st : HState V d) (Sst : Finset V) (S a : ℝ) (n b : ℕ)
  (pd : PartData V) (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)
  {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (sl : ℕ)

/-- **The concrete stage model** (L8's `StageData`) on the query tree of `st`. -/
def stageC : StageData d (Lift.AsgS Ω sl) (Fin X.length) where
  a := a
  ostop := hstop (baseO P st Sst S n)
  sI K y := cp n (Hit P st (NK G X K) ∅) y
  sj j y := cp n (Hit P st {z j} (Dj X E X' Dc j)) y
  spl I y := splV pd X b I (rowV P st y)
  piece0 := piece0C pd X
  YI I := Yfam P Dw st (Dref X E Dc I) (keepC P st Sst S) sl
  Yj j := Yfam P Dw st (Dj X E X' Dc j) (keepC P st Sst S) sl

end Def

section Hyp

variable (P : PortNumbering G d) (st : HState V d) (Sst : Finset V) (S a : ℝ) (n b : ℕ)
  (pd : PartData V) (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)
  {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (sl : ℕ)

lemma not_VIn_empty (y : List (Fin d)) : ¬ VIn P st (∅ : Finset V) y := by
  rintro ⟨v, -, hv⟩; simp at hv

lemma NK_mono {K K' : Finset (Fin X.length)} (h : K ⊆ K') : NK G X K ⊆ NK G X K' :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma hit_mono_T {T T' B : Finset V} (hT : T ⊆ T') {ω : List (Fin d)} (h : Hit P st T B ω) :
    Hit P st T' B ω := by
  obtain ⟨k, hk, hV, hB⟩ := h
  exact ⟨k, hk, VIn_mono P st hT hV, hB⟩

/-- A visit to `N_I` at a strict prefix makes `s(I) = 1` there. -/
lemma sI_eq_one_of_visit [NeZero d] {K : Finset (Fin X.length)} {ρ : List (Fin d)} {k : ℕ}
    (hk : k ≤ ρ.length) (hV : VIn P st (NK G X K) (ρ.take k)) :
    cp n (Hit P st (NK G X K) ∅) (ρ.take k) = 1 := by
  refine cp_of_all fun x => ⟨k, by simp; omega, ?_, fun k' _ => not_VIn_empty P st _⟩
  have hl : (ρ.take k).length = k := by simp; omega
  have e : (ρ.take k ++ x).take k = ρ.take k := by
    rw [List.take_append_of_le_length (le_of_eq hl.symm)]; simp
  rwa [e]

/-- **L8's `StageHyp` for the concrete stage model.** -/
theorem stageHyp_C [NeZero d] (hinj : PortInj P) {ε0 : ℝ} (hpd : pd.OK G d b ε0 X)
    (hE : Join.EmitOK G X E X' z) (ha : 0 < a) (ha1 : a ≤ 1) (hεa : ε0 < a)
    (J : Finset (Fin X.length)) :
    StageHyp (stageC P st Sst S a n b pd X E X' z Dc Dw sl) n ε0 (2 * b + 1) (PcC pd X) J where
  a_pos := ha
  eps_lt := hεa
  CL_nonneg := by positivity
  sI_nonneg I y := cp_nonneg _ _ _
  mI I y hy _ := cp_mart hy
  sj_le I j _ y hjI := cp_mono fun ω h => by
    obtain ⟨k, hk, hV, -⟩ := h
    refine ⟨k, hk, VIn_mono P st (fun v hv => ?_) hV, fun k' _ => not_VIn_empty P st _⟩
    rw [mem_singleton] at hv; subst hv
    exact mem_biUnion.mpr ⟨j, hjI, (hE j j.2).2.2.2⟩
  mono K K' y h := cp_mono fun ω => hit_mono_T P st (NK_mono X h)
  piece0_mem j _ := (piece0_mem hpd j).1
  piece0_pc j _ := piece0_pc hpd j
  split I ρ hI haI hpreI _ := by
    -- no strict prefix visits `N_I`
    have hnv : ∀ K ⊆ I, ∀ k < ρ.length, ¬ VIn P st (NK G X K) (ρ.take k) := by
      intro K hK k hk hV
      have h1 := sI_eq_one_of_visit P st n X hk.le (VIn_mono P st (NK_mono X hK) hV)
      have h2 := hpreI k hk
      simp only [stageC] at h2
      linarith
    -- the crossing row is live
    rcases hρ : runL P st ρ with _ | sρ
    · exfalso
      have h0 := cp_hit_dead (n := n) (B := ∅) P (fun k hk => hnv I subset_rfl k hk) hρ
      simp only [stageC] at haI
      linarith
    have hrow : rowV P st ρ = some sρ.x := by simp [rowV, hρ]
    have hbound : ∀ K ⊆ I.filter fun i : Fin X.length =>
        Far b (cenOf pd X I (some sρ.x)) (i : ℕ),
        cp n (Hit P st (NK G X K) ∅) ρ ≤ ε0 := by
      intro K hK
      have hKI : K ⊆ I := hK.trans (filter_subset _ _)
      refine (cp_hit_le P hinj (fun k hk => ⟨hnv K hKI k hk, not_VIn_empty P st _⟩) hρ).trans ?_
      simp only [sdiff_empty, Join.resG_univ]
      exact green_NK_le hpd hI sρ.x hK
    simp only [stageC, StageData.rest, hrow]
    refine ⟨splV_fst_sub b I _, splV_snd_sub b I _, ?_, hbound _ (splV_snd_far b I _),
      hbound _ (rest_far b I _), pcC_splV_snd hI b _, pcC_rest hI b _⟩
    exact_mod_cast splV_card hpd hI (b := b) sρ.x

/-- The number of pieces met by the retained indices. -/
theorem card_pieces_C {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) (J : Finset (Fin X.length)) :
    ((J.image (stageC P st Sst S a n b pd X E X' z Dc Dw sl).piece0).card : ℝ) ≤ pd.K := by
  exact_mod_cast card_image_piece0 hpd J

end Hyp

end CriticalCounting.Walks.Prop31.Concrete8
