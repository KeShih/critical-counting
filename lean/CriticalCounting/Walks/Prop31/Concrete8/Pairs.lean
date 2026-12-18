import CriticalCounting.Walks.Prop31.Concrete8.Stage
import CriticalCounting.Walks.Prop31.Concrete8.CutProb

/-!
# Concrete8/Pairs: the comparisons of Lemma 8.1 on the query tree and their structural hypotheses

Lane L15. Paper (§8, proof of Lemma 8.1, tex 646–688), blueprint B3 S8.12, S8.22–S8.23:

> For target `j` compare `Y^{D^{(j)}}` and `Y^{D^{(j)+}}`, stopped at the first row in
> `D^{(j)} ∪ {z_j}`, death, the auxiliary cutoff, or `s_j ≥ a`. … From any pre-crossing row compare
> the two actual tuples and the reference until first reaching `N_I`, or until failure or a fresh
> auxiliary cutoff. In an individual stage compare just until reaching `z_j` with its fixed
> restrictions.

## Objects (word data `X, E, X', z, D_c`; query start `st`)
* `stopP j` — L8's comparison stop of target `j`: hereditary closure of `baseCmp (2S) n D^{(j)+}` or
  `s_j ≥ a`; `PC j = cmpOf … D^{(j)} D^{(j)+} (keepC …) (stopP j)`.
* `stop1C j = hstop (baseCmp (6S) n D^{(j)+})` (target pair, second cutoff),
  `stop2C j I = hstop (baseCmp (6S) n (D_0 ∪ E_{<min I} ∪ N_I))` (reference pair of an interval).
* `tgtC j = 1[s_j ≥ a]`, `ctC j = 1[tgt = 0 ∧ nzStop ≠ 0]` (so L8's `hclass` holds by definition).

## Statements
* containments: `Dref_sub_Dj` (`j ∈ I`), `Dj_sub_Dref_NK` (`j ∈ I`, `I` an interval: `D^{(j)} ∖ D^{ref}_I ⊆ N_I`),
  costs `cost_Dj`, `cost_Djp`, `cost_Dref` (`b(D) ≤ V + 94S` from `b(D_c) ≤ V + 93S`, `b(N_all) ≤ S`);
* `cmpHyp_PC`, `cmpHyp_W1`, `cmpHyp_W2` (L8's `H`, `hH1`, `hH2`);
* `stopO_C`, `stopT_C`, `her_C`, `st1_C`, `st2_C`, `depth_C` (L8's `hstopO`, `hstopT`, `hher`, `hst1`,
  `hst2`, `hdepth`).

## Deviations
None beyond the bookkeeping constants (`2S` outer cutoff, `6S` comparison cutoff).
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

/-! ### Containments and costs of the priors -/

section Priors

variable (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)

lemma minIdx_le {I : Finset (Fin X.length)} {j : Fin X.length} (hj : j ∈ I) :
    minIdx I ≤ (j : ℕ) := by
  unfold minIdx
  rw [dif_pos ⟨j, hj⟩]
  exact Fin.le_def.mp (min'_le I j hj)

lemma minIdx_mem {I : Finset (Fin X.length)} (hI : I.Nonempty) :
    ∃ i ∈ I, (i : ℕ) = minIdx I := by
  unfold minIdx; rw [dif_pos hI]
  exact ⟨I.min' hI, min'_mem I hI, rfl⟩

lemma Dref_sub_Dj {I : Finset (Fin X.length)} {j : Fin X.length} (hj : j ∈ I) :
    Dref X E Dc I ⊆ Dj X E X' Dc j := by
  intro v hv
  unfold Dref at hv; unfold Dj Join.prior
  rcases mem_union.mp hv with h | h
  · exact mem_union_left _ (mem_union_left _ h)
  · obtain ⟨i, hi, hv⟩ := mem_biUnion.mp h
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) (minIdx_le X hj)), hv⟩))

lemma Dj_sub_Djp (j : Fin X.length) : Dj X E X' Dc j ⊆ Djp X E X' z Dc j := subset_insert _ _

lemma cnbhd_sub_NK {I : Finset (Fin X.length)} {i : Fin X.length} (hi : i ∈ I) :
    Join.cnbhd G (X.get i) ⊆ NK G X I :=
  subset_biUnion_of_mem (fun i : Fin X.length => Join.cnbhd G (X.get i)) hi

/-- `D^{(j)} ⊆ D^{ref}_I ∪ N_I` for `j ∈ I`, `I` an interval (B3 S8.22(e)). -/
lemma Dj_sub_Dref_NK (hE : Join.EmitOK G X E X' z) {I : Finset (Fin X.length)} (hiv : IsIv I)
    {j : Fin X.length} (hj : j ∈ I) : Dj X E X' Dc j ⊆ Dref X E Dc I ∪ NK G X I := by
  intro v hv
  unfold Dj Join.prior at hv
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
      have hij : i < (j : ℕ) := mem_range.mp hi
      by_cases hmin : i < minIdx I
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hmin, hvi⟩))
      · refine mem_union_right _ ?_
        have hiX : i < X.length := lt_trans hij j.2
        obtain ⟨i₀, hi₀, hi₀e⟩ := minIdx_mem X ⟨j, hj⟩
        have hiI : (⟨i, hiX⟩ : Fin X.length) ∈ I :=
          hiv i₀ hi₀ j hj ⟨i, hiX⟩ (Fin.le_def.mpr (by simp; omega)) (Fin.le_def.mpr (by simp; omega))
        refine cnbhd_sub_NK X hiI ?_
        have := ((hE i hiX).2.1) hvi
        simpa using this
  · refine mem_union_right _ ?_
    refine cnbhd_sub_NK X hj ?_
    have := (hE j j.2).2.2.1 h
    simpa using this

/-- Every prior of Lemma 8.1 lies in `D_c ∪ N_all`. -/
lemma Djp_sub (hE : Join.EmitOK G X E X' z) (j : Fin X.length) :
    Djp X E X' z Dc j ⊆ Dc ∪ NK G X univ := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_union_right _ (cnbhd_sub_NK X (mem_univ j) (by simpa using (hE j j.2).2.2.2))
  unfold Dj Join.prior at hv
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
      have hiX : i < X.length := lt_trans (mem_range.mp hi) j.2
      exact mem_union_right _ (cnbhd_sub_NK X (mem_univ (⟨i, hiX⟩ : Fin X.length))
        (by simpa using (hE i hiX).2.1 hvi))
  · exact mem_union_right _ (cnbhd_sub_NK X (mem_univ j) (by simpa using (hE j j.2).2.2.1 h))

lemma indS_le_nbW {D : Finset V} (hD : D ⊆ Dc ∪ NK G X univ) (v : V) :
    indS D v ≤ indS Dc v + Geom.nbW G X v := by
  have hnb : 0 ≤ Geom.nbW G X v := by unfold Geom.nbW; positivity
  unfold indS
  by_cases hv : v ∈ D
  · rw [if_pos hv]
    rcases mem_union.mp (hD hv) with h | h
    · rw [if_pos h]; linarith
    · obtain ⟨i, -, hvi⟩ := mem_biUnion.mp h
      have := one_le_nbW_of_mem (List.get_mem X i) (z := v) (by simpa [Join.cnbhd, nbhd] using hvi)
      split_ifs <;> linarith
  · rw [if_neg hv]; split_ifs <;> linarith

variable {Sst : Finset V} {S Vb : ℝ}

lemma cost_of_sub (hDc : AccLe G d Sst (indS Dc) (Vb + 93 * S))
    (hX : AccLe G d Sst (Geom.nbW G X) S) {D : Finset V} (hD : D ⊆ Dc ∪ NK G X univ) :
    AccLe G d Sst (indS D) (Vb + 94 * S) :=
  (hDc.add hX).mono (indS_le_nbW X Dc hD) (by linarith)

lemma Dj_sub (hE : Join.EmitOK G X E X' z) (j : Fin X.length) :
    Dj X E X' Dc j ⊆ Dc ∪ NK G X univ := (Dj_sub_Djp X E X' z Dc j).trans (Djp_sub X E X' z Dc hE j)

lemma Dref_sub (hE : Join.EmitOK G X E X' z) (I : Finset (Fin X.length)) :
    Dref X E Dc I ⊆ Dc ∪ NK G X univ := by
  intro v hv
  unfold Dref at hv
  rcases mem_union.mp hv with h | h
  · exact mem_union_left _ h
  · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
    by_cases hiX : i < X.length
    · exact mem_union_right _ (cnbhd_sub_NK X (mem_univ (⟨i, hiX⟩ : Fin X.length))
        (by simpa using (hE i hiX).2.1 hvi))
    · exfalso
      have hm := mem_range.mp hi
      unfold minIdx at hm
      split_ifs at hm with hne
      · have := (I.min' hne).2; omega
      · omega

end Priors

/-! ### The comparisons and their stops -/

section Comparisons

variable (P : PortNumbering G d) (st : HState V d) (Sst : Finset V) (S a : ℝ) (n b : ℕ)
  (pd : PartData V) (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)
  {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (sl : ℕ)

/-- The base stop of the comparison of target `j`. -/
def baseP (j : Fin X.length) (r : List (Fin d)) : Prop :=
  baseCmp P st Sst (2 * S) n (Djp X E X' z Dc j) r ∨
    a ≤ cp n (Hit P st {z j} (Dj X E X' Dc j)) r

/-- L8's comparison stop of target `j`. -/
def stopP (j : Fin X.length) : List (Fin d) → Bool := hstop (baseP P st Sst S a n X E X' z Dc j)

/-- **The comparison of target `j`** (Setting C for `D^{(j)}`, `D^{(j)+}`). -/
def PC (j : Fin X.length) : CmpData d (Lift.AsgS Ω sl) :=
  cmpOf P Dw st (Dj X E X' Dc j) (Djp X E X' z Dc j) (keepC P st Sst S)
    (stopP P st Sst S a n X E X' z Dc j) sl

/-- The target pair's own stop (second cutoff `6S`). -/
def stop1C (j : Fin X.length) : List (Fin d) → Bool :=
  hstop (baseCmp P st Sst (6 * S) n (Djp X E X' z Dc j))

/-- The reference pair's stop on an interval `I ∋ j` (for `I ∌ j`, never used by L8 except in
`hst2`, it is the target's own stop). -/
def stop2C (j : Fin X.length) (I : Finset (Fin X.length)) : List (Fin d) → Bool :=
  if j ∈ I then hstop (baseCmp P st Sst (6 * S) n (Dref X E Dc I ∪ NK G X I))
  else stopP P st Sst S a n X E X' z Dc j

/-- Target stops. -/
def tgtC (j : Fin X.length) (y : List (Fin d)) : ℝ :=
  ind (a ≤ cp n (Hit P st {z j} (Dj X E X' Dc j)) y)

/-- Nonzero non-target stops (`hclass` by definition). -/
def ctC (j : Fin X.length) (y : List (Fin d)) : ℝ :=
  ind (tgtC P st a n X E X' z Dc j y = 0 ∧
    nzStop (PC P st Sst S a n X E X' z Dc Dw sl j) y = 1)

lemma hstop_plain_false {c : ℝ} (hc : c ≤ 6 * S) {B : Finset V} {p : List (Fin d)}
    (hp : hstop (baseCmp P st Sst c n B) p = false) :
    ¬ Dead P st p ∧ ¬ VIn P st B p ∧ ∀ k ≤ p.length, ¬ CutAt P st Sst (6 * S) (p.take k) := by
  have h := hstop_false_iff.mp hp
  have hp' := h p.length le_rfl
  rw [List.take_length] at hp'
  exact ⟨fun hD => hp' (Or.inl hD), fun hV => hp' (Or.inr (Or.inl hV)),
    fun k hk hC => h k hk (Or.inr (Or.inr (Or.inl (CutAt_mono P st Sst hc hC))))⟩

theorem cmpHyp_PC (hd : 2 ≤ d) (hst : P.Good st) (hS : 0 ≤ S) (j : Fin X.length) :
    CmpHyp (PC P st Sst S a n X E X' z Dc Dw sl j) := by
  refine cmpHyp_C P Dw st Sst S hd hst _ _ _ sl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hstop_baseCmp_false P st Sst S (by linarith) hp
  exact ⟨h1, fun hV => h2 (VIn_mono P st (union_subset (Dj_sub_Djp X E X' z Dc j) subset_rfl) hV),
    h3⟩

theorem cmpHyp_W1 (hd : 2 ≤ d) (hst : P.Good st) (j : Fin X.length) :
    CmpHyp (cmpW (PC P st Sst S a n X E X' z Dc Dw sl j) (stop1C P st Sst S n X E X' z Dc j)) := by
  show CmpHyp (cmpOf P Dw st (Dj X E X' Dc j) (Djp X E X' z Dc j) (keepC P st Sst S)
    (stop1C P st Sst S n X E X' z Dc j) sl)
  refine cmpHyp_C P Dw st Sst S hd hst _ _ _ sl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hstop_plain_false P st Sst S n le_rfl hp
  exact ⟨h1, fun hV => h2 (VIn_mono P st (union_subset (Dj_sub_Djp X E X' z Dc j) subset_rfl) hV),
    h3⟩

theorem cmpHyp_W2 (hd : 2 ≤ d) (hst : P.Good st) (hE : Join.EmitOK G X E X' z)
    (j : Fin X.length) (I : Finset (Fin X.length)) (hiv : IsIv I) (hj : j ∈ I) :
    CmpHyp (refC (stageC P st Sst S a n b pd X E X' z Dc Dw sl)
      (PC P st Sst S a n X E X' z Dc Dw sl j) (stop1C P st Sst S n X E X' z Dc j)
      (stop2C P st Sst S a n X E X' z Dc j) (.inter I)) := by
  show CmpHyp (cmpOf P Dw st (Dref X E Dc I) (Dj X E X' Dc j) (keepC P st Sst S)
    (stop2C P st Sst S a n X E X' z Dc j I) sl)
  refine cmpHyp_C P Dw st Sst S hd hst _ _ _ sl fun p hp => ?_
  simp only [stop2C, if_pos hj] at hp
  obtain ⟨h1, h2, h3⟩ := hstop_plain_false P st Sst S n le_rfl hp
  refine ⟨h1, fun hV => h2 (VIn_mono P st (union_subset subset_union_left ?_) hV), h3⟩
  exact Dj_sub_Dref_NK X E X' z Dc hE hiv hj

/-! ### Relations between the stops (L8's `hstopO`, `hstopT`, `hher`, `hst1`, `hst2`, `hdepth`) -/

theorem stopO_C (j : Fin X.length) (y : List (Fin d))
    (h : hstop (baseO P st Sst S n) y = true) : stopP P st Sst S a n X E X' z Dc j y = true :=
  hstop_mono (fun r hr => by
    rcases hr with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))) h

theorem stopT_C (j : Fin X.length) (y : List (Fin d))
    (h : a ≤ cp n (Hit P st {z j} (Dj X E X' Dc j)) y) :
    stopP P st Sst S a n X E X' z Dc j y = true := hstop_of_base (Or.inr h)

theorem her_C (j : Fin X.length) (y : List (Fin d)) (i : Fin d)
    (h : stopP P st Sst S a n X E X' z Dc j y = true) :
    stopP P st Sst S a n X E X' z Dc j (y ++ [i]) = true := hstop_her i h

theorem st1_C (hS : 0 ≤ S) (j : Fin X.length) (y : List (Fin d))
    (h : stop1C P st Sst S n X E X' z Dc j y = true) :
    stopP P st Sst S a n X E X' z Dc j y = true :=
  hstop_mono (fun r hr => by
    rcases hr with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (CutAt_mono P st Sst (by linarith) h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))) h

theorem depth_C (y : List (Fin d)) (hy : y.length = n) :
    hstop (baseO P st Sst S n) y = true := hstop_of_base (Or.inr (Or.inr (by omega)))

end Comparisons

end CriticalCounting.Walks.Prop31.Concrete8
