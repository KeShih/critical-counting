import CritFPTAS.SCStaticDefs
import CritFPTAS.ScaleLemma1
import CritFPTAS.ScaleDampCycle
import CritFPTAS.SCGreenSplice
import CritFPTAS.scclkrowsFinal
import CritFPTAS.SCClockHC
import CritFPTAS.Vacancy

/-!
# SC-STATIC node [Y2]: uniform remaining expectation for static biases (`Y2Stmt`)

Source: `proof/static.md:22–55`; frozen node `CritFPTAS.SCStatic.N.y2` (`SCStaticNodes.lean:45`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace N

open Finset SimpleGraph

namespace Y2Proof

/-! ## §1. `remSum` / `UnifRem` toolkit -/

section RemToolkit

variable {d : ℕ}

lemma bareLiveP_closed {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ t (w : Word d t) (ℓ : Letter d), P.bareLiveP (t + 1) (ext w ℓ) → P.bareLiveP t w := by
  intro t w ℓ h
  unfold DirectedProblem.bareLiveP at h ⊢
  rw [P.bareRun_ext] at h
  cases hw : P.bareRun w with
  | none => rw [hw] at h; simp at h
  | some bs => rfl

lemma condE_le_const (hd : 2 ≤ d) (Φ : Fn d) {M : ℝ} (hM : ∀ t w, Φ t w ≤ M) :
    ∀ k t (w : Word d t), condE Φ k t w ≤ M
  | 0, t, w => hM t w
  | k + 1, t, w => by
    simp only [condE]
    calc DeletionTree.avgL (fun ℓ => condE Φ k (t + 1) (ext w ℓ))
        ≤ DeletionTree.avgL (fun _ => M) :=
          DeletionTree.am_avgL_mono fun ℓ => condE_le_const hd Φ hM k _ _
      _ = M := DeletionTree.am_avgL_const hd M

lemma remSum_mono_k (live : LiveP d) {Y : Fn d}
    (hY : ∀ t (w : Word d t), live t w → 0 ≤ Y t w) :
    ∀ k t (w : Word d t), remSum live Y k t w ≤ remSum live Y (k + 1) t w
  | 0, t, w => s1_remSum_nonneg live hY 1 t w
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs with hw
    · exact add_le_add le_rfl (DeletionTree.am_avgL_mono fun ℓ => remSum_mono_k live hY k _ _)
    · exact le_rfl

lemma unifRem_mono {live : LiveP d} {Y Y' : Fn d} {B : ℝ}
    (h : ∀ t (w : Word d t), live t w → Y t w ≤ Y' t w) (hB : UnifRem live Y' B) :
    UnifRem live Y B := fun k t w =>
  (s1_remSum_mono live 0 (fun t _ w hw => h t w hw) k t w (Nat.zero_le _)).trans (hB k t w)

lemma unifRem_add {live : LiveP d} {Y Y' : Fn d} {B B' : ℝ}
    (hB : UnifRem live Y B) (hB' : UnifRem live Y' B') :
    UnifRem live (fun t w => Y t w + Y' t w) (B + B') := fun k t w => by
  rw [s1_remSum_add]
  exact add_le_add (hB k t w) (hB' k t w)

lemma unifRem_smul {live : LiveP d} {c : ℝ} (hc : 0 ≤ c) {Y : Fn d} {B : ℝ}
    (hB : UnifRem live Y B) :
    UnifRem live (fun t w => c * Y t w) (c * B) := fun k t w => by
  rw [s1_remSum_smul]
  exact mul_le_mul_of_nonneg_left (hB k t w) hc

/-- Potential telescoping bound for `UnifRem`. -/
lemma unifRem_of_pot (hd : 2 ≤ d) (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    (Φ Y E : Fn d) {M CE BE : ℝ} (hΦ0 : ∀ t w, 0 ≤ Φ t w) (hΦM : ∀ t w, Φ t w ≤ M)
    (hCE : 0 ≤ CE) (hBE : UnifRem live E BE)
    (hl : ∀ t (w : Word d t), live t w →
      Φ t w + Y t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) + CE * E t w)
    (hdd : ∀ t (w : Word d t), ¬ live t w →
      Φ t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ))) :
    UnifRem live Y (M + CE * BE) := by
  have hpot := s1_remSum_le live hclosed Φ (fun t w => Y t w - CE * E t w) 0
    (fun t _ w hw => by linarith [hl t w hw]) (fun t _ w hw => hdd t w hw)
  intro k t w
  have hsub : remSum live (fun t w => Y t w - CE * E t w) k t w =
      remSum live Y k t w - CE * remSum live E k t w := by
    have e : (fun t w => Y t w - CE * E t w) = fun t w => Y t w + (-CE) * E t w := by
      funext t w; ring
    rw [e, s1_remSum_add, s1_remSum_smul]; ring
  have h1 := hpot k t w (Nat.zero_le _)
  rw [hsub] at h1
  have h2 := condE_le_const hd Φ hΦM k t w
  have h3 := hΦ0 t w
  have h4 := mul_le_mul_of_nonneg_left (hBE k t w) hCE
  linarith

open Classical in
/-- Probability of dying on the next step has `UnifRem ≤ 1`. -/
def dieNext (live : LiveP d) : Fn d := fun t w =>
  DeletionTree.avgL (fun ℓ => if live (t + 1) (ext w ℓ) then (0 : ℝ) else 1)

open Classical in
lemma unifRem_dieNext (hd : 2 ≤ d) (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) :
    UnifRem live (dieNext live) 1 := by
  let Φ : Fn d := fun t w => if live t w then 0 else 1
  have h0 : ∀ t w, 0 ≤ Φ t w := fun t w => by dsimp [Φ]; split_ifs <;> norm_num
  have h1 : ∀ t w, Φ t w ≤ 1 := fun t w => by dsimp [Φ]; split_ifs <;> norm_num
  have hE0 : UnifRem live (fun _ _ => (0 : ℝ)) 0 := fun k t w => by
    have : remSum live (fun _ _ => (0 : ℝ)) k t w = 0 := by
      have := s1_remSum_smul live 0 (fun _ _ => (1 : ℝ)) k t w
      simpa using this
    linarith
  have hmain := unifRem_of_pot hd live hclosed Φ (dieNext live) (fun _ _ => 0) h0 h1 le_rfl hE0
    (fun t w hw => by
      dsimp [Φ, dieNext]
      rw [if_pos hw, zero_add, mul_zero, add_zero])
    (fun t w hw => by
      dsimp [Φ]
      rw [if_neg hw]
      have hall : ∀ ℓ, (if live (t + 1) (ext w ℓ) then (0 : ℝ) else 1) = 1 := fun ℓ =>
        if_neg (fun h => hw (hclosed t w ℓ h))
      simp only [hall, DeletionTree.am_avgL_const hd]; exact le_rfl)
  simpa using hmain

open Classical in
/-- Exact shift identity: `remSum` of live next-step expectation equals expected `remSum`. -/
lemma remSum_avgL_live_eq (live : LiveP d) (F : Fn d) :
    ∀ k t (w : Word d t), live t w →
      remSum live (fun t w => DeletionTree.avgL
          (fun ℓ => if live (t + 1) (ext w ℓ) then F (t + 1) (ext w ℓ) else 0)) k t w =
        DeletionTree.avgL (fun ℓ => remSum live F k (t + 1) (ext w ℓ))
  | 0, t, w, _ => by simp [remSum, s1_avgL_zero]
  | k + 1, t, w, hw => by
    simp only [remSum, if_pos hw]
    rw [← DeletionTree.am_avgL_add]
    congr 1; funext ℓ
    by_cases hℓ : live (t + 1) (ext w ℓ)
    · simp only [if_pos hℓ, remSum_avgL_live_eq live F k (t + 1) (ext w ℓ) hℓ]
    · simp only [if_neg hℓ, s1_remSum_dead live _ _ hℓ k, zero_add]

open Classical in
/-- Shift lemma: if `UnifRem live F B` and `F ≤ MF`, then `UnifRem live (avgL F_next) (B + MF)`. -/
lemma unifRem_shift (hd : 2 ≤ d) (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    (F : Fn d) {B MF : ℝ} (hB0 : 0 ≤ B) (hMF0 : 0 ≤ MF)
    (hFM : ∀ t w, F t w ≤ MF) (hF : UnifRem live F B) :
    UnifRem live (fun t w => DeletionTree.avgL (fun ℓ => F (t + 1) (ext w ℓ))) (B + MF) := by
  have hlive_part : UnifRem live (fun t w => DeletionTree.avgL
      (fun ℓ => if live (t + 1) (ext w ℓ) then F (t + 1) (ext w ℓ) else 0)) B := by
    intro k t w
    by_cases hw : live t w
    · rw [remSum_avgL_live_eq live F k t w hw]
      calc DeletionTree.avgL (fun ℓ => remSum live F k (t + 1) (ext w ℓ))
          ≤ DeletionTree.avgL (fun _ => B) := DeletionTree.am_avgL_mono fun ℓ => hF k _ _
        _ = B := DeletionTree.am_avgL_const hd B
    · rw [s1_remSum_dead live _ w hw k]; exact hB0
  have hdie := unifRem_smul hMF0 (unifRem_dieNext hd live hclosed)
  rw [mul_one] at hdie
  refine unifRem_mono (fun t w _ => ?_) (unifRem_add hlive_part hdie)
  dsimp [dieNext]
  rw [← DeletionTree.am_avgL_smul, ← DeletionTree.am_avgL_add]
  refine DeletionTree.am_avgL_mono fun ℓ => ?_
  split_ifs
  · linarith
  · linarith [hFM (t + 1) (ext w ℓ)]

open Classical in
/-- Unshift lemma: if `avgL (1_live * F_next)` has `UnifRem B` and `F ≤ MF` on live words,
then `F` has `UnifRem (MF + B)`. -/
lemma unifRem_of_avgL_live (live : LiveP d) (F : Fn d) {B MF : ℝ}
    (hB0 : 0 ≤ B) (hMF0 : 0 ≤ MF)
    (hFM : ∀ t (w : Word d t), live t w → F t w ≤ MF)
    (havg : UnifRem live (fun t w => DeletionTree.avgL
      (fun ℓ => if live (t + 1) (ext w ℓ) then F (t + 1) (ext w ℓ) else 0)) B) :
    UnifRem live F (MF + B) := by
  intro k t w
  cases k with
  | zero => simp [remSum]; linarith
  | succ k =>
    by_cases hw : live t w
    · simp only [remSum, if_pos hw]
      rw [← remSum_avgL_live_eq live F k t w hw]
      exact add_le_add (hFM t w hw) (havg k t w)
    · rw [s1_remSum_dead live _ w hw]; linarith

/-- Lagged function: `lagFn G (t + 1) w = G t (Fin.tail w)`, `0` at `t = 0`. -/
def lagFn (G : Fn d) : Fn d
  | 0, _ => 0
  | t + 1, w => G t (Fin.tail w)

lemma avgL_remSum_lagFn_le (hd : 2 ≤ d) (live : LiveP d) (G : Fn d)
    (hG0 : ∀ t (w : Word d t), live t w → 0 ≤ G t w) :
    ∀ k t (w : Word d t), live t w →
      DeletionTree.avgL (fun ℓ => remSum live (lagFn G) k (t + 1) (ext w ℓ)) ≤ remSum live G k t w
  | 0, t, w, _ => by simp [remSum, s1_avgL_zero]
  | k + 1, t, w, hw => by
    have hstep : ∀ ℓ : Letter d,
        remSum live (lagFn G) (k + 1) (t + 1) (ext w ℓ) ≤
          G t w + remSum live G k (t + 1) (ext w ℓ) := by
      intro ℓ
      simp only [remSum]
      by_cases hℓ : live (t + 1) (ext w ℓ)
      · rw [if_pos hℓ]
        have hlag : lagFn G (t + 1) (ext w ℓ) = G t w := by simp [lagFn, s1_ext_tail]
        rw [hlag]
        exact add_le_add le_rfl (avgL_remSum_lagFn_le hd live G hG0 k (t + 1) (ext w ℓ) hℓ)
      · rw [if_neg hℓ, s1_remSum_dead live G _ hℓ k, add_zero]
        exact hG0 t w hw
    calc DeletionTree.avgL (fun ℓ => remSum live (lagFn G) (k + 1) (t + 1) (ext w ℓ))
        ≤ DeletionTree.avgL (fun ℓ => G t w + remSum live G k (t + 1) (ext w ℓ)) :=
          DeletionTree.am_avgL_mono hstep
      _ = G t w + DeletionTree.avgL (fun ℓ => remSum live G k (t + 1) (ext w ℓ)) := by
          rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_const hd]
      _ = remSum live G (k + 1) t w := by simp [remSum, if_pos hw]

lemma unifRem_lag (hd : 2 ≤ d) (live : LiveP d) (G : Fn d) {MG BG : ℝ}
    (hMG0 : 0 ≤ MG) (hBG0 : 0 ≤ BG)
    (hG0 : ∀ t (w : Word d t), live t w → 0 ≤ G t w)
    (hGM : ∀ t (w : Word d t), live t w → lagFn G t w ≤ MG)
    (hBG : UnifRem live G BG) :
    UnifRem live (lagFn G) (MG + BG) := by
  intro k t w
  cases k with
  | zero => simp [remSum]; linarith
  | succ k =>
    by_cases hw : live t w
    · simp only [remSum, if_pos hw]
      exact add_le_add (hGM t w hw)
        ((avgL_remSum_lagFn_le hd live G hG0 k t w hw).trans (hBG k t w))
    · rw [s1_remSum_dead live _ w hw]; linarith

/-- Function equal to `c` at `t = 1` and `0` elsewhere. -/
def atStepOne (c : ℝ) : Fn d
  | 1, _ => c
  | _, _ => 0

lemma remSum_atStepOne_ge_two (live : LiveP d) (c : ℝ) :
    ∀ k t (w : Word d t), 2 ≤ t → remSum live (atStepOne c) k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, ht => by
    simp only [remSum]
    split_ifs
    · have h0 : atStepOne c t w = 0 := by
        cases t with
        | zero => omega
        | succ t' => cases t' with
          | zero => omega
          | succ _ => rfl
      have hrec : ∀ ℓ, remSum live (atStepOne c) k (t + 1) (ext w ℓ) = 0 :=
        fun ℓ => remSum_atStepOne_ge_two live c k (t + 1) (ext w ℓ) (by omega)
      simp [h0, hrec, s1_avgL_zero]
    · rfl

lemma unifRem_atStepOne (hd : 2 ≤ d) (live : LiveP d) {c : ℝ} (hc : 0 ≤ c) :
    UnifRem live (atStepOne c) c := by
  intro k t w
  match t with
  | 0 =>
    cases k with
    | zero => simpa [remSum] using hc
    | succ k =>
      simp only [remSum]
      split_ifs
      · have h0 : atStepOne c 0 w = 0 := rfl
        rw [h0, zero_add]
        have h1 : ∀ ℓ, remSum live (atStepOne c) k 1 (ext w ℓ) ≤ c := by
          intro ℓ
          cases k with
          | zero => simpa [remSum] using hc
          | succ k' =>
            simp only [remSum]
            split_ifs
            · have hrec : ∀ ℓ', remSum live (atStepOne c) k' 2 (ext (ext w ℓ) ℓ') = 0 :=
                fun ℓ' => remSum_atStepOne_ge_two live c k' 2 _ le_rfl
              simp [atStepOne, hrec, s1_avgL_zero]
            · exact hc
        calc DeletionTree.avgL (fun ℓ => remSum live (atStepOne c) k 1 (ext w ℓ))
            ≤ DeletionTree.avgL (fun _ => c) := DeletionTree.am_avgL_mono h1
          _ = c := DeletionTree.am_avgL_const hd c
      · exact hc
  | 1 =>
    cases k with
    | zero => simpa [remSum] using hc
    | succ k =>
      simp only [remSum]
      split_ifs
      · have hrec : ∀ ℓ, remSum live (atStepOne c) k 2 (ext w ℓ) = 0 :=
          fun ℓ => remSum_atStepOne_ge_two live c k 2 _ le_rfl
        simp [atStepOne, hrec, s1_avgL_zero]
      · exact hc
  | t' + 2 =>
    rw [remSum_atStepOne_ge_two live c k (t' + 2) w (by omega)]
    exact hc

open Classical in
/-- Geometric convolution in `UnifRem`: if `A(ext w ℓ) ≤ r A(w) + E₀(w) + E₁(ext w ℓ)` on every
live transition with `0 ≤ r < 1`, `0 ≤ A ≤ MA`, `UnifRem E₀ B₀`, `UnifRem E₁ B₁`, then
`UnifRem A ((MA + B₀ + B₁) / (1 - r))`. -/
lemma unifRem_geom_conv (hd : 2 ≤ d) (live : LiveP d) (A E₀ E₁ : Fn d) {r MA B₀ B₁ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hMA0 : 0 ≤ MA) (hB₀0 : 0 ≤ B₀) (hB₁0 : 0 ≤ B₁)
    (hA0 : ∀ t (w : Word d t), live t w → 0 ≤ A t w)
    (hAM : ∀ t (w : Word d t), live t w → A t w ≤ MA)
    (hE₀0 : ∀ t (w : Word d t), live t w → 0 ≤ E₀ t w)
    (hB₀ : UnifRem live E₀ B₀) (hB₁ : UnifRem live E₁ B₁)
    (hstep : ∀ t (w : Word d t) (ℓ : Letter d), live t w → live (t + 1) (ext w ℓ) →
      A (t + 1) (ext w ℓ) ≤ r * A t w + E₀ t w + E₁ (t + 1) (ext w ℓ)) :
    UnifRem live A ((MA + B₀ + B₁) / (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  have hbd0 : 0 ≤ (MA + B₀ + B₁) / (1 - r) := div_nonneg (by linarith) h1r.le
  intro k t w
  cases k with
  | zero => simp [remSum]; exact hbd0
  | succ k =>
    by_cases hw : live t w
    · have havg_le : ∀ t' (w' : Word d t'), live t' w' →
          DeletionTree.avgL (fun ℓ => if live (t' + 1) (ext w' ℓ) then A (t' + 1) (ext w' ℓ) else 0) ≤
            r * A t' w' + E₀ t' w' +
              DeletionTree.avgL (fun ℓ => if live (t' + 1) (ext w' ℓ) then E₁ (t' + 1) (ext w' ℓ) else 0) := by
        intro t' w' hw'
        have hconst := DeletionTree.am_avgL_const hd (r * A t' w' + E₀ t' w')
        rw [← hconst, ← DeletionTree.am_avgL_add]
        refine DeletionTree.am_avgL_mono fun ℓ => ?_
        by_cases hℓ : live (t' + 1) (ext w' ℓ)
        · rw [if_pos hℓ, if_pos hℓ]; exact hstep t' w' ℓ hw' hℓ
        · rw [if_neg hℓ, if_neg hℓ, add_zero]
          exact add_nonneg (mul_nonneg hr0 (hA0 t' w' hw')) (hE₀0 t' w' hw')
      have hrem_avg := s1_remSum_mono live 0 (fun t' _ w' hw' => havg_le t' w' hw') k t w (Nat.zero_le _)
      rw [remSum_avgL_live_eq live A k t w hw] at hrem_avg
      rw [s1_remSum_add, s1_remSum_add, s1_remSum_smul, remSum_avgL_live_eq live E₁ k t w hw] at hrem_avg
      have hE1_le : DeletionTree.avgL (fun ℓ => remSum live E₁ k (t + 1) (ext w ℓ)) ≤ B₁ := by
        calc DeletionTree.avgL (fun ℓ => remSum live E₁ k (t + 1) (ext w ℓ))
            ≤ DeletionTree.avgL (fun _ => B₁) := DeletionTree.am_avgL_mono fun ℓ => hB₁ k _ _
          _ = B₁ := DeletionTree.am_avgL_const hd B₁
      have hA_mono : remSum live A k t w ≤ remSum live A (k + 1) t w := remSum_mono_k live hA0 k t w
      have hS : remSum live A (k + 1) t w =
          A t w + DeletionTree.avgL (fun ℓ => remSum live A k (t + 1) (ext w ℓ)) := by
        simp [remSum, if_pos hw]
      have h1 : remSum live A (k + 1) t w ≤
          MA + r * remSum live A (k + 1) t w + B₀ + B₁ := by
        have hAm := hAM t w hw
        have hB0m := hB₀ k t w
        have hrA := mul_le_mul_of_nonneg_left hA_mono hr0
        linarith
      rw [le_div_iff₀ h1r]
      linarith
    · rw [s1_remSum_dead live A w hw]; exact hbd0

end RemToolkit

/-! ## §2. `h(v)` = deficiency + `hStar`, covariance bridge, and `UnifRem` for `h` -/

section HFun

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma abs_ncov_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (T : Finset V) (x y : V) : |SCClkRows.ncov G b T x y| ≤ 1 := by
  unfold SCClkRows.ncov
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · rw [if_pos h]
    set Zv := SCClock.Zw G b T
    have hZ1 : 1 ≤ Zv := SCClock.one_le_Zw (G := G) hb T
    have hZ0 : 0 < Zv := by linarith
    set Zxy : ℝ := if G.Adj x y then 0 else SCClock.Zw G b (delN G (delN G T x) y)
    have hxy0 : 0 ≤ Zxy := by
      dsimp [Zxy]; split_ifs
      · exact le_rfl
      · exact zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hxyZ : Zxy ≤ Zv := by
      dsimp [Zxy]; split_ifs
      · exact hZ0.le
      · exact SCClkRows.NP.rd_Zw_mono G hb ((SCGen.delN_subset (G := G)).trans (SCGen.delN_subset (G := G)))
    have hx0 : 0 ≤ SCClock.Zw G b (delN G T x) := zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hxZ : SCClock.Zw G b (delN G T x) ≤ Zv := SCClkRows.NP.rd_Zw_mono G hb (SCGen.delN_subset (G := G))
    have hy0 : 0 ≤ SCClock.Zw G b (delN G T y) := zero_le_one.trans (SCClock.one_le_Zw (G := G) hb _)
    have hyZ : SCClock.Zw G b (delN G T y) ≤ Zv := SCClkRows.NP.rd_Zw_mono G hb (SCGen.delN_subset (G := G))
    have hZ2 : 0 < Zv ^ 2 := by positivity
    rw [abs_div, abs_of_pos hZ2, div_le_one hZ2, abs_le]
    have h1 : Zxy * Zv ≤ Zv ^ 2 := by nlinarith
    have h2 : SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y) ≤ Zv ^ 2 := by nlinarith
    have h3 : 0 ≤ Zxy * Zv := mul_nonneg hxy0 hZ0.le
    have h4 : 0 ≤ SCClock.Zw G b (delN G T x) * SCClock.Zw G b (delN G T y) := mul_nonneg hx0 hy0
    constructor <;> linarith
  · rw [if_neg h, abs_zero]; exact zero_le_one

lemma sibVals_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (T X : Finset V) (v : V) :
    BddAbove (SCClkSib.sibVals G d T X v) :=
  ⟨1, by rintro s ⟨b, hb, i, -, i', -, -, -, -, rfl⟩; exact abs_ncov_le_one G (fun x => (hb.1 x).1) T i i'⟩

lemma le_Bsup (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {T X : Finset V} {v : V}
    {b : V → ℝ} (hb : SCClkSib.SibAdm d T X b) {i i' : V} (hi : i ∈ T) (hi' : i' ∈ T)
    (hne : i ≠ i') (hvi : G.Adj v i) (hvi' : G.Adj v i') :
    |SCClkRows.ncov G b T i i'| ≤ SCClkSib.Bsup G d T X v :=
  le_csSup (sibVals_bddAbove G d T X v) ⟨b, hb, i, hi, i', hi', hne, hvi, hvi', rfl⟩

lemma hStar_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) :
    0 ≤ SCClkSib.hStar G d v :=
  Real.sSup_nonneg (by rintro s ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact abs_nonneg _)

lemma hStar_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) :
    SCClkSib.hStar G d v ≤ 1 :=
  Real.sSup_le (by rintro s ⟨b, hb, i, -, i', -, -, -, -, rfl⟩; exact abs_ncov_le_one G (fun x => (hb.1 x).1) _ i i')
    zero_le_one

lemma sum_indep_zero_del (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} {S : Finset V}
    (hS : ∀ v ∈ S, b v = 0) (T : Finset V) (g : Finset V → ℝ) :
    ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * g J =
      ∑ J ∈ indepSets G (T \ S), (∏ v ∈ J, b v) * g J := by
  symm
  refine sum_subset (fun J hJ => ?_) (fun J hJT hJn => ?_)
  · rw [SCClock.mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans sdiff_subset, hJ.2⟩
  · rw [SCClock.mem_indepSets] at hJT hJn
    have : ¬ J ⊆ T \ S := fun h => hJn ⟨h, hJT.2⟩
    obtain ⟨v, hvJ, hvn⟩ := not_subset.1 this
    have hvS : v ∈ S := by
      by_contra hv
      exact hvn (mem_sdiff.2 ⟨hJT.1 hvJ, hv⟩)
    rw [prod_eq_zero hvJ (hS v hvS), zero_mul]

lemma hcCov_zero_del (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} {S : Finset V}
    (hS : ∀ v ∈ S, b v = 0) (T : Finset V) (f g : Finset V → ℝ) :
    SCClock.hcCov G b T f g = SCClock.hcCov G b (T \ S) f g := by
  have hE : ∀ h : Finset V → ℝ, SCClock.hcE G b T h = SCClock.hcE G b (T \ S) h := by
    intro h
    unfold SCClock.hcE SCClock.Zw
    rw [sum_indep_zero_del G hS T h]
    have := sum_indep_zero_del G hS T (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
  unfold SCClock.hcCov
  rw [hE, hE, hE]

/-- Covariance of two neighbours after deleting `v` and `S ⊆ N(v)` is `≤ λ_c² hStar(v)`. -/
lemma static_cov_le_hStar {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) (hS : S ⊆ univ.filter (G.Adj v)) {i i' : V}
    (hvi : G.Adj v i) (hvi' : G.Adj v i') (hiS : i ∉ S) (hiS' : i' ∉ S) (hne : i ≠ i') :
    |SCClock.hcCov G (fun _ => lamc d) ((univ.erase v) \ S) (SCClock.occ i) (SCClock.occ i')| ≤
      lamc d ^ 2 * SCClkSib.hStar G d v := by
  have hL : 0 < lamc d := lamc_pos hd
  set b : V → ℝ := fun x => if x ∈ S then 0 else lamc d with hbdef
  have hb0 : ∀ x, 0 ≤ b x := fun x => by simp only [hbdef]; split_ifs <;> linarith
  have hadm : SCClkSib.SibAdm d (univ.erase v) (univ.filter (G.Adj v)) b := by
    refine ⟨fun x => ⟨hb0 x, ?_⟩, fun x _ hx => ?_⟩
    · simp only [hbdef]; split_ifs <;> linarith
    · have : x ∉ S := fun h => hx (hS h)
      simp only [hbdef, if_neg this]
  have hiT : i ∈ univ.erase v := mem_erase.2 ⟨(G.ne_of_adj hvi).symm, mem_univ _⟩
  have hiT' : i' ∈ univ.erase v := mem_erase.2 ⟨(G.ne_of_adj hvi').symm, mem_univ _⟩
  have hbr := SCClkRows.NP.rd_bridge (G := G) (T := univ.erase v) hb0 hiT hiT' hne
  have hbi : b i = lamc d := by simp only [hbdef, if_neg hiS]
  have hbi' : b i' = lamc d := by simp only [hbdef, if_neg hiS']
  rw [hbi, hbi'] at hbr
  have hzero : ∀ x ∈ S, b x = 0 := fun x hx => by simp only [hbdef, if_pos hx]
  have hcov : SCClock.hcCov G (fun _ => lamc d) ((univ.erase v) \ S) (SCClock.occ i)
      (SCClock.occ i') = SCClock.hcCov G b (univ.erase v) (SCClock.occ i) (SCClock.occ i') := by
    rw [hcCov_zero_del G hzero (univ.erase v)]
    unfold SCClock.hcCov
    have hc : ∀ h : Finset V → ℝ, SCClock.hcE G (fun _ => lamc d) ((univ.erase v) \ S) h =
        SCClock.hcE G b ((univ.erase v) \ S) h := fun h =>
      SCClock.hcE_congr (G := G) (fun x hx => by
        have : x ∉ S := (mem_sdiff.1 hx).2
        simp only [hbdef, if_neg this]) h
    rw [hc, hc, hc]
  rw [hcov, ← hbr, abs_mul, abs_of_pos (by positivity : 0 < lamc d * lamc d)]
  have := le_Bsup G hadm hiT hiT' hne hvi hvi'
  have e : lamc d ^ 2 = lamc d * lamc d := sq _
  rw [e]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- On `P.GS`, isolated vertices outside `T₁` factor out of `hcE`. -/
lemma hcE_union_isolated (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {T₁ U : Finset V} (hdisj : Disjoint T₁ U) (hiso : ∀ u ∈ U, ∀ y, ¬ G.Adj u y)
    (f : Finset V → ℝ) (hf : ∀ J₁ J₂, J₁ ⊆ T₁ → J₂ ⊆ U → f (J₁ ∪ J₂) = f J₁) :
    SCClock.hcE G b (T₁ ∪ U) f = SCClock.hcE G b T₁ f := by
  have hsum : ∀ g : Finset V → ℝ, (∀ J₁ J₂, J₁ ⊆ T₁ → J₂ ⊆ U → g (J₁ ∪ J₂) = g J₁) →
      ∑ J ∈ indepSets G (T₁ ∪ U), (∏ x ∈ J, b x) * g J =
        (∑ J₁ ∈ indepSets G T₁, (∏ x ∈ J₁, b x) * g J₁) *
          (∑ J₂ ∈ U.powerset, ∏ x ∈ J₂, b x) := by
    intro g hg
    rw [sum_mul_sum, ← sum_product']
    refine sum_bij' (fun J _ => (J ∩ T₁, J ∩ U)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      rw [SCClock.mem_indepSets] at hJ
      rw [mem_product, SCClock.mem_indepSets, mem_powerset]
      refine ⟨⟨inter_subset_right, fun x hx y hy =>
        hJ.2 x (mem_of_mem_inter_left hx) y (mem_of_mem_inter_left hy)⟩, inter_subset_right⟩
    · intro p hp
      rw [mem_product, SCClock.mem_indepSets, mem_powerset] at hp
      rw [SCClock.mem_indepSets]
      refine ⟨union_subset (hp.1.1.trans subset_union_left) (hp.2.trans subset_union_right),
        fun x hx y hy => ?_⟩
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hp.1.2 x hx y hy
      · exact fun h => hiso y (hp.2 hy) x h.symm
      · exact hiso x (hp.2 hx) y
      · exact hiso x (hp.2 hx) y
    · intro J hJ
      rw [SCClock.mem_indepSets] at hJ
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases mem_union.1 (hJ.1 hx) with h | h <;> tauto
    · intro p hp
      rw [mem_product, SCClock.mem_indepSets, mem_powerset] at hp
      ext x
      · simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h2, hT⟩
          · exact h1
          · exact absurd (hp.2 h2) (Finset.disjoint_left.1 hdisj hT)
        · intro h; exact ⟨Or.inl h, hp.1.1 h⟩
      · simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h2, hU⟩
          · exact absurd (hp.1.1 h1) (Finset.disjoint_right.1 hdisj hU)
          · exact h2
        · intro h; exact ⟨Or.inr h, hp.2 h⟩
    · intro J hJ
      rw [SCClock.mem_indepSets] at hJ
      have hJeq : J = (J ∩ T₁) ∪ (J ∩ U) := by
        ext x; simp only [mem_union, mem_inter]
        constructor
        · intro hx; rcases mem_union.1 (hJ.1 hx) with h | h <;> tauto
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdis : Disjoint (J ∩ T₁) (J ∩ U) := hdisj.mono inter_subset_right inter_subset_right
      conv_lhs => rw [hJeq]
      rw [prod_union hdis, hg _ _ inter_subset_right inter_subset_right]
      ring
  have hUpos : 0 < ∑ J₂ ∈ U.powerset, ∏ x ∈ J₂, b x := by
    have h1 : (1 : ℝ) ≤ ∑ J₂ ∈ U.powerset, ∏ x ∈ J₂, b x := by
      have := single_le_sum (f := fun J₂ : Finset V => ∏ x ∈ J₂, b x)
        (fun J₂ _ => prod_nonneg fun x _ => hb x) (empty_mem_powerset U)
      simpa using this
    linarith
  unfold SCClock.hcE SCClock.Zw
  rw [hsum f hf]
  have h1 := hsum (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [mul_one] at h1
  rw [h1, mul_div_mul_right _ _ hUpos.ne']

lemma indepSets_G_eq_GS {d : ℕ} (P : DirectedProblem V d) {T : Finset V} (hT : T ⊆ P.S) :
    indepSets P.G T = indepSets P.GS T := by
  ext J
  rw [SCClock.mem_indepSets, SCClock.mem_indepSets]
  simp only [IsIndep, DirectedProblem.GS]
  constructor
  · rintro ⟨hJT, hI⟩
    exact ⟨hJT, fun x hx y hy h => hI x hx y hy h.1⟩
  · rintro ⟨hJT, hI⟩
    exact ⟨hJT, fun x hx y hy h => hI x hx y hy ⟨h, hT (hJT hx), hT (hJT hy)⟩⟩

lemma hcCov_G_eq_GS {d : ℕ} (P : DirectedProblem V d) (b : V → ℝ) {T : Finset V} (hT : T ⊆ P.S)
    (f g : Finset V → ℝ) : SCClock.hcCov P.G b T f g = SCClock.hcCov P.GS b T f g := by
  have hE : ∀ h, SCClock.hcE P.G b T h = SCClock.hcE P.GS b T h := fun h => by
    unfold SCClock.hcE SCClock.Zw; rw [indepSets_G_eq_GS P hT]
  unfold SCClock.hcCov; rw [hE, hE, hE]

/-- Bridge from `hcCov` on `P.G` inside `P.S` to `hStar P.GS`. -/
lemma static_cov_le_hStar_S {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d)
    {v : V} (hv : v ∈ P.S) (S' : Finset V) (hS' : S' ⊆ P.GS.neighborFinset v)
    {i i' : V} (hvi : P.GS.Adj v i) (hvi' : P.GS.Adj v i')
    (hiS : i ∉ S') (hiS' : i' ∉ S') (hne : i ≠ i') :
    |SCClock.hcCov P.G (fun _ => lamc d) ((P.S.erase v) \ S') (SCClock.occ i) (SCClock.occ i')| ≤
      lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
  have hT1sub : (P.S.erase v) \ S' ⊆ P.S := sdiff_subset.trans (erase_subset _ _)
  rw [hcCov_G_eq_GS P _ hT1sub]
  set T₁ := (P.S.erase v) \ S'
  set U := univ \ P.S
  have hdisj : Disjoint T₁ U := by
    rw [Finset.disjoint_left]
    intro x hx hU
    exact (mem_sdiff.1 hU).2 (hT1sub hx)
  have hiso : ∀ u ∈ U, ∀ y, ¬ P.GS.Adj u y := by
    intro u hu y hadj
    exact (mem_sdiff.1 hu).2 hadj.2.1
  have hT2 : (univ.erase v) \ S' = T₁ ∪ U := by
    ext x
    simp only [T₁, U, mem_sdiff, mem_erase, mem_univ, true_and, mem_union]
    by_cases hx : x ∈ P.S
    · simp [hx]
    · have hxv : x ≠ v := fun h => hx (h ▸ hv)
      have hxS' : x ∉ S' := fun h => by
        have := (P.GS.mem_neighborFinset v x).1 (hS' h)
        exact hx this.2.2
      simp [hx, hxv, hxS']
  have hiU : i ∉ U := fun h => (mem_sdiff.1 h).2 hvi.2.2
  have hi'U : i' ∉ U := fun h => (mem_sdiff.1 h).2 hvi'.2.2
  have hocc : ∀ z, z ∉ U → ∀ J₁ J₂ : Finset V, J₁ ⊆ T₁ → J₂ ⊆ U →
      SCClock.occ z (J₁ ∪ J₂) = SCClock.occ z J₁ := by
    intro z hz J₁ J₂ _ hJ2
    unfold SCClock.occ
    have : z ∉ J₂ := fun h => hz (hJ2 h)
    simp [mem_union, this]
  have hocc2 : ∀ J₁ J₂ : Finset V, J₁ ⊆ T₁ → J₂ ⊆ U →
      SCClock.occ i (J₁ ∪ J₂) * SCClock.occ i' (J₁ ∪ J₂) =
        SCClock.occ i J₁ * SCClock.occ i' J₁ := fun J₁ J₂ h1 h2 => by
    rw [hocc i hiU J₁ J₂ h1 h2, hocc i' hi'U J₁ J₂ h1 h2]
  have hcov_eq : SCClock.hcCov P.GS (fun _ => lamc d) T₁ (SCClock.occ i) (SCClock.occ i') =
      SCClock.hcCov P.GS (fun _ => lamc d) ((univ.erase v) \ S') (SCClock.occ i) (SCClock.occ i') := by
    rw [hT2]
    unfold SCClock.hcCov
    have hl := (lamc_pos hd).le
    rw [hcE_union_isolated P.GS (fun _ => hl) hdisj hiso _ hocc2,
      hcE_union_isolated P.GS (fun _ => hl) hdisj hiso _ (hocc i hiU),
      hcE_union_isolated P.GS (fun _ => hl) hdisj hiso _ (hocc i' hi'U)]
  rw [hcov_eq]
  have hS'f : S' ⊆ univ.filter (P.GS.Adj v) := by
    intro x hx
    rw [mem_filter]
    exact ⟨mem_univ _, (P.GS.mem_neighborFinset v x).1 (hS' hx)⟩
  exact static_cov_le_hStar hd P.GS v S' hS'f hvi hvi' hiS hiS' hne

/-- The vertex error `h(v) = 1_{deg_{G[S]}(v) < d+1} + hStar(v)`. -/
def hFun {d : ℕ} (P : DirectedProblem V d) (v : V) : ℝ :=
  (if P.GS.degree v < d + 1 then 1 else 0) + SCClkSib.hStar P.GS d v

lemma hFun_nonneg {d : ℕ} (P : DirectedProblem V d) (v : V) : 0 ≤ hFun P v := by
  unfold hFun
  refine add_nonneg ?_ (hStar_nonneg P.GS d v)
  split_ifs <;> norm_num

lemma hFun_le_two {d : ℕ} (P : DirectedProblem V d) (v : V) : hFun P v ≤ 2 := by
  unfold hFun
  have h1 : (if P.GS.degree v < d + 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 := hStar_le_one P.GS d v
  linarith

lemma hStar_le_hFun {d : ℕ} (P : DirectedProblem V d) (v : V) :
    SCClkSib.hStar P.GS d v ≤ hFun P v := by
  unfold hFun
  have : (0 : ℝ) ≤ if P.GS.degree v < d + 1 then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma one_le_hFun_of_def {d : ℕ} (P : DirectedProblem V d) {v : V} (hv : P.GS.degree v < d + 1) :
    1 ≤ hFun P v := by
  unfold hFun
  rw [if_pos hv]
  linarith [hStar_nonneg P.GS d v]

lemma def_ind_le_missFrac {d : ℕ} (P : DirectedProblem V d) (v : V) :
    (if P.GS.degree v < d + 1 then (1 : ℝ) else 0) ≤
      ((d : ℝ) + 1) * SCGreen.missFrac P.GS d v := by
  unfold SCGreen.missFrac
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hdeg := P.GS_degree_le v
  have hrew : ((d : ℝ) + 1) * (1 - (P.GS.degree v : ℝ) / ((d : ℝ) + 1)) =
      (d : ℝ) + 1 - (P.GS.degree v : ℝ) := by field_simp
  rw [hrew]
  split_ifs with h
  · have : (P.GS.degree v : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast h
    linarith
  · have : (P.GS.degree v : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg
    linarith

lemma unifRem_hFun {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (SCClkRows.curVal P (hFun P)) Ch := by
  obtain ⟨Ccov, hCcov0, hCcov⟩ := H_c40cost
  refine ⟨2 * ((d : ℝ) + 1) + Ccov, by positivity, fun V _ _ P => ?_⟩
  have hmiss_nn : ∀ y : V, 0 ≤ SCGreen.missFrac P.GS d y := by
    intro y
    unfold SCGreen.missFrac
    have hdeg : (P.GS.degree y : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast P.GS_degree_le y
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hdeg
  have hpot : SCClkRows.PotLe P.GS d (SCGreen.missFrac P.GS d) 2 :=
    fun a => SCGreen.green_miss_le (by omega) P.GS_degree_le a
  have hmiss_ur : UnifRem P.bareLiveP (SCClkRows.curVal P (SCGreen.missFrac P.GS d)) 2 :=
    SCClkRows.N.costNorm_pot hd P (SCGreen.missFrac P.GS d) hmiss_nn hpot
  have hdef_ur : UnifRem P.bareLiveP
      (SCClkRows.curVal P (fun v => if P.GS.degree v < d + 1 then 1 else 0))
      (2 * ((d : ℝ) + 1)) := by
    have hsc := unifRem_smul (c := (d : ℝ) + 1) (by positivity) hmiss_ur
    rw [mul_comm] at hsc
    refine unifRem_mono (fun t w _ => ?_) hsc
    unfold SCClkRows.curVal
    cases P.bareRun w with
    | none => simp
    | some bs => exact def_ind_le_missFrac P bs.cur
  have hsum := unifRem_add hdef_ur (hCcov V P)
  refine unifRem_mono (fun t w _ => ?_) hsum
  unfold SCClkRows.curVal hFun
  cases P.bareRun w with
  | none => simp
  | some bs => exact le_rfl

end HFun

/-! ## §3. Bare walk invariants, `x_edge`, and ordered vacancy recursion -/

section EdgeRec

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

lemma bareRun_inv (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      bs.cur ∈ P.S ∧ bs.visited ⊆ P.S ∧ (bs.pred = none → bs.cur = P.root) ∧
      ∀ u, bs.pred = some u → u ∈ P.S ∧ P.GS.Adj u bs.cur
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    exact ⟨P.root_mem, by simp [P.root_mem], fun _ => rfl, fun u hu => by cases hu⟩
  | t + 1, w, bs, h => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, P.bareRun_ext] at h
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hcur0, hvis0, -, -⟩ := bareRun_inv P (Fin.tail w) bs0 h0
    unfold DirectedProblem.bareStep at hs
    cases hslot : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
    | none => rw [hslot] at hs; simp at hs
    | some u' =>
      rw [hslot] at hs
      dsimp only at hs
      split_ifs at hs with hu'
      rw [Option.some.injEq] at hs
      subst hs
      have hadj : P.G.Adj bs0.cur u' := (P.slot_adj _ _ _ _ hslot).1
      refine ⟨hu'.1, insert_subset_iff.2 ⟨hu'.1, hvis0⟩, (fun h => by cases h), fun u hu => ?_⟩
      cases hu
      exact ⟨hcur0, hadj, hcur0, hu'.1⟩

lemma root_degree_le_d (P : DirectedProblem V d) : P.GS.degree P.root ≤ d := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : P.GS.neighborFinset P.root ⊆
      (Finset.univ : Finset (Fin d)).biUnion fun j => (P.slots P.root none j).toFinset := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨j, hj⟩ := P.slot_cover P.root none u hu.2.2 hu.1 (by simp) (fun _ => rfl)
      (fun _ h => by cases h)
    exact mem_biUnion.2 ⟨j, mem_univ _, by simp [hj]⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j : Fin d, (P.slots P.root none j).toFinset.card ≤ ∑ _j : Fin d, 1 :=
        sum_le_sum fun j _ => by cases P.slots P.root none j <;> simp
    _ = d := by simp

/-- At a full vertex `v` (`deg_{G[S]}(v) = d + 1`) with neighbour `u` in `G[S]`, the `d` forward
slots `P.slots v (some u) j` are all `some w_j`, injectively enumerating `N_{G[S]}(v) \ {u}`. -/
lemma full_slots_exist (hd : 2 ≤ d) (P : DirectedProblem V d) {v u : V} (hdeg : P.GS.degree v = d + 1)
    (huv : P.GS.Adj u v) :
    ∃ w : Fin d → V,
      (∀ j, P.slots v (some u) j = some (w j)) ∧
      Function.Injective w ∧
      (∀ j, w j ∈ (P.GS.neighborFinset v).erase u) ∧
      (P.GS.neighborFinset v).erase u = univ.image w := by
  classical
  set N := (P.GS.neighborFinset v).erase u
  have huN : u ∈ P.GS.neighborFinset v := (P.GS.mem_neighborFinset v u).2 huv.symm
  have hNcard : N.card = d := by
    rw [card_erase_of_mem huN, P.GS.card_neighborFinset_eq_degree, hdeg]; omega
  have hcov : ∀ x ∈ N, ∃ j : Fin d, P.slots v (some u) j = some x := by
    intro x hx
    rw [mem_erase, P.GS.mem_neighborFinset] at hx
    exact P.slot_cover v (some u) x hx.2.2.2 hx.2.1 (fun h => hx.1 (Option.some.inj h).symm)
      (fun h => by cases h) (fun y hy => by cases hy; exact huv.1.symm)
  let φ : V → Fin d := fun x => if hx : x ∈ N then Classical.choose (hcov x hx) else ⟨0, by omega⟩
  have hφ : ∀ x ∈ N, P.slots v (some u) (φ x) = some x := fun x hx => by
    dsimp [φ]; rw [dif_pos hx]; exact Classical.choose_spec (hcov x hx)
  have hφ_inj : Set.InjOn φ (N : Set V) := by
    intro x hx y hy hxy
    have h1 := hφ x hx
    have h2 := hφ y hy
    rw [hxy] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have himg : N.image φ = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hφ_inj, hNcard, Fintype.card_fin]
  have hslot_some : ∀ j : Fin d, ∃ x ∈ N, P.slots v (some u) j = some x := by
    intro j
    have hj : j ∈ N.image φ := by rw [himg]; exact mem_univ j
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
    exact ⟨x, hx, hφ x hx⟩
  choose w hwN hwslot using hslot_some
  refine ⟨w, hwslot, ?_, hwN, ?_⟩
  · intro j₁ j₂ h12
    have h1 := hwslot j₁
    have h2 := hwslot j₂
    rw [h12] at h1
    exact P.slot_inj v (some u) j₁ j₂ (w j₂) h1 h2
  · ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hcov x hx
      refine ⟨j, Option.some.inj ((hwslot j).symm.trans hj)⟩
    · rintro ⟨j, rfl⟩
      exact hwN j

/-- Exact covariance identity for deleting one vertex `s` from `R`:
`vac(R - s, w) - vac(R, w) = Cov_R(σ_s, σ_w) / vac(R, s)`. -/
lemma vac_erase_sub_eq_cov_div (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hl : 0 ≤ lam)
    {R : Finset V} {s w : V} (hs : s ∈ R) (hw : w ∈ R) (hsw : s ≠ w) :
    vac G lam (R.erase s) w - vac G lam R w =
      SCClock.hcCov G (fun _ => lam) R (SCClock.occ s) (SCClock.occ w) / vac G lam R s := by
  have hvac_pos : 0 < vac G lam R s := vac_pos hl R s
  have hZR : 0 < Z G lam R := Z_pos hl R
  have hZRs : 0 < Z G lam (R.erase s) := Z_pos hl (R.erase s)
  have hwRs : w ∈ R.erase s := mem_erase.2 ⟨hsw.symm, hw⟩
  have h1 : vac G lam (R.erase s) w = 1 - SCClock.hcOcc G (fun _ => lam) (R.erase s) w := by
    rw [SCClock.hcOcc_const_eq_one_sub_vac hl hwRs]; ring
  have h2 : vac G lam R w = 1 - SCClock.hcOcc G (fun _ => lam) R w := by
    rw [SCClock.hcOcc_const_eq_one_sub_vac hl hw]; ring
  have h3 : vac G lam R s = 1 - SCClock.hcOcc G (fun _ => lam) R s := by
    rw [SCClock.hcOcc_const_eq_one_sub_vac hl hs]; ring
  -- Express `vac(R, s) * hcOcc(R - s, w)` as `hcE(R, (1 - occ s) * occ w)`
  have hsplit : vac G lam R s * SCClock.hcOcc G (fun _ => lam) (R.erase s) w =
      SCClock.hcOcc G (fun _ => lam) R w -
        SCClock.hcE G (fun _ => lam) R (fun J => SCClock.occ s J * SCClock.occ w J) := by
    unfold vac SCClock.hcOcc SCClock.hcE
    rw [SCClock.Zw_const, SCClock.Zw_const]
    have hmul : Z G lam (R.erase s) / Z G lam R *
        ((∑ J ∈ indepSets G (R.erase s), (∏ _ ∈ J, lam) * SCClock.occ w J) / Z G lam (R.erase s)) =
        (∑ J ∈ indepSets G (R.erase s), (∏ _ ∈ J, lam) * SCClock.occ w J) / Z G lam R := by
      field_simp
    rw [hmul, ← sub_div]
    congr 1
    rw [← sum_sub_distrib]
    have hfilt := (sum_filter_add_sum_filter_not (indepSets G R) (fun J => s ∈ J)
      (fun J => (∏ _ ∈ J, lam) * SCClock.occ w J)).symm
    have hRs_eq : (indepSets G R).filter (fun J => s ∉ J) = indepSets G (R.erase s) := by
      ext J
      simp only [mem_filter, SCClock.mem_indepSets]
      constructor
      · rintro ⟨⟨hJR, hI⟩, hsJ⟩
        exact ⟨fun x hx => mem_erase.2 ⟨fun h => hsJ (h ▸ hx), hJR hx⟩, hI⟩
      · rintro ⟨hJR, hI⟩
        exact ⟨⟨fun x hx => (mem_erase.1 (hJR hx)).2, hI⟩, fun h => (mem_erase.1 (hJR h)).1 rfl⟩
    rw [hRs_eq] at hfilt
    have hmem_sum : ∑ J ∈ indepSets G R, (∏ _ ∈ J, lam) * (SCClock.occ s J * SCClock.occ w J) =
        ∑ J ∈ (indepSets G R).filter (fun J => s ∈ J), (∏ _ ∈ J, lam) * SCClock.occ w J := by
      rw [sum_filter]
      refine sum_congr rfl fun J _ => ?_
      unfold SCClock.occ; split_ifs <;> ring
    have hsub_sum : ∑ J ∈ indepSets G R,
        ((∏ _ ∈ J, lam) * SCClock.occ w J - (∏ _ ∈ J, lam) * (SCClock.occ s J * SCClock.occ w J)) =
        (∑ J ∈ indepSets G R, (∏ _ ∈ J, lam) * SCClock.occ w J) -
          ∑ J ∈ indepSets G R, (∏ _ ∈ J, lam) * (SCClock.occ s J * SCClock.occ w J) :=
      sum_sub_distrib _ _
    rw [hsub_sum, hmem_sum]
    linarith
  rw [eq_div_iff hvac_pos.ne']
  unfold SCClock.hcCov
  change (vac G lam (R.erase s) w - vac G lam R w) * vac G lam R s =
    SCClock.hcE G (fun _ => lam) R (fun J => SCClock.occ s J * SCClock.occ w J) -
      SCClock.hcOcc G (fun _ => lam) R s * SCClock.hcOcc G (fun _ => lam) R w
  rw [h1, h2]
  have e : (1 - SCClock.hcOcc G (fun _ => lam) (R.erase s) w - (1 - SCClock.hcOcc G (fun _ => lam) R w)) *
      vac G lam R s =
      SCClock.hcOcc G (fun _ => lam) R w * vac G lam R s -
        vac G lam R s * SCClock.hcOcc G (fun _ => lam) (R.erase s) w := by ring
  rw [e, hsplit, h3]
  ring

/-- Edge log-vacancy `x_{uv} = log(vac(S - u, v) / q)`. -/
def xEdge (P : DirectedProblem V d) (u v : V) : ℝ :=
  Real.log (vac P.G (lamc d) (P.S.erase u) v / qd d)

/-- Lower and upper bounds on `x_{uv}`. -/
def xMin (d : ℕ) : ℝ := Real.log (1 / ((1 + lamc d) * qd d))
def xMax (d : ℕ) : ℝ := Real.log (1 / qd d)
def xBound (d : ℕ) : ℝ := max (-xMin d) (xMax d)

lemma xMin_neg (hd : 2 ≤ d) : xMin d < 0 := by
  unfold xMin
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hl := lamc_pos hd
  have h1 : 1 < (1 + lamc d) * qd d := by
    have hmul := lamc_mul_qd_pow hd
    have hqd_le : qd d ^ d ≤ qd d := by
      have : qd d ^ (d - 1) ≤ 1 := pow_le_one₀ hq.le hq1.le
      calc qd d ^ d = qd d ^ (d - 1) * qd d := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ 1 * qd d := mul_le_mul_of_nonneg_right this hq.le
        _ = qd d := one_mul _
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlam_ge : 1 / ((d : ℝ) - 1) ≤ lamc d * qd d := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hqd_le hl.le
    have hpq : qd d + 1 / ((d : ℝ) - 1) > 1 := by
      unfold qd
      have h1' : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hd0 : (0 : ℝ) < d := by linarith
      rw [gt_iff_lt, ← sub_pos]
      have e : ((d : ℝ) - 1) / d + 1 / ((d : ℝ) - 1) - 1 = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
        field_simp; ring
      rw [e]; positivity
    linarith
  exact Real.log_neg (by positivity) ((div_lt_one (by positivity)).2 h1)

lemma xMax_pos (hd : 2 ≤ d) : 0 < xMax d := by
  unfold xMax
  exact Real.log_pos ((one_lt_div (qd_pos hd)).2 (qd_lt_one hd))

lemma xBound_pos (hd : 2 ≤ d) : 0 < xBound d :=
  lt_of_lt_of_le (xMax_pos hd) (le_max_right _ _)

lemma xEdge_mem (hd : 2 ≤ d) (P : DirectedProblem V d) (u v : V) :
    xMin d ≤ xEdge P u v ∧ xEdge P u v ≤ xMax d := by
  have hq := qd_pos hd
  have hl := lamc_pos hd
  have hlo := inv_one_add_le_vac (G := P.G) hl.le (P.S.erase u) v
  have hhi := vac_le_one (G := P.G) hl.le (P.S.erase u) v
  unfold xEdge xMin xMax
  constructor
  · refine Real.log_le_log (by positivity) ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right hlo hq.le
  · exact Real.log_le_log (div_pos (vac_pos hl.le _ _) hq) (div_le_div_of_nonneg_right hhi hq.le)

lemma xEdge_abs_le (hd : 2 ≤ d) (P : DirectedProblem V d) (u v : V) :
    |xEdge P u v| ≤ xBound d := by
  obtain ⟨h1, h2⟩ := xEdge_mem hd P u v
  rw [abs_le]
  unfold xBound
  exact ⟨by linarith [le_max_left (-xMin d) (xMax d)], h2.trans (le_max_right _ _)⟩

/-- The scalar log-vacancy recursion `f(z) = -log(q + p e^{dz})`. -/
def fMap (d : ℕ) (z : ℝ) : ℝ := -Real.log (qd d + AH.pd d * Real.exp ((d : ℝ) * z))

lemma fMap_arg_pos (hd : 2 ≤ d) (z : ℝ) : 0 < qd d + AH.pd d * Real.exp ((d : ℝ) * z) := by
  have := qd_pos hd
  have : 0 < AH.pd d := by unfold AH.pd; positivity
  positivity

lemma fMap_zero (hd : 2 ≤ d) : fMap d 0 = 0 := by
  unfold fMap
  have h := AH.pd_add_qd (by omega : 1 ≤ d)
  simp [add_comm (qd d), h]

lemma fMap_antitone_and_lip (hd : 2 ≤ d) {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    0 ≤ fMap d z₁ - fMap d z₂ ∧ fMap d z₁ - fMap d z₂ ≤ (d : ℝ) * (z₂ - z₁) := by
  have hq := qd_pos hd
  have hp : 0 < AH.pd d := by unfold AH.pd; positivity
  have ha1 := fMap_arg_pos hd z₁
  have ha2 := fMap_arg_pos hd z₂
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hexp : Real.exp ((d : ℝ) * z₁) ≤ Real.exp ((d : ℝ) * z₂) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hd0.le)
  have hdiff : fMap d z₁ - fMap d z₂ =
      Real.log ((qd d + AH.pd d * Real.exp ((d : ℝ) * z₂)) /
        (qd d + AH.pd d * Real.exp ((d : ℝ) * z₁))) := by
    unfold fMap
    rw [Real.log_div ha2.ne' ha1.ne']
    ring
  rw [hdiff]
  constructor
  · refine Real.log_nonneg ((one_le_div ha1).2 ?_)
    nlinarith
  · calc Real.log ((qd d + AH.pd d * Real.exp ((d : ℝ) * z₂)) /
            (qd d + AH.pd d * Real.exp ((d : ℝ) * z₁)))
        ≤ Real.log (Real.exp ((d : ℝ) * (z₂ - z₁))) := by
          refine Real.log_le_log (div_pos ha2 ha1) ((div_le_iff₀ ha1).2 ?_)
          have he : Real.exp ((d : ℝ) * (z₂ - z₁)) * Real.exp ((d : ℝ) * z₁) =
              Real.exp ((d : ℝ) * z₂) := by rw [← Real.exp_add]; congr 1; ring
          have h1e : 1 ≤ Real.exp ((d : ℝ) * (z₂ - z₁)) :=
            Real.one_le_exp (mul_nonneg hd0.le (sub_nonneg.2 h))
          calc qd d + AH.pd d * Real.exp ((d : ℝ) * z₂)
              ≤ Real.exp ((d : ℝ) * (z₂ - z₁)) * qd d +
                  AH.pd d * (Real.exp ((d : ℝ) * (z₂ - z₁)) * Real.exp ((d : ℝ) * z₁)) := by
                rw [he]; nlinarith
            _ = Real.exp ((d : ℝ) * (z₂ - z₁)) * (qd d + AH.pd d * Real.exp ((d : ℝ) * z₁)) := by ring
      _ = (d : ℝ) * (z₂ - z₁) := Real.log_exp _

lemma fMap_lipschitz (hd : 2 ≤ d) (z₁ z₂ : ℝ) :
    |fMap d z₁ - fMap d z₂| ≤ (d : ℝ) * |z₁ - z₂| := by
  rcases le_total z₁ z₂ with h | h
  · obtain ⟨h0, h1⟩ := fMap_antitone_and_lip hd h
    rw [abs_of_nonneg h0, abs_of_nonpos (sub_nonpos.2 h)]
    linarith
  · obtain ⟨h0, h1⟩ := fMap_antitone_and_lip hd h
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]
    exact h1

/-- Constant for the ordered vacancy recursion error `|x_{uv} - f(m)| ≤ cRec d * hStar(v)`. -/
def cRec (d : ℕ) : ℝ := (d : ℝ) ^ 2 * (1 + lamc d) ^ 2 * lamc d ^ 2

lemma cRec_nonneg (hd : 2 ≤ d) : 0 ≤ cRec d := by
  unfold cRec; have := (lamc_pos hd).le; positivity

/-- Helper: restoring a list `l` of deleted neighbours of `v` changes `vac` by at most
`l.length * (1 + λ) * λ² * hStar(v)`. -/
lemma vac_sdiff_err (hd : 2 ≤ d) (P : DirectedProblem V d) {v : V} (hv : v ∈ P.S)
    (w : V) (hvw : P.GS.Adj v w) :
    ∀ (l : List V) (S₀ : Finset V), S₀ ⊆ P.GS.neighborFinset v → w ∉ S₀ →
      (∀ s ∈ l, s ∈ P.GS.neighborFinset v ∧ s ≠ w) →
      |vac P.G (lamc d) ((P.S.erase v) \ (S₀ ∪ l.toFinset)) w -
        vac P.G (lamc d) ((P.S.erase v) \ S₀) w| ≤
      (l.length : ℝ) * (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v
  | [], S₀, _, _, _ => by simp
  | s :: l, S₀, hS₀, hwS₀, hl => by
    have hs_mem : s ∈ P.GS.neighborFinset v := (hl s (by simp)).1
    have hsw : s ≠ w := (hl s (by simp)).2
    have hl' : ∀ x ∈ l, x ∈ P.GS.neighborFinset v ∧ x ≠ w :=
      fun x hx => hl x (by simp [hx])
    have hS1 : insert s S₀ ⊆ P.GS.neighborFinset v := insert_subset hs_mem hS₀
    have hwS1 : w ∉ insert s S₀ := by simp [Ne.symm hsw, hwS₀]
    have hset : S₀ ∪ (s :: l).toFinset = insert s S₀ ∪ l.toFinset := by
      ext x; simp
    rw [hset]
    have hih := vac_sdiff_err hd P hv w hvw l (insert s S₀) hS1 hwS1 hl'
    have hstep : |vac P.G (lamc d) ((P.S.erase v) \ insert s S₀) w -
        vac P.G (lamc d) ((P.S.erase v) \ S₀) w| ≤
        (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
      by_cases hsS₀ : s ∈ S₀
      · rw [insert_eq_of_mem hsS₀, sub_self, abs_zero]
        have := (lamc_pos hd).le
        have := hStar_nonneg P.GS d v
        positivity
      · have hR_eq : (P.S.erase v) \ insert s S₀ = ((P.S.erase v) \ S₀).erase s := by
          ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
        rw [hR_eq]
        have hvs : P.GS.Adj v s := (P.GS.mem_neighborFinset v s).1 hs_mem
        have hsR : s ∈ (P.S.erase v) \ S₀ :=
          mem_sdiff.2 ⟨mem_erase.2 ⟨(P.GS.ne_of_adj hvs).symm, hvs.2.2⟩, hsS₀⟩
        have hwR : w ∈ (P.S.erase v) \ S₀ :=
          mem_sdiff.2 ⟨mem_erase.2 ⟨(P.GS.ne_of_adj hvw).symm, hvw.2.2⟩, hwS₀⟩
        rw [vac_erase_sub_eq_cov_div P.G (lamc_pos hd).le hsR hwR hsw]
        have hvp := vac_pos (G := P.G) (lamc_pos hd).le ((P.S.erase v) \ S₀) s
        have hvlo := inv_one_add_le_vac (G := P.G) (lamc_pos hd).le ((P.S.erase v) \ S₀) s
        have hcov := static_cov_le_hStar_S hd P hv S₀ hS₀ hvs hvw hsS₀ hwS₀ hsw
        rw [abs_div, abs_of_pos hvp, div_le_iff₀ hvp]
        have hnn : 0 ≤ lamc d ^ 2 * SCClkSib.hStar P.GS d v :=
          mul_nonneg (sq_nonneg _) (hStar_nonneg P.GS d v)
        have h1 : 1 ≤ (1 + lamc d) * vac P.G (lamc d) ((P.S.erase v) \ S₀) s := by
          rw [one_div] at hvlo
          have h1l : (0 : ℝ) < 1 + lamc d := by linarith [lamc_pos hd]
          have := mul_le_mul_of_nonneg_left hvlo h1l.le
          rwa [mul_inv_cancel₀ h1l.ne'] at this
        calc |SCClock.hcCov P.G (fun _ => lamc d) ((P.S.erase v) \ S₀) (SCClock.occ s) (SCClock.occ w)|
            ≤ lamc d ^ 2 * SCClkSib.hStar P.GS d v := hcov
          _ = 1 * (lamc d ^ 2 * SCClkSib.hStar P.GS d v) := (one_mul _).symm
          _ ≤ ((1 + lamc d) * vac P.G (lamc d) ((P.S.erase v) \ S₀) s) *
                (lamc d ^ 2 * SCClkSib.hStar P.GS d v) :=
              mul_le_mul_of_nonneg_right h1 hnn
          _ = (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v *
                vac P.G (lamc d) ((P.S.erase v) \ S₀) s := by ring
    have htri := abs_sub_le (vac P.G (lamc d) ((P.S.erase v) \ (insert s S₀ ∪ l.toFinset)) w)
      (vac P.G (lamc d) ((P.S.erase v) \ insert s S₀) w)
      (vac P.G (lamc d) ((P.S.erase v) \ S₀) w)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Elementary log Lipschitz bound on `[c, ∞)`: `|log a - log b| ≤ c⁻¹ |a - b|`. -/
lemma abs_log_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ c⁻¹ * |a - b| := by
  have h1 : ∀ {x y : ℝ}, c ≤ x → x ≤ y → Real.log y - Real.log x ≤ c⁻¹ * (y - x) := by
    intro x y hx hxy
    have hx0 : 0 < x := lt_of_lt_of_le hc hx
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    rw [← Real.log_div hy0.ne' hx0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have he : y / x - 1 = x⁻¹ * (y - x) := by field_simp
    rw [he] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hc hx) (sub_nonneg.2 hxy))
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (lt_of_lt_of_le hc ha) hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    exact h1 ha hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (lt_of_lt_of_le hc hb) hba)),
      abs_of_nonneg (sub_nonneg.2 hba)]
    exact h1 hb hba

/-- Product form of `seqVac`: `seqVac G lam S' l = ∏ k, vac(S' \ (l.take k), l[k])`. -/
lemma seqVac_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    ∀ (l : List V) (S' : Finset V),
      seqVac G lam S' l =
        ∏ k : Fin l.length, vac G lam (S' \ (l.take (k : ℕ)).toFinset) l[k]
  | [], S' => by simp [seqVac]
  | a :: l', S' => by
    rw [seqVac, seqVac_eq_prod G lam l' (S'.erase a)]
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    congr 1
    · simp
    · refine prod_congr rfl fun k _ => ?_
      have hset : S'.erase a \ (l'.take (k : ℕ)).toFinset =
          S' \ ((a :: l').take ((k : ℕ) + 1)).toFinset := by
        ext x
        simp only [List.take_succ_cons, List.toFinset_cons, mem_sdiff, mem_erase, mem_insert]
        tauto
      rw [hset]
      rfl

/-- **Ordered vacancy recursion at a full vertex** (`static.md:27–30`):
if `deg_{G[S]}(v) = d + 1` and `u ~ v` in `G[S]`, with forward children `w : Fin d → V`, then
`|x_{uv} - f((1/d) ∑_j x_{v, w_j})| ≤ cRec d * hStar(v)`. -/
lemma xEdge_rec_err (hd : 2 ≤ d) (P : DirectedProblem V d) {v u : V}
    (hdeg : P.GS.degree v = d + 1) (huv : P.GS.Adj u v)
    (w : Fin d → V) (hw_inj : Function.Injective w)
    (hw_eq : (P.GS.neighborFinset v).erase u = univ.image w) :
    |xEdge P u v - fMap d (((d : ℝ)⁻¹) * ∑ j : Fin d, xEdge P v (w j))| ≤
      cRec d * SCClkSib.hStar P.GS d v := by
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hvS : v ∈ P.S := huv.2.2
  have hv_mem : v ∈ P.S.erase u := mem_erase.2 ⟨(P.GS.ne_of_adj huv).symm, hvS⟩
  have hvw : ∀ j, P.GS.Adj v (w j) := fun j => by
    have : w j ∈ (P.GS.neighborFinset v).erase u := by rw [hw_eq]; exact mem_image_of_mem w (mem_univ j)
    exact (P.GS.mem_neighborFinset v _).1 (mem_of_mem_erase this)
  have hwu : ∀ j, w j ≠ u := fun j => by
    have : w j ∈ (P.GS.neighborFinset v).erase u := by rw [hw_eq]; exact mem_image_of_mem w (mem_univ j)
    exact (mem_erase.1 this).1
  set l : List V := List.ofFn w
  have hlen : l.length = d := List.length_ofFn
  have hnb : ∀ z ∈ (P.S.erase u).erase v, z ∈ l ↔ P.G.Adj v z := by
    intro z hz
    rw [mem_erase, mem_erase] at hz
    have hmem : z ∈ l ↔ z ∈ univ.image w := by
      simp only [l, List.mem_ofFn, mem_image, mem_univ, true_and]
    rw [hmem, ← hw_eq, mem_erase, P.GS.mem_neighborFinset]
    exact ⟨fun h => h.2.1, fun h => ⟨hz.2.1, h, hvS, hz.2.2⟩⟩
  have hrec := inv_vac_eq (G := P.G) hl.le hv_mem l hnb
  set Tj : Fin d → Finset V := fun j =>
    (P.S.erase v) \ (∅ ∪ (u :: l.take (j : ℕ)).toFinset)
  have hseq_eq : seqVac P.G (lamc d) ((P.S.erase u).erase v) l =
      ∏ j : Fin d, vac P.G (lamc d) (Tj j) (w j) := by
    rw [seqVac_eq_prod P.G (lamc d) l ((P.S.erase u).erase v)]
    refine Finset.prod_bij (fun k _ => ⟨(k : ℕ), by omega⟩) (fun _ _ => mem_univ _)
      (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨(j : ℕ), by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun k _ => ?_)
    have hset : (P.S.erase u).erase v \ (l.take (k : ℕ)).toFinset = Tj ⟨(k : ℕ), by omega⟩ := by
      ext x
      simp only [Tj, empty_union, List.toFinset_cons, mem_sdiff, mem_erase, mem_insert]
      tauto
    have hget : l[k] = w ⟨(k : ℕ), by omega⟩ := by simp [l]
    rw [hset, hget]
  -- Define `xOrd j = log(vac(Tj j, w j) / q)` and `mOrd = (1/d) ∑ xOrd`
  set xOrd : Fin d → ℝ := fun j => Real.log (vac P.G (lamc d) (Tj j) (w j) / qd d)
  set mOrd : ℝ := (d : ℝ)⁻¹ * ∑ j : Fin d, xOrd j
  set m : ℝ := (d : ℝ)⁻¹ * ∑ j : Fin d, xEdge P v (w j)
  -- Exact identity: `xEdge P u v = fMap d mOrd`
  have hprod_eq : ∏ j : Fin d, vac P.G (lamc d) (Tj j) (w j) =
      qd d ^ d * Real.exp ((d : ℝ) * mOrd) := by
    have hdm : (d : ℝ) * mOrd = ∑ j : Fin d, xOrd j := by
      dsimp [mOrd]; field_simp
    rw [hdm, Real.exp_sum]
    have hfac : ∀ j : Fin d, vac P.G (lamc d) (Tj j) (w j) = qd d * Real.exp (xOrd j) := by
      intro j
      dsimp [xOrd]
      rw [Real.exp_log (div_pos (vac_pos hl.le _ _) hq)]
      field_simp
    calc ∏ j : Fin d, vac P.G (lamc d) (Tj j) (w j)
        = ∏ j : Fin d, (qd d * Real.exp (xOrd j)) := prod_congr rfl fun j _ => hfac j
      _ = (∏ _j : Fin d, qd d) * ∏ j : Fin d, Real.exp (xOrd j) := prod_mul_distrib
      _ = qd d ^ d * ∏ j : Fin d, Real.exp (xOrd j) := by simp
  have hx_eq_f : xEdge P u v = fMap d mOrd := by
    have hvp : 0 < vac P.G (lamc d) (P.S.erase u) v := vac_pos hl.le _ _
    have hq_mul : qd d * (lamc d * qd d ^ d) = AH.pd d := by
      rw [lamc_mul_qd_pow hd]
      unfold qd AH.pd
      have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hinv : qd d / vac P.G (lamc d) (P.S.erase u) v =
        qd d + AH.pd d * Real.exp ((d : ℝ) * mOrd) := by
      rw [hseq_eq, hprod_eq] at hrec
      calc qd d / vac P.G (lamc d) (P.S.erase u) v
          = qd d * (1 / vac P.G (lamc d) (P.S.erase u) v) := by ring
        _ = qd d * (1 + lamc d * (qd d ^ d * Real.exp ((d : ℝ) * mOrd))) := by rw [hrec]
        _ = qd d + (qd d * (lamc d * qd d ^ d)) * Real.exp ((d : ℝ) * mOrd) := by ring
        _ = qd d + AH.pd d * Real.exp ((d : ℝ) * mOrd) := by rw [hq_mul]
    unfold xEdge fMap
    rw [← hinv, ← Real.log_inv, inv_div]
  -- Bound `|xOrd j - xEdge P v (w j)| ≤ d * (1 + λ)^2 * λ^2 * hStar(v)`
  have hterm : ∀ j : Fin d,
      |xOrd j - xEdge P v (w j)| ≤ (d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
    intro j
    have hmem_del : ∀ s ∈ u :: l.take (j : ℕ), s ∈ P.GS.neighborFinset v ∧ s ≠ w j := by
      intro s hs
      rcases List.mem_cons.1 hs with hsu | hs'
      · rw [hsu]; exact ⟨(P.GS.mem_neighborFinset v u).2 huv.symm, (hwu j).symm⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hs'
        have hkj : k < (j : ℕ) := by
          have := List.length_take_le (j : ℕ) l; omega
        have hs_eq : s = w ⟨k, by omega⟩ := by
          rw [← hget, List.getElem_take]; simp [l]
        rw [hs_eq]
        refine ⟨(P.GS.mem_neighborFinset v _).2 (hvw _), fun h => ?_⟩
        have := hw_inj h
        have : k = (j : ℕ) := congrArg Fin.val this
        omega
    have herr := vac_sdiff_err hd P hvS (w j) (hvw j) (u :: l.take (j : ℕ)) ∅
      (empty_subset _) (notMem_empty _) hmem_del
    have hlen_del : ((u :: l.take (j : ℕ)).length : ℝ) ≤ d := by
      have : (u :: l.take (j : ℕ)).length ≤ d := by
        simp only [List.length_cons, List.length_take, hlen]
        have := j.isLt
        omega
      exact_mod_cast this
    have hnn_h : 0 ≤ (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (hStar_nonneg P.GS d v)
    have herr' : |vac P.G (lamc d) (Tj j) (w j) - vac P.G (lamc d) (P.S.erase v) (w j)| ≤
        (d : ℝ) * (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
      simpa only [Tj, sdiff_empty] using herr.trans (by
        have := mul_le_mul_of_nonneg_right hlen_del hnn_h
        linarith)
    have hsub : xOrd j - xEdge P v (w j) =
        Real.log (vac P.G (lamc d) (Tj j) (w j)) - Real.log (vac P.G (lamc d) (P.S.erase v) (w j)) := by
      dsimp [xOrd]; unfold xEdge
      rw [Real.log_div (vac_pos hl.le _ _).ne' hq.ne', Real.log_div (vac_pos hl.le _ _).ne' hq.ne']
      ring
    rw [hsub]
    have hcpos : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
    have hlog := abs_log_sub_le hcpos
      (inv_one_add_le_vac (G := P.G) hl.le (Tj j) (w j))
      (inv_one_add_le_vac (G := P.G) hl.le (P.S.erase v) (w j))
    rw [one_div, inv_inv] at hlog
    calc |Real.log (vac P.G (lamc d) (Tj j) (w j)) - Real.log (vac P.G (lamc d) (P.S.erase v) (w j))|
        ≤ (1 + lamc d) * |vac P.G (lamc d) (Tj j) (w j) - vac P.G (lamc d) (P.S.erase v) (w j)| := hlog
      _ ≤ (1 + lamc d) * ((d : ℝ) * (1 + lamc d) * lamc d ^ 2 * SCClkSib.hStar P.GS d v) :=
          mul_le_mul_of_nonneg_left herr' (by linarith)
      _ = (d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by ring
  have hm_err : |mOrd - m| ≤ (d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
    have he : mOrd - m = (d : ℝ)⁻¹ * ∑ j : Fin d, (xOrd j - xEdge P v (w j)) := by
      dsimp [mOrd, m]; rw [← mul_sub, sum_sub_distrib]
    rw [he, abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ j : Fin d, (xOrd j - xEdge P v (w j))|
        ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, |xOrd j - xEdge P v (w j)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 hd0.le)
      _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, ((d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hterm j) (inv_nonneg.2 hd0.le)
      _ = (d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  rw [hx_eq_f]
  calc |fMap d mOrd - fMap d m| ≤ (d : ℝ) * |mOrd - m| := fMap_lipschitz hd mOrd m
    _ ≤ (d : ℝ) * ((d : ℝ) * (1 + lamc d) ^ 2 * lamc d ^ 2 * SCClkSib.hStar P.GS d v) :=
        mul_le_mul_of_nonneg_left hm_err hd0.le
    _ = cRec d * SCClkSib.hStar P.GS d v := by unfold cRec; ring

/-- Extended `x_i` along the bare walk: retains `x_{v, u}` on a repeat, uses `0` on a missing
step or at `t = 0`, and stays frozen after the first bare failure (`static.md:34`). -/
def xVal (P : DirectedProblem V d) : Fn d
  | 0, _ => 0
  | t + 1, w =>
    match P.bareRun (Fin.tail w) with
    | none => xVal P t (Fin.tail w)
    | some bs =>
      match P.slots bs.cur bs.pred ((w 0).1 (w 0).2) with
      | none => 0
      | some u => if u ∈ P.S then xEdge P bs.cur u else 0

lemma xVal_mem (hd : 2 ≤ d) (P : DirectedProblem V d) :
    ∀ t (w : Word d t), xMin d ≤ xVal P t w ∧ xVal P t w ≤ xMax d
  | 0, _ => ⟨(xMin_neg hd).le, (xMax_pos hd).le⟩
  | t + 1, w => by
    simp only [xVal]
    cases P.bareRun (Fin.tail w) with
    | none => exact xVal_mem hd P t (Fin.tail w)
    | some bs =>
      dsimp only
      cases P.slots bs.cur bs.pred ((w 0).1 (w 0).2) with
      | none => exact ⟨(xMin_neg hd).le, (xMax_pos hd).le⟩
      | some u =>
        dsimp only
        split_ifs
        · exact xEdge_mem hd P bs.cur u
        · exact ⟨(xMin_neg hd).le, (xMax_pos hd).le⟩

lemma xVal_abs_le (hd : 2 ≤ d) (P : DirectedProblem V d) (t : ℕ) (w : Word d t) :
    |xVal P t w| ≤ xBound d := by
  obtain ⟨h1, h2⟩ := xVal_mem hd P t w
  rw [abs_le]
  unfold xBound
  exact ⟨by linarith [le_max_left (-xMin d) (xMax d)], h2.trans (le_max_right _ _)⟩

/-- On a bare-dead word, `xVal` is frozen under every extension. -/
lemma xVal_dead_ext (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (hw : ¬ P.bareLiveP t w)
    (ℓ : Letter d) : xVal P (t + 1) (ext w ℓ) = xVal P t w := by
  have hnone : P.bareRun w = none := by
    unfold DirectedProblem.bareLiveP at hw
    cases h : P.bareRun w with
    | none => rfl
    | some _ => rw [h] at hw; simp at hw
  simp [xVal, s1_ext_tail, hnone]

/-- On a bare-live word with `bs.pred = some u`, `xVal` equals `xEdge P u bs.cur`. -/
lemma xVal_live_eq (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V) (u : V),
      P.bareRun w = some bs → bs.pred = some u → xVal P t w = xEdge P u bs.cur
  | 0, w, bs, u, h, hp => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h; cases hp
  | t + 1, w, bs, u, h, hp => by
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    rw [hw, P.bareRun_ext] at h
    obtain ⟨bs0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    unfold DirectedProblem.bareStep at hs
    cases hslot : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
    | none => rw [hslot] at hs; simp at hs
    | some u' =>
      rw [hslot] at hs
      dsimp only at hs
      split_ifs at hs with hu'
      rw [Option.some.injEq] at hs
      subst hs
      simp only at hp
      cases hp
      simp [xVal, h0, hslot, hu'.1]

/-- At a full bare-live vertex, `xVal` at `ext w ℓ` equals `xEdge P bs.cur (w_child (ℓ.1 ℓ.2))`
whether the step succeeds or repeats! -/
lemma xVal_full_ext (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {bs : BareState V} {u : V}
    (hb : P.bareRun w = some bs) (hp : bs.pred = some u) (wch : Fin d → V)
    (hwslot : ∀ j, P.slots bs.cur (some u) j = some (wch j))
    (hwS : ∀ j, wch j ∈ P.S) (ℓ : Letter d) :
    xVal P (t + 1) (ext w ℓ) = xEdge P bs.cur (wch (ℓ.1 ℓ.2)) := by
  unfold xVal
  rw [s1_ext_tail, hb]
  dsimp only
  rw [hp]
  simp [ext, hwslot, hwS]

end EdgeRec

/-! ## §4. Scalar analysis of `f`, `b`, `b^{2-η}`, and `T` -/

section ScalarAnalysis

/-! ### Exponential Taylor bounds on `[-B, B]` -/

lemma exp_sub_one_abs_le {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |Real.exp x - 1| ≤ Real.exp B * |x| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hx0))]
    rcases eq_or_lt_of_le hx0 with rfl | hxp
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hxp
        Real.continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t)
      have he : Real.exp x - 1 = Real.exp c * x := by
        rw [Real.exp_zero, sub_zero] at hslope
        rw [eq_div_iff hxp.ne'] at hslope; linarith
      rw [he]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hc.2.le.trans hx)) hx0
  · rw [abs_of_nonpos hx0, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 hx0))]
    have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have h2 : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith

lemma exp_sub_one_sub_id_bounds {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ Real.exp B * x ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    let g : ℝ → ℝ := fun t => Real.exp t - 1 - t - Real.exp B * t ^ 2
    have hanti : AntitoneOn g (Set.Icc 0 B) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => Real.exp t - 1 - Real.exp B * (2 * t))
        (convex_Icc 0 B) (by fun_prop) (fun t _ => ?_) (fun t ht => ?_)
      · have h1 := (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub
          ((hasDerivAt_pow 2 t).const_mul (Real.exp B))
        have h2 : Real.exp t - 1 - Real.exp B * (2 * t) =
            Real.exp t - 1 - Real.exp B * ((2 : ℕ) * t ^ (2 - 1)) := by norm_num
        rw [h2]; exact h1.hasDerivWithinAt
      · rw [interior_Icc] at ht
        have h1 : Real.exp t - 1 ≤ Real.exp B * t := by
          have := exp_sub_one_abs_le hB (by rw [abs_of_nonneg ht.1.le]; exact ht.2.le)
          rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ht.1.le)), abs_of_nonneg ht.1.le] at this
          exact this
        have : 0 ≤ Real.exp B * t := mul_nonneg (Real.exp_pos B).le ht.1.le
        linarith
    have := hanti ⟨le_rfl, hB⟩ ⟨hx0, hx⟩ hx0
    dsimp [g] at this
    simp only [Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at this
    linarith
  · rw [abs_of_nonpos hx0] at hx
    let g : ℝ → ℝ := fun t => Real.exp t - 1 - t - t ^ 2
    have hmono : MonotoneOn g (Set.Iic 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp t - 1 - 2 * t)
        (convex_Iic 0) (by fun_prop) (fun t _ => ?_) (fun t ht => ?_)
      · have h1 := (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub (hasDerivAt_pow 2 t)
        have h2 : Real.exp t - 1 - 2 * t = Real.exp t - 1 - (2 : ℕ) * t ^ (2 - 1) := by norm_num
        rw [h2]; exact h1.hasDerivWithinAt
      · rw [interior_Iic] at ht
        have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        linarith [ht.out]
    have hle : g x ≤ g 0 := hmono hx0 (Set.mem_Iic.2 le_rfl) hx0
    dsimp [g] at hle
    simp only [Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hle
    have h1e : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith [sq_nonneg x]

/-! ### Derivatives and convexity of `-f` and `b` -/

lemma hasDerivAt_neg_fMap {d : ℕ} (hd : 2 ≤ d) (z : ℝ) :
    HasDerivAt (fun t => -fMap d t)
      (Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z))) z := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : HasDerivAt (fun t => (d : ℝ) * t) (d : ℝ) z := by
    simpa using (hasDerivAt_id z).const_mul (d : ℝ)
  have h2 : HasDerivAt (fun t => qd d + AH.pd d * Real.exp ((d : ℝ) * t))
      (Real.exp ((d : ℝ) * z)) z := by
    have := ((Real.hasDerivAt_exp ((d : ℝ) * z)).comp z h1).const_mul (AH.pd d)
    have he : AH.pd d * (Real.exp ((d : ℝ) * z) * (d : ℝ)) = Real.exp ((d : ℝ) * z) := by
      unfold AH.pd; field_simp
    rw [he] at this
    simpa using this.const_add (qd d)
  have hlog := h2.log (fMap_arg_pos hd z).ne'
  simpa [fMap] using hlog

lemma neg_fMap_deriv_ge_one {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) := by
  have harg := fMap_arg_pos hd z
  rw [one_le_div harg]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hexp : 1 ≤ Real.exp ((d : ℝ) * z) := Real.one_le_exp (mul_nonneg hd0 hz)
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  have hq0 := qd_pos hd
  nlinarith

lemma neg_fMap_deriv_mono {d : ℕ} (hd : 2 ≤ d) :
    Monotone (fun z => Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z))) := by
  intro z₁ z₂ hz
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq0 := qd_pos hd
  have hexp : Real.exp ((d : ℝ) * z₁) ≤ Real.exp ((d : ℝ) * z₂) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz hd0)
  rw [div_le_div_iff₀ (fMap_arg_pos hd z₁) (fMap_arg_pos hd z₂)]
  nlinarith

lemma neg_fMap_convex {d : ℕ} (hd : 2 ≤ d) : ConvexOn ℝ Set.univ (fun z => -fMap d z) := by
  have hdiff : Differentiable ℝ (fun z => -fMap d z) :=
    fun z => (hasDerivAt_neg_fMap hd z).differentiableAt
  have hderiv : deriv (fun z => -fMap d z) =
      fun z => Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) := by
    funext z; exact (hasDerivAt_neg_fMap hd z).deriv
  refine Monotone.convexOn_univ_of_deriv hdiff ?_
  rw [hderiv]; exact neg_fMap_deriv_mono hd

/-- The convex function `b(z) = max(-z, -f(z))` (`static.md:31`). -/
def bMap (d : ℕ) (z : ℝ) : ℝ := max (-z) (-fMap d z)

lemma neg_fMap_nonpos_of_nonpos {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : z ≤ 0) : -fMap d z ≤ 0 := by
  have h := (fMap_antitone_and_lip hd hz).1
  rw [fMap_zero hd] at h; linarith

lemma neg_fMap_nonneg_of_nonneg {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ -fMap d z := by
  have h := (fMap_antitone_and_lip hd hz).1
  rw [fMap_zero hd] at h; linarith

lemma bMap_eq_neg_of_nonpos {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : z ≤ 0) : bMap d z = -z := by
  unfold bMap
  exact max_eq_left (le_trans (neg_fMap_nonpos_of_nonpos hd hz) (by linarith))

lemma bMap_eq_neg_fMap_of_nonneg {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    bMap d z = -fMap d z := by
  unfold bMap
  exact max_eq_right (le_trans (by linarith) (neg_fMap_nonneg_of_nonneg hd hz))

lemma bMap_nonneg {d : ℕ} (hd : 2 ≤ d) (z : ℝ) : 0 ≤ bMap d z := by
  rcases le_total z 0 with h | h
  · rw [bMap_eq_neg_of_nonpos hd h]; linarith
  · rw [bMap_eq_neg_fMap_of_nonneg hd h]; exact neg_fMap_nonneg_of_nonneg hd h

lemma bMap_zero {d : ℕ} (hd : 2 ≤ d) : bMap d 0 = 0 := by
  rw [bMap_eq_neg_of_nonpos hd le_rfl]; norm_num

lemma bMap_le_d_mul_abs {d : ℕ} (hd : 2 ≤ d) (z : ℝ) : bMap d z ≤ (d : ℝ) * |z| := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  unfold bMap
  refine max_le ?_ ?_
  · calc -z ≤ |z| := neg_le_abs z
      _ ≤ (d : ℝ) * |z| := by nlinarith [abs_nonneg z]
  · have h := fMap_lipschitz hd z 0
    rw [fMap_zero hd, sub_zero, sub_zero] at h
    exact (neg_le_abs _).trans h

lemma bMap_le_bound {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : |z| ≤ xBound d) :
    bMap d z ≤ (d : ℝ) * xBound d :=
  (bMap_le_d_mul_abs hd z).trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg d))

lemma bMap_lipschitz {d : ℕ} (hd : 2 ≤ d) (z₁ z₂ : ℝ) :
    |bMap d z₁ - bMap d z₂| ≤ (d : ℝ) * |z₁ - z₂| := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h1 : |-z₁ - -z₂| ≤ (d : ℝ) * |z₁ - z₂| := by
    have : |-z₁ - -z₂| = |z₁ - z₂| := by rw [show -z₁ - -z₂ = -(z₁ - z₂) by ring, abs_neg]
    rw [this]; nlinarith [abs_nonneg (z₁ - z₂)]
  have h2 : |-fMap d z₁ - -fMap d z₂| ≤ (d : ℝ) * |z₁ - z₂| := by
    have : |-fMap d z₁ - -fMap d z₂| = |fMap d z₁ - fMap d z₂| := by
      rw [show -fMap d z₁ - -fMap d z₂ = -(fMap d z₁ - fMap d z₂) by ring, abs_neg]
    rw [this]; exact fMap_lipschitz hd z₁ z₂
  unfold bMap
  rw [abs_le]
  rw [abs_le] at h1 h2
  constructor
  · have : max (-z₂) (-fMap d z₂) ≤ max (-z₁) (-fMap d z₁) + (d : ℝ) * |z₁ - z₂| :=
      max_le (by linarith [le_max_left (-z₁) (-fMap d z₁)])
        (by linarith [le_max_right (-z₁) (-fMap d z₁)])
    linarith
  · have : max (-z₁) (-fMap d z₁) ≤ max (-z₂) (-fMap d z₂) + (d : ℝ) * |z₁ - z₂| :=
      max_le (by linarith [le_max_left (-z₂) (-fMap d z₂)])
        (by linarith [le_max_right (-z₂) (-fMap d z₂)])
    linarith

lemma bMap_avg_le {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) :
    bMap d ((d : ℝ)⁻¹ * ∑ j : Fin d, x j) ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, bMap d (x j) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold bMap
  refine max_le ?_ ?_
  · rw [← mul_neg, ← sum_neg_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_max_left _ _) (inv_nonneg.2 hd0.le)
  · have hj := (neg_fMap_convex hd).map_sum_le (t := (univ : Finset (Fin d)))
      (w := fun _ => (d : ℝ)⁻¹) (p := x) (fun _ _ => inv_nonneg.2 hd0.le)
      (by simp [hd0.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← mul_sum] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_max_right _ _)
      (inv_nonneg.2 hd0.le))

/-! ### Cubic loss `b(f(z)) ≤ b(z) - c |z|³` for `z ∈ [xMin, 0]` -/

lemma poly_one_sub_pow_eq (d : ℕ) (s : ℝ) :
    1 - ((d : ℝ) + 1) * s ^ d + (d : ℝ) * s ^ (d + 1) =
      (1 - s) ^ 2 * ∑ k ∈ range d, ((k : ℝ) + 1) * s ^ k := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih]
    push_cast
    ring

lemma poly_one_sub_pow_ge {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) :
    (1 - s) ^ 2 ≤ 1 - ((d : ℝ) + 1) * s ^ d + (d : ℝ) * s ^ (d + 1) := by
  rw [poly_one_sub_pow_eq]
  have h1 : (1 : ℝ) ≤ ∑ k ∈ range d, ((k : ℝ) + 1) * s ^ k := by
    have := single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) * s ^ k)
      (fun k _ => by positivity) (mem_range.2 (by omega : 0 < d))
    simpa using this
  nlinarith [sq_nonneg (1 - s)]

/-- Helper function `φ(s) = d log(q + p s^d) - log(p s) + log(1 - q s)` satisfies
`φ(s) ≥ q (1 - s)³ / 3` on `(0, 1]`. -/
lemma phi_ge_cubic {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    qd d / 3 * (1 - s) ^ 3 ≤
      (d : ℝ) * Real.log (qd d + AH.pd d * s ^ d) - Real.log (AH.pd d * s) +
        Real.log (1 - qd d * s) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq0 := qd_pos hd
  have hq1 := qd_lt_one hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  let g : ℝ → ℝ := fun t =>
    (d : ℝ) * Real.log (qd d + AH.pd d * t ^ d) - Real.log (AH.pd d * t) +
      Real.log (1 - qd d * t) - qd d / 3 * (1 - t) ^ 3
  have harg1 : ∀ t ∈ Set.Icc s 1, 0 < qd d + AH.pd d * t ^ d := fun t ht => by
    have : 0 < t := lt_of_lt_of_le hs0 ht.1
    positivity
  have harg2 : ∀ t ∈ Set.Icc s 1, 0 < AH.pd d * t := fun t ht =>
    mul_pos hp0 (lt_of_lt_of_le hs0 ht.1)
  have harg3 : ∀ t ∈ Set.Icc s 1, 0 < 1 - qd d * t := fun t ht => by nlinarith [ht.2]
  have hcont : ContinuousOn g (Set.Icc s 1) := by
    refine (((ContinuousOn.mul continuousOn_const
      ((ContinuousOn.add continuousOn_const
        (ContinuousOn.mul continuousOn_const (continuousOn_pow d))).log
          (fun t ht => (harg1 t ht).ne'))).sub
      ((ContinuousOn.mul continuousOn_const continuousOn_id).log
        (fun t ht => (harg2 t ht).ne'))).add
      ((ContinuousOn.sub continuousOn_const
        (ContinuousOn.mul continuousOn_const continuousOn_id)).log
          (fun t ht => (harg3 t ht).ne'))).sub
      (ContinuousOn.mul continuousOn_const
        ((ContinuousOn.sub continuousOn_const continuousOn_id).pow 3))
  have hderiv : ∀ t ∈ interior (Set.Icc s 1),
      HasDerivWithinAt g
        ((d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t - qd d / (1 - qd d * t) +
          qd d * (1 - t) ^ 2) (interior (Set.Icc s 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have htI : t ∈ Set.Icc s 1 := ⟨ht.1.le, ht.2.le⟩
    have ht0 : 0 < t := lt_of_lt_of_le hs0 ht.1.le
    have h1 : HasDerivAt (fun x => qd d + AH.pd d * x ^ d) (t ^ (d - 1)) t := by
      have := ((hasDerivAt_pow d t).const_mul (AH.pd d)).const_add (qd d)
      have he : AH.pd d * ((d : ℝ) * t ^ (d - 1)) = t ^ (d - 1) := by
        unfold AH.pd; field_simp
      rw [he] at this; exact this
    have h1' := (h1.log (harg1 t htI).ne').const_mul (d : ℝ)
    have h2 : HasDerivAt (fun x => AH.pd d * x) (AH.pd d) t := by
      simpa using (hasDerivAt_id t).const_mul (AH.pd d)
    have h2' : HasDerivAt (fun x => Real.log (AH.pd d * x)) (1 / t) t := by
      have := h2.log (harg2 t htI).ne'
      have he : AH.pd d / (AH.pd d * t) = 1 / t := by field_simp
      rwa [he] at this
    have h3 : HasDerivAt (fun x => 1 - qd d * x) (-qd d) t := by
      have := ((hasDerivAt_id t).const_mul (qd d)).const_sub 1
      simpa using this
    have h3' := h3.log (harg3 t htI).ne'
    have h4 : HasDerivAt (fun x => qd d / 3 * (1 - x) ^ 3) (-qd d * (1 - t) ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (1 - t)).comp t ha
      have hc := hb.const_mul (qd d / 3)
      have he : qd d / 3 * (3 * (1 - t) ^ 2 * -1) = -qd d * (1 - t) ^ 2 := by ring
      rwa [he] at hc
    have hall := ((h1'.sub h2').add h3').sub h4
    have he : (d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t +
        -qd d / (1 - qd d * t) - -qd d * (1 - t) ^ 2 =
        (d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t - qd d / (1 - qd d * t) +
          qd d * (1 - t) ^ 2 := by ring
    rw [he] at hall
    exact hall.hasDerivWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Icc s 1),
      (d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t - qd d / (1 - qd d * t) +
        qd d * (1 - t) ^ 2 ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have htI : t ∈ Set.Icc s 1 := ⟨ht.1.le, ht.2.le⟩
    have ht0 : 0 < t := lt_of_lt_of_le hs0 ht.1.le
    have ha1 := harg1 t htI
    have ha3 := harg3 t htI
    have hden_pos : 0 < t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d) := by positivity
    have hden_le : t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d) ≤ 1 := by
      have htd : t ^ d ≤ 1 := pow_le_one₀ ht0.le ht.2.le
      have ha1_le : qd d + AH.pd d * t ^ d ≤ 1 := by nlinarith
      have ha3_le : 1 - qd d * t ≤ 1 := by nlinarith
      have h12 : t * (1 - qd d * t) ≤ 1 := by nlinarith [ht.2]
      nlinarith
    have hpow_t : t * t ^ (d - 1) = t ^ d := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hcomb : (d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t - qd d / (1 - qd d * t) =
        -(qd d * (1 - ((d : ℝ) + 1) * t ^ d + (d : ℝ) * t ^ (d + 1))) /
          (t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d)) := by
      rw [eq_div_iff hden_pos.ne']
      have he1 : ((d : ℝ) * (t ^ (d - 1) / (qd d + AH.pd d * t ^ d)) - 1 / t -
          qd d / (1 - qd d * t)) * (t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d)) =
          (d : ℝ) * (t * t ^ (d - 1)) * (1 - qd d * t) - (qd d + AH.pd d * t ^ d) := by
        field_simp; ring
      rw [he1, hpow_t, pow_succ]
      unfold qd AH.pd
      field_simp; ring
    rw [hcomb]
    have hpoly := poly_one_sub_pow_ge (d := d) (by omega) ht0.le
    have hnum_ge : qd d * (1 - t) ^ 2 ≤ qd d * (1 - ((d : ℝ) + 1) * t ^ d + (d : ℝ) * t ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left hpoly hq0.le
    have hdiv_ge : qd d * (1 - t) ^ 2 ≤
        qd d * (1 - ((d : ℝ) + 1) * t ^ d + (d : ℝ) * t ^ (d + 1)) /
          (t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d)) := by
      rw [le_div_iff₀ hden_pos]
      have : qd d * (1 - t) ^ 2 * (t * (1 - qd d * t) * (qd d + AH.pd d * t ^ d)) ≤
          qd d * (1 - t) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg hq0.le (sq_nonneg _))
      linarith
    rw [neg_div]; linarith
  have hanti : AntitoneOn g (Set.Icc s 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s 1) hcont hderiv hnonpos
  have hge := hanti ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
  have hg1 : g 1 = 0 := by
    dsimp [g]
    have h1q : 1 - qd d * 1 = AH.pd d := by linarith
    have hqp : qd d + AH.pd d * (1 : ℝ) ^ d = 1 := by simp [add_comm (qd d), hpq]
    rw [hqp, h1q, mul_one, Real.log_one, mul_zero, zero_sub, sub_self]
    ring
  rw [hg1] at hge
  dsimp [g] at hge
  linarith

lemma bMap_fMap_le_with_loss {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : z ≤ 0) :
    bMap d (fMap d z) + AH.pd d * qd d / 6 * (1 - Real.exp z) ^ 3 ≤ bMap d z := by
  have hq0 := qd_pos hd
  have hq1 := qd_lt_one hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  set s := Real.exp z
  have hs0 : 0 < s := Real.exp_pos z
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.2 hz
  have hsd : s ^ d = Real.exp ((d : ℝ) * z) := by
    dsimp [s]; rw [← Real.exp_nat_mul]
  have hf_nonneg : 0 ≤ fMap d z := by
    have := neg_fMap_nonpos_of_nonpos hd hz; linarith
  rw [bMap_eq_neg_fMap_of_nonneg hd hf_nonneg, bMap_eq_neg_of_nonpos hd hz]
  -- `-fMap d (fMap d z) = log(q + p * (q + p s^d)^{-d})`
  have harg : 0 < qd d + AH.pd d * s ^ d := by positivity
  have hexp_f : Real.exp ((d : ℝ) * fMap d z) = (qd d + AH.pd d * s ^ d) ^ (-(d : ℝ)) := by
    unfold fMap
    rw [← hsd]
    have he : (d : ℝ) * -Real.log (qd d + AH.pd d * s ^ d) =
        (-(d : ℝ)) * Real.log (qd d + AH.pd d * s ^ d) := by ring
    rw [he, Real.rpow_def_of_pos harg]; ring_nf
  have hexp_f' : (qd d + AH.pd d * s ^ d) ^ (-(d : ℝ)) = ((qd d + AH.pd d * s ^ d) ^ d)⁻¹ := by
    rw [Real.rpow_neg harg.le, Real.rpow_natCast]
  set H := s * (qd d + AH.pd d * ((qd d + AH.pd d * s ^ d) ^ d)⁻¹)
  have hHpos : 0 < H := by positivity
  have hdiff : -fMap d (fMap d z) - (-z) = Real.log H := by
    have hout : -fMap d (fMap d z) = Real.log (qd d + AH.pd d * Real.exp ((d : ℝ) * fMap d z)) := by
      unfold fMap; rw [neg_neg]
    rw [hout, hexp_f, hexp_f']
    have hlog_s : Real.log s = z := Real.log_exp z
    rw [Real.log_mul hs0.ne' (by positivity), hlog_s]
    ring
  -- Show `H ≤ exp(- p q / 6 * (1 - s)^3)` via `phi_ge_cubic`
  set phi := (d : ℝ) * Real.log (qd d + AH.pd d * s ^ d) - Real.log (AH.pd d * s) +
    Real.log (1 - qd d * s)
  have hphi := phi_ge_cubic hd hs0 hs1
  have h1qs : AH.pd d ≤ 1 - qd d * s := by nlinarith
  have h1qs_pos : 0 < 1 - qd d * s := lt_of_lt_of_le hp0 h1qs
  have hephi : Real.exp (-phi) =
      AH.pd d * s / ((qd d + AH.pd d * s ^ d) ^ d * (1 - qd d * s)) := by
    have h1 : Real.exp (-phi) =
        Real.exp (Real.log (AH.pd d * s)) /
          (Real.exp ((d : ℝ) * Real.log (qd d + AH.pd d * s ^ d)) *
            Real.exp (Real.log (1 - qd d * s))) := by
      dsimp [phi]
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    rw [h1, Real.exp_log (mul_pos hp0 hs0), Real.exp_log h1qs_pos]
    have hpow : Real.exp ((d : ℝ) * Real.log (qd d + AH.pd d * s ^ d)) =
        (qd d + AH.pd d * s ^ d) ^ d := by
      rw [← Real.rpow_natCast (qd d + AH.pd d * s ^ d) d, Real.rpow_def_of_pos harg, mul_comm]
    rw [hpow]
  have hH_eq : H = 1 - (1 - qd d * s) * (1 - Real.exp (-phi)) := by
    have hne1 : (qd d + AH.pd d * s ^ d) ^ d ≠ 0 := (pow_pos harg d).ne'
    have hne2 : 1 - qd d * s ≠ 0 := h1qs_pos.ne'
    have hmul : (1 - qd d * s) * Real.exp (-phi) =
        AH.pd d * s * ((qd d + AH.pd d * s ^ d) ^ d)⁻¹ := by
      rw [hephi, div_eq_mul_inv, mul_inv]
      field_simp [hne1, hne2]
    dsimp [H]
    rw [mul_sub, mul_one, hmul]
    ring
  set y := qd d / 3 * (1 - s) ^ 3
  have hy0 : 0 ≤ y := mul_nonneg (div_nonneg hq0.le (by norm_num)) (pow_nonneg (sub_nonneg.2 hs1) 3)
  have hy1 : y ≤ 1 := by
    have h1s : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.2 hs1) (by linarith)
    dsimp [y]; nlinarith
  have h1me : y / 2 ≤ 1 - Real.exp (-phi) := by
    have h1 : Real.exp (-phi) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
    have h3 : y / 2 ≤ 1 - (1 + y)⁻¹ := by
      have : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
      rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hH_le : H ≤ Real.exp (-(AH.pd d * qd d / 6 * (1 - s) ^ 3)) := by
    have h1 : AH.pd d * qd d / 6 * (1 - s) ^ 3 ≤ (1 - qd d * s) * (1 - Real.exp (-phi)) := by
      have : AH.pd d * qd d / 6 * (1 - s) ^ 3 = AH.pd d * (y / 2) := by dsimp [y]; ring
      rw [this]
      exact mul_le_mul h1qs h1me (by positivity) h1qs_pos.le
    calc H = 1 - (1 - qd d * s) * (1 - Real.exp (-phi)) := hH_eq
      _ ≤ -(AH.pd d * qd d / 6 * (1 - s) ^ 3) + 1 := by linarith
      _ ≤ Real.exp (-(AH.pd d * qd d / 6 * (1 - s) ^ 3)) := Real.add_one_le_exp _
  have hlogH : Real.log H ≤ -(AH.pd d * qd d / 6 * (1 - s) ^ 3) := by
    calc Real.log H ≤ Real.log (Real.exp (-(AH.pd d * qd d / 6 * (1 - s) ^ 3))) :=
          Real.log_le_log hHpos hH_le
      _ = -(AH.pd d * qd d / 6 * (1 - s) ^ 3) := Real.log_exp _
  linarith

lemma bMap_fMap_le {d : ℕ} (hd : 2 ≤ d) (z : ℝ) : bMap d (fMap d z) ≤ bMap d z := by
  rcases le_total z 0 with hz | hz
  · have h := bMap_fMap_le_with_loss hd hz
    have h1 : 0 ≤ AH.pd d * qd d / 6 * (1 - Real.exp z) ^ 3 := by
      have hp : 0 ≤ AH.pd d := by unfold AH.pd; positivity
      have hq := (qd_pos hd).le
      have hs : 0 ≤ 1 - Real.exp z := sub_nonneg.2 (Real.exp_le_one_iff.2 hz)
      positivity
    linarith
  · have hf0 : fMap d z ≤ 0 := by have := neg_fMap_nonneg_of_nonneg hd hz; linarith
    rw [bMap_eq_neg_of_nonpos hd hf0, bMap_eq_neg_fMap_of_nonneg hd hz]

def cCube (d : ℕ) : ℝ := AH.pd d * qd d * Real.exp (3 * xMin d) / 6

lemma cCube_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cCube d := by
  unfold cCube
  have hp : 0 < AH.pd d := by unfold AH.pd; positivity
  have hq := qd_pos hd
  positivity

lemma bMap_fMap_cubic_loss {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz1 : xMin d ≤ z) (hz2 : z ≤ 0) :
    bMap d (fMap d z) + cCube d * (-z) ^ 3 ≤ bMap d z := by
  have h := bMap_fMap_le_with_loss hd hz2
  have h1 : Real.exp (xMin d) * (-z) ≤ 1 - Real.exp z := by
    have he : 1 - Real.exp z = Real.exp z * (Real.exp (-z) - 1) := by
      rw [mul_sub, ← Real.exp_add]; simp
    rw [he]
    have hge1 : -z ≤ Real.exp (-z) - 1 := by linarith [Real.add_one_le_exp (-z)]
    have hge2 : Real.exp (xMin d) ≤ Real.exp z := Real.exp_le_exp.2 hz1
    calc Real.exp (xMin d) * (-z) ≤ Real.exp z * (-z) :=
          mul_le_mul_of_nonneg_right hge2 (by linarith)
      _ ≤ Real.exp z * (Real.exp (-z) - 1) := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos z).le
  have hpow : Real.exp (3 * xMin d) * (-z) ^ 3 ≤ (1 - Real.exp z) ^ 3 := by
    have he : Real.exp (3 * xMin d) * (-z) ^ 3 = (Real.exp (xMin d) * (-z)) ^ 3 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [he]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) h1 3
  have hpq : 0 ≤ AH.pd d * qd d / 6 := by
    have : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    have := (qd_pos hd).le; positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hpq
  unfold cCube
  linarith

/-! ### Linear lower bound and quadratic deviation of `f(m) + m` -/

def cFlin (d : ℕ) : ℝ := min (1 / (1 + xMax d)) (Real.exp ((d : ℝ) * xMin d))

lemma cFlin_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cFlin d := by
  unfold cFlin
  exact lt_min (div_pos one_pos (by linarith [xMax_pos hd])) (Real.exp_pos _)

lemma fMap_lower_linear {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz1 : xMin d ≤ z) (hz2 : z ≤ xMax d) :
    cFlin d * |z| ≤ |fMap d z| := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq0 := qd_pos hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  have hpd : AH.pd d * (d : ℝ) = 1 := by unfold AH.pd; field_simp
  rcases le_total 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0, abs_of_nonpos (by linarith [neg_fMap_nonneg_of_nonneg hd hz0])]
    have harg : 1 + z ≤ qd d + AH.pd d * Real.exp ((d : ℝ) * z) := by
      have he : 1 + (d : ℝ) * z ≤ Real.exp ((d : ℝ) * z) := by linarith [Real.add_one_le_exp ((d : ℝ) * z)]
      have := mul_le_mul_of_nonneg_left he hp0.le
      nlinarith
    have hlog : z / (1 + z) ≤ Real.log (1 + z) := by
      have h1z : 0 < 1 + z := by linarith
      have := Real.log_le_sub_one_of_pos (inv_pos.2 h1z)
      rw [Real.log_inv] at this
      have he : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
      linarith
    have hlog2 : Real.log (1 + z) ≤ -fMap d z := by
      unfold fMap; rw [neg_neg]
      exact Real.log_le_log (by linarith) harg
    have hfrac : 1 / (1 + xMax d) * z ≤ z / (1 + z) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith [xMax_pos hd]) (by linarith)]
      nlinarith
    calc cFlin d * z ≤ 1 / (1 + xMax d) * z := mul_le_mul_of_nonneg_right (min_le_left _ _) hz0
      _ ≤ -fMap d z := by linarith
  · rw [abs_of_nonpos hz0, abs_of_nonneg (by linarith [neg_fMap_nonpos_of_nonpos hd hz0])]
    have hlog : 1 - (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) ≤ fMap d z := by
      unfold fMap
      linarith [Real.log_le_sub_one_of_pos (fMap_arg_pos hd z)]
    have he1 : 1 - (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) =
        AH.pd d * Real.exp ((d : ℝ) * z) * (Real.exp (-((d : ℝ) * z)) - 1) := by
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]; simp; linarith
    have he2 : -((d : ℝ) * z) ≤ Real.exp (-((d : ℝ) * z)) - 1 := by
      linarith [Real.add_one_le_exp (-((d : ℝ) * z))]
    have he3 : Real.exp ((d : ℝ) * xMin d) ≤ Real.exp ((d : ℝ) * z) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz1 hd0.le)
    have hbound : Real.exp ((d : ℝ) * xMin d) * (-z) ≤
        AH.pd d * Real.exp ((d : ℝ) * z) * (Real.exp (-((d : ℝ) * z)) - 1) := by
      calc Real.exp ((d : ℝ) * xMin d) * (-z)
          = AH.pd d * Real.exp ((d : ℝ) * xMin d) * (-((d : ℝ) * z)) := by
            have : AH.pd d * (-((d : ℝ) * z)) = -z := by rw [mul_neg, ← mul_assoc, hpd]; ring
            calc Real.exp ((d : ℝ) * xMin d) * (-z)
                = Real.exp ((d : ℝ) * xMin d) * (AH.pd d * (-((d : ℝ) * z))) := by rw [this]
              _ = _ := by ring
        _ ≤ AH.pd d * Real.exp ((d : ℝ) * z) * (-((d : ℝ) * z)) := by
            have : 0 ≤ -((d : ℝ) * z) := by nlinarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he3 hp0.le) this
        _ ≤ AH.pd d * Real.exp ((d : ℝ) * z) * (Real.exp (-((d : ℝ) * z)) - 1) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
    calc cFlin d * -z ≤ Real.exp ((d : ℝ) * xMin d) * -z :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ ≤ fMap d z := by linarith

def cFsq (d : ℕ) : ℝ := Real.exp ((d : ℝ) * xBound d) * (d : ℝ) ^ 2

lemma cFsq_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cFsq d := by
  unfold cFsq
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma fMap_add_id_bounds {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : |z| ≤ xBound d) :
    0 ≤ -fMap d z - z ∧ -fMap d z - z ≤ cFsq d * z ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hq0 := qd_pos hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  have hlin : -qd d + AH.pd d * ((d : ℝ) - 1) = 0 := by unfold qd AH.pd; field_simp; ring
  set A := qd d * Real.exp (-z) + AH.pd d * Real.exp (((d : ℝ) - 1) * z)
  have hApos : 0 < A := by positivity
  have hlog : -fMap d z - z = Real.log A := by
    unfold fMap
    rw [neg_neg]
    have hlz : Real.log (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) - Real.log (Real.exp z) =
        Real.log ((qd d + AH.pd d * Real.exp ((d : ℝ) * z)) / Real.exp z) :=
      (Real.log_div (fMap_arg_pos hd z).ne' (Real.exp_pos z).ne').symm
    rw [Real.log_exp] at hlz
    rw [hlz]
    congr 1
    rw [add_div, mul_div_assoc, ← Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    have : (d : ℝ) * z - z = ((d : ℝ) - 1) * z := by ring
    rw [this]
  set B := (d : ℝ) * xBound d
  have hB0 : 0 ≤ B := mul_nonneg hd0.le (xBound_pos hd).le
  have hz1 : |-z| ≤ B := by
    rw [abs_neg]; calc |z| ≤ xBound d := hz
      _ ≤ (d : ℝ) * xBound d := by nlinarith [xBound_pos hd]
  have hz2 : |((d : ℝ) - 1) * z| ≤ B := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc ((d : ℝ) - 1) * |z| ≤ (d : ℝ) * |z| := by nlinarith [abs_nonneg z]
      _ ≤ (d : ℝ) * xBound d := mul_le_mul_of_nonneg_left hz hd0.le
  obtain ⟨h1a, h1b⟩ := exp_sub_one_sub_id_bounds hB0 hz1
  obtain ⟨h2a, h2b⟩ := exp_sub_one_sub_id_bounds hB0 hz2
  have hA_eq : A = 1 + qd d * (Real.exp (-z) - 1 - (-z)) +
      AH.pd d * (Real.exp (((d : ℝ) - 1) * z) - 1 - ((d : ℝ) - 1) * z) := by
    dsimp [A]
    have : 1 + qd d * (Real.exp (-z) - 1 - -z) +
        AH.pd d * (Real.exp (((d : ℝ) - 1) * z) - 1 - ((d : ℝ) - 1) * z) =
        qd d * Real.exp (-z) + AH.pd d * Real.exp (((d : ℝ) - 1) * z) +
          (1 - (AH.pd d + qd d)) - (-qd d + AH.pd d * ((d : ℝ) - 1)) * z := by ring
    rw [this, hpq, hlin]; ring
  have hA_ge : 1 ≤ A := by rw [hA_eq]; nlinarith
  have hA_le : A ≤ 1 + cFsq d * z ^ 2 := by
    rw [hA_eq]
    have hsq1 : (-z) ^ 2 ≤ (d : ℝ) ^ 2 * z ^ 2 := by nlinarith [sq_nonneg z]
    have hsq2 : (((d : ℝ) - 1) * z) ^ 2 ≤ (d : ℝ) ^ 2 * z ^ 2 := by
      have : ((d : ℝ) - 1) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg z)
    have ht1 : Real.exp (-z) - 1 - -z ≤ cFsq d * z ^ 2 :=
      h1b.trans (by unfold cFsq; dsimp [B]; nlinarith [Real.exp_pos B])
    have ht2 : Real.exp (((d : ℝ) - 1) * z) - 1 - ((d : ℝ) - 1) * z ≤ cFsq d * z ^ 2 :=
      h2b.trans (by unfold cFsq; dsimp [B]; nlinarith [Real.exp_pos B])
    have h1 := mul_le_mul_of_nonneg_left ht1 hq0.le
    have h2 := mul_le_mul_of_nonneg_left ht2 hp0.le
    nlinarith
  rw [hlog]
  exact ⟨Real.log_nonneg hA_ge, (Real.log_le_sub_one_of_pos hApos).trans (by linarith)⟩

/-! ### `psiMap(z) = b(z)^{2-η}` and its Jensen gap (`static.md:38`) -/

def psiMap (d : ℕ) (η z : ℝ) : ℝ := bMap d z ^ (2 - η)

lemma psiMap_nonneg {d : ℕ} (hd : 2 ≤ d) (η z : ℝ) : 0 ≤ psiMap d η z :=
  Real.rpow_nonneg (bMap_nonneg hd z) _

lemma psiMap_le_bound {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη1 : η < 1) {z : ℝ} (hz : |z| ≤ xBound d) :
    psiMap d η z ≤ ((d : ℝ) * xBound d) ^ (2 - η) :=
  Real.rpow_le_rpow (bMap_nonneg hd z) (bMap_le_bound hd hz) (by linarith)

/-- `b^α - a^α ≤ α B^{α-1} (b - a)` for `0 ≤ a ≤ b ≤ B` and `1 ≤ α`. -/
lemma rpow_sub_le_of_ge_one {a b B α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbB : b ≤ B) (hα : 1 ≤ α) :
    b ^ α - a ^ α ≤ α * B ^ (α - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ => t ^ α) (Set.Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by linarith))
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t :=
      fun t _ => Real.hasDerivAt_rpow_const (Or.inr hα)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ α)
      (fun t => α * t ^ (α - 1)) hlt hcont hderiv
    have he : b ^ α - a ^ α = α * c ^ (α - 1) * (b - a) := by
      rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope; linarith
    rw [he]
    have hc0 : 0 ≤ c := le_trans ha hc.1.le
    have hcB : c ≤ B := le_trans hc.2.le hbB
    have hpow : c ^ (α - 1) ≤ B ^ (α - 1) := Real.rpow_le_rpow hc0 hcB (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (sub_nonneg.2 hab)

lemma psiMap_lipschitz_on {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη1 : η < 1) {z₁ z₂ : ℝ}
    (hz1 : |z₁| ≤ xBound d) (hz2 : |z₂| ≤ xBound d) :
    |psiMap d η z₁ - psiMap d η z₂| ≤
      (2 - η) * ((d : ℝ) * xBound d) ^ (1 - η) * (d : ℝ) * |z₁ - z₂| := by
  have hα : 1 ≤ 2 - η := by linarith
  have hB1 := bMap_le_bound hd hz1
  have hB2 := bMap_le_bound hd hz2
  have h1 : |bMap d z₁ ^ (2 - η) - bMap d z₂ ^ (2 - η)| ≤
      (2 - η) * ((d : ℝ) * xBound d) ^ (1 - η) * |bMap d z₁ - bMap d z₂| := by
    have he : (2 - η) - 1 = 1 - η := by ring
    rcases le_total (bMap d z₁) (bMap d z₂) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (bMap_nonneg hd z₁) h (by linarith))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), ← he]
      exact rpow_sub_le_of_ge_one (bMap_nonneg hd z₁) h hB2 hα
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (bMap_nonneg hd z₂) h (by linarith))),
        abs_of_nonneg (sub_nonneg.2 h), ← he]
      exact rpow_sub_le_of_ge_one (bMap_nonneg hd z₂) h hB1 hα
  unfold psiMap
  calc |bMap d z₁ ^ (2 - η) - bMap d z₂ ^ (2 - η)|
      ≤ (2 - η) * ((d : ℝ) * xBound d) ^ (1 - η) * |bMap d z₁ - bMap d z₂| := h1
    _ ≤ (2 - η) * ((d : ℝ) * xBound d) ^ (1 - η) * ((d : ℝ) * |z₁ - z₂|) :=
        mul_le_mul_of_nonneg_left (bMap_lipschitz hd z₁ z₂) (by
          have : 0 ≤ (d : ℝ) * xBound d := mul_nonneg (Nat.cast_nonneg d) (xBound_pos hd).le
          exact mul_nonneg (by linarith) (Real.rpow_nonneg this _))
    _ = _ := by ring

/-- Derivative of `psiMap d η`. -/
def psiDeriv (d : ℕ) (η z : ℝ) : ℝ :=
  if z ≤ 0 then -((2 - η) * (-z) ^ (1 - η))
  else (2 - η) * (-fMap d z) ^ (1 - η) *
    (Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z)))

lemma hasDerivAt_psiMap {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (z : ℝ) :
    HasDerivAt (psiMap d η) (psiDeriv d η z) z := by
  have he : (2 - η) - 1 = 1 - η := by ring
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hloc : psiMap d η =ᶠ[nhds z] fun t => (-t) ^ (2 - η) := by
      filter_upwards [gt_mem_nhds hz] with t ht
      unfold psiMap; rw [bMap_eq_neg_of_nonpos hd ht.le]
    have h1 : HasDerivAt (fun t : ℝ => (-t) ^ (2 - η)) (-((2 - η) * (-z) ^ (1 - η))) z := by
      have ha : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
      have hb : HasDerivAt (fun t : ℝ => (-t) ^ (2 - η)) ((2 - η) * (-z) ^ (1 - η) * -1) z := by
        simpa [Function.comp_def, he] using
          (Real.hasDerivAt_rpow_const (x := -z) (p := 2 - η) (Or.inr (by linarith))).comp z ha
      convert hb using 1; ring
    have hd' := h1.congr_of_eventuallyEq hloc
    unfold psiDeriv; rw [if_pos hz.le]; exact hd'
  · -- At `z = 0`, `psiMap t = O(|t|^{2-η})`, so derivative is `0`
    unfold psiDeriv
    rw [if_pos le_rfl, neg_zero, Real.zero_rpow (by linarith), mul_zero, neg_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : psiMap d η 0 = 0 := by unfold psiMap; rw [bMap_zero hd, Real.zero_rpow (by linarith)]
    refine squeeze_zero_norm' (a := fun t : ℝ => (d : ℝ) ^ (2 - η) * |t| ^ (1 - η)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      rw [abs_of_nonneg (psiMap_nonneg hd η t)]
      have hb : psiMap d η t ≤ ((d : ℝ) * |t|) ^ (2 - η) :=
        Real.rpow_le_rpow (bMap_nonneg hd t) (bMap_le_d_mul_abs hd t) (by linarith)
      rw [Real.mul_rpow (Nat.cast_nonneg d) (abs_nonneg t)] at hb
      have hpow : |t|⁻¹ * |t| ^ (2 - η) = |t| ^ (1 - η) := by
        have htpos : 0 < |t| := abs_pos.2 ht0
        rw [← Real.rpow_neg_one, ← Real.rpow_add htpos]; congr 1; ring
      calc |t|⁻¹ * psiMap d η t ≤ |t|⁻¹ * ((d : ℝ) ^ (2 - η) * |t| ^ (2 - η)) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (abs_nonneg t))
        _ = (d : ℝ) ^ (2 - η) * (|t|⁻¹ * |t| ^ (2 - η)) := by ring
        _ = (d : ℝ) ^ (2 - η) * |t| ^ (1 - η) := by rw [hpow]
    · have htend : Filter.Tendsto (fun t : ℝ => (d : ℝ) ^ (2 - η) * |t| ^ (1 - η)) (nhdsWithin 0 {0}ᶜ)
          (nhds ((d : ℝ) ^ (2 - η) * (0 : ℝ) ^ (1 - η))) := by
        refine Filter.Tendsto.const_mul _ ?_
        have hcont : Continuous (fun t : ℝ => |t| ^ (1 - η)) :=
          Continuous.rpow_const continuous_abs (fun _ => Or.inr (by linarith))
        have h0' : Filter.Tendsto (fun t : ℝ => |t| ^ (1 - η)) (nhdsWithin 0 {0}ᶜ)
            (nhds (|(0 : ℝ)| ^ (1 - η))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0'
      simpa [Real.zero_rpow (by linarith : (1 - η) ≠ 0)] using htend
  · have hloc : psiMap d η =ᶠ[nhds z] fun t => (-fMap d t) ^ (2 - η) := by
      filter_upwards [lt_mem_nhds hz] with t ht
      unfold psiMap; rw [bMap_eq_neg_fMap_of_nonneg hd ht.le]
    have h1 := (Real.hasDerivAt_rpow_const (x := -fMap d z) (p := 2 - η)
      (Or.inr (by linarith))).comp z (hasDerivAt_neg_fMap hd z)
    rw [he] at h1
    have hd' := h1.congr_of_eventuallyEq hloc
    unfold psiDeriv; rw [if_neg (not_le.2 hz)]; exact hd'

lemma continuous_psiDeriv {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη1 : η < 1) :
    Continuous (psiDeriv d η) := by
  have hc1 : Continuous (fun z : ℝ => -((2 - η) * (-z) ^ (1 - η))) :=
    (Continuous.mul continuous_const
      (Continuous.rpow_const continuous_neg (fun _ => Or.inr (by linarith)))).neg
  have hc2 : Continuous (fun z : ℝ => (2 - η) * (-fMap d z) ^ (1 - η) *
      (Real.exp ((d : ℝ) * z) / (qd d + AH.pd d * Real.exp ((d : ℝ) * z)))) := by
    have hf : Continuous (fun z => -fMap d z) := by
      have heq : (fun z => -fMap d z) = fun z => Real.log (qd d + AH.pd d * Real.exp ((d : ℝ) * z)) := by
        funext z; unfold fMap; rw [neg_neg]
      rw [heq]
      exact Continuous.log (Continuous.add continuous_const
        (Continuous.mul continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
        (fun z => (fMap_arg_pos hd z).ne')
    refine Continuous.mul (Continuous.mul continuous_const
      (hf.rpow_const (fun _ => Or.inr (by linarith)))) ?_
    exact Continuous.div (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      (Continuous.add continuous_const
        (Continuous.mul continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      (fun z => (fMap_arg_pos hd z).ne')
  have heq0 : -((2 - η) * (-(0 : ℝ)) ^ (1 - η)) =
      (2 - η) * (-fMap d 0) ^ (1 - η) *
        (Real.exp ((d : ℝ) * 0) / (qd d + AH.pd d * Real.exp ((d : ℝ) * 0))) := by
    rw [neg_zero, fMap_zero hd, neg_zero, Real.zero_rpow (by linarith)]; ring
  refine Continuous.if_le hc1 hc2 continuous_id continuous_const (fun z hz => by subst hz; exact heq0)

/-- Second-derivative quadratic lower bound for `psiMap d η` on `[-M, M]`. -/
lemma psiMap_quad_lower {d : ℕ} (hd : 2 ≤ d) {η M : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hM : 0 < M)
    {m x : ℝ} (hm : |m| ≤ M) (hx : |x| ≤ M) :
    psiMap d η m + psiDeriv d η m * (x - m) +
        (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) * (x - m) ^ 2 ≤
      psiMap d η x := by
  set κ := (2 - η) * (1 - η) * (d : ℝ) ^ (-η) * M ^ (-η)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  -- `psiDeriv d η t - κ * t` is monotone on `[-M, 0]` and on `[0, M]`, hence on `[-M, M]`
  let g : ℝ → ℝ := fun t => psiDeriv d η t - κ * t
  have hg_cont : Continuous g := (continuous_psiDeriv hd hη1).sub (continuous_const.mul continuous_id)
  have hmono_neg : MonotoneOn g (Set.Icc (-M) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => -((2 - η) * ((1 - η) * (-t) ^ (-η) * -1)) - κ)
      (convex_Icc (-M) 0) hg_cont.continuousOn (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      have hloc : psiDeriv d η =ᶠ[nhds t] fun s => -((2 - η) * (-s) ^ (1 - η)) := by
        filter_upwards [gt_mem_nhds ht.2] with s hs; unfold psiDeriv; rw [if_pos hs.le]
      have ha : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hb : HasDerivAt (fun s : ℝ => (-s) ^ (1 - η)) ((1 - η) * (-t) ^ (-η) * -1) t := by
        have he : (1 - η) - 1 = -η := by ring
        simpa [Function.comp_def, he] using
          (Real.hasDerivAt_rpow_const (x := -t) (p := 1 - η) (Or.inl (by linarith [ht.2]))).comp t ha
      have hc := (hb.const_mul (2 - η)).neg
      have hd1' := (hc.congr_of_eventuallyEq hloc).sub (by simpa using (hasDerivAt_id t).const_mul κ)
      exact hd1'.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h1 : -((2 - η) * ((1 - η) * (-t) ^ (-η) * -1)) - κ =
          (2 - η) * (1 - η) * ((-t) ^ (-η) - (d : ℝ) ^ (-η) * M ^ (-η)) := by dsimp [κ]; ring
      rw [h1]
      have hpow1 : M ^ (-η) ≤ (-t) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
      have hd_le : (d : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
      have hpow2 : (d : ℝ) ^ (-η) * M ^ (-η) ≤ M ^ (-η) := by
        nlinarith [Real.rpow_nonneg hM.le (-η)]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hmono_pos : MonotoneOn g (Set.Icc 0 M) := by
    let g'pos : ℝ → ℝ := fun t =>
      (2 - η) * ((1 - η) * (-fMap d t) ^ (-η) *
        (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t)))) *
        (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t))) +
      (2 - η) * (-fMap d t) ^ (1 - η) *
        (((d : ℝ) * Real.exp ((d : ℝ) * t) * (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) -
          Real.exp ((d : ℝ) * t) * Real.exp ((d : ℝ) * t)) /
            (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) ^ 2) - κ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g'pos) (convex_Icc 0 M) hg_cont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      have hloc : psiDeriv d η =ᶠ[nhds t] fun s =>
          (2 - η) * (-fMap d s) ^ (1 - η) *
            (Real.exp ((d : ℝ) * s) / (qd d + AH.pd d * Real.exp ((d : ℝ) * s))) := by
        filter_upwards [lt_mem_nhds ht.1] with s hs; unfold psiDeriv; rw [if_neg (not_le.2 hs)]
      have hft_pos : 0 < -fMap d t := by
        have hexp : 1 < Real.exp ((d : ℝ) * t) := Real.one_lt_exp_iff.2 (mul_pos hd0 ht.1)
        have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
        have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
        unfold fMap; rw [neg_neg]
        exact Real.log_pos (by nlinarith)
      have hf1 := hasDerivAt_neg_fMap hd t
      have hf_pow : HasDerivAt (fun s => (-fMap d s) ^ (1 - η))
          ((1 - η) * (-fMap d t) ^ (-η) *
            (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t)))) t := by
        have he : (1 - η) - 1 = -η := by ring
        simpa [Function.comp_def, he] using
          (Real.hasDerivAt_rpow_const (x := -fMap d t) (p := 1 - η) (Or.inl hft_pos.ne')).comp t hf1
      have hnum : HasDerivAt (fun s => Real.exp ((d : ℝ) * s)) ((d : ℝ) * Real.exp ((d : ℝ) * t)) t := by
        have h1 : HasDerivAt (fun s => Real.exp ((d : ℝ) * s)) (Real.exp ((d : ℝ) * t) * (d : ℝ)) t := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_exp ((d : ℝ) * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (d : ℝ))
        convert h1 using 1; ring
      have hden : HasDerivAt (fun s => qd d + AH.pd d * Real.exp ((d : ℝ) * s))
          (Real.exp ((d : ℝ) * t)) t := by
        have := (hnum.const_mul (AH.pd d)).const_add (qd d)
        have he : AH.pd d * ((d : ℝ) * Real.exp ((d : ℝ) * t)) = Real.exp ((d : ℝ) * t) := by
          unfold AH.pd; field_simp
        rwa [he] at this
      have hfrac := hnum.div hden (fMap_arg_pos hd t).ne'
      have hprod := (hf_pow.const_mul (2 - η)).mul hfrac
      have hall := (hprod.congr_of_eventuallyEq hloc).sub (by simpa using (hasDerivAt_id t).const_mul κ)
      exact hall.hasDerivWithinAt
    · rw [interior_Icc] at ht
      dsimp [g'pos]
      have hft_pos : 0 < -fMap d t := by
        have hexp : 1 < Real.exp ((d : ℝ) * t) := Real.one_lt_exp_iff.2 (mul_pos hd0 ht.1)
        have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
        have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
        unfold fMap; rw [neg_neg]
        exact Real.log_pos (by nlinarith)
      have hft_le : -fMap d t ≤ (d : ℝ) * M := by
        have h := fMap_lipschitz hd t 0
        rw [fMap_zero hd, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at h
        calc -fMap d t ≤ |fMap d t| := neg_le_abs _
          _ ≤ (d : ℝ) * t := h
          _ ≤ (d : ℝ) * M := mul_le_mul_of_nonneg_left ht.2.le hd0.le
      have hpow_ge : (d : ℝ) ^ (-η) * M ^ (-η) ≤ (-fMap d t) ^ (-η) := by
        rw [← Real.mul_rpow hd0.le hM.le]
        exact Real.rpow_le_rpow_of_nonpos hft_pos hft_le (by linarith)
      have hfp_ge : 1 ≤ Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) :=
        neg_fMap_deriv_ge_one hd ht.1.le
      have hterm2_nn : 0 ≤ (2 - η) * (-fMap d t) ^ (1 - η) *
          (((d : ℝ) * Real.exp ((d : ℝ) * t) * (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) -
            Real.exp ((d : ℝ) * t) * Real.exp ((d : ℝ) * t)) /
              (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) ^ 2) := by
        have hnum_nn : 0 ≤ (d : ℝ) * Real.exp ((d : ℝ) * t) * (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) -
            Real.exp ((d : ℝ) * t) * Real.exp ((d : ℝ) * t) := by
          have hpd : (d : ℝ) * AH.pd d = 1 := by unfold AH.pd; field_simp
          have hq0 := qd_pos hd
          have : (d : ℝ) * Real.exp ((d : ℝ) * t) * (qd d + AH.pd d * Real.exp ((d : ℝ) * t)) -
              Real.exp ((d : ℝ) * t) * Real.exp ((d : ℝ) * t) =
              (d : ℝ) * qd d * Real.exp ((d : ℝ) * t) +
                ((d : ℝ) * AH.pd d - 1) * Real.exp ((d : ℝ) * t) ^ 2 := by ring
          rw [this, hpd, sub_self, zero_mul, add_zero]
          positivity
        refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hft_pos.le _))
          (div_nonneg hnum_nn (sq_nonneg _))
      have hterm1_ge : κ ≤ (2 - η) * ((1 - η) * (-fMap d t) ^ (-η) *
          (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t)))) *
          (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t))) := by
        have hsq : 1 ≤ (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t))) ^ 2 := by
          nlinarith
        have hbase : κ ≤ (2 - η) * (1 - η) * (-fMap d t) ^ (-η) := by
          dsimp [κ]; nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - η) (by linarith : 0 ≤ 1 - η)]
        have : (2 - η) * ((1 - η) * (-fMap d t) ^ (-η) *
            (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t)))) *
            (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t))) =
            ((2 - η) * (1 - η) * (-fMap d t) ^ (-η)) *
              (Real.exp ((d : ℝ) * t) / (qd d + AH.pd d * Real.exp ((d : ℝ) * t))) ^ 2 := by ring
        rw [this]
        have hnn : 0 ≤ (2 - η) * (1 - η) * (-fMap d t) ^ (-η) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hft_pos.le _)
        nlinarith
      linarith
  have hg_mono : MonotoneOn g (Set.Icc (-M) M) := by
    intro a ha b hb hab
    rcases le_total a 0 with ha0 | ha0
    · rcases le_total b 0 with hb0 | hb0
      · exact hmono_neg ⟨ha.1, ha0⟩ ⟨hb.1, hb0⟩ hab
      · exact (hmono_neg ⟨ha.1, ha0⟩ ⟨by linarith, le_rfl⟩ ha0).trans
          (hmono_pos ⟨le_rfl, hM.le⟩ ⟨hb0, hb.2⟩ hb0)
    · exact hmono_pos ⟨ha0, ha.2⟩ ⟨le_trans ha0 hab, hb.2⟩ hab
  -- Now let `h(t) = psiMap t - psiMap m - psiDeriv m * (t - m) - κ/2 * (t - m)^2`
  let h : ℝ → ℝ := fun t =>
    psiMap d η t - psiMap d η m - psiDeriv d η m * (t - m) - κ / 2 * (t - m) ^ 2
  have hh_deriv : ∀ t, HasDerivAt h (g t - g m) t := by
    intro t
    have h1 := hasDerivAt_psiMap hd hη0 hη1 t
    have h2 : HasDerivAt (fun s => psiDeriv d η m * (s - m)) (psiDeriv d η m) t := by
      simpa using ((hasDerivAt_id t).sub_const m).const_mul (psiDeriv d η m)
    have h3 : HasDerivAt (fun s => κ / 2 * (s - m) ^ 2) (κ * (t - m)) t := by
      have h3a : HasDerivAt (fun s => κ / 2 * (s - m) ^ 2) (κ / 2 * ((2 : ℕ) * (t - m) ^ 1 * 1)) t := by
        simpa [Function.comp_def] using
          ((hasDerivAt_pow 2 (t - m)).comp t ((hasDerivAt_id t).sub_const m)).const_mul (κ / 2)
      convert h3a using 1; push_cast; ring
    have hall : HasDerivAt h (psiDeriv d η t - psiDeriv d η m - κ * (t - m)) t :=
      ((h1.sub_const (psiMap d η m)).sub h2).sub h3
    convert hall using 1; dsimp [g]; ring
  have hmI : m ∈ Set.Icc (-M) M := abs_le.1 hm
  have hxI : x ∈ Set.Icc (-M) M := abs_le.1 hx
  have hh0 : h m = 0 := by dsimp [h]; ring
  have hge : 0 ≤ h x := by
    rcases le_total m x with hmx | hxm
    · have hmono : MonotoneOn h (Set.Icc m M) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m M)
          (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hh_deriv t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact sub_nonneg.2 (hg_mono hmI ⟨le_trans hmI.1 ht.1.le, ht.2.le⟩ ht.1.le))
      rw [← hh0]; exact hmono ⟨le_rfl, hmI.2⟩ ⟨hmx, hxI.2⟩ hmx
    · have hanti : AntitoneOn h (Set.Icc (-M) m) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-M) m)
          (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hh_deriv t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact sub_nonpos.2 (hg_mono ⟨ht.1.le, le_trans ht.2.le hmI.2⟩ hmI ht.2.le))
      rw [← hh0]; exact hanti ⟨hxI.1, hxm⟩ ⟨hmI.1, le_rfl⟩ hxm
  dsimp [h, κ] at hge
  linarith

lemma psiMap_jensen_gap {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (x : Fin d → ℝ) {M : ℝ} (hM : 0 < M) (hx : ∀ j, |x j| ≤ M) :
    (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) *
        ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - (d : ℝ)⁻¹ * ∑ i : Fin d, x i) ^ 2) ≤
      (d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (x j) -
        psiMap d η ((d : ℝ)⁻¹ * ∑ i : Fin d, x i) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set m := (d : ℝ)⁻¹ * ∑ i : Fin d, x i
  have hm : |m| ≤ M := by
    dsimp [m]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ i : Fin d, x i| ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, |x i| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 hd0.le)
      _ ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, M :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hx i) (inv_nonneg.2 hd0.le)
      _ = M := by simp [hd0.ne']
  have hsum : ∑ j : Fin d, (psiMap d η m + psiDeriv d η m * (x j - m) +
      (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) * (x j - m) ^ 2) ≤
      ∑ j : Fin d, psiMap d η (x j) :=
    sum_le_sum fun j _ => psiMap_quad_lower hd hη0 hη1 hM hm (hx j)
  have hlin0 : ∑ j : Fin d, (x j - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]; field_simp; ring
  have hL : (d : ℝ)⁻¹ * ∑ j : Fin d, (psiMap d η m + psiDeriv d η m * (x j - m) +
      (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) * (x j - m) ^ 2) =
      psiMap d η m + (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) *
        ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hlin0, mul_zero, add_zero,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hd0.le)
  rw [hL] at hmul
  linarith

/-! ### Properties of `Tpow η` (`T(z) = sgn(z)|z|^{1-η/2}`) and contraction -/

lemma Tpow_zero {η : ℝ} (hη1 : η < 1) : Tpow η 0 = 0 := by
  unfold Tpow; rw [if_pos le_rfl, Real.zero_rpow (by linarith)]

lemma Tpow_neg {η : ℝ} (hη1 : η < 1) (z : ℝ) : Tpow η (-z) = -Tpow η z := by
  unfold Tpow
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [if_pos (by linarith), if_neg (not_le.2 hz), neg_neg]
  · simp [Real.zero_rpow (by linarith : 1 - η / 2 ≠ 0)]
  · rw [if_neg (by linarith), if_pos hz.le, neg_neg]

lemma Tpow_abs {η : ℝ} (z : ℝ) : |Tpow η z| = |z| ^ (1 - η / 2) := by
  unfold Tpow
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, abs_of_nonneg hz, abs_of_nonneg (Real.rpow_nonneg hz _)]
  · push Not at hz
    rw [if_neg (not_le.2 hz), abs_neg, abs_of_neg hz, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

lemma Tpow_mul_pos {η c : ℝ} (hη1 : η < 1) (hc : 0 ≤ c) (z : ℝ) :
    Tpow η (c * z) = c ^ (1 - η / 2) * Tpow η z := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · have h1 : 1 - η / 2 ≠ 0 := by linarith
    unfold Tpow; simp [Real.zero_rpow h1]
  · unfold Tpow
    by_cases hz : 0 ≤ z
    · rw [if_pos (mul_nonneg hc hz), if_pos hz, Real.mul_rpow hc hz]
    · push Not at hz
      have hcz : c * z < 0 := mul_neg_of_pos_of_neg hcp hz
      rw [if_neg (not_le.2 hcz), if_neg (not_le.2 hz),
        show -(c * z) = c * (-z) by ring, Real.mul_rpow hc (by linarith), mul_neg]

lemma Tpow_mono {η : ℝ} (hη1 : η < 1) {a b : ℝ} (hab : a ≤ b) : Tpow η a ≤ Tpow η b := by
  unfold Tpow
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, if_pos (le_trans ha hab)]
    exact Real.rpow_le_rpow ha hab (by linarith)
  · push Not at ha
    rw [if_neg (not_le.2 ha)]
    by_cases hb : 0 ≤ b
    · rw [if_pos hb]
      have h1 : 0 ≤ (-a) ^ (1 - η / 2) := Real.rpow_nonneg (by linarith) _
      have h2 : 0 ≤ b ^ (1 - η / 2) := Real.rpow_nonneg hb _
      linarith
    · push Not at hb
      rw [if_neg (not_le.2 hb)]
      have := Real.rpow_le_rpow (by linarith : 0 ≤ -b) (by linarith : -b ≤ -a) (by linarith : 0 ≤ 1 - η / 2)
      linarith

lemma rpow_add_le_add_rpow {γ x y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ γ ≤ x ^ γ + y ^ γ := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [Real.zero_rpow hγ0.ne']
  · have h1 : x / (x + y) ≤ (x / (x + y)) ^ γ :=
      Real.self_le_rpow_of_le_one (div_nonneg hx hpos.le) ((div_le_one hpos).2 (by linarith)) hγ1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ γ :=
      Real.self_le_rpow_of_le_one (div_nonneg hy hpos.le) ((div_le_one hpos).2 (by linarith)) hγ1
    rw [Real.div_rpow hx hpos.le] at h1
    rw [Real.div_rpow hy hpos.le] at h2
    have hsum : 1 ≤ x ^ γ / (x + y) ^ γ + y ^ γ / (x + y) ^ γ := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp
      linarith
    rw [← add_div, one_le_div (Real.rpow_pos_of_pos hpos γ)] at hsum
    exact hsum

lemma Tpow_holder {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (a b : ℝ) :
    |Tpow η a - Tpow η b| ≤ 2 * |a - b| ^ (1 - η / 2) := by
  set γ := 1 - η / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  have hstep : ∀ u v : ℝ, u ≤ v → Tpow η v - Tpow η u ≤ 2 * (v - u) ^ γ := by
    intro u v huv
    unfold Tpow
    by_cases hu : 0 ≤ u
    · rw [if_pos (le_trans hu huv), if_pos hu]
      have := rpow_add_le_add_rpow hγ0 hγ1 hu (sub_nonneg.2 huv)
      rw [add_sub_cancel] at this
      have hnn : 0 ≤ (v - u) ^ γ := Real.rpow_nonneg (sub_nonneg.2 huv) _
      linarith
    · push Not at hu
      rw [if_neg (not_le.2 hu)]
      by_cases hv : 0 ≤ v
      · rw [if_pos hv]
        have h1 : v ^ γ ≤ (v - u) ^ γ := Real.rpow_le_rpow hv (by linarith) hγ0.le
        have h2 : (-u) ^ γ ≤ (v - u) ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le
        linarith
      · push Not at hv
        rw [if_neg (not_le.2 hv)]
        have := rpow_add_le_add_rpow hγ0 hγ1 (by linarith : 0 ≤ -v) (sub_nonneg.2 huv)
        have he : -v + (v - u) = -u := by ring
        rw [he] at this
        have hnn : 0 ≤ (v - u) ^ γ := Real.rpow_nonneg (sub_nonneg.2 huv) _
        linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    exact hstep a b hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 hba)),
      abs_of_nonneg (sub_nonneg.2 hba)]
    exact hstep b a hba

/-- Derivative bound for `t ↦ t^γ` (`0 < γ < 1`) away from zero:
`v^γ - u^γ ≤ γ c^{γ-1} (v - u)` for `0 < c ≤ u ≤ v`. -/
lemma rpow_sub_le_deriv_away {γ c u v : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc : 0 < c) (hcu : c ≤ u) (huv : u ≤ v) :
    v ^ γ - u ^ γ ≤ γ * c ^ (γ - 1) * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ => t ^ γ) (Set.Icc u v) :=
      ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hc hcu) ht.1).ne')
    have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun x : ℝ => x ^ γ) (γ * t ^ (γ - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_trans (lt_of_lt_of_le hc hcu) ht.1).ne')
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ γ)
      (fun x => γ * x ^ (γ - 1)) hlt hcont hderiv
    have he : v ^ γ - u ^ γ = γ * t ^ (γ - 1) * (v - u) := by
      rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope; linarith
    rw [he]
    have hpow : t ^ (γ - 1) ≤ c ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hc (le_trans hcu ht.1.le) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hγ0.le) (sub_nonneg.2 huv)

lemma Tpow_deriv_bound_away_pos {η c a b : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Tpow η a - Tpow η b| ≤ (1 - η / 2) * c ^ (-η / 2) * |a - b| := by
  set γ := 1 - η / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have he : γ - 1 = -η / 2 := by dsimp [γ]; ring
  have ha0 : 0 ≤ a := le_trans hc.le ha
  have hb0 : 0 ≤ b := le_trans hc.le hb
  unfold Tpow
  rw [if_pos ha0, if_pos hb0]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha0 hab hγ0.le)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), ← he]
    exact rpow_sub_le_deriv_away hγ0 hγ1 hc ha hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb0 hba hγ0.le)),
      abs_of_nonneg (sub_nonneg.2 hba), ← he]
    exact rpow_sub_le_deriv_away hγ0 hγ1 hc hb hba

/-- Lower bound `c^γ - a^γ ≥ γ (c - a)` for `0 ≤ a ≤ c ≤ 1` and `0 < γ < 1`. -/
lemma rpow_sub_ge_linear_unit {γ a c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : 0 ≤ a) (hac : a ≤ c) (hc1 : c ≤ 1) :
    γ * (c - a) ≤ c ^ γ - a ^ γ := by
  let g : ℝ → ℝ := fun t => t ^ γ - γ * t
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hγ0.le)).sub
      (continuousOn_const.mul continuousOn_id)
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => γ * t ^ (γ - 1) - γ)
      (convex_Icc 0 1) hcont (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).sub
        (by simpa using (hasDerivAt_id t).const_mul γ)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h1 : 1 ≤ t ^ (γ - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith)
      nlinarith
  have := hmono ⟨ha, le_trans hac hc1⟩ ⟨le_trans ha hac, hc1⟩ hac
  dsimp [g] at this; linarith

lemma Tpow_lower_unit {η a b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1 - η / 2) * |a - b| ≤ |Tpow η a - Tpow η b| := by
  set γ := 1 - η / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hstep : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → u ≤ v → γ * (v - u) ≤ Tpow η v - Tpow η u := by
    intro u v hu hv huv
    rw [abs_le] at hu hv
    unfold Tpow
    by_cases hu0 : 0 ≤ u
    · rw [if_pos (le_trans hu0 huv), if_pos hu0]
      exact rpow_sub_ge_linear_unit hγ0 hγ1 hu0 huv hv.2
    · push Not at hu0
      rw [if_neg (not_le.2 hu0)]
      by_cases hv0 : 0 ≤ v
      · rw [if_pos hv0]
        have h1 : v ≤ v ^ γ := Real.self_le_rpow_of_le_one hv0 hv.2 hγ1.le
        have h2 : -u ≤ (-u) ^ γ := Real.self_le_rpow_of_le_one (by linarith) (by linarith) hγ1.le
        nlinarith
      · push Not at hv0
        rw [if_neg (not_le.2 hv0)]
        have := rpow_sub_ge_linear_unit hγ0 hγ1 (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u) (by linarith)
        linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 hab))]
    exact hstep a b ha hb hab
  · rw [abs_of_nonneg (sub_nonneg.2 hba),
      abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 hba))]
    exact hstep b a hb ha hba

/-- `E_j |T(x_j) - T(m)|²` is dominated by the `b^{2-η}` Jensen gap (`static.md:38–39`). -/
lemma varT_le_jensen_gap {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (x : Fin d → ℝ) :
    (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η ((d : ℝ)⁻¹ * ∑ i : Fin d, x i)) ^ 2 ≤
      64 * (d : ℝ) / ((2 - η) * (1 - η) * (d : ℝ) ^ (-η)) *
        ((d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (x j) -
          psiMap d η ((d : ℝ)⁻¹ * ∑ i : Fin d, x i)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set m := (d : ℝ)⁻¹ * ∑ i : Fin d, x i
  have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j₀, -, hj₀_max⟩ := exists_max_image univ (fun j => |x j|) hne
  set M := |x j₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hκ0 : 0 < (2 - η) * (1 - η) * (d : ℝ) ^ (-η) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hd0 _)
  rcases eq_or_lt_of_le hM0 with hM_eq | hM_pos
  · have hx0 : ∀ j, x j = 0 := fun j => abs_eq_zero.1 (le_antisymm (by linarith [hj₀_max j (mem_univ j)]) (abs_nonneg _))
    have hm0 : m = 0 := by dsimp [m]; simp [hx0]
    simp [hx0, hm0, Tpow_zero hη1, psiMap, bMap_zero hd, Real.zero_rpow (by linarith : 2 - η ≠ 0)]
  · have hgap := psiMap_jensen_gap hd hη0 hη1 x hM_pos (fun j => hj₀_max j (mem_univ j))
    -- It suffices to show `(1/d) ∑ (T(x_j) - T(m))² ≤ 32 d * M^{-η} * (1/d) ∑ (x_j - m)²`
    suffices hvar : (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2 ≤
        32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) by
      have hne : (2 - η) * (1 - η) * (d : ℝ) ^ (-η) ≠ 0 := hκ0.ne'
      calc (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2
          ≤ 32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := hvar
        _ = 64 * (d : ℝ) / ((2 - η) * (1 - η) * (d : ℝ) ^ (-η)) *
              ((2 - η) * (1 - η) * (d : ℝ) ^ (-η) / 2 * M ^ (-η) *
                ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2)) := by
              rw [div_mul_eq_mul_div, eq_div_iff hne]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
    -- Split: either all `x j ∈ [M/2, M]`, or all `x j ∈ [-M, -M/2]`, or `∃ j₁` far from `x j₀`
    by_cases hall_pos : ∀ j : Fin d, M / 2 ≤ x j
    · have hm_ge : M / 2 ≤ m := by
        dsimp [m]
        have : ∑ _i : Fin d, M / 2 ≤ ∑ i : Fin d, x i := sum_le_sum fun i _ => hall_pos i
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
      have hterm : ∀ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2 ≤ 4 * M ^ (-η) * (x j - m) ^ 2 := by
        intro j
        have h1 := Tpow_deriv_bound_away_pos hη0 hη1 (by linarith : 0 < M / 2) (hall_pos j) hm_ge
        have h2 : (1 - η / 2) * (M / 2) ^ (-η / 2) ≤ 2 * M ^ (-η / 2) := by
          have hdiv : (M / 2) ^ (-η / 2) = M ^ (-η / 2) * (2 : ℝ) ^ (η / 2) := by
            rw [Real.div_rpow hM_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 2; ring
          rw [hdiv]
          have h2p : (2 : ℝ) ^ (η / 2) ≤ 2 := by
            calc (2 : ℝ) ^ (η / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          have h12 : 1 - η / 2 ≤ 1 := by linarith
          have hmp : 0 ≤ M ^ (-η / 2) := Real.rpow_nonneg hM_pos.le _
          calc (1 - η / 2) * (M ^ (-η / 2) * (2 : ℝ) ^ (η / 2))
              ≤ 1 * (M ^ (-η / 2) * 2) :=
                mul_le_mul h12 (mul_le_mul_of_nonneg_left h2p hmp) (by positivity) zero_le_one
            _ = 2 * M ^ (-η / 2) := by ring
        have h3 : |Tpow η (x j) - Tpow η m| ≤ 2 * M ^ (-η / 2) * |x j - m| :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs, mul_pow, mul_pow, sq_abs] at hsq
        have hmp2 : (M ^ (-η / 2)) ^ 2 = M ^ (-η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; ring
        rw [hmp2] at hsq; linarith
      calc (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2
          ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, (4 * M ^ (-η) * (x j - m) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hterm j) (inv_nonneg.2 hd0.le)
        _ = 4 * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by rw [← mul_sum]; ring
        _ ≤ 32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by
            have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
            have hnn : 0 ≤ M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) :=
              mul_nonneg (Real.rpow_nonneg hM_pos.le _)
                (mul_nonneg (inv_nonneg.2 hd0.le) (sum_nonneg fun _ _ => sq_nonneg _))
            nlinarith
    · by_cases hall_neg : ∀ j : Fin d, x j ≤ -(M / 2)
      · have hm_le : m ≤ -(M / 2) := by
          dsimp [m]
          have : ∑ i : Fin d, x i ≤ ∑ _i : Fin d, -(M / 2) := sum_le_sum fun i _ => hall_neg i
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
        have hterm : ∀ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2 ≤ 4 * M ^ (-η) * (x j - m) ^ 2 := by
          intro j
          have h1 := Tpow_deriv_bound_away_pos hη0 hη1 (by linarith : 0 < M / 2)
            (by linarith [hall_neg j] : M / 2 ≤ -x j) (by linarith : M / 2 ≤ -m)
          rw [Tpow_neg hη1, Tpow_neg hη1, show -Tpow η (x j) - -Tpow η m = -(Tpow η (x j) - Tpow η m) by ring,
            abs_neg, show -x j - -m = -(x j - m) by ring, abs_neg] at h1
          have h2 : (1 - η / 2) * (M / 2) ^ (-η / 2) ≤ 2 * M ^ (-η / 2) := by
            have hdiv : (M / 2) ^ (-η / 2) = M ^ (-η / 2) * (2 : ℝ) ^ (η / 2) := by
              rw [Real.div_rpow hM_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
            rw [hdiv]
            have h2p : (2 : ℝ) ^ (η / 2) ≤ 2 := by
              calc (2 : ℝ) ^ (η / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
            have hmp : 0 ≤ M ^ (-η / 2) := Real.rpow_nonneg hM_pos.le _
            calc (1 - η / 2) * (M ^ (-η / 2) * (2 : ℝ) ^ (η / 2))
                ≤ 1 * (M ^ (-η / 2) * 2) :=
                  mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h2p hmp) (by positivity) zero_le_one
              _ = 2 * M ^ (-η / 2) := by ring
          have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs, mul_pow, mul_pow, sq_abs] at hsq
          have hmp2 : (M ^ (-η / 2)) ^ 2 = M ^ (-η) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; ring
          rw [hmp2] at hsq; linarith
        calc (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2
            ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, (4 * M ^ (-η) * (x j - m) ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hterm j) (inv_nonneg.2 hd0.le)
          _ = 4 * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by rw [← mul_sum]; ring
          _ ≤ 32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by
              have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
              have hnn : 0 ≤ M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) :=
                mul_nonneg (Real.rpow_nonneg hM_pos.le _)
                  (mul_nonneg (inv_nonneg.2 hd0.le) (sum_nonneg fun _ _ => sq_nonneg _))
              nlinarith
      · -- Case B: `∃ j₁` with `|x j₀ - x j₁| ≥ M / 2` and `j₁ ≠ j₀`
        push Not at hall_pos hall_neg
        have hex : ∃ j₁ : Fin d, j₁ ≠ j₀ ∧ M / 2 ≤ |x j₀ - x j₁| := by
          rcases le_total 0 (x j₀) with hj0p | hj0n
          · have hx0eq : x j₀ = M := by dsimp [M]; rw [abs_of_nonneg hj0p]
            obtain ⟨j₁, hj₁⟩ := hall_pos
            refine ⟨j₁, fun h => by subst h; linarith, ?_⟩
            calc M / 2 ≤ x j₀ - x j₁ := by linarith
              _ ≤ |x j₀ - x j₁| := le_abs_self _
          · have hx0eq : x j₀ = -M := by dsimp [M]; rw [abs_of_nonpos hj0n]; ring
            obtain ⟨j₁, hj₁⟩ := hall_neg
            refine ⟨j₁, fun h => by subst h; linarith, ?_⟩
            calc M / 2 ≤ x j₁ - x j₀ := by linarith
              _ ≤ |x j₁ - x j₀| := le_abs_self _
              _ = |x j₀ - x j₁| := abs_sub_comm _ _
        obtain ⟨j₁, hne10, hfar⟩ := hex
        have htwo : M ^ 2 / 8 ≤ (x j₀ - m) ^ 2 + (x j₁ - m) ^ 2 := by
          have htri : M / 2 ≤ |x j₀ - m| + |x j₁ - m| :=
            hfar.trans (by
              have := abs_sub_le (x j₀) m (x j₁)
              rwa [abs_sub_comm m (x j₁)] at this)
          have hsq1 : (M / 2) ^ 2 ≤ (|x j₀ - m| + |x j₁ - m|) ^ 2 :=
            pow_le_pow_left₀ (by linarith) htri 2
          nlinarith [sq_nonneg (|x j₀ - m| - |x j₁ - m|), sq_abs (x j₀ - m), sq_abs (x j₁ - m)]
        have hsum_ge : M ^ 2 / 8 ≤ ∑ j : Fin d, (x j - m) ^ 2 := by
          have hpair : {j₀, j₁} ⊆ (univ : Finset (Fin d)) := subset_univ _
          calc M ^ 2 / 8 ≤ (x j₀ - m) ^ 2 + (x j₁ - m) ^ 2 := htwo
            _ = ∑ j ∈ ({j₀, j₁} : Finset (Fin d)), (x j - m) ^ 2 := by
                rw [sum_pair hne10.symm]
            _ ≤ ∑ j : Fin d, (x j - m) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => sq_nonneg _
        have hRHS_ge : 4 * M ^ (2 - η) ≤
            32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) := by
          have hMp : M ^ (2 - η) = M ^ (-η) * M ^ 2 := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; ring
          rw [hMp]
          have h1 : 32 * (d : ℝ) * M ^ (-η) * ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j - m) ^ 2) =
              32 * M ^ (-η) * ∑ j : Fin d, (x j - m) ^ 2 := by field_simp
          rw [h1]
          have h2 := mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32)
            (Real.rpow_nonneg hM_pos.le (-η)))
          linarith
        have hm_le : |m| ≤ M := by
          dsimp [m]; rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
          calc (d : ℝ)⁻¹ * |∑ i : Fin d, x i| ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, |x i| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 hd0.le)
            _ ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, M :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hj₀_max i (mem_univ i)) (inv_nonneg.2 hd0.le)
            _ = M := by simp [hd0.ne']
        have hLHS_le : (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2 ≤ 4 * M ^ (2 - η) := by
          have hterm : ∀ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2 ≤ 4 * M ^ (2 - η) := by
            intro j
            have h1 : |Tpow η (x j)| ≤ M ^ (1 - η / 2) := by
              rw [Tpow_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (hj₀_max j (mem_univ j)) (by linarith)
            have h2 : |Tpow η m| ≤ M ^ (1 - η / 2) := by
              rw [Tpow_abs]; exact Real.rpow_le_rpow (abs_nonneg _) hm_le (by linarith)
            have h3 : |Tpow η (x j) - Tpow η m| ≤ 2 * M ^ (1 - η / 2) :=
              (abs_sub _ _).trans (by linarith)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
            rw [sq_abs, mul_pow] at hsq
            have hMp2 : (M ^ (1 - η / 2)) ^ 2 = M ^ (2 - η) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; ring
            rw [hMp2] at hsq; linarith
          calc (d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (x j) - Tpow η m) ^ 2
              ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, (4 * M ^ (2 - η)) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hterm j) (inv_nonneg.2 hd0.le)
            _ = 4 * M ^ (2 - η) := by simp [hd0.ne']
        exact hLHS_le.trans hRHS_ge

/-- `(T(f(m)) + T(m))² ≤ C |m|³` on `[xMin, xMax]` (`static.md:41`). -/
lemma Tpow_fMap_add_sq_le {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {m : ℝ} (hm1 : xMin d ≤ m) (hm2 : m ≤ xMax d) :
    (Tpow η (fMap d m) + Tpow η m) ^ 2 ≤
      (cFsq d * (min (cFlin d) 1) ^ (-η / 2)) ^ 2 * xBound d ^ (1 - η) * |m| ^ 3 := by
  have hm_abs : |m| ≤ xBound d := by
    rw [abs_le]; unfold xBound
    exact ⟨by linarith [le_max_left (-xMin d) (xMax d)], hm2.trans (le_max_right _ _)⟩
  have hc0 : 0 < min (cFlin d) 1 := lt_min (cFlin_pos hd) one_pos
  rcases eq_or_ne m 0 with rfl | hmne
  · simp [fMap_zero hd, Tpow_zero hη1]
  · have hm_pos : 0 < |m| := abs_pos.2 hmne
    have hlin := fMap_lower_linear hd hm1 hm2
    obtain ⟨hdiff0, hdiff1⟩ := fMap_add_id_bounds hd hm_abs
    -- `T(f(m)) + T(m) = T(f(m)) - T(-m)`, and `f(m)` and `-m` have the same sign with modulus `≥ c0 |m|`
    have hval : |Tpow η (fMap d m) + Tpow η m| ≤
        cFsq d * (min (cFlin d) 1) ^ (-η / 2) * |m| ^ (2 - η / 2) := by
      have heq : Tpow η (fMap d m) + Tpow η m = Tpow η (fMap d m) - Tpow η (-m) := by
        rw [Tpow_neg hη1]; ring
      rw [heq]
      have hsame : |Tpow η (fMap d m) - Tpow η (-m)| ≤
          (1 - η / 2) * (min (cFlin d) 1 * |m|) ^ (-η / 2) * |fMap d m - (-m)| := by
        rcases lt_or_gt_of_ne hmne with hmneg | hmpos
        · have hfpos : 0 ≤ fMap d m := by linarith [neg_fMap_nonpos_of_nonpos hd hmneg.le]
          have h1 : min (cFlin d) 1 * |m| ≤ fMap d m := by
            rw [abs_of_nonneg hfpos] at hlin
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le).trans hlin
          have h2 : min (cFlin d) 1 * |m| ≤ -m := by
            rw [abs_of_neg hmneg]
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (by linarith)
          exact Tpow_deriv_bound_away_pos hη0 hη1 (mul_pos hc0 hm_pos) h1 h2
        · have hfneg : fMap d m ≤ 0 := by linarith [neg_fMap_nonneg_of_nonneg hd hmpos.le]
          have h1 : min (cFlin d) 1 * |m| ≤ -fMap d m := by
            rw [abs_of_nonpos hfneg] at hlin
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le).trans hlin
          have h2 : min (cFlin d) 1 * |m| ≤ m := by
            rw [abs_of_pos hmpos]
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmpos.le).trans (by linarith)
          have h := Tpow_deriv_bound_away_pos hη0 hη1 (mul_pos hc0 hm_pos) h1 h2
          rw [Tpow_neg hη1, show -Tpow η (fMap d m) - Tpow η m = -(Tpow η (fMap d m) - Tpow η (-m)) by
            rw [Tpow_neg hη1]; ring, abs_neg,
            show -fMap d m - m = -(fMap d m - -m) by ring, abs_neg] at h
          exact h
      have habs_diff : |fMap d m - (-m)| ≤ cFsq d * |m| ^ 2 := by
        have : fMap d m - (-m) = -(-fMap d m - m) := by ring
        rw [this, abs_neg, abs_of_nonneg hdiff0, sq_abs]
        exact hdiff1
      have h12 : 1 - η / 2 ≤ 1 := by linarith
      calc |Tpow η (fMap d m) - Tpow η (-m)|
          ≤ (1 - η / 2) * (min (cFlin d) 1 * |m|) ^ (-η / 2) * |fMap d m - (-m)| := hsame
        _ ≤ 1 * (min (cFlin d) 1 * |m|) ^ (-η / 2) * (cFsq d * |m| ^ 2) := by
            refine mul_le_mul ?_ habs_diff (abs_nonneg _)
              (mul_nonneg zero_le_one (Real.rpow_nonneg (mul_pos hc0 hm_pos).le _))
            exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (mul_pos hc0 hm_pos).le _)
        _ = cFsq d * (min (cFlin d) 1) ^ (-η / 2) * (|m| ^ (-η / 2) * |m| ^ 2) := by
            rw [Real.mul_rpow hc0.le hm_pos.le]; ring
        _ = cFsq d * (min (cFlin d) 1) ^ (-η / 2) * |m| ^ (2 - η / 2) := by
            rw [← Real.rpow_natCast |m| 2, ← Real.rpow_add hm_pos]; congr 2; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hval 2
    rw [sq_abs, mul_pow] at hsq
    have hpow : (|m| ^ (2 - η / 2)) ^ 2 ≤ xBound d ^ (1 - η) * |m| ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have he : (2 - η / 2) * (2 : ℕ) = (1 - η) + (3 : ℕ) := by push_cast; ring
      rw [he, Real.rpow_add hm_pos, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm_pos.le hm_abs (by linarith)) (pow_nonneg hm_pos.le 3)
    calc (Tpow η (fMap d m) + Tpow η m) ^ 2
        ≤ (cFsq d * (min (cFlin d) 1) ^ (-η / 2)) ^ 2 * (|m| ^ (2 - η / 2)) ^ 2 := hsq
      _ ≤ (cFsq d * (min (cFlin d) 1) ^ (-η / 2)) ^ 2 * (xBound d ^ (1 - η) * |m| ^ 3) :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = _ := by ring

/-! ### Global contraction of `T(b + p(z - b))` and perturbed contraction (`static.md:48–53`) -/

def rhoT (d : ℕ) (η : ℝ) : ℝ :=
  max (AH.pd d ^ (1 - η / 2)) (1 - (1 - η / 2) * (1 - AH.pd d) / 2)

lemma rhoT_nonneg {d : ℕ} (hd : 2 ≤ d) (η : ℝ) : 0 ≤ rhoT d η := by
  unfold rhoT
  have hp : 0 ≤ AH.pd d := by unfold AH.pd; positivity
  exact le_trans (Real.rpow_nonneg hp _) (le_max_left _ _)

lemma rhoT_lt_one {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : rhoT d η < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hp1 : AH.pd d < 1 := by unfold AH.pd; rw [div_lt_one (by linarith)]; linarith
  unfold rhoT
  refine max_lt ?_ ?_
  · exact Real.rpow_lt_one hp0.le hp1 (by linarith)
  · have h1 : 0 < 1 - η / 2 := by linarith
    have h2 : 0 < 1 - AH.pd d := by linarith
    have : 0 < (1 - η / 2) * (1 - AH.pd d) / 2 := by positivity
    linarith

lemma Tpow_contraction_unit {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (b : ℝ) :
    Tpow η (b + AH.pd d) - Tpow η b ≤ rhoT d η * (Tpow η (b + 1) - Tpow η b) := by
  set p := AH.pd d
  set γ := 1 - η / 2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by dsimp [p]; unfold AH.pd; positivity
  have hp1 : p < 1 := by dsimp [p]; unfold AH.pd; rw [div_lt_one (by linarith)]; linarith
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hden_pos : 0 ≤ Tpow η (b + 1) - Tpow η b := sub_nonneg.2 (Tpow_mono hη1 (by linarith))
  by_cases hb0 : 0 ≤ b
  · -- Region 1: `b ≥ 0`, ratio ≤ `p^γ` via antitonicity of `u ↦ (u+1)^γ - u^γ`
    have hanti : AntitoneOn (fun u : ℝ => (u + 1) ^ γ - u ^ γ) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun u => γ * (u + 1) ^ (γ - 1) - γ * u ^ (γ - 1))
        (convex_Ici 0)
        (((continuousOn_id.add continuousOn_const).rpow_const (fun u hu => Or.inl (by
          change u + 1 ≠ 0; linarith [hu.out]))).sub
          (continuousOn_id.rpow_const (fun _ _ => Or.inr hγ0.le)))
        (fun u hu => ?_) (fun u hu => ?_)
      · rw [interior_Ici] at hu
        have h1 : HasDerivAt (fun x : ℝ => (x + 1) ^ γ) (γ * (u + 1) ^ (γ - 1)) u := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_rpow_const (x := u + 1) (p := γ) (Or.inl (by linarith [hu.out]))).comp u
              ((hasDerivAt_id u).add_const 1)
        have h2 := Real.hasDerivAt_rpow_const (x := u) (p := γ) (Or.inl hu.out.ne')
        exact (h1.sub h2).hasDerivWithinAt
      · rw [interior_Ici] at hu
        have hpow : (u + 1) ^ (γ - 1) ≤ u ^ (γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hu.out (by linarith) (by linarith)
        nlinarith
    have hbp : b ≤ b / p := by rw [le_div_iff₀ hp0]; nlinarith
    have hstep := hanti hb0 (div_nonneg hb0 hp0.le) hbp
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hp0.le γ)
    have hL : p ^ γ * ((b / p + 1) ^ γ - (b / p) ^ γ) = (b + p) ^ γ - b ^ γ := by
      rw [mul_sub, ← Real.mul_rpow hp0.le (by positivity), ← Real.mul_rpow hp0.le (div_nonneg hb0 hp0.le)]
      have e1 : p * (b / p + 1) = b + p := by field_simp
      have e2 : p * (b / p) = b := by field_simp
      rw [e1, e2]
    rw [hL] at hmul
    unfold Tpow
    rw [if_pos (by linarith : 0 ≤ b + p), if_pos hb0, if_pos (by linarith : 0 ≤ b + 1)]
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      have := hden_pos; unfold Tpow at this
      rwa [if_pos (by linarith : 0 ≤ b + 1), if_pos hb0] at this))
  · push Not at hb0
    by_cases hb1 : b ≤ -1
    · -- Region 2: `b ≤ -1`, ratio ≤ `p ≤ p^γ` via MVT on `[a, a+1-p]` and `[a+1-p, a+1]`
      set a := -(b + 1)
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have hsub : (a + 1) ^ γ - (a + 1 - p) ^ γ ≤ p * ((a + 1) ^ γ - a ^ γ) := by
        obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ γ)
          (fun t => γ * t ^ (γ - 1)) (by linarith : a + 1 - p < a + 1)
          (continuousOn_id.rpow_const (fun _ _ => Or.inr hγ0.le))
          (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
        obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ γ)
          (fun t => γ * t ^ (γ - 1)) (by linarith : a < a + 1 - p)
          (continuousOn_id.rpow_const (fun _ _ => Or.inr hγ0.le))
          (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
        have hc₂pos : 0 < c₂ := lt_of_le_of_lt ha0 hc₂.1
        have hc₂1 : c₂ ≤ c₁ := le_trans hc₂.2.le hc₁.1.le
        have hder : γ * c₁ ^ (γ - 1) ≤ γ * c₂ ^ (γ - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc₂pos hc₂1 (by linarith)) hγ0.le
        have he1 : (a + 1) ^ γ - (a + 1 - p) ^ γ = p * (γ * c₁ ^ (γ - 1)) := by
          have : a + 1 - (a + 1 - p) = p := by ring
          rw [this, eq_div_iff hp0.ne'] at hs₁; linarith
        have he2 : (a + 1 - p) ^ γ - a ^ γ = (1 - p) * (γ * c₂ ^ (γ - 1)) := by
          have : a + 1 - p - a = 1 - p := by ring
          rw [this, eq_div_iff (by linarith : 1 - p ≠ 0)] at hs₂; linarith
        have hcross : (1 - p) * ((a + 1) ^ γ - (a + 1 - p) ^ γ) ≤
            p * ((a + 1 - p) ^ γ - a ^ γ) := by
          rw [he1, he2]
          have hmul := mul_le_mul_of_nonneg_left hder (mul_nonneg hp0.le (by linarith : 0 ≤ 1 - p))
          linarith
        linarith
      have hp_le : p ≤ p ^ γ := Real.self_le_rpow_of_le_one hp0.le hp1.le hγ1.le
      have hTb1 : Tpow η (b + 1) = -(a ^ γ) := by
        rcases eq_or_lt_of_le hb1 with rfl | hlt
        · dsimp [a]; norm_num [Tpow_zero hη1, Real.zero_rpow hγ0.ne']
        · unfold Tpow; rw [if_neg (by linarith)]
      have hTbp : Tpow η (b + p) = -((a + 1 - p) ^ γ) := by
        unfold Tpow; rw [if_neg (by linarith)]; congr 2; dsimp [a]; ring
      have hTb : Tpow η b = -((a + 1) ^ γ) := by
        unfold Tpow; rw [if_neg (not_le.2 hb0)]; congr 2; dsimp [a]; ring
      rw [hTbp, hTb, hTb1]
      have hdiff_nn : 0 ≤ (a + 1) ^ γ - a ^ γ :=
        sub_nonneg.2 (Real.rpow_le_rpow ha0 (by linarith) hγ0.le)
      calc -((a + 1 - p) ^ γ) - -((a + 1) ^ γ) = (a + 1) ^ γ - (a + 1 - p) ^ γ := by ring
        _ ≤ p * ((a + 1) ^ γ - a ^ γ) := hsub
        _ ≤ p ^ γ * ((a + 1) ^ γ - a ^ γ) := mul_le_mul_of_nonneg_right hp_le hdiff_nn
        _ ≤ rhoT d η * ((a + 1) ^ γ - a ^ γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff_nn
        _ = rhoT d η * (-a ^ γ - -(a + 1) ^ γ) := by ring
    · -- Region 3: `-1 < b < 0`, put `u = -b ∈ (0, 1)`
      push Not at hb1
      set u := -b
      have hu0 : 0 < u := by dsimp [u]; linarith
      have hu1 : u < 1 := by dsimp [u]; linarith
      have hden_le : (1 - u) ^ γ + u ^ γ ≤ 2 := by
        have h1 : (1 - u) ^ γ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hγ0.le
        have h2 : u ^ γ ≤ 1 := Real.rpow_le_one hu0.le hu1.le hγ0.le
        linarith
      have h1m : 1 - (1 - η / 2) * (1 - p) / 2 ≤ rhoT d η := le_max_right _ _
      by_cases hup : p ≤ u
      · -- Subcase 3a: `p ≤ u < 1`
        have hgap : (1 - p) ^ γ ≤ (1 - u) ^ γ + (u - p) ^ γ := by
          have := rpow_add_le_add_rpow hγ0 hγ1.le (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ u - p)
          have he : 1 - u + (u - p) = 1 - p := by ring
          rwa [he] at this
        have h1p : γ * (1 - p) ≤ (1 - p) ^ γ := by
          have := Real.self_le_rpow_of_le_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1) hγ1.le
          nlinarith
        unfold Tpow
        rw [if_pos (by linarith : 0 ≤ b + 1), if_neg (not_le.2 hb0)]
        have hbp : -(b + p) = u - p := by dsimp [u]; ring
        have hb1e : b + 1 = 1 - u := by dsimp [u]; ring
        have hbe : -b = u := by dsimp [u]
        have hbp_val : (if 0 ≤ b + p then (b + p) ^ γ else -(-(b + p)) ^ γ) = -((u - p) ^ γ) := by
          by_cases h : b + p = 0
          · have hup0 : u - p = 0 := by dsimp [u]; linarith
            rw [h, hup0, if_pos le_rfl, Real.zero_rpow hγ0.ne', neg_zero]
          · have hneg : ¬ 0 ≤ b + p := by dsimp [u] at hup; intro h'; exact h (by linarith)
            rw [if_neg hneg, hbp]
        rw [hbp_val, hb1e, hbe]
        have hdiff_ge : γ * (1 - p) / 2 * ((1 - u) ^ γ + u ^ γ) ≤ (1 - u) ^ γ + (u - p) ^ γ := by
          have : γ * (1 - p) / 2 * ((1 - u) ^ γ + u ^ γ) ≤ γ * (1 - p) / 2 * 2 :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
          linarith
        have hnn : 0 ≤ (1 - u) ^ γ + u ^ γ :=
          add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hu0.le _)
        have h2 := mul_le_mul_of_nonneg_right h1m hnn
        dsimp [γ] at hdiff_ge h2 ⊢
        linarith
      · -- Subcase 3b: `0 < u < p`
        push Not at hup
        have hgap : γ * (1 - p) ≤ (1 - u) ^ γ - (p - u) ^ γ := by
          have := rpow_sub_ge_linear_unit hγ0 hγ1 (by linarith : 0 ≤ p - u)
            (by linarith : p - u ≤ 1 - u) (by linarith : 1 - u ≤ 1)
          have he : 1 - u - (p - u) = 1 - p := by ring
          rwa [he] at this
        unfold Tpow
        rw [if_pos (by linarith : 0 ≤ b + p), if_pos (by linarith : 0 ≤ b + 1), if_neg (not_le.2 hb0)]
        have he1 : b + p = p - u := by dsimp [u]; ring
        have he2 : b + 1 = 1 - u := by dsimp [u]; ring
        have he3 : -b = u := by dsimp [u]
        rw [he1, he2, he3]
        have hdiff_ge : γ * (1 - p) / 2 * ((1 - u) ^ γ + u ^ γ) ≤ (1 - u) ^ γ - (p - u) ^ γ := by
          have : γ * (1 - p) / 2 * ((1 - u) ^ γ + u ^ γ) ≤ γ * (1 - p) / 2 * 2 :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
          linarith
        have hnn : 0 ≤ (1 - u) ^ γ + u ^ γ :=
          add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hu0.le _)
        have h2 := mul_le_mul_of_nonneg_right h1m hnn
        dsimp [γ] at hdiff_ge h2 ⊢
        linarith

/-- Global contraction: `|T(b + p(z - b)) - T(b)| ≤ rhoT d η * |T(z) - T(b)|` (`static.md:48`). -/
lemma Tpow_contraction {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (b z : ℝ) :
    |Tpow η (b + AH.pd d * (z - b)) - Tpow η b| ≤ rhoT d η * |Tpow η z - Tpow η b| := by
  rcases eq_or_ne z b with rfl | hne
  · simp
  · have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `z < b`: flip signs and scale by `s = b - z > 0`
      set s := b - z
      have hs : 0 < s := sub_pos.2 hlt
      have hunit := Tpow_contraction_unit hd hη0 hη1 (-b / s)
      have hmul := mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hs.le (1 - η / 2))
      rw [mul_sub, ← Tpow_mul_pos hη1 hs.le, ← Tpow_mul_pos hη1 hs.le,
        show s ^ (1 - η / 2) * (rhoT d η * (Tpow η (-b / s + 1) - Tpow η (-b / s))) =
          rhoT d η * (s ^ (1 - η / 2) * Tpow η (-b / s + 1) - s ^ (1 - η / 2) * Tpow η (-b / s)) by ring,
        ← Tpow_mul_pos hη1 hs.le, ← Tpow_mul_pos hη1 hs.le] at hmul
      have e1 : s * (-b / s + AH.pd d) = -(b + AH.pd d * (z - b)) := by dsimp [s]; field_simp; ring
      have e2 : s * (-b / s) = -b := by field_simp
      have e3 : s * (-b / s + 1) = -z := by dsimp [s]; field_simp; ring
      rw [e1, e2, e3, Tpow_neg hη1, Tpow_neg hη1, Tpow_neg hη1] at hmul
      have h1 : b + AH.pd d * (z - b) ≤ b := by nlinarith
      rw [abs_of_nonpos (sub_nonpos.2 (Tpow_mono hη1 h1)),
        abs_of_nonpos (sub_nonpos.2 (Tpow_mono hη1 hlt.le))]
      linarith
    · -- `b < z`: scale by `s = z - b > 0`
      set s := z - b
      have hs : 0 < s := sub_pos.2 hgt
      have hunit := Tpow_contraction_unit hd hη0 hη1 (b / s)
      have hmul := mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hs.le (1 - η / 2))
      rw [mul_sub, ← Tpow_mul_pos hη1 hs.le, ← Tpow_mul_pos hη1 hs.le,
        show s ^ (1 - η / 2) * (rhoT d η * (Tpow η (b / s + 1) - Tpow η (b / s))) =
          rhoT d η * (s ^ (1 - η / 2) * Tpow η (b / s + 1) - s ^ (1 - η / 2) * Tpow η (b / s)) by ring,
        ← Tpow_mul_pos hη1 hs.le, ← Tpow_mul_pos hη1 hs.le] at hmul
      have e1 : s * (b / s + AH.pd d) = b + AH.pd d * (z - b) := by dsimp [s]; field_simp
      have e2 : s * (b / s) = b := by field_simp
      have e3 : s * (b / s + 1) = z := by dsimp [s]; field_simp; ring
      rw [e1, e2, e3] at hmul
      have h1 : b ≤ b + AH.pd d * (z - b) := by nlinarith
      rw [abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 h1)),
        abs_of_nonneg (sub_nonneg.2 (Tpow_mono hη1 hgt.le))]
      exact hmul

/-- Perturbed contraction (`static.md:50–53`): for `M = max |b| |z| ≤ Mmax` and `|e| ≤ Ce * M²`,
`|T(b + p(z - b) + e) - T(b)| ≤ ((1 + ρ)/2) |T(z) - T(b)| + C * M^{3/2}`. -/
lemma Tpow_perturbed_contraction {d : ℕ} (hd : 2 ≤ d) {η Ce Mmax : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hCe : 0 ≤ Ce) (hMmax : 0 < Mmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b z e : ℝ, max |b| |z| ≤ Mmax → |e| ≤ Ce * (max |b| |z|) ^ 2 →
      |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η b| ≤
        (1 + rhoT d η) / 2 * |Tpow η z - Tpow η b| + C * (max |b| |z|) ^ (3 / 2 : ℝ) := by
  set γ := 1 - η / 2
  set ρ := rhoT d η
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hγhalf : 1 / 2 < γ := by dsimp [γ]; linarith
  have hρ0 : 0 ≤ ρ := rhoT_nonneg hd η
  have hρ1 : ρ < 1 := rhoT_lt_one hd hη0 hη1
  set δ := (1 - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set M₀ : ℝ := min (1 / (4 * (Ce + 1))) ((δ * γ / (8 * (Ce ^ γ + 1))) ^ (1 / γ))
  have hM₀ : 0 < M₀ := lt_min (by positivity)
    (Real.rpow_pos_of_pos (div_pos (mul_pos hδ hγ0) (by positivity)) _)
  set C₁ : ℝ := 4 ^ (1 - γ) * Ce * Mmax ^ (γ - 1 / 2)
  set C₂ : ℝ := 2 * (Ce * Mmax ^ 2) ^ γ / M₀ ^ (3 / 2 : ℝ)
  refine ⟨max C₁ C₂, le_trans (by positivity : 0 ≤ C₁) (le_max_left _ _), fun b z e hMle he => ?_⟩
  set M := max |b| |z|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg b) (le_max_left _ _)
  have hbM : |b| ≤ M := le_max_left _ _
  have hzM : |z| ≤ M := le_max_right _ _
  have hcontr : |Tpow η (b + AH.pd d * (z - b)) - Tpow η b| ≤ ρ * |Tpow η z - Tpow η b| :=
    Tpow_contraction hd hη0 hη1 b z
  have htri : |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η b| ≤
      |Tpow η (b + AH.pd d * (z - b)) - Tpow η b| +
        |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η (b + AH.pd d * (z - b))| := by
    have heq : Tpow η (b + AH.pd d * (z - b) + e) - Tpow η b =
        (Tpow η (b + AH.pd d * (z - b)) - Tpow η b) +
          (Tpow η (b + AH.pd d * (z - b) + e) - Tpow η (b + AH.pd d * (z - b))) := by ring
    rw [heq]; exact abs_add_le _ _
  rcases eq_or_lt_of_le hM0 with hMeq | hMpos
  · have hMzero : M = 0 := hMeq.symm
    have he0 : e = 0 := by rw [hMzero] at he; simpa using he
    rw [he0, add_zero, hMzero, Real.zero_rpow (by norm_num), mul_zero, add_zero]
    exact hcontr.trans (mul_le_mul_of_nonneg_right (by dsimp [ρ]; linarith) (abs_nonneg _))
  · by_cases hbig : M₀ ≤ M
    · -- Large `M ≥ M₀`: use Hölder bound on `|e|` and divide by `M₀^{3/2}`
      have hhold : |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η (b + AH.pd d * (z - b))| ≤
          2 * (Ce * Mmax ^ 2) ^ γ := by
        have h1 := Tpow_holder hη0 hη1 (b + AH.pd d * (z - b) + e) (b + AH.pd d * (z - b))
        rw [add_sub_cancel_left] at h1
        have he_max : |e| ≤ Ce * Mmax ^ 2 :=
          he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMle 2) hCe)
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) he_max hγ0.le) (by norm_num))
      have hC2 : 2 * (Ce * Mmax ^ 2) ^ γ ≤ C₂ * M ^ (3 / 2 : ℝ) := by
        dsimp [C₂]
        have hpow : M₀ ^ (3 / 2 : ℝ) ≤ M ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hM₀.le hbig (by norm_num)
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hM₀ _)]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hC : C₂ * M ^ (3 / 2 : ℝ) ≤ max C₁ C₂ * M ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hM0 _)
      have hρ_le : ρ * |Tpow η z - Tpow η b| ≤ (1 + ρ) / 2 * |Tpow η z - Tpow η b| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    · -- Small `0 < M < M₀`
      push Not at hbig
      have heM : |e| ≤ M / 4 := by
        have h1 : M ≤ 1 / (4 * (Ce + 1)) := hbig.le.trans (min_le_left _ _)
        have h2 : Ce * M ≤ 1 / 4 := by
          have : Ce * M ≤ (Ce + 1) * (1 / (4 * (Ce + 1))) :=
            mul_le_mul (by linarith) h1 hM0 (by linarith)
          have hne : Ce + 1 ≠ 0 := by linarith
          have heq : (Ce + 1) * (1 / (4 * (Ce + 1))) = 1 / 4 := by field_simp
          linarith
        calc |e| ≤ Ce * M ^ 2 := he
          _ = (Ce * M) * M := by ring
          _ ≤ (1 / 4) * M := mul_le_mul_of_nonneg_right h2 hM0
          _ = M / 4 := by ring
      by_cases hclose : |z - b| ≤ M / 4
      · -- Subcase 1: `|z - b| ≤ M / 4`, both `u` and `u + e` stay `≥ M/4` away from `0` with same sign as `b`
        have hb_big : 3 * M / 4 ≤ |b| := by
          by_contra hlt; push Not at hlt
          have hb_lt : |b| < M := by linarith
          have hz_lt : |z| < M := by
            have := abs_sub_le z b 0; simp only [sub_zero] at this; linarith
          have : M < M := max_lt hb_lt hz_lt
          linarith
        set u := b + AH.pd d * (z - b)
        have hp1 : AH.pd d ≤ 1 := by
          unfold AH.pd; have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          rw [div_le_one (by linarith)]; linarith
        have hp0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
        have hu_dist : |u - b| ≤ M / 4 := by
          dsimp [u]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hp0]
          calc AH.pd d * |z - b| ≤ 1 * (M / 4) := mul_le_mul hp1 hclose (abs_nonneg _) zero_le_one
            _ = M / 4 := one_mul _
        have hue_dist : |u + e - b| ≤ M / 2 := by
          have := abs_add_le (u - b) e
          have heq : u + e - b = (u - b) + e := by ring
          rw [heq]; linarith
        have hpert : |Tpow η (u + e) - Tpow η u| ≤ γ * (M / 4) ^ (γ - 1) * |e| := by
          have heq_γ : γ - 1 = -η / 2 := by dsimp [γ]; ring
          rcases le_total 0 b with hb_pos | hb_neg
          · rw [abs_of_nonneg hb_pos] at hb_big
            have hu_ge : M / 4 ≤ u := by have := (abs_le.1 hu_dist).1; linarith
            have hue_ge : M / 4 ≤ u + e := by have := (abs_le.1 hue_dist).1; linarith
            have h := Tpow_deriv_bound_away_pos hη0 hη1 (by linarith : 0 < M / 4) hue_ge hu_ge
            rw [add_sub_cancel_left, ← heq_γ] at h; exact h
          · rw [abs_of_nonpos hb_neg] at hb_big
            have hu_ge : M / 4 ≤ -u := by have := (abs_le.1 hu_dist).2; linarith
            have hue_ge : M / 4 ≤ -(u + e) := by have := (abs_le.1 hue_dist).2; linarith
            have h := Tpow_deriv_bound_away_pos hη0 hη1 (by linarith : 0 < M / 4) hue_ge hu_ge
            rw [Tpow_neg hη1, Tpow_neg hη1, show -Tpow η (u + e) - -Tpow η u = -(Tpow η (u + e) - Tpow η u) by ring,
              abs_neg, show -(u + e) - -u = -e by ring, abs_neg, ← heq_γ] at h
            exact h
        have hpert_bound : |Tpow η (u + e) - Tpow η u| ≤ C₁ * M ^ (3 / 2 : ℝ) := by
          have h4 : (M / 4) ^ (γ - 1) = 4 ^ (1 - γ) * M ^ (γ - 1) := by
            rw [Real.div_rpow hMpos.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show -(γ - 1) = 1 - γ by ring]; ring
          have hMpow : M ^ (γ - 1) * M ^ 2 ≤ Mmax ^ (γ - 1 / 2) * M ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add hMpos]
            have he2 : γ - 1 + (2 : ℕ) = (γ - 1 / 2) + 3 / 2 := by push_cast; ring
            rw [he2, Real.rpow_add hMpos]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM0 hMle (by linarith))
              (Real.rpow_nonneg hM0 _)
          calc |Tpow η (u + e) - Tpow η u|
              ≤ γ * (M / 4) ^ (γ - 1) * |e| := hpert
            _ ≤ 1 * (4 ^ (1 - γ) * M ^ (γ - 1)) * (Ce * M ^ 2) := by
                rw [h4]
                refine mul_le_mul ?_ he (abs_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_right hγ1.le (by positivity)
            _ = 4 ^ (1 - γ) * Ce * (M ^ (γ - 1) * M ^ 2) := by ring
            _ ≤ 4 ^ (1 - γ) * Ce * (Mmax ^ (γ - 1 / 2) * M ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hMpow (by positivity)
            _ = C₁ * M ^ (3 / 2 : ℝ) := by dsimp [C₁]; ring
        have hC : C₁ * M ^ (3 / 2 : ℝ) ≤ max C₁ C₂ * M ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hM0 _)
        have hρ_le : ρ * |Tpow η z - Tpow η b| ≤ (1 + ρ) / 2 * |Tpow η z - Tpow η b| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      · -- Subcase 2: `|z - b| > M / 4`, absorb Hölder perturbation into `δ * |T(z) - T(b)|`
        push Not at hclose
        have hlow : γ / 4 * M ^ γ ≤ |Tpow η z - Tpow η b| := by
          have hz1 : |z / M| ≤ 1 := by
            rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact hzM
          have hb1 : |b / M| ≤ 1 := by
            rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact hbM
          have hlu := Tpow_lower_unit hη0 hη1 hz1 hb1
          have hmul := mul_le_mul_of_nonneg_left hlu (Real.rpow_nonneg hMpos.le γ)
          have hR : M ^ γ * |Tpow η (z / M) - Tpow η (b / M)| = |Tpow η z - Tpow η b| := by
            rw [← abs_of_pos (Real.rpow_pos_of_pos hMpos γ), ← abs_mul, mul_sub,
              ← Tpow_mul_pos hη1 hMpos.le, ← Tpow_mul_pos hη1 hMpos.le,
              mul_div_cancel₀ _ hMpos.ne', mul_div_cancel₀ _ hMpos.ne']
          rw [hR] at hmul
          have hL : M ^ γ * (γ * |z / M - b / M|) = γ * M ^ γ * (|z - b| / M) := by
            rw [← sub_div, abs_div, abs_of_pos hMpos]; ring
          rw [hL] at hmul
          have hfrac : 1 / 4 ≤ |z - b| / M := by rw [le_div_iff₀ hMpos]; linarith
          calc γ / 4 * M ^ γ = γ * M ^ γ * (1 / 4) := by ring
            _ ≤ γ * M ^ γ * (|z - b| / M) :=
                mul_le_mul_of_nonneg_left hfrac (mul_nonneg hγ0.le (Real.rpow_nonneg hM0 _))
            _ ≤ |Tpow η z - Tpow η b| := hmul
        have hMγ_le : M ^ γ ≤ δ * γ / (8 * (Ce ^ γ + 1)) := by
          have h1 : M ≤ (δ * γ / (8 * (Ce ^ γ + 1))) ^ (1 / γ) := hbig.le.trans (min_le_right _ _)
          have h2 := Real.rpow_le_rpow hM0 h1 hγ0.le
          rw [← Real.rpow_mul (by positivity : 0 ≤ δ * γ / (8 * (Ce ^ γ + 1))),
            one_div_mul_cancel hγ0.ne', Real.rpow_one] at h2
          exact h2
        have hpert_le : |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η (b + AH.pd d * (z - b))| ≤
            δ * |Tpow η z - Tpow η b| := by
          have h1 := Tpow_holder hη0 hη1 (b + AH.pd d * (z - b) + e) (b + AH.pd d * (z - b))
          rw [add_sub_cancel_left] at h1
          have h2 : |e| ^ γ ≤ Ce ^ γ * (M ^ γ * M ^ γ) := by
            calc |e| ^ γ ≤ (Ce * M ^ 2) ^ γ := Real.rpow_le_rpow (abs_nonneg _) he hγ0.le
              _ = Ce ^ γ * (M ^ 2) ^ γ := Real.mul_rpow hCe (sq_nonneg M)
              _ = Ce ^ γ * (M ^ γ * M ^ γ) := by
                  rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM0,
                    ← Real.rpow_add hMpos]; congr 2; push_cast; ring
          have h3 : 2 * Ce ^ γ * M ^ γ ≤ δ * (γ / 4) := by
            have hbase : Ce ^ γ * M ^ γ ≤ (Ce ^ γ + 1) * (δ * γ / (8 * (Ce ^ γ + 1))) :=
              mul_le_mul (by linarith) hMγ_le (Real.rpow_nonneg hM0 _) (by positivity)
            have hne : Ce ^ γ + 1 ≠ 0 := by positivity
            have heq : (Ce ^ γ + 1) * (δ * γ / (8 * (Ce ^ γ + 1))) = δ * γ / 8 := by field_simp
            linarith
          calc |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η (b + AH.pd d * (z - b))|
              ≤ 2 * |e| ^ γ := h1
            _ ≤ 2 * (Ce ^ γ * (M ^ γ * M ^ γ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (2 * Ce ^ γ * M ^ γ) * M ^ γ := by ring
            _ ≤ (δ * (γ / 4)) * M ^ γ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM0 _)
            _ = δ * (γ / 4 * M ^ γ) := by ring
            _ ≤ δ * |Tpow η z - Tpow η b| := mul_le_mul_of_nonneg_left hlow hδ.le
        have hCnn : 0 ≤ max C₁ C₂ * M ^ (3 / 2 : ℝ) :=
          mul_nonneg (le_trans (by positivity : 0 ≤ C₁) (le_max_left _ _)) (Real.rpow_nonneg hM0 _)
        have hsumρ : ρ * |Tpow η z - Tpow η b| + δ * |Tpow η z - Tpow η b| =
            (1 + ρ) / 2 * |Tpow η z - Tpow η b| := by dsimp [δ]; ring
        linarith

end ScalarAnalysis

/-! ## §5. `UnifRem` for `|xVal|³` and `(T(x') + T(x))²` -/

section XBounds

lemma avgL_slot_eq {d : ℕ} (hd : 2 ≤ d) (φ : Fin d → ℝ) :
    DeletionTree.avgL (fun ℓ : Letter d => φ (ℓ.1 ℓ.2)) = (d : ℝ)⁻¹ * ∑ j : Fin d, φ j := by
  rw [bdc_avgL_slot hd φ, one_div]

lemma add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
  nlinarith [sq_nonneg (a - b)]

lemma hFun_pow_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (v : V) : hFun P v ^ 3 ≤ 4 * hFun P v := by
  have h0 := hFun_nonneg P v
  have h2 := hFun_le_two P v
  nlinarith [sq_nonneg (hFun P v)]

lemma avg_cube_ge {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ((d : ℝ)⁻¹ * ∑ j : Fin d, a j) ^ 3 ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, a j ^ 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ 3) := convexOn_pow 3
  have hj := hconv.map_sum_le (t := (univ : Finset (Fin d)))
    (w := fun _ => (d : ℝ)⁻¹) (p := a) (fun _ _ => inv_nonneg.2 hd0.le)
    (by simp [hd0.ne']) (fun j _ => ha j)
  simpa [smul_eq_mul, ← mul_sum] using hj

/-- `UnifRem` for `(x_i)_+³` (`static.md:34–35`). -/
lemma unifRem_xPlus3 {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (fun t w => max 0 (xVal P t w) ^ 3) B := by
  obtain ⟨Ch, hCh0, hCh⟩ := unifRem_hFun hd H_c40cost
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c₁ := cCube d / (4 * (d : ℝ) ^ 3)
  have hc₁ : 0 < c₁ := div_pos (cCube_pos hd) (by positivity)
  set MΦ := (d : ℝ) * xBound d
  have hMΦ0 : 0 ≤ MΦ := mul_nonneg hd0.le (xBound_pos hd).le
  set CE := max (MΦ + c₁ * xBound d ^ 3) ((d : ℝ) * cRec d + c₁ * 16 * cRec d ^ 3)
  have hCE0 : 0 ≤ CE := le_trans (add_nonneg hMΦ0 (mul_nonneg hc₁.le (pow_nonneg (xBound_pos hd).le 3)))
    (le_max_left _ _)
  refine ⟨(MΦ + CE * Ch) / c₁, div_nonneg (add_nonneg hMΦ0 (mul_nonneg hCE0 hCh0)) hc₁.le,
    fun V _ _ P => ?_⟩
  let Φ : Fn d := fun t w => bMap d (xVal P t w)
  let Y : Fn d := fun t w => c₁ * max 0 (xVal P t w) ^ 3
  have hΦ0 : ∀ t w, 0 ≤ Φ t w := fun t w => bMap_nonneg hd _
  have hΦM : ∀ t w, Φ t w ≤ MΦ := fun t w => bMap_le_bound hd (xVal_abs_le hd P t w)
  have hl : ∀ t (w : Word d t), P.bareLiveP t w →
      Φ t w + Y t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) +
        CE * SCClkRows.curVal P (hFun P) t w := by
    intro t w hw
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      have hcur : SCClkRows.curVal P (hFun P) t w = hFun P bs.cur := by
        unfold SCClkRows.curVal; rw [hb]
      rw [hcur]
      obtain ⟨hcurS, -, hroot, hpred⟩ := bareRun_inv P w bs hb
      by_cases hfull : P.GS.degree bs.cur = d + 1
      · -- Full vertex: `bs.pred` must be `some u`
        cases hp : bs.pred with
        | none =>
          have hrt := hroot hp
          have hdeg := root_degree_le_d P
          rw [hrt] at hfull; omega
        | some u =>
          obtain ⟨-, huv⟩ := hpred u hp
          obtain ⟨wch, hwslot, hwinj, hwN, hweq⟩ := full_slots_exist hd P hfull huv
          have hwS : ∀ j, wch j ∈ P.S := fun j =>
            ((P.GS.mem_neighborFinset bs.cur _).1 (mem_of_mem_erase (hwN j))).2.2
          have havg : DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) =
              (d : ℝ)⁻¹ * ∑ j : Fin d, bMap d (xEdge P bs.cur (wch j)) := by
            have he : (fun ℓ : Letter d => Φ (t + 1) (ext w ℓ)) =
                fun ℓ => bMap d (xEdge P bs.cur (wch (ℓ.1 ℓ.2))) := by
              funext ℓ; dsimp [Φ]; rw [xVal_full_ext P w hb hp wch hwslot hwS ℓ]
            rw [he]; exact avgL_slot_eq hd (fun j => bMap d (xEdge P bs.cur (wch j)))
          rw [havg]
          set m := (d : ℝ)⁻¹ * ∑ j : Fin d, xEdge P bs.cur (wch j)
          have hm1 : xMin d ≤ m := by
            dsimp [m]
            have : ∑ _j : Fin d, xMin d ≤ ∑ j : Fin d, xEdge P bs.cur (wch j) :=
              sum_le_sum fun j _ => (xEdge_mem hd P bs.cur (wch j)).1
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
          have hx_eq : xVal P t w = xEdge P u bs.cur := xVal_live_eq P w bs u hb hp
          have herr : |xVal P t w - fMap d m| ≤ cRec d * hFun P bs.cur := by
            rw [hx_eq]
            exact (xEdge_rec_err hd P hfull huv wch hwinj hweq).trans
              (mul_le_mul_of_nonneg_left (hStar_le_hFun P bs.cur) (cRec_nonneg hd))
          set δ := xVal P t w - fMap d m
          have hδ_le : |δ| ≤ cRec d * hFun P bs.cur := herr
          have hδ3 : |δ| ^ 3 ≤ 4 * cRec d ^ 3 * hFun P bs.cur := by
            calc |δ| ^ 3 ≤ (cRec d * hFun P bs.cur) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ_le 3
              _ = cRec d ^ 3 * hFun P bs.cur ^ 3 := mul_pow _ _ _
              _ ≤ cRec d ^ 3 * (4 * hFun P bs.cur) :=
                  mul_le_mul_of_nonneg_left (hFun_pow_le P bs.cur) (pow_nonneg (cRec_nonneg hd) 3)
              _ = 4 * cRec d ^ 3 * hFun P bs.cur := by ring
          have hb_lip : bMap d (xVal P t w) ≤ bMap d (fMap d m) + (d : ℝ) * |δ| := by
            have := (abs_le.1 (bMap_lipschitz hd (xVal P t w) (fMap d m))).2
            linarith
          have hb_avg : bMap d m ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, bMap d (xEdge P bs.cur (wch j)) :=
            bMap_avg_le hd (fun j => xEdge P bs.cur (wch j))
          have hCE_ge : (d : ℝ) * cRec d + c₁ * 16 * cRec d ^ 3 ≤ CE := le_max_right _ _
          have hCE_mul := mul_le_mul_of_nonneg_right hCE_ge (hFun_nonneg P bs.cur)
          dsimp [Φ, Y]
          rcases le_total 0 m with hm0 | hm0
          · have hf0 : fMap d m ≤ 0 := by linarith [neg_fMap_nonneg_of_nonneg hd hm0]
            have hxp : max 0 (xVal P t w) ≤ |δ| :=
              max_le (abs_nonneg _) (by have := (abs_le.1 (le_refl |δ|)).2; dsimp [δ] at *; linarith)
            have hxp3 : max 0 (xVal P t w) ^ 3 ≤ 4 * cRec d ^ 3 * hFun P bs.cur :=
              (pow_le_pow_left₀ (le_max_left _ _) hxp 3).trans hδ3
            have hbf := bMap_fMap_le hd m
            have hd_err : (d : ℝ) * |δ| ≤ (d : ℝ) * cRec d * hFun P bs.cur := by
              calc (d : ℝ) * |δ| ≤ (d : ℝ) * (cRec d * hFun P bs.cur) :=
                    mul_le_mul_of_nonneg_left hδ_le hd0.le
                _ = (d : ℝ) * cRec d * hFun P bs.cur := by ring
            have hnn_c : 0 ≤ c₁ * 12 * cRec d ^ 3 * hFun P bs.cur := by
              have := cRec_nonneg hd; have := hFun_nonneg P bs.cur; positivity
            nlinarith
          · have hf_le : fMap d m ≤ (d : ℝ) * (-m) := by
              have h := (fMap_antitone_and_lip hd hm0).2
              rw [fMap_zero hd, sub_zero, zero_sub] at h; exact h
            have hxp : max 0 (xVal P t w) ≤ (d : ℝ) * (-m) + |δ| :=
              max_le (add_nonneg (mul_nonneg hd0.le (by linarith)) (abs_nonneg _))
                (by dsimp [δ]; linarith [le_abs_self (xVal P t w - fMap d m)])
            have hxp3 : max 0 (xVal P t w) ^ 3 ≤
                4 * (d : ℝ) ^ 3 * (-m) ^ 3 + 16 * cRec d ^ 3 * hFun P bs.cur := by
              calc max 0 (xVal P t w) ^ 3 ≤ ((d : ℝ) * (-m) + |δ|) ^ 3 :=
                    pow_le_pow_left₀ (le_max_left _ _) hxp 3
                _ ≤ 4 * ((d : ℝ) * (-m)) ^ 3 + 4 * |δ| ^ 3 :=
                    add_cube_le (mul_nonneg hd0.le (by linarith)) (abs_nonneg _)
                _ = 4 * (d : ℝ) ^ 3 * (-m) ^ 3 + 4 * |δ| ^ 3 := by rw [mul_pow]; ring
                _ ≤ 4 * (d : ℝ) ^ 3 * (-m) ^ 3 + 4 * (4 * cRec d ^ 3 * hFun P bs.cur) := by linarith
                _ = 4 * (d : ℝ) ^ 3 * (-m) ^ 3 + 16 * cRec d ^ 3 * hFun P bs.cur := by ring
            have hloss := bMap_fMap_cubic_loss hd hm1 hm0
            have hc1_eq : c₁ * (4 * (d : ℝ) ^ 3 * (-m) ^ 3) = cCube d * (-m) ^ 3 := by
              dsimp [c₁]; field_simp [hd0.ne']
            have hd_err : (d : ℝ) * |δ| ≤ (d : ℝ) * cRec d * hFun P bs.cur := by
              calc (d : ℝ) * |δ| ≤ (d : ℝ) * (cRec d * hFun P bs.cur) :=
                    mul_le_mul_of_nonneg_left hδ_le hd0.le
                _ = (d : ℝ) * cRec d * hFun P bs.cur := by ring
            have hc1_xp := mul_le_mul_of_nonneg_left hxp3 hc₁.le
            rw [mul_add, hc1_eq] at hc1_xp
            linarith
      · -- Deficient vertex: `1 ≤ hFun P bs.cur`
        have hdef : P.GS.degree bs.cur < d + 1 := lt_of_le_of_ne (P.GS_degree_le bs.cur) hfull
        have hh1 : 1 ≤ hFun P bs.cur := one_le_hFun_of_def P hdef
        have hΦle := hΦM t w
        have hYle : Y t w ≤ c₁ * xBound d ^ 3 := by
          dsimp [Y]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) ?_ 3) hc₁.le
          exact max_le (xBound_pos hd).le ((le_abs_self _).trans (xVal_abs_le hd P t w))
        have havg_nn : 0 ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) :=
          DeletionTree.am_avgL_nonneg fun ℓ => hΦ0 (t + 1) (ext w ℓ)
        have hCE_ge : MΦ + c₁ * xBound d ^ 3 ≤ CE := le_max_left _ _
        nlinarith
  have hdd : ∀ t (w : Word d t), ¬ P.bareLiveP t w →
      Φ t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t w hw
    have he : (fun ℓ : Letter d => Φ (t + 1) (ext w ℓ)) = fun _ => Φ t w := by
      funext ℓ; dsimp [Φ]; rw [xVal_dead_ext P w hw ℓ]
    rw [he, DeletionTree.am_avgL_const hd]
  have hur := unifRem_of_pot hd P.bareLiveP (bareLiveP_closed P) Φ Y
    (SCClkRows.curVal P (hFun P)) hΦ0 hΦM hCE0 (hCh V P) hl hdd
  have hsc := unifRem_smul (c := c₁⁻¹) (inv_nonneg.2 hc₁.le) hur
  rw [← div_eq_inv_mul] at hsc
  refine unifRem_mono (fun t w _ => ?_) hsc
  dsimp [Y]; field_simp; exact le_rfl

/-- `UnifRem` for `|x_i|³` (`static.md:35–36`). -/
lemma unifRem_xAbs3 {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (fun t w => |xVal P t w| ^ 3) B := by
  obtain ⟨Bp, hBp0, hBp⟩ := unifRem_xPlus3 hd H_c40cost
  obtain ⟨Ch, hCh0, hCh⟩ := unifRem_hFun hd H_c40cost
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set C1 := 4 * (d : ℝ) ^ 3
  set C2 := max (xBound d ^ 3) (16 * cRec d ^ 3)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := le_trans (pow_nonneg (xBound_pos hd).le 3) (le_max_left _ _)
  refine ⟨Bp + (C1 * (Bp + xBound d ^ 3) + C2 * Ch),
    by have := pow_nonneg (xBound_pos hd).le 3; positivity, fun V _ _ P => ?_⟩
  have hshift := unifRem_shift hd P.bareLiveP (bareLiveP_closed P)
    (fun t w => max 0 (xVal P t w) ^ 3) hBp0 (pow_nonneg (xBound_pos hd).le 3)
    (fun t w => pow_le_pow_left₀ (le_max_left _ _)
      (max_le (xBound_pos hd).le ((le_abs_self _).trans (xVal_abs_le hd P t w))) 3)
    (hBp V P)
  have hminus : UnifRem P.bareLiveP (fun t w => max 0 (-xVal P t w) ^ 3)
      (C1 * (Bp + xBound d ^ 3) + C2 * Ch) := by
    refine unifRem_mono (fun t w hw => ?_)
      (unifRem_add (unifRem_smul hC1 hshift) (unifRem_smul hC2 (hCh V P)))
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      have hcur : SCClkRows.curVal P (hFun P) t w = hFun P bs.cur := by
        unfold SCClkRows.curVal; rw [hb]
      rw [hcur]
      obtain ⟨-, -, hroot, hpred⟩ := bareRun_inv P w bs hb
      by_cases hfull : P.GS.degree bs.cur = d + 1
      · cases hp : bs.pred with
        | none =>
          have := root_degree_le_d P; rw [hroot hp] at hfull; omega
        | some u =>
          obtain ⟨-, huv⟩ := hpred u hp
          obtain ⟨wch, hwslot, hwinj, hwN, hweq⟩ := full_slots_exist hd P hfull huv
          have hwS : ∀ j, wch j ∈ P.S := fun j =>
            ((P.GS.mem_neighborFinset bs.cur _).1 (mem_of_mem_erase (hwN j))).2.2
          have havg : DeletionTree.avgL (fun ℓ => max 0 (xVal P (t + 1) (ext w ℓ)) ^ 3) =
              (d : ℝ)⁻¹ * ∑ j : Fin d, max 0 (xEdge P bs.cur (wch j)) ^ 3 := by
            have he : (fun ℓ : Letter d => max 0 (xVal P (t + 1) (ext w ℓ)) ^ 3) =
                fun ℓ => max 0 (xEdge P bs.cur (wch (ℓ.1 ℓ.2))) ^ 3 := by
              funext ℓ; rw [xVal_full_ext P w hb hp wch hwslot hwS ℓ]
            rw [he]; exact avgL_slot_eq hd (fun j => max 0 (xEdge P bs.cur (wch j)) ^ 3)
          rw [havg]
          set m := (d : ℝ)⁻¹ * ∑ j : Fin d, xEdge P bs.cur (wch j)
          have hm_le : max 0 m ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, max 0 (xEdge P bs.cur (wch j)) := by
            refine max_le (mul_nonneg (inv_nonneg.2 hd0.le) (sum_nonneg fun _ _ => le_max_left _ _)) ?_
            exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_max_right _ _) (inv_nonneg.2 hd0.le)
          have hm3_le : max 0 m ^ 3 ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, max 0 (xEdge P bs.cur (wch j)) ^ 3 :=
            (pow_le_pow_left₀ (le_max_left _ _) hm_le 3).trans
              (avg_cube_ge hd (fun j => max 0 (xEdge P bs.cur (wch j))) (fun _ => le_max_left _ _))
          have hx_eq : xVal P t w = xEdge P u bs.cur := xVal_live_eq P w bs u hb hp
          set δ := xVal P t w - fMap d m
          have hδ_le : |δ| ≤ cRec d * hFun P bs.cur := by
            dsimp [δ]; rw [hx_eq]
            exact (xEdge_rec_err hd P hfull huv wch hwinj hweq).trans
              (mul_le_mul_of_nonneg_left (hStar_le_hFun P bs.cur) (cRec_nonneg hd))
          have hnf_le : -fMap d m ≤ (d : ℝ) * max 0 m := by
            rcases le_total m 0 with hm0 | hm0
            · exact (neg_fMap_nonpos_of_nonpos hd hm0).trans (mul_nonneg hd0.le (le_max_left _ _))
            · have h := (fMap_antitone_and_lip hd hm0).2
              rw [fMap_zero hd, zero_sub, sub_zero] at h
              rw [max_eq_right hm0]; exact h
          have hxm : max 0 (-xVal P t w) ≤ (d : ℝ) * max 0 m + |δ| :=
            max_le (add_nonneg (mul_nonneg hd0.le (le_max_left _ _)) (abs_nonneg _))
              (by dsimp [δ]; linarith [neg_le_abs (xVal P t w - fMap d m)])
          have hδ3 : |δ| ^ 3 ≤ 4 * cRec d ^ 3 * hFun P bs.cur := by
            calc |δ| ^ 3 ≤ (cRec d * hFun P bs.cur) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ_le 3
              _ = cRec d ^ 3 * hFun P bs.cur ^ 3 := mul_pow _ _ _
              _ ≤ cRec d ^ 3 * (4 * hFun P bs.cur) :=
                  mul_le_mul_of_nonneg_left (hFun_pow_le P bs.cur) (pow_nonneg (cRec_nonneg hd) 3)
              _ = 4 * cRec d ^ 3 * hFun P bs.cur := by ring
          calc max 0 (-xVal P t w) ^ 3 ≤ ((d : ℝ) * max 0 m + |δ|) ^ 3 :=
                pow_le_pow_left₀ (le_max_left _ _) hxm 3
            _ ≤ 4 * ((d : ℝ) * max 0 m) ^ 3 + 4 * |δ| ^ 3 :=
                add_cube_le (mul_nonneg hd0.le (le_max_left _ _)) (abs_nonneg _)
            _ = C1 * max 0 m ^ 3 + 4 * |δ| ^ 3 := by dsimp [C1]; rw [mul_pow]; ring
            _ ≤ C1 * ((d : ℝ)⁻¹ * ∑ j : Fin d, max 0 (xEdge P bs.cur (wch j)) ^ 3) +
                  16 * cRec d ^ 3 * hFun P bs.cur := by
                have := mul_le_mul_of_nonneg_left hm3_le hC1; linarith
            _ ≤ C1 * ((d : ℝ)⁻¹ * ∑ j : Fin d, max 0 (xEdge P bs.cur (wch j)) ^ 3) +
                  C2 * hFun P bs.cur := by
                have := mul_le_mul_of_nonneg_right (le_max_right (xBound d ^ 3) (16 * cRec d ^ 3))
                  (hFun_nonneg P bs.cur)
                linarith
      · have hdef : P.GS.degree bs.cur < d + 1 := lt_of_le_of_ne (P.GS_degree_le bs.cur) hfull
        have hh1 : 1 ≤ hFun P bs.cur := one_le_hFun_of_def P hdef
        have havg_nn : 0 ≤ DeletionTree.avgL (fun ℓ => max 0 (xVal P (t + 1) (ext w ℓ)) ^ 3) :=
          DeletionTree.am_avgL_nonneg fun ℓ => pow_nonneg (le_max_left _ _) 3
        have hxm_le : max 0 (-xVal P t w) ^ 3 ≤ xBound d ^ 3 :=
          pow_le_pow_left₀ (le_max_left _ _)
            (max_le (xBound_pos hd).le ((neg_le_abs _).trans (xVal_abs_le hd P t w))) 3
        have hC2_ge : xBound d ^ 3 ≤ C2 := le_max_left _ _
        nlinarith
  refine unifRem_mono (fun t w _ => ?_) (unifRem_add (hBp V P) hminus)
  rcases le_total 0 (xVal P t w) with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith : -xVal P t w ≤ 0),
      zero_pow (by norm_num), add_zero]
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith : 0 ≤ -xVal P t w),
      zero_pow (by norm_num), zero_add]

/-- Squared alternating `T(x)` step difference: `(T(x_{i+1}) + T(x_i))²`, `0` at `t = 0`. -/
def TxEdge {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (η : ℝ) :
    Fn d
  | 0, _ => 0
  | t + 1, w => (Tpow η (xVal P (t + 1) w) + Tpow η (xVal P t (Fin.tail w))) ^ 2

lemma TxEdge_le_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) {η : ℝ} (hη1 : η < 1) :
    ∀ t (w : Word d t), TxEdge P η t w ≤ 4 * xBound d ^ (2 - η)
  | 0, _ => by simp only [TxEdge]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (xBound_pos hd).le _)
  | t + 1, w => by
    simp only [TxEdge]
    have h1 : |Tpow η (xVal P (t + 1) w)| ≤ xBound d ^ (1 - η / 2) := by
      rw [Tpow_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (xVal_abs_le hd P _ _) (by linarith)
    have h2 : |Tpow η (xVal P t (Fin.tail w))| ≤ xBound d ^ (1 - η / 2) := by
      rw [Tpow_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (xVal_abs_le hd P _ _) (by linarith)
    have h3 : |Tpow η (xVal P (t + 1) w) + Tpow η (xVal P t (Fin.tail w))| ≤ 2 * xBound d ^ (1 - η / 2) :=
      (abs_add_le _ _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, mul_pow] at hsq
    have hpow : (xBound d ^ (1 - η / 2)) ^ 2 = xBound d ^ (2 - η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (xBound_pos hd).le]; congr 1; ring
    rw [hpow] at hsq; linarith

lemma fMap_mem_xBound {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm2 : m ≤ xMax d) :
    |fMap d m| ≤ xBound d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq0 := qd_pos hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have h1 : fMap d m ≤ xMax d := by
    unfold fMap xMax
    have hge : qd d ≤ qd d + AH.pd d * Real.exp ((d : ℝ) * m) := by
      linarith [mul_pos hp0 (Real.exp_pos ((d : ℝ) * m))]
    have := Real.log_le_log hq0 hge
    rw [Real.log_div one_ne_zero hq0.ne', Real.log_one, zero_sub]
    linarith
  have h2 : xMin d ≤ fMap d m := by
    have hexp_le : Real.exp ((d : ℝ) * m) ≤ (qd d ^ d)⁻¹ := by
      have hle : Real.exp ((d : ℝ) * m) ≤ Real.exp ((d : ℝ) * xMax d) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm2 hd0.le)
      have heq : Real.exp ((d : ℝ) * xMax d) = (qd d ^ d)⁻¹ := by
        unfold xMax
        rw [Real.exp_nat_mul, Real.exp_log (div_pos one_pos hq0), one_div, inv_pow]
      rwa [heq] at hle
    have harg_le : qd d + AH.pd d * Real.exp ((d : ℝ) * m) ≤ (1 + lamc d) * qd d := by
      have hlam : AH.pd d * (qd d ^ d)⁻¹ = lamc d * qd d := by
        rw [lamc_eq hd]; unfold AH.pd
        have hqne : qd d ≠ 0 := hq0.ne'
        rw [pow_succ]; field_simp
      calc qd d + AH.pd d * Real.exp ((d : ℝ) * m)
          ≤ qd d + AH.pd d * (qd d ^ d)⁻¹ := by nlinarith
        _ = qd d + lamc d * qd d := by rw [hlam]
        _ = (1 + lamc d) * qd d := by ring
    unfold xMin fMap
    rw [Real.log_div one_ne_zero (by have := lamc_pos hd; positivity), Real.log_one, zero_sub]
    have := Real.log_le_log (fMap_arg_pos hd m) harg_le
    linarith
  rw [abs_le]; unfold xBound
  exact ⟨by linarith [le_max_left (-xMin d) (xMax d)], h1.trans (le_max_right _ _)⟩

/-- Child `T`-variance at full bare-live vertices, `0` otherwise. -/
def varTFn {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (η : ℝ) :
    Fn d := fun t w =>
  match P.bareRun w with
  | none => 0
  | some bs =>
    if P.GS.degree bs.cur = d + 1 then
      match bs.pred with
      | none => 0
      | some _ =>
        DeletionTree.avgL (fun ℓ =>
          (Tpow η (xVal P (t + 1) (ext w ℓ)) -
            Tpow η (DeletionTree.avgL (fun ℓ' => xVal P (t + 1) (ext w ℓ')))) ^ 2)
    else 0

/-- Step A of `unifRem_TxEdge`: `UnifRem` for `varTFn` via `psiMap` telescoping (`static.md:38–39`). -/
lemma unifRem_varTFn {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (varTFn P η) B := by
  obtain ⟨Ch, hCh0, hCh⟩ := unifRem_hFun hd H_c40cost
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set cGap : ℝ := (2 - η) * (1 - η) * (d : ℝ) ^ (-η) / (64 * (d : ℝ))
  have hcGap : 0 < cGap := by
    dsimp [cGap]
    have : 0 < (d : ℝ) ^ (-η) := Real.rpow_pos_of_pos hd0 _
    have h1 : 0 < 2 - η := by linarith
    have h2 : 0 < 1 - η := by linarith
    positivity
  set MΨ := ((d : ℝ) * xBound d) ^ (2 - η)
  have hMΨ0 : 0 ≤ MΨ := Real.rpow_nonneg (mul_nonneg hd0.le (xBound_pos hd).le) _
  set LΨ := (2 - η) * ((d : ℝ) * xBound d) ^ (1 - η) * (d : ℝ)
  have hLΨ0 : 0 ≤ LΨ :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (mul_nonneg hd0.le (xBound_pos hd).le) _)) hd0.le
  set CEΨ := max MΨ (LΨ * cRec d)
  have hCEΨ0 : 0 ≤ CEΨ := le_trans hMΨ0 (le_max_left _ _)
  refine ⟨(MΨ + CEΨ * Ch) / cGap, div_nonneg (add_nonneg hMΨ0 (mul_nonneg hCEΨ0 hCh0)) hcGap.le,
    fun V _ _ P => ?_⟩
  let Φ : Fn d := fun t w => psiMap d η (xVal P t w)
  let Y : Fn d := fun t w => cGap * varTFn P η t w
  have hΦ0 : ∀ t w, 0 ≤ Φ t w := fun t w => psiMap_nonneg hd η _
  have hΦM : ∀ t w, Φ t w ≤ MΨ := fun t w => psiMap_le_bound hd hη1 (xVal_abs_le hd P t w)
  have hl : ∀ t (w : Word d t), P.bareLiveP t w →
      Φ t w + Y t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) +
        CEΨ * SCClkRows.curVal P (hFun P) t w := by
    intro t w hw
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      have hcur : SCClkRows.curVal P (hFun P) t w = hFun P bs.cur := by
        unfold SCClkRows.curVal; rw [hb]
      rw [hcur]
      obtain ⟨-, -, hroot, hpred⟩ := bareRun_inv P w bs hb
      by_cases hfull : P.GS.degree bs.cur = d + 1
      · cases hp : bs.pred with
        | none =>
          have := root_degree_le_d P; rw [hroot hp] at hfull; omega
        | some u =>
          obtain ⟨-, huv⟩ := hpred u hp
          obtain ⟨wch, hwslot, hwinj, hwN, hweq⟩ := full_slots_exist hd P hfull huv
          have hwS : ∀ j, wch j ∈ P.S := fun j =>
            ((P.GS.mem_neighborFinset bs.cur _).1 (mem_of_mem_erase (hwN j))).2.2
          set m := (d : ℝ)⁻¹ * ∑ j : Fin d, xEdge P bs.cur (wch j)
          have hm_eq : DeletionTree.avgL (fun ℓ' => xVal P (t + 1) (ext w ℓ')) = m := by
            have he : (fun ℓ' : Letter d => xVal P (t + 1) (ext w ℓ')) =
                fun ℓ' => xEdge P bs.cur (wch (ℓ'.1 ℓ'.2)) := by
              funext ℓ'; exact xVal_full_ext P w hb hp wch hwslot hwS ℓ'
            rw [he]; exact avgL_slot_eq hd (fun j => xEdge P bs.cur (wch j))
          have hvar_eq : varTFn P η t w = (d : ℝ)⁻¹ * ∑ j : Fin d,
              (Tpow η (xEdge P bs.cur (wch j)) - Tpow η m) ^ 2 := by
            unfold varTFn; rw [hb]; dsimp only; rw [if_pos hfull, hp]; dsimp only; rw [hm_eq]
            have he : (fun ℓ : Letter d => (Tpow η (xVal P (t + 1) (ext w ℓ)) - Tpow η m) ^ 2) =
                fun ℓ => (Tpow η (xEdge P bs.cur (wch (ℓ.1 ℓ.2))) - Tpow η m) ^ 2 := by
              funext ℓ; rw [xVal_full_ext P w hb hp wch hwslot hwS ℓ]
            rw [he]; exact avgL_slot_eq hd (fun j => (Tpow η (xEdge P bs.cur (wch j)) - Tpow η m) ^ 2)
          have havgΨ : DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) =
              (d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (xEdge P bs.cur (wch j)) := by
            have he : (fun ℓ : Letter d => Φ (t + 1) (ext w ℓ)) =
                fun ℓ => psiMap d η (xEdge P bs.cur (wch (ℓ.1 ℓ.2))) := by
              funext ℓ; dsimp [Φ]; rw [xVal_full_ext P w hb hp wch hwslot hwS ℓ]
            rw [he]; exact avgL_slot_eq hd (fun j => psiMap d η (xEdge P bs.cur (wch j)))
          have hgap := varT_le_jensen_gap hd hη0 hη1 (fun j => xEdge P bs.cur (wch j))
          have hgap' : cGap * varTFn P η t w ≤
              DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) - psiMap d η m := by
            rw [hvar_eq, havgΨ]
            have hne : (2 - η) * (1 - η) * (d : ℝ) ^ (-η) ≠ 0 :=
              (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hd0 _)).ne'
            have hcprod : cGap * (64 * (d : ℝ) / ((2 - η) * (1 - η) * (d : ℝ) ^ (-η))) = 1 := by
              dsimp [cGap]; rw [div_mul_div_comm, mul_comm (64 * (d : ℝ))]; exact div_self (by
                have h64 : (64 * (d : ℝ)) ≠ 0 := by positivity
                exact mul_ne_zero hne h64)
            calc cGap * ((d : ℝ)⁻¹ * ∑ j : Fin d, (Tpow η (xEdge P bs.cur (wch j)) - Tpow η m) ^ 2)
                ≤ cGap * (64 * (d : ℝ) / ((2 - η) * (1 - η) * (d : ℝ) ^ (-η)) *
                    ((d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (xEdge P bs.cur (wch j)) - psiMap d η m)) :=
                  mul_le_mul_of_nonneg_left hgap hcGap.le
              _ = (cGap * (64 * (d : ℝ) / ((2 - η) * (1 - η) * (d : ℝ) ^ (-η)))) *
                    ((d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (xEdge P bs.cur (wch j)) - psiMap d η m) := by ring
              _ = (d : ℝ)⁻¹ * ∑ j : Fin d, psiMap d η (xEdge P bs.cur (wch j)) - psiMap d η m := by
                  rw [hcprod, one_mul]
          have hm2 : m ≤ xMax d := by
            dsimp [m]
            have : ∑ j : Fin d, xEdge P bs.cur (wch j) ≤ ∑ _j : Fin d, xMax d :=
              sum_le_sum fun j _ => (xEdge_mem hd P _ _).2
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
          have hfm_abs : |fMap d m| ≤ xBound d := fMap_mem_xBound hd hm2
          have hlip := psiMap_lipschitz_on hd hη1 (xVal_abs_le hd P t w) hfm_abs
          have hpsi_f : psiMap d η (fMap d m) ≤ psiMap d η m :=
            Real.rpow_le_rpow (bMap_nonneg hd _) (bMap_fMap_le hd m) (by linarith)
          have hx_eq : xVal P t w = xEdge P u bs.cur := xVal_live_eq P w bs u hb hp
          have herr : |xVal P t w - fMap d m| ≤ cRec d * hFun P bs.cur := by
            rw [hx_eq]
            exact (xEdge_rec_err hd P hfull huv wch hwinj hweq).trans
              (mul_le_mul_of_nonneg_left (hStar_le_hFun P bs.cur) (cRec_nonneg hd))
          have h1 : Φ t w - psiMap d η m ≤ CEΨ * hFun P bs.cur := by
            have habs := (abs_le.1 hlip).2
            calc Φ t w - psiMap d η m ≤ psiMap d η (xVal P t w) - psiMap d η (fMap d m) := by
                  dsimp [Φ]; linarith
              _ ≤ LΨ * |xVal P t w - fMap d m| := habs
              _ ≤ LΨ * (cRec d * hFun P bs.cur) := mul_le_mul_of_nonneg_left herr hLΨ0
              _ = (LΨ * cRec d) * hFun P bs.cur := by ring
              _ ≤ CEΨ * hFun P bs.cur := mul_le_mul_of_nonneg_right (le_max_right _ _) (hFun_nonneg P bs.cur)
          dsimp [Y]; linarith
      · have hdef : P.GS.degree bs.cur < d + 1 := lt_of_le_of_ne (P.GS_degree_le bs.cur) hfull
        have hh1 : 1 ≤ hFun P bs.cur := one_le_hFun_of_def P hdef
        have hvar0 : varTFn P η t w = 0 := by unfold varTFn; rw [hb]; dsimp only; rw [if_neg hfull]
        have havg_nn : 0 ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) :=
          DeletionTree.am_avgL_nonneg fun ℓ => hΦ0 (t + 1) (ext w ℓ)
        dsimp [Y]; rw [hvar0, mul_zero, add_zero]
        have hΦle := hΦM t w
        have hCE_ge : MΨ ≤ CEΨ := le_max_left _ _
        nlinarith
  have hdd : ∀ t (w : Word d t), ¬ P.bareLiveP t w →
      Φ t w ≤ DeletionTree.avgL (fun ℓ => Φ (t + 1) (ext w ℓ)) := by
    intro t w hw
    have he : (fun ℓ : Letter d => Φ (t + 1) (ext w ℓ)) = fun _ => Φ t w := by
      funext ℓ; dsimp [Φ]; rw [xVal_dead_ext P w hw ℓ]
    rw [he, DeletionTree.am_avgL_const hd]
  have hur := unifRem_of_pot hd P.bareLiveP (bareLiveP_closed P) Φ Y
    (SCClkRows.curVal P (hFun P)) hΦ0 hΦM hCEΨ0 (hCh V P) hl hdd
  have hsc := unifRem_smul (c := cGap⁻¹) (inv_nonneg.2 hcGap.le) hur
  rw [← div_eq_inv_mul] at hsc
  refine unifRem_mono (fun t w _ => ?_) hsc
  dsimp [Y]; field_simp; exact le_rfl

/-- `UnifRem` for `(T(x_{i+1}) + T(x_i))²` (`static.md:38–42`). -/
lemma unifRem_TxEdge {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (TxEdge P η) B := by
  obtain ⟨Ch, hCh0, hCh⟩ := unifRem_hFun hd H_c40cost
  obtain ⟨Bx3, hBx30, hBx3⟩ := unifRem_xAbs3 hd H_c40cost
  obtain ⟨Bvar, hBvar0, hBvar⟩ := unifRem_varTFn hd H_c40cost hη0 hη1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set MTx := 4 * xBound d ^ (2 - η)
  have hMTx0 : 0 ≤ MTx := mul_nonneg (by norm_num) (Real.rpow_nonneg (xBound_pos hd).le _)
  set Cfm := (cFsq d * (min (cFlin d) 1) ^ (-η / 2)) ^ 2 * xBound d ^ (1 - η)
  have hCfm0 : 0 ≤ Cfm := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (xBound_pos hd).le _)
  set Cmx := 4 * Cfm * (cFlin d)⁻¹ ^ 3
  have hCmx0 : 0 ≤ Cmx := mul_nonneg (mul_nonneg (by norm_num) hCfm0) (pow_nonneg (inv_nonneg.2 (cFlin_pos hd).le) 3)
  set Cmh := 16 * Cfm * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3 +
    4 * (2 * cRec d) ^ (1 - η) * cRec d
  set Cdef := max MTx (4 * Cmh)
  have hCdef0 : 0 ≤ Cdef := le_trans hMTx0 (le_max_left _ _)
  set Bavg := 2 * Bvar + 4 * Cmx * Bx3 + Cdef * Ch
  have hBavg0 : 0 ≤ Bavg := by positivity
  refine ⟨MTx + Bavg, add_nonneg hMTx0 hBavg0, fun V _ _ P => ?_⟩
  classical
  have havg_Tx : UnifRem P.bareLiveP
      (fun t w => DeletionTree.avgL
        (fun ℓ => if P.bareLiveP (t + 1) (ext w ℓ) then TxEdge P η (t + 1) (ext w ℓ) else 0)) Bavg := by
    refine unifRem_mono (fun t w hw => ?_)
      (unifRem_add (unifRem_add (unifRem_smul (by norm_num : (0 : ℝ) ≤ 2) (hBvar V P))
        (unifRem_smul (by positivity : 0 ≤ 4 * Cmx) (hBx3 V P)))
        (unifRem_smul hCdef0 (hCh V P)))
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      have hcur : SCClkRows.curVal P (hFun P) t w = hFun P bs.cur := by
        unfold SCClkRows.curVal; rw [hb]
      rw [hcur]
      obtain ⟨-, -, hroot, hpred⟩ := bareRun_inv P w bs hb
      have hdrop : DeletionTree.avgL
          (fun ℓ => if P.bareLiveP (t + 1) (ext w ℓ) then TxEdge P η (t + 1) (ext w ℓ) else 0) ≤
          DeletionTree.avgL (fun ℓ => (Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t w)) ^ 2) := by
        refine DeletionTree.am_avgL_mono fun ℓ => ?_
        split_ifs
        · simp [TxEdge, s1_ext_tail]
        · exact sq_nonneg _
      by_cases hfull : P.GS.degree bs.cur = d + 1
      · cases hp : bs.pred with
        | none =>
          have := root_degree_le_d P; rw [hroot hp] at hfull; omega
        | some u =>
          obtain ⟨-, huv⟩ := hpred u hp
          obtain ⟨wch, hwslot, hwinj, hwN, hweq⟩ := full_slots_exist hd P hfull huv
          have hwS : ∀ j, wch j ∈ P.S := fun j =>
            ((P.GS.mem_neighborFinset bs.cur _).1 (mem_of_mem_erase (hwN j))).2.2
          set m := DeletionTree.avgL (fun ℓ' => xVal P (t + 1) (ext w ℓ'))
          have hm_eq : m = (d : ℝ)⁻¹ * ∑ j : Fin d, xEdge P bs.cur (wch j) := by
            dsimp [m]
            have he : (fun ℓ' : Letter d => xVal P (t + 1) (ext w ℓ')) =
                fun ℓ' => xEdge P bs.cur (wch (ℓ'.1 ℓ'.2)) := by
              funext ℓ'; exact xVal_full_ext P w hb hp wch hwslot hwS ℓ'
            rw [he]; exact avgL_slot_eq hd (fun j => xEdge P bs.cur (wch j))
          have hm1 : xMin d ≤ m := by
            rw [hm_eq]
            have : ∑ _j : Fin d, xMin d ≤ ∑ j : Fin d, xEdge P bs.cur (wch j) :=
              sum_le_sum fun j _ => (xEdge_mem hd P bs.cur (wch j)).1
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
          have hm2 : m ≤ xMax d := by
            rw [hm_eq]
            have : ∑ j : Fin d, xEdge P bs.cur (wch j) ≤ ∑ _j : Fin d, xMax d :=
              sum_le_sum fun j _ => (xEdge_mem hd P bs.cur (wch j)).2
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hd0.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul] at this
          have hvar_eq : varTFn P η t w = DeletionTree.avgL
              (fun ℓ => (Tpow η (xVal P (t + 1) (ext w ℓ)) - Tpow η m) ^ 2) := by
            unfold varTFn; rw [hb]; dsimp only; rw [if_pos hfull, hp]
          have hpt : ∀ ℓ : Letter d,
              (Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t w)) ^ 2 ≤
                2 * (Tpow η (xVal P (t + 1) (ext w ℓ)) - Tpow η m) ^ 2 +
                  4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 +
                  4 * (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2 := by
            intro ℓ
            set a := Tpow η (xVal P (t + 1) (ext w ℓ)) - Tpow η m
            set b := Tpow η (fMap d m) + Tpow η m
            set c := Tpow η (xVal P t w) - Tpow η (fMap d m)
            have he : Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t w) = a + (b + c) := by
              dsimp [a, b, c]; ring
            rw [he]; nlinarith [sq_nonneg (a - (b + c)), sq_nonneg (b - c)]
          have havg_split : DeletionTree.avgL
              (fun ℓ => (Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t w)) ^ 2) ≤
              2 * varTFn P η t w + 4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 +
                4 * (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2 := by
            calc DeletionTree.avgL (fun ℓ => (Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t w)) ^ 2)
                ≤ DeletionTree.avgL (fun ℓ =>
                    2 * (Tpow η (xVal P (t + 1) (ext w ℓ)) - Tpow η m) ^ 2 +
                      (4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 +
                        4 * (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2)) :=
                  DeletionTree.am_avgL_mono fun ℓ => by linarith [hpt ℓ]
              _ = 2 * varTFn P η t w + (4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 +
                    4 * (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2) := by
                  rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_smul,
                    DeletionTree.am_avgL_const hd, hvar_eq]
              _ = _ := by ring
          have hx_eq : xVal P t w = xEdge P u bs.cur := xVal_live_eq P w bs u hb hp
          set δ := xVal P t w - fMap d m
          have hδ_le : |δ| ≤ cRec d * hFun P bs.cur := by
            dsimp [δ]; rw [hx_eq, hm_eq]
            exact (xEdge_rec_err hd P hfull huv wch hwinj hweq).trans
              (mul_le_mul_of_nonneg_left (hStar_le_hFun P bs.cur) (cRec_nonneg hd))
          have hm_le_x : |m| ≤ (cFlin d)⁻¹ * (|xVal P t w| + |δ|) := by
            have hlin := fMap_lower_linear hd hm1 hm2
            have htri : |fMap d m| ≤ |xVal P t w| + |δ| := by
              have : fMap d m = xVal P t w - δ := by dsimp [δ]; ring
              rw [this]; exact abs_sub _ _
            rw [← le_div_iff₀' (cFlin_pos hd), div_eq_inv_mul] at hlin
            exact hlin.trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (cFlin_pos hd).le))
          have hm3 : |m| ^ 3 ≤ 4 * (cFlin d)⁻¹ ^ 3 * |xVal P t w| ^ 3 +
              16 * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3 * hFun P bs.cur := by
            have hδ3 : |δ| ^ 3 ≤ 4 * cRec d ^ 3 * hFun P bs.cur := by
              calc |δ| ^ 3 ≤ (cRec d * hFun P bs.cur) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ_le 3
                _ = cRec d ^ 3 * hFun P bs.cur ^ 3 := mul_pow _ _ _
                _ ≤ cRec d ^ 3 * (4 * hFun P bs.cur) :=
                    mul_le_mul_of_nonneg_left (hFun_pow_le P bs.cur) (pow_nonneg (cRec_nonneg hd) 3)
                _ = 4 * cRec d ^ 3 * hFun P bs.cur := by ring
            have hinv3 : 0 ≤ (cFlin d)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 (cFlin_pos hd).le) 3
            calc |m| ^ 3 ≤ ((cFlin d)⁻¹ * (|xVal P t w| + |δ|)) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) hm_le_x 3
              _ = (cFlin d)⁻¹ ^ 3 * (|xVal P t w| + |δ|) ^ 3 := mul_pow _ _ _
              _ ≤ (cFlin d)⁻¹ ^ 3 * (4 * |xVal P t w| ^ 3 + 4 * |δ| ^ 3) :=
                  mul_le_mul_of_nonneg_left (add_cube_le (abs_nonneg _) (abs_nonneg _)) hinv3
              _ ≤ (cFlin d)⁻¹ ^ 3 * (4 * |xVal P t w| ^ 3 + 4 * (4 * cRec d ^ 3 * hFun P bs.cur)) :=
                  mul_le_mul_of_nonneg_left (by linarith) hinv3
              _ = _ := by ring
          have hTfm : (Tpow η (fMap d m) + Tpow η m) ^ 2 ≤ Cfm * |m| ^ 3 :=
            Tpow_fMap_add_sq_le hd hη0 hη1 hm1 hm2
          have hTδ : (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2 ≤
              4 * (2 * cRec d) ^ (1 - η) * cRec d * hFun P bs.cur := by
            have hh := Tpow_holder hη0 hη1 (xVal P t w) (fMap d m)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
            rw [sq_abs, mul_pow] at hsq
            have hδ_top : |δ| ≤ 2 * cRec d := by
              have := hFun_le_two P bs.cur; have := cRec_nonneg hd; nlinarith
            have hpow : (|δ| ^ (1 - η / 2)) ^ 2 ≤ (2 * cRec d) ^ (1 - η) * (cRec d * hFun P bs.cur) := by
              rcases eq_or_lt_of_le (abs_nonneg δ) with h0 | hpos
              · rw [← h0, Real.zero_rpow (by linarith), zero_pow (by norm_num)]
                exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (cRec_nonneg hd)) _)
                  (mul_nonneg (cRec_nonneg hd) (hFun_nonneg P bs.cur))
              · rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
                have he : (1 - η / 2) * (2 : ℕ) = (1 - η) + 1 := by push_cast; ring
                rw [he, Real.rpow_add hpos, Real.rpow_one]
                exact mul_le_mul (Real.rpow_le_rpow hpos.le hδ_top (by linarith)) hδ_le hpos.le
                  (Real.rpow_nonneg (mul_nonneg (by norm_num) (cRec_nonneg hd)) _)
            calc (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2
                ≤ 2 ^ 2 * (|δ| ^ (1 - η / 2)) ^ 2 := hsq
              _ ≤ 4 * ((2 * cRec d) ^ (1 - η) * (cRec d * hFun P bs.cur)) := by linarith
              _ = _ := by ring
          have hCdef_mul := mul_le_mul_of_nonneg_right (le_max_right MTx (4 * Cmh)) (hFun_nonneg P bs.cur)
          have hTfm_exp : 4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 ≤
              4 * Cmx * |xVal P t w| ^ 3 + 4 * (16 * Cfm * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3) * hFun P bs.cur := by
            have h1 := mul_le_mul_of_nonneg_left hm3 hCfm0
            have h2 := mul_le_mul_of_nonneg_left (hTfm.trans h1) (by norm_num : (0 : ℝ) ≤ 4)
            have heq : 4 * (Cfm * (4 * (cFlin d)⁻¹ ^ 3 * |xVal P t w| ^ 3 +
                16 * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3 * hFun P bs.cur)) =
                4 * Cmx * |xVal P t w| ^ 3 + 4 * (16 * Cfm * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3) * hFun P bs.cur := by
              dsimp [Cmx]; ring
            linarith
          have hcomb : 4 * (Tpow η (fMap d m) + Tpow η m) ^ 2 +
              4 * (Tpow η (xVal P t w) - Tpow η (fMap d m)) ^ 2 ≤
              4 * Cmx * |xVal P t w| ^ 3 + Cdef * hFun P bs.cur := by
            have heq : 4 * Cmh * hFun P bs.cur =
                4 * (16 * Cfm * (cFlin d)⁻¹ ^ 3 * cRec d ^ 3) * hFun P bs.cur +
                  4 * (4 * (2 * cRec d) ^ (1 - η) * cRec d * hFun P bs.cur) := by
              dsimp [Cmh]; ring
            linarith
          linarith
      · have hdef : P.GS.degree bs.cur < d + 1 := lt_of_le_of_ne (P.GS_degree_le bs.cur) hfull
        have hh1 : 1 ≤ hFun P bs.cur := one_le_hFun_of_def P hdef
        have hvar0 : varTFn P η t w = 0 := by unfold varTFn; rw [hb]; dsimp only; rw [if_neg hfull]
        have havg_le : DeletionTree.avgL
            (fun ℓ => if P.bareLiveP (t + 1) (ext w ℓ) then TxEdge P η (t + 1) (ext w ℓ) else 0) ≤ MTx := by
          calc DeletionTree.avgL
                (fun ℓ => if P.bareLiveP (t + 1) (ext w ℓ) then TxEdge P η (t + 1) (ext w ℓ) else 0)
              ≤ DeletionTree.avgL (fun _ => MTx) :=
                DeletionTree.am_avgL_mono fun ℓ => by
                  split_ifs
                  · exact TxEdge_le_bound hd P hη1 (t + 1) (ext w ℓ)
                  · exact hMTx0
            _ = MTx := DeletionTree.am_avgL_const hd MTx
        have hCdef_ge : MTx ≤ Cdef := le_max_left _ _
        have hx_nn : 0 ≤ 4 * Cmx * |xVal P t w| ^ 3 := by positivity
        rw [hvar0, mul_zero, zero_add]
        have h1 : MTx ≤ Cdef * hFun P bs.cur := by
          calc MTx ≤ Cdef * 1 := by linarith
            _ ≤ Cdef * hFun P bs.cur := mul_le_mul_of_nonneg_left hh1 hCdef0
        linarith
  exact unifRem_of_avgL_live P.bareLiveP (TxEdge P η) hBavg0 hMTx0
    (fun t w _ => TxEdge_le_bound hd P hη1 t w) havg_Tx

end XBounds

/-! ## §6. Exact edge identity for `y`, `UnifRem` for `|y|³`, `D_y`, and `edgeTy` -/

section YBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

lemma gibbsMarg_mem (hd : 2 ≤ d) (P : DirectedProblem V d) (v : V) :
    0 ≤ AH.gibbsMarg P v ∧ AH.gibbsMarg P v ≤ 1 := by
  classical
  unfold AH.gibbsMarg AH.hardcoreProb
  have hZ : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hl := (lamc_pos hd).le
  refine ⟨div_nonneg (sum_nonneg fun I _ => by split_ifs <;> [exact pow_nonneg hl _; exact le_rfl]) hZ.le,
    (div_le_one hZ).2 ?_⟩
  unfold Z
  refine sum_le_sum fun I _ => ?_
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hl _

lemma biasAt_abs_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) (v : V) :
    |AH.biasAt P v| ≤ 1 := by
  obtain ⟨h0, h1⟩ := gibbsMarg_mem hd P v
  have hp0 := AH.p0_pos d
  have hp1 := AH.p0_lt_one (by omega : 1 ≤ d)
  unfold AH.biasAt; rw [abs_le]; constructor <;> linarith

lemma gibbsMarg_eq_one_sub_vac (hd : 2 ≤ d) (P : DirectedProblem V d) {v : V} (hv : v ∈ P.S) :
    AH.gibbsMarg P v = 1 - vac P.G (lamc d) P.S v := by
  classical
  have h1 : AH.gibbsMarg P v = SCClock.hcOcc P.G (fun _ => lamc d) P.S v := by
    unfold AH.gibbsMarg AH.hardcoreProb SCClock.hcOcc SCClock.hcE
    rw [SCClock.Zw_const]
    congr 1
    refine sum_congr rfl fun I _ => ?_
    rw [prod_const]
    unfold SCClock.occ
    split_ifs <;> simp
  rw [h1, SCClock.hcOcc_const_eq_one_sub_vac (lamc_pos hd).le hv]

/-- Exact hard-core edge identity: for `u ~ v` in `G[S]`,
`E_G σ_v = (1 - E_G σ_u)(1 - vac(S - u, v))`. -/
lemma gibbsMarg_edge_eq (hd : 2 ≤ d) (P : DirectedProblem V d) {u v : V} (huv : P.GS.Adj u v) :
    AH.gibbsMarg P v = (1 - AH.gibbsMarg P u) * (1 - vac P.G (lamc d) (P.S.erase u) v) := by
  have hl := (lamc_pos hd).le
  have huS : u ∈ P.S := huv.2.1
  have hvS : v ∈ P.S := huv.2.2
  have hv_mem : v ∈ P.S.erase u := mem_erase.2 ⟨(P.GS.ne_of_adj huv).symm, hvS⟩
  have hdel_eq : delN P.G P.S v = delN P.G (P.S.erase u) v := by
    ext x
    simp only [delN, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hxv, hxS⟩, hna⟩
      exact ⟨⟨hxv, fun h => hna (h ▸ huv.1.symm), hxS⟩, hna⟩
    · rintro ⟨⟨hxv, -, hxS⟩, hna⟩
      exact ⟨⟨hxv, hxS⟩, hna⟩
  have hZ1 := Z_delete (G := P.G) (lamc d) hvS
  have hZ2 := Z_delete (G := P.G) (lamc d) hv_mem
  rw [← hdel_eq] at hZ2
  have hdiff : Z P.G (lamc d) P.S - Z P.G (lamc d) (P.S.erase v) =
      Z P.G (lamc d) (P.S.erase u) - Z P.G (lamc d) ((P.S.erase u).erase v) := by linarith
  rw [gibbsMarg_eq_one_sub_vac hd P hvS, gibbsMarg_eq_one_sub_vac hd P huS]
  unfold vac
  have hZS := (Z_pos (G := P.G) hl P.S).ne'
  have hZSu := (Z_pos (G := P.G) hl (P.S.erase u)).ne'
  field_simp [hZS, hZSu]
  rw [hdiff]; ring

/-- Exact bias edge identity (`static.md:45–47`):
`y(v) = -p y(u) - q (1 - E_G σ_u) (e^{x_{uv}} - 1)`. -/
lemma biasAt_edge_eq (hd : 2 ≤ d) (P : DirectedProblem V d) {u v : V} (huv : P.GS.Adj u v) :
    AH.biasAt P v = -AH.pd d * AH.biasAt P u -
      qd d * (1 - AH.gibbsMarg P u) * (Real.exp (xEdge P u v) - 1) := by
  have hq0 := qd_pos hd
  have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
  have hvac_eq : vac P.G (lamc d) (P.S.erase u) v = qd d * Real.exp (xEdge P u v) := by
    unfold xEdge
    rw [Real.exp_log (div_pos (vac_pos (lamc_pos hd).le _ _) hq0)]
    field_simp
  have hp0_id : AH.pd d * (1 - AH.p0 d) = AH.p0 d := by
    unfold AH.pd AH.p0
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hedge := gibbsMarg_edge_eq hd P huv
  rw [hvac_eq] at hedge
  unfold AH.biasAt
  rw [hedge]
  have h1q : 1 - qd d = AH.pd d := by linarith
  calc (1 - AH.gibbsMarg P u) * (1 - qd d * Real.exp (xEdge P u v)) - AH.p0 d
      = (1 - AH.gibbsMarg P u) * (1 - qd d) - AH.p0 d -
          qd d * (1 - AH.gibbsMarg P u) * (Real.exp (xEdge P u v) - 1) := by ring
    _ = (1 - AH.gibbsMarg P u) * AH.pd d - AH.pd d * (1 - AH.p0 d) -
          qd d * (1 - AH.gibbsMarg P u) * (Real.exp (xEdge P u v) - 1) := by rw [h1q, hp0_id]
    _ = -AH.pd d * (AH.gibbsMarg P u - AH.p0 d) -
          qd d * (1 - AH.gibbsMarg P u) * (Real.exp (xEdge P u v) - 1) := by ring

/-- `UnifRem` for `|y(v_i)|³` (`static.md:47`). -/
lemma unifRem_yAbs3 {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (SCClkRows.curVal P (fun v => |AH.biasAt P v| ^ 3)) B := by
  obtain ⟨Bx3, hBx30, hBx3⟩ := unifRem_xAbs3 hd H_c40cost
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < AH.pd d := by unfold AH.pd; positivity
  have hp1 : AH.pd d < 1 := by unfold AH.pd; rw [div_lt_one (by linarith)]; linarith
  set Ce := Real.exp (xBound d)
  set Cx := Ce ^ 3 / (1 - AH.pd d) ^ 2
  have hCx0 : 0 ≤ Cx := by positivity
  refine ⟨(1 + 0 + Cx * Bx3) / (1 - AH.pd d), by positivity, fun V _ _ P => ?_⟩
  let A : Fn d := SCClkRows.curVal P (fun v => |AH.biasAt P v| ^ 3)
  let E₀ : Fn d := fun _ _ => 0
  let E₁ : Fn d := fun t w => Cx * |xVal P t w| ^ 3
  have hE₀_ur : UnifRem P.bareLiveP E₀ 0 := fun k t w => by
    have := s1_remSum_smul P.bareLiveP 0 (fun _ _ => (1 : ℝ)) k t w
    dsimp [E₀]; simp at this; linarith
  refine unifRem_geom_conv hd P.bareLiveP A E₀ E₁ hp0.le hp1 zero_le_one le_rfl (mul_nonneg hCx0 hBx30)
    (fun t w _ => by dsimp [A, SCClkRows.curVal]; cases P.bareRun w <;> positivity)
    (fun t w _ => by
      dsimp [A, SCClkRows.curVal]
      cases P.bareRun w with
      | none => exact zero_le_one
      | some bs =>
        calc |AH.biasAt P bs.cur| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (biasAt_abs_le_one hd P bs.cur) 3
          _ = 1 := one_pow 3)
    (fun _ _ _ => le_rfl) hE₀_ur (unifRem_smul hCx0 (hBx3 V P)) ?_
  intro t w ℓ hw hℓ
  unfold DirectedProblem.bareLiveP at hw hℓ
  cases hb : P.bareRun w with
  | none => rw [hb] at hw; simp at hw
  | some bs =>
    cases hb' : P.bareRun (ext w ℓ) with
    | none => rw [hb'] at hℓ; simp at hℓ
    | some bs' =>
      have hpred' : bs'.pred = some bs.cur := by
        rw [P.bareRun_ext, hb] at hb'
        unfold DirectedProblem.bareStep at hb'
        cases hslot : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
        | none => simp [hslot] at hb'
        | some u' =>
          simp only [Option.bind_some, hslot] at hb'
          split_ifs at hb'
          rw [Option.some.injEq] at hb'; subst hb'; rfl
      obtain ⟨-, -, -, hpr'⟩ := bareRun_inv P (ext w ℓ) bs' hb'
      obtain ⟨-, huv⟩ := hpr' bs.cur hpred'
      have hx_eq : xVal P (t + 1) (ext w ℓ) = xEdge P bs.cur bs'.cur :=
        xVal_live_eq P (ext w ℓ) bs' bs.cur hb' hpred'
      have hedge := biasAt_edge_eq hd P huv
      have hgm := gibbsMarg_mem hd P bs.cur
      have hq0 := qd_pos hd
      have hq1 := qd_lt_one hd
      have hexp := exp_sub_one_abs_le (xBound_pos hd).le (xEdge_abs_le hd P bs.cur bs'.cur)
      have hy_abs : |AH.biasAt P bs'.cur| ≤
          AH.pd d * |AH.biasAt P bs.cur| + Ce * |xEdge P bs.cur bs'.cur| := by
        rw [hedge]
        have h1 := abs_sub (-AH.pd d * AH.biasAt P bs.cur)
          (qd d * (1 - AH.gibbsMarg P bs.cur) * (Real.exp (xEdge P bs.cur bs'.cur) - 1))
        rw [abs_mul, abs_neg, abs_of_pos hp0, abs_mul, abs_mul,
          abs_of_pos hq0, abs_of_nonneg (by linarith : 0 ≤ 1 - AH.gibbsMarg P bs.cur)] at h1
        have hprod : qd d * (1 - AH.gibbsMarg P bs.cur) ≤ 1 := by nlinarith
        have h2 : qd d * (1 - AH.gibbsMarg P bs.cur) * |Real.exp (xEdge P bs.cur bs'.cur) - 1| ≤
            Ce * |xEdge P bs.cur bs'.cur| := by
          calc qd d * (1 - AH.gibbsMarg P bs.cur) * |Real.exp (xEdge P bs.cur bs'.cur) - 1|
              ≤ 1 * (Ce * |xEdge P bs.cur bs'.cur|) :=
                mul_le_mul hprod hexp (abs_nonneg _) zero_le_one
            _ = Ce * |xEdge P bs.cur bs'.cur| := one_mul _
        linarith
      -- Cube via `(p a + (1-p) b)³ ≤ p a³ + (1-p) b³`
      have hconv3 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (AH.pd d * a + (1 - AH.pd d) * b) ^ 3 ≤ AH.pd d * a ^ 3 + (1 - AH.pd d) * b ^ 3 := by
        intro a b ha hb
        have hdiff : AH.pd d * a ^ 3 + (1 - AH.pd d) * b ^ 3 - (AH.pd d * a + (1 - AH.pd d) * b) ^ 3 =
            AH.pd d * (1 - AH.pd d) * (a - b) ^ 2 * ((1 + AH.pd d) * a + (2 - AH.pd d) * b) := by ring
        have hnn : 0 ≤ AH.pd d * (1 - AH.pd d) * (a - b) ^ 2 *
            ((1 + AH.pd d) * a + (2 - AH.pd d) * b) := by
          have : 0 ≤ (1 + AH.pd d) * a + (2 - AH.pd d) * b := by nlinarith
          have : 0 ≤ AH.pd d * (1 - AH.pd d) := mul_nonneg hp0.le (by linarith)
          exact mul_nonneg (mul_nonneg this (sq_nonneg _)) ‹_›
        linarith
      dsimp [A, E₀, E₁, SCClkRows.curVal]
      rw [hb, hb', hx_eq, add_zero]
      have h1p : 0 < 1 - AH.pd d := by linarith
      have hrew : AH.pd d * |AH.biasAt P bs.cur| + Ce * |xEdge P bs.cur bs'.cur| =
          AH.pd d * |AH.biasAt P bs.cur| +
            (1 - AH.pd d) * (Ce / (1 - AH.pd d) * |xEdge P bs.cur bs'.cur|) := by
        field_simp [h1p.ne']
      calc |AH.biasAt P bs'.cur| ^ 3
          ≤ (AH.pd d * |AH.biasAt P bs.cur| + Ce * |xEdge P bs.cur bs'.cur|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hy_abs 3
        _ = (AH.pd d * |AH.biasAt P bs.cur| +
              (1 - AH.pd d) * (Ce / (1 - AH.pd d) * |xEdge P bs.cur bs'.cur|)) ^ 3 := by rw [hrew]
        _ ≤ AH.pd d * |AH.biasAt P bs.cur| ^ 3 +
              (1 - AH.pd d) * (Ce / (1 - AH.pd d) * |xEdge P bs.cur bs'.cur|) ^ 3 :=
            hconv3 _ _ (abs_nonneg _) (by positivity)
        _ = AH.pd d * |AH.biasAt P bs.cur| ^ 3 + Cx * |xEdge P bs.cur bs'.cur| ^ 3 := by
            dsimp [Cx]; rw [mul_pow, div_pow]; field_simp [h1p.ne']

/-- Squared discrepancy `(T(y(v_i)) + T((1 - p₀) x_i))²`, `0` on dead words. -/
def Dy (P : DirectedProblem V d) (η : ℝ) : Fn d := fun t w =>
  match P.bareRun w with
  | some bs => (Tpow η (AH.biasAt P bs.cur) + Tpow η ((1 - AH.p0 d) * xVal P t w)) ^ 2
  | none => 0

lemma Dy_le_bound (hd : 2 ≤ d) (P : DirectedProblem V d) {η : ℝ} (hη1 : η < 1) (t : ℕ) (w : Word d t) :
    Dy P η t w ≤ (1 + xBound d ^ (1 - η / 2)) ^ 2 := by
  dsimp [Dy]
  cases P.bareRun w with
  | none => positivity
  | some bs =>
    have h1 : |Tpow η (AH.biasAt P bs.cur)| ≤ 1 := by
      rw [Tpow_abs]
      exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P bs.cur) (by linarith)
    have h2 : |Tpow η ((1 - AH.p0 d) * xVal P t w)| ≤ xBound d ^ (1 - η / 2) := by
      rw [Tpow_abs, abs_mul, abs_of_nonneg (by linarith [AH.p0_lt_one (by omega : 1 ≤ d)])]
      have hc0 : 1 - AH.p0 d ≤ 1 := by linarith [AH.p0_pos d]
      have hprod : (1 - AH.p0 d) * |xVal P t w| ≤ xBound d := by
        calc (1 - AH.p0 d) * |xVal P t w| ≤ 1 * xBound d :=
              mul_le_mul hc0 (xVal_abs_le hd P t w) (abs_nonneg _) zero_le_one
          _ = xBound d := one_mul _
      exact Real.rpow_le_rpow (mul_nonneg (by linarith [AH.p0_lt_one (by omega : 1 ≤ d)]) (abs_nonneg _))
        hprod (by linarith)
    have h3 : |Tpow η (AH.biasAt P bs.cur) + Tpow η ((1 - AH.p0 d) * xVal P t w)| ≤
        1 + xBound d ^ (1 - η / 2) := (abs_add_le _ _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs] at hsq

lemma sq_contr_split {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (r * a + b) ^ 2 ≤ r * a ^ 2 + b ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have he : r * a ^ 2 + b ^ 2 / (1 - r) - (r * a + b) ^ 2 =
      r / (1 - r) * ((1 - r) * a - b) ^ 2 := by field_simp [h1r.ne']; ring
  have hnn : 0 ≤ r / (1 - r) * ((1 - r) * a - b) ^ 2 :=
    mul_nonneg (div_nonneg hr0.le h1r.le) (sq_nonneg _)
  linarith

/-- Single live-step contraction inequality for `Dy` (`static.md:48–54`). -/
lemma Dy_step_le {d : ℕ} (hd : 2 ≤ d) {η Cp : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (_hCp0 : 0 ≤ Cp)
    (hCp : ∀ b z e : ℝ, max |b| |z| ≤ max 1 (xBound d) →
      |e| ≤ (Real.exp (xBound d) / (1 - AH.p0 d) ^ 2 + Real.exp (xBound d) / (1 - AH.p0 d)) *
          (max |b| |z|) ^ 2 →
      |Tpow η (b + AH.pd d * (z - b) + e) - Tpow η b| ≤
        (1 + rhoT d η) / 2 * |Tpow η z - Tpow η b| + Cp * (max |b| |z|) ^ (3 / 2 : ℝ))
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (hw : P.bareLiveP t w) (hℓ : P.bareLiveP (t + 1) (ext w ℓ)) :
    Dy P η (t + 1) (ext w ℓ) ≤
      (1 + rhoT d η) / 2 * Dy P η t w +
        (2 / (1 - (1 + rhoT d η) / 2) * Cp ^ 2) *
          SCClkRows.curVal P (fun v => |AH.biasAt P v| ^ 3) t w +
        ((2 / (1 - (1 + rhoT d η) / 2) * (((1 + rhoT d η) / 2) ^ 2 * (1 - AH.p0 d) ^ (2 - η))) *
            TxEdge P η (t + 1) (ext w ℓ) +
          (2 / (1 - (1 + rhoT d η) / 2) * Cp ^ 2) * |xVal P (t + 1) (ext w ℓ)| ^ 3) := by
  set c₀ := 1 - AH.p0 d
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [AH.p0_lt_one (by omega : 1 ≤ d)]
  have hc₀1 : c₀ ≤ 1 := by dsimp [c₀]; linarith [AH.p0_pos d]
  set r₁ := (1 + rhoT d η) / 2
  have hr₁0 : 0 < r₁ := by dsimp [r₁]; linarith [rhoT_nonneg hd η]
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith [rhoT_lt_one hd hη0 hη1]
  have h1r₁ : 0 < 1 - r₁ := by linarith
  set K_Tx := 2 / (1 - r₁) * (r₁ ^ 2 * c₀ ^ (2 - η))
  set K_p := 2 / (1 - r₁) * Cp ^ 2
  have hKp0 : 0 ≤ K_p := mul_nonneg (div_nonneg (by norm_num) h1r₁.le) (sq_nonneg _)
  unfold DirectedProblem.bareLiveP at hw hℓ
  cases hb : P.bareRun w with
  | none => rw [hb] at hw; simp at hw
  | some bs =>
    cases hb' : P.bareRun (ext w ℓ) with
    | none => rw [hb'] at hℓ; simp at hℓ
    | some bs' =>
      have hpred' : bs'.pred = some bs.cur := by
        rw [P.bareRun_ext, hb] at hb'
        unfold DirectedProblem.bareStep at hb'
        cases hslot : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
        | none => simp [hslot] at hb'
        | some u' =>
          simp only [Option.bind_some, hslot] at hb'
          split_ifs at hb'
          rw [Option.some.injEq] at hb'; subst hb'; rfl
      obtain ⟨-, -, -, hpr'⟩ := bareRun_inv P (ext w ℓ) bs' hb'
      obtain ⟨-, huv⟩ := hpr' bs.cur hpred'
      have hx'_eq : xVal P (t + 1) (ext w ℓ) = xEdge P bs.cur bs'.cur :=
        xVal_live_eq P (ext w ℓ) bs' bs.cur hb' hpred'
      set x' := xVal P (t + 1) (ext w ℓ)
      set b := -(c₀ * x')
      set z := -AH.biasAt P bs.cur
      set e := -qd d * c₀ * (Real.exp x' - 1 - x') + qd d * AH.biasAt P bs.cur * (Real.exp x' - 1)
      have hy_eq : AH.biasAt P bs'.cur = b + AH.pd d * (z - b) + e := by
        have h := biasAt_edge_eq hd P huv
        rw [← hx'_eq] at h
        have hpq := AH.pd_add_qd (by omega : 1 ≤ d)
        have h1p : 1 - AH.pd d = qd d := by linarith
        have hgm : 1 - AH.gibbsMarg P bs.cur = c₀ - AH.biasAt P bs.cur := by
          dsimp [c₀]; unfold AH.biasAt; ring
        rw [hgm] at h; rw [h]; dsimp [b, z, e]
        have : -AH.pd d * AH.biasAt P bs.cur - qd d * (c₀ - AH.biasAt P bs.cur) * (Real.exp x' - 1) =
            -(c₀ * x') + AH.pd d * (-AH.biasAt P bs.cur - -(c₀ * x')) +
              (-qd d * c₀ * (Real.exp x' - 1 - x') + qd d * AH.biasAt P bs.cur * (Real.exp x' - 1)) +
              (1 - AH.pd d - qd d) * c₀ * x' := by ring
        rw [this, h1p, sub_self, zero_mul, zero_mul, add_zero]
      set M := max |b| |z|
      have hM0 : 0 ≤ M := le_trans (abs_nonneg b) (le_max_left _ _)
      have hMle : M ≤ max 1 (xBound d) := by
        refine max_le ?_ ?_
        · dsimp [b]; rw [abs_neg, abs_mul, abs_of_pos hc₀]
          calc c₀ * |x'| ≤ 1 * xBound d :=
                mul_le_mul hc₀1 (xVal_abs_le hd P _ _) (abs_nonneg _) zero_le_one
            _ = xBound d := one_mul _
            _ ≤ max 1 (xBound d) := le_max_right _ _
        · dsimp [z]; rw [abs_neg]
          exact (biasAt_abs_le_one hd P bs.cur).trans (le_max_left _ _)
      have he_le : |e| ≤ (Real.exp (xBound d) / c₀ ^ 2 + Real.exp (xBound d) / c₀) * M ^ 2 := by
        have hx'M : |x'| ≤ M / c₀ := by
          have hbM : |b| ≤ M := le_max_left _ _
          dsimp [b] at hbM; rw [abs_neg, abs_mul, abs_of_pos hc₀] at hbM
          rwa [le_div_iff₀' hc₀]
        have hyM : |AH.biasAt P bs.cur| ≤ M := by
          have hzM : |z| ≤ M := le_max_right _ _
          dsimp [z] at hzM; rwa [abs_neg] at hzM
        have hex1 := exp_sub_one_abs_le (xBound_pos hd).le (xVal_abs_le hd P (t + 1) (ext w ℓ))
        obtain ⟨hex2a, hex2b⟩ := exp_sub_one_sub_id_bounds (xBound_pos hd).le (xVal_abs_le hd P (t + 1) (ext w ℓ))
        have hq0 := qd_pos hd
        have hq1 := qd_lt_one hd
        have ht1 : |-qd d * c₀ * (Real.exp x' - 1 - x')| ≤ Real.exp (xBound d) / c₀ ^ 2 * M ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hq0, abs_of_pos hc₀, abs_of_nonneg hex2a]
          have hqc : qd d * c₀ ≤ 1 := by nlinarith
          have hxsq : x' ^ 2 ≤ M ^ 2 / c₀ ^ 2 := by
            rw [← sq_abs, ← div_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hx'M 2
          calc qd d * c₀ * (Real.exp x' - 1 - x')
              ≤ 1 * (Real.exp (xBound d) * x' ^ 2) := mul_le_mul hqc hex2b hex2a zero_le_one
            _ = Real.exp (xBound d) * x' ^ 2 := one_mul _
            _ ≤ Real.exp (xBound d) * (M ^ 2 / c₀ ^ 2) :=
                mul_le_mul_of_nonneg_left hxsq (Real.exp_pos _).le
            _ = Real.exp (xBound d) / c₀ ^ 2 * M ^ 2 := by ring
        have ht2 : |qd d * AH.biasAt P bs.cur * (Real.exp x' - 1)| ≤ Real.exp (xBound d) / c₀ * M ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hq0]
          calc qd d * |AH.biasAt P bs.cur| * |Real.exp x' - 1|
              ≤ 1 * M * (Real.exp (xBound d) * |x'|) :=
                mul_le_mul (mul_le_mul hq1.le hyM (abs_nonneg _) zero_le_one) hex1 (abs_nonneg _) (by linarith)
            _ = Real.exp (xBound d) * (M * |x'|) := by ring
            _ ≤ Real.exp (xBound d) * (M * (M / c₀)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx'M hM0) (Real.exp_pos _).le
            _ = Real.exp (xBound d) / c₀ * M ^ 2 := by ring
        calc |e| ≤ |-qd d * c₀ * (Real.exp x' - 1 - x')| +
              |qd d * AH.biasAt P bs.cur * (Real.exp x' - 1)| := abs_add_le _ _
          _ ≤ Real.exp (xBound d) / c₀ ^ 2 * M ^ 2 + Real.exp (xBound d) / c₀ * M ^ 2 :=
              add_le_add ht1 ht2
          _ = _ := by ring
      have hpert : |Tpow η (AH.biasAt P bs'.cur) - Tpow η b| ≤
          r₁ * |Tpow η z - Tpow η b| + Cp * M ^ (3 / 2 : ℝ) := by
        rw [hy_eq]; exact hCp b z e hMle he_le
      have hL_eq : Tpow η (AH.biasAt P bs'.cur) - Tpow η b =
          Tpow η (AH.biasAt P bs'.cur) + Tpow η (c₀ * x') := by
        dsimp [b]; rw [Tpow_neg hη1]; ring
      have hR_tri : |Tpow η z - Tpow η b| ≤
          |Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)| +
            c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| := by
        have heq : Tpow η z - Tpow η b =
            -(Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)) +
              (Tpow η (c₀ * x') + Tpow η (c₀ * xVal P t w)) := by
          dsimp [z, b]; rw [Tpow_neg hη1, Tpow_neg hη1]; ring
        have hfact : |Tpow η (c₀ * x') + Tpow η (c₀ * xVal P t w)| =
            c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| := by
          rw [Tpow_mul_pos hη1 hc₀.le x', Tpow_mul_pos hη1 hc₀.le (xVal P t w),
            ← mul_add, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
        rw [heq]
        have h1 := abs_add_le (-(Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)))
          (Tpow η (c₀ * x') + Tpow η (c₀ * xVal P t w))
        rw [abs_neg, hfact] at h1
        exact h1
      have hroot_le : |Tpow η (AH.biasAt P bs'.cur) + Tpow η (c₀ * x')| ≤
          r₁ * |Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)| +
            (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| + Cp * M ^ (3 / 2 : ℝ)) := by
        rw [← hL_eq]
        have hmul := mul_le_mul_of_nonneg_left hR_tri hr₁0.le
        linarith
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hroot_le 2
      rw [sq_abs] at hsq1
      have hsq2 := sq_contr_split hr₁0 hr₁1 (a := |Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)|)
        (b := r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| + Cp * M ^ (3 / 2 : ℝ))
      rw [sq_abs] at hsq2
      have hsq_u : (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| + Cp * M ^ (3 / 2 : ℝ)) ^ 2 ≤
          2 * (r₁ ^ 2 * c₀ ^ (2 - η)) * (Tpow η x' + Tpow η (xVal P t w)) ^ 2 +
            2 * Cp ^ 2 * M ^ 3 := by
        have h1 : (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| + Cp * M ^ (3 / 2 : ℝ)) ^ 2 ≤
            2 * (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)|) ^ 2 +
              2 * (Cp * M ^ (3 / 2 : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| - Cp * M ^ (3 / 2 : ℝ))]
        have hc2 : (c₀ ^ (1 - η / 2)) ^ 2 = c₀ ^ (2 - η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]; congr 1; ring
        have hM3 : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
        rw [mul_pow, mul_pow, sq_abs, hc2, mul_pow, hM3] at h1
        linarith
      have hM3_le : M ^ 3 ≤ |x'| ^ 3 + |AH.biasAt P bs.cur| ^ 3 := by
        have hb3 : |b| ^ 3 ≤ |x'| ^ 3 := by
          dsimp [b]; rw [abs_neg, abs_mul, abs_of_pos hc₀]
          refine pow_le_pow_left₀ (mul_nonneg hc₀.le (abs_nonneg _)) ?_ 3
          calc c₀ * |x'| ≤ 1 * |x'| := mul_le_mul_of_nonneg_right hc₀1 (abs_nonneg _)
            _ = |x'| := one_mul _
        have hz3 : |z| ^ 3 = |AH.biasAt P bs.cur| ^ 3 := by dsimp [z]; rw [abs_neg]
        rcases le_total |b| |z| with hbz | hzb
        · have : M = |z| := max_eq_right hbz
          rw [this, hz3]; linarith [pow_nonneg (abs_nonneg x') 3]
        · have : M = |b| := max_eq_left hzb
          rw [this]; linarith [pow_nonneg (abs_nonneg (AH.biasAt P bs.cur)) 3]
      have hTx_eq : (Tpow η x' + Tpow η (xVal P t w)) ^ 2 = TxEdge P η (t + 1) (ext w ℓ) := by
        change (Tpow η x' + Tpow η (xVal P t w)) ^ 2 =
          (Tpow η (xVal P (t + 1) (ext w ℓ)) + Tpow η (xVal P t (Fin.tail (ext w ℓ)))) ^ 2
        rw [s1_ext_tail]
      have hdiv_le : (r₁ * c₀ ^ (1 - η / 2) * |Tpow η x' + Tpow η (xVal P t w)| + Cp * M ^ (3 / 2 : ℝ)) ^ 2 / (1 - r₁) ≤
          K_Tx * TxEdge P η (t + 1) (ext w ℓ) + K_p * (|x'| ^ 3 + |AH.biasAt P bs.cur| ^ 3) := by
        rw [← hTx_eq]
        have hstep1 := div_le_div_of_nonneg_right hsq_u h1r₁.le
        have hstep2 : (2 * (r₁ ^ 2 * c₀ ^ (2 - η)) * (Tpow η x' + Tpow η (xVal P t w)) ^ 2 +
            2 * Cp ^ 2 * M ^ 3) / (1 - r₁) =
            K_Tx * (Tpow η x' + Tpow η (xVal P t w)) ^ 2 + K_p * M ^ 3 := by
          dsimp [K_Tx, K_p]; ring
        rw [hstep2] at hstep1
        have := mul_le_mul_of_nonneg_left hM3_le hKp0
        linarith
      have hDy1 : Dy P η (t + 1) (ext w ℓ) = (Tpow η (AH.biasAt P bs'.cur) + Tpow η (c₀ * x')) ^ 2 := by
        unfold Dy; rw [hb']
      have hDy0 : Dy P η t w = (Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)) ^ 2 := by
        unfold Dy; rw [hb]
      have hcur : SCClkRows.curVal P (fun v => |AH.biasAt P v| ^ 3) t w = |AH.biasAt P bs.cur| ^ 3 := by
        unfold SCClkRows.curVal; rw [hb]
      rw [hDy1, hDy0, hcur]
      change (Tpow η (AH.biasAt P bs'.cur) + Tpow η (c₀ * x')) ^ 2 ≤
        r₁ * (Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P t w)) ^ 2 +
          K_p * |AH.biasAt P bs.cur| ^ 3 + (K_Tx * TxEdge P η (t + 1) (ext w ℓ) + K_p * |x'| ^ 3)
      linarith

/-- `UnifRem` for `Dy` (`static.md:48–54`). -/
lemma unifRem_Dy {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (Dy P η) B := by
  obtain ⟨Bx3, hBx30, hBx3⟩ := unifRem_xAbs3 hd H_c40cost
  obtain ⟨By3, hBy30, hBy3⟩ := unifRem_yAbs3 hd H_c40cost
  obtain ⟨BTx, hBTx0, hBTx⟩ := unifRem_TxEdge hd H_c40cost hη0 hη1
  set c₀ := 1 - AH.p0 d
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [AH.p0_lt_one (by omega : 1 ≤ d)]
  set Mmax := max 1 (xBound d)
  have hMmax : 0 < Mmax := lt_of_lt_of_le one_pos (le_max_left _ _)
  set Ce2 := Real.exp (xBound d) / c₀ ^ 2 + Real.exp (xBound d) / c₀
  have hCe2 : 0 ≤ Ce2 := by positivity
  obtain ⟨Cp, hCp0, hCp⟩ := Tpow_perturbed_contraction hd hη0 hη1 hCe2 hMmax
  set r₁ := (1 + rhoT d η) / 2
  have hr₁0 : 0 < r₁ := by dsimp [r₁]; linarith [rhoT_nonneg hd η]
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith [rhoT_lt_one hd hη0 hη1]
  have h1r₁ : 0 < 1 - r₁ := by linarith
  set MDy := (1 + xBound d ^ (1 - η / 2)) ^ 2
  have hMDy0 : 0 ≤ MDy := sq_nonneg _
  set K_Tx := 2 / (1 - r₁) * (r₁ ^ 2 * c₀ ^ (2 - η))
  set K_p := 2 / (1 - r₁) * Cp ^ 2
  have hKTx0 : 0 ≤ K_Tx :=
    mul_nonneg (div_nonneg (by norm_num) h1r₁.le)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hc₀.le _))
  have hKp0 : 0 ≤ K_p := mul_nonneg (div_nonneg (by norm_num) h1r₁.le) (sq_nonneg _)
  set B₀ := K_p * By3
  set B₁ := K_Tx * BTx + K_p * Bx3
  have hB₀0 : 0 ≤ B₀ := mul_nonneg hKp0 hBy30
  have hB₁0 : 0 ≤ B₁ := add_nonneg (mul_nonneg hKTx0 hBTx0) (mul_nonneg hKp0 hBx30)
  refine ⟨(MDy + B₀ + B₁) / (1 - r₁), div_nonneg (by linarith) h1r₁.le, fun V _ _ P => ?_⟩
  let E₀ : Fn d := fun t w => K_p * SCClkRows.curVal P (fun v => |AH.biasAt P v| ^ 3) t w
  let E₁ : Fn d := fun t w => K_Tx * TxEdge P η t w + K_p * |xVal P t w| ^ 3
  refine unifRem_geom_conv hd P.bareLiveP (Dy P η) E₀ E₁ hr₁0.le hr₁1 hMDy0 hB₀0 hB₁0
    (fun t w _ => by dsimp [Dy]; cases P.bareRun w <;> positivity)
    (fun t w _ => Dy_le_bound hd P hη1 t w)
    (fun t w _ => by
      dsimp [E₀, SCClkRows.curVal]
      cases P.bareRun w with
      | none => simp
      | some bs => exact mul_nonneg hKp0 (pow_nonneg (abs_nonneg _) 3))
    (unifRem_smul hKp0 (hBy3 V P))
    (unifRem_add (unifRem_smul hKTx0 (hBTx V P)) (unifRem_smul hKp0 (hBx3 V P)))
    (fun t w ℓ hw hℓ => Dy_step_le hd hη0 hη1 hCp0 hCp P w ℓ hw hℓ)

/-- Traversed edge squared `T(y)` difference: `(T(y(v_i)) + T(y(v_{i-1})))²`, `0` at `t = 0` or dead. -/
def edgeTy (P : DirectedProblem V d) (η : ℝ) : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs =>
    match bs.pred with
    | some u => (Tpow η (AH.biasAt P bs.cur) + Tpow η (AH.biasAt P u)) ^ 2
    | none => 0
  | none => 0

lemma edgeTy_nonneg (P : DirectedProblem V d) (η : ℝ) (t : ℕ) (w : Word d t) :
    0 ≤ edgeTy P η t w := by
  unfold edgeTy
  cases P.bareRun w with
  | none => exact le_rfl
  | some bs =>
    dsimp only
    cases bs.pred with
    | none => exact le_rfl
    | some _ => exact sq_nonneg _

lemma edgeTy_le_four (hd : 2 ≤ d) (P : DirectedProblem V d) {η : ℝ} (hη1 : η < 1) (t : ℕ) (w : Word d t) :
    edgeTy P η t w ≤ 4 := by
  unfold edgeTy
  cases P.bareRun w with
  | none => norm_num
  | some bs =>
    dsimp only
    cases bs.pred with
    | none => norm_num
    | some u =>
      dsimp only
      have h1 : |Tpow η (AH.biasAt P bs.cur)| ≤ 1 := by
        rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
      have h2 : |Tpow η (AH.biasAt P u)| ≤ 1 := by
        rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
      have h3 : |Tpow η (AH.biasAt P bs.cur) + Tpow η (AH.biasAt P u)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at hsq; linarith

lemma unifRem_edgeTy {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.bareLiveP (edgeTy P η) B := by
  obtain ⟨BDy, hBDy0, hBDy⟩ := unifRem_Dy hd H_c40cost hη0 hη1
  obtain ⟨BTx, hBTx0, hBTx⟩ := unifRem_TxEdge hd H_c40cost hη0 hη1
  set c₀ := 1 - AH.p0 d
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [AH.p0_lt_one (by omega : 1 ≤ d)]
  set MDy := (1 + xBound d ^ (1 - η / 2)) ^ 2
  have hMDy0 : 0 ≤ MDy := sq_nonneg _
  set Ctx := 3 * c₀ ^ (2 - η)
  have hCtx0 : 0 ≤ Ctx := mul_nonneg (by norm_num) (Real.rpow_nonneg hc₀.le _)
  refine ⟨4 + 3 * BDy + 3 * (MDy + BDy) + Ctx * BTx, by positivity, fun V _ _ P => ?_⟩
  have hlag := unifRem_lag hd P.bareLiveP (Dy P η) hMDy0 hBDy0
    (fun t w _ => by dsimp [Dy]; cases P.bareRun w <;> positivity)
    (fun t w _ => by cases t with | zero => exact hMDy0 | succ t' => exact Dy_le_bound hd P hη1 t' (Fin.tail w))
    (hBDy V P)
  have hsum := unifRem_add
    (unifRem_add (unifRem_add (unifRem_atStepOne hd P.bareLiveP (by norm_num : (0 : ℝ) ≤ 4))
      (unifRem_smul (by norm_num : (0 : ℝ) ≤ 3) (hBDy V P)))
      (unifRem_smul (by norm_num : (0 : ℝ) ≤ 3) hlag))
    (unifRem_smul hCtx0 (hBTx V P))
  refine unifRem_mono (fun t w hw => ?_) hsum
  match t with
  | 0 =>
    have he0 : edgeTy P η 0 w = 0 := by simp [edgeTy, DirectedProblem.bareRun]
    rw [he0]
    have h1 : 0 ≤ atStepOne (d := d) 4 0 w := le_rfl
    have h2 : 0 ≤ Dy P η 0 w := by dsimp [Dy]; cases P.bareRun w <;> positivity
    have h3 : 0 ≤ lagFn (Dy P η) 0 w := le_rfl
    have h4 : 0 ≤ TxEdge P η 0 w := le_rfl
    nlinarith
  | 1 =>
    have hle := edgeTy_le_four hd P hη1 1 w
    have h1 : atStepOne (d := d) 4 1 w = 4 := rfl
    have h2 : 0 ≤ Dy P η 1 w := by dsimp [Dy]; cases P.bareRun w <;> positivity
    have h3 : 0 ≤ lagFn (Dy P η) 1 w := by dsimp [lagFn, Dy]; cases P.bareRun (Fin.tail w) <;> positivity
    have h4 : 0 ≤ TxEdge P η 1 w := sq_nonneg _
    nlinarith
  | t' + 2 =>
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      have hw_eq : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
      have hb_ext := hb
      rw [hw_eq, P.bareRun_ext] at hb_ext
      obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 hb_ext
      have hpred : bs.pred = some bs0.cur := by
        unfold DirectedProblem.bareStep at hstep
        cases hslot : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
        | none => simp [hslot] at hstep
        | some u' =>
          simp only [hslot] at hstep
          split_ifs at hstep
          rw [Option.some.injEq] at hstep; subst hstep; rfl
      set A := Tpow η (AH.biasAt P bs.cur) + Tpow η (c₀ * xVal P (t' + 2) w)
      set B := Tpow η (AH.biasAt P bs0.cur) + Tpow η (c₀ * xVal P (t' + 1) (Fin.tail w))
      set C := c₀ ^ (1 - η / 2) * (Tpow η (xVal P (t' + 2) w) + Tpow η (xVal P (t' + 1) (Fin.tail w)))
      have hid : Tpow η (AH.biasAt P bs.cur) + Tpow η (AH.biasAt P bs0.cur) = A + B - C := by
        dsimp [A, B, C]
        rw [mul_add, ← Tpow_mul_pos hη1 hc₀.le, ← Tpow_mul_pos hη1 hc₀.le]
        ring
      have h3sq : (A + B - C) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
        nlinarith [sq_nonneg (A - B), sq_nonneg (A + C), sq_nonneg (B + C)]
      have hCsq : 3 * C ^ 2 = Ctx * TxEdge P η (t' + 2) w := by
        dsimp [C, Ctx, TxEdge]
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
        have he : (1 - η / 2) * (2 : ℕ) = 2 - η := by push_cast; ring
        rw [he]; ring
      have hA_eq : A ^ 2 = Dy P η (t' + 2) w := by dsimp [A, Dy]; rw [hb]
      have hB_eq : B ^ 2 = lagFn (Dy P η) (t' + 2) w := by dsimp [B, lagFn, Dy]; rw [hb0]
      have hedge_eq : edgeTy P η (t' + 2) w = (Tpow η (AH.biasAt P bs.cur) + Tpow η (AH.biasAt P bs0.cur)) ^ 2 := by
        unfold edgeTy; rw [hb]; dsimp only; rw [hpred]
      have h1 : atStepOne (d := d) 4 (t' + 2) w = 0 := rfl
      rw [hedge_eq, hid, h1, zero_add, ← hA_eq, ← hB_eq, ← hCsq]
      exact h3sq

end YBounds

end Y2Proof

/-! ## §7. Final assembly: `y2_proof` -/

open Y2Proof in
/-- **[Y2]** (`static.md:22–55`): uniform conditional remaining expectation bound on the bare path
for `y2Cost`. Frozen statement (`SCStaticNodes.lean:45`), verbatim. -/
theorem y2_proof {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) : Y2Stmt d := by
  classical
  intro η hη0 hη1
  obtain ⟨Ch, hCh0, hCh⟩ := unifRem_hFun hd H_c40cost
  obtain ⟨By3, hBy30, hBy3⟩ := unifRem_yAbs3 hd H_c40cost
  obtain ⟨Bedge, hBedge0, hBedge⟩ := unifRem_edgeTy hd H_c40cost hη0 hη1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Ctot := By3 + (Bedge + (d : ℝ) * Bedge + 4 * (d : ℝ) * 1 + 4 * ((d : ℝ) + 1) * Ch)
  refine ⟨Ctot, by positivity, fun V _ _ P => ?_⟩
  have hlive_edge : UnifRem P.bareLiveP
      (fun t w => DeletionTree.avgL
        (fun ℓ => if P.bareLiveP (t + 1) (ext w ℓ) then edgeTy P η (t + 1) (ext w ℓ) else 0)) Bedge := by
    intro k t w
    by_cases hw : P.bareLiveP t w
    · rw [remSum_avgL_live_eq P.bareLiveP (edgeTy P η) k t w hw]
      calc DeletionTree.avgL (fun ℓ => remSum P.bareLiveP (edgeTy P η) k (t + 1) (ext w ℓ))
          ≤ DeletionTree.avgL (fun _ => Bedge) := DeletionTree.am_avgL_mono fun ℓ => hBedge V P k _ _
        _ = Bedge := DeletionTree.am_avgL_const hd Bedge
    · rw [s1_remSum_dead P.bareLiveP _ w hw k]; exact hBedge0
  have hnb_ur : UnifRem P.bareLiveP
      (SCClkRows.curVal P (fun v => ∑ u ∈ P.GS.neighborFinset v,
        (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P v)) ^ 2))
      (Bedge + (d : ℝ) * Bedge + 4 * (d : ℝ) * 1 + 4 * ((d : ℝ) + 1) * Ch) := by
    have hcomb := unifRem_add
      (unifRem_add
        (unifRem_add (hBedge V P) (unifRem_smul hd0.le hlive_edge))
        (unifRem_smul (by positivity : 0 ≤ 4 * (d : ℝ)) (unifRem_dieNext hd P.bareLiveP (bareLiveP_closed P))))
      (unifRem_smul (by positivity : 0 ≤ 4 * ((d : ℝ) + 1)) (hCh V P))
    refine unifRem_mono (fun t w hw => ?_) hcomb
    unfold DirectedProblem.bareLiveP at hw
    cases hb : P.bareRun w with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      unfold SCClkRows.curVal
      rw [hb]
      dsimp only
      obtain ⟨-, -, hroot, hpred⟩ := bareRun_inv P w bs hb
      by_cases hfull : P.GS.degree bs.cur = d + 1
      · cases hp : bs.pred with
        | none =>
          have := root_degree_le_d P; rw [hroot hp] at hfull; omega
        | some u =>
          obtain ⟨-, huv⟩ := hpred u hp
          obtain ⟨wch, hwslot, hwinj, hwN, hweq⟩ := full_slots_exist hd P hfull huv
          have hwS : ∀ j, wch j ∈ P.S := fun j =>
            ((P.GS.mem_neighborFinset bs.cur _).1 (mem_of_mem_erase (hwN j))).2.2
          have huN : u ∈ P.GS.neighborFinset bs.cur :=
            (P.GS.mem_neighborFinset bs.cur u).2 huv.symm
          have hsum_split : ∑ u' ∈ P.GS.neighborFinset bs.cur,
              (Tpow η (AH.biasAt P u') + Tpow η (AH.biasAt P bs.cur)) ^ 2 =
              (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P bs.cur)) ^ 2 +
                ∑ j : Fin d, (Tpow η (AH.biasAt P (wch j)) + Tpow η (AH.biasAt P bs.cur)) ^ 2 := by
            rw [← add_sum_erase _ _ huN, hweq, sum_image (fun a _ b _ h => hwinj h)]
          have hin_eq : (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P bs.cur)) ^ 2 = edgeTy P η t w := by
            unfold edgeTy; rw [hb]; dsimp only; rw [hp]; dsimp only; ring
          have hout_avg : ∑ j : Fin d, (Tpow η (AH.biasAt P (wch j)) + Tpow η (AH.biasAt P bs.cur)) ^ 2 =
              (d : ℝ) * DeletionTree.avgL (fun ℓ =>
                (Tpow η (AH.biasAt P (wch (ℓ.1 ℓ.2))) + Tpow η (AH.biasAt P bs.cur)) ^ 2) := by
            rw [avgL_slot_eq hd (fun j => (Tpow η (AH.biasAt P (wch j)) + Tpow η (AH.biasAt P bs.cur)) ^ 2)]
            field_simp [hd0.ne']
          have hpt : ∀ ℓ : Letter d,
              (Tpow η (AH.biasAt P (wch (ℓ.1 ℓ.2))) + Tpow η (AH.biasAt P bs.cur)) ^ 2 ≤
                (if P.bareLiveP (t + 1) (ext w ℓ) then edgeTy P η (t + 1) (ext w ℓ) else 0) +
                  4 * (if P.bareLiveP (t + 1) (ext w ℓ) then (0 : ℝ) else 1) := by
            intro ℓ
            by_cases hℓ : P.bareLiveP (t + 1) (ext w ℓ)
            · rw [if_pos hℓ, if_pos hℓ, mul_zero, add_zero]
              have hstep : P.bareRun (ext w ℓ) =
                  some ⟨insert (wch (ℓ.1 ℓ.2)) bs.visited, wch (ℓ.1 ℓ.2), some bs.cur⟩ := by
                rw [P.bareRun_ext, hb]
                unfold DirectedProblem.bareStep
                simp only [Option.bind_some, hp, hwslot]
                split_ifs with hcond
                · rfl
                · exfalso
                  unfold DirectedProblem.bareLiveP at hℓ
                  rw [P.bareRun_ext, hb] at hℓ
                  unfold DirectedProblem.bareStep at hℓ
                  simp only [Option.bind_some, hp, hwslot, if_neg hcond] at hℓ
                  simp at hℓ
              unfold edgeTy; rw [hstep]
            · rw [if_neg hℓ, if_neg hℓ, zero_add, mul_one]
              have h1 : |Tpow η (AH.biasAt P (wch (ℓ.1 ℓ.2)))| ≤ 1 := by
                rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
              have h2 : |Tpow η (AH.biasAt P bs.cur)| ≤ 1 := by
                rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
              have h3 : |Tpow η (AH.biasAt P (wch (ℓ.1 ℓ.2))) + Tpow η (AH.biasAt P bs.cur)| ≤ 2 :=
                (abs_add_le _ _).trans (by linarith)
              have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
              rw [sq_abs] at hsq; linarith
          have hout_le : (d : ℝ) * DeletionTree.avgL (fun ℓ =>
                (Tpow η (AH.biasAt P (wch (ℓ.1 ℓ.2))) + Tpow η (AH.biasAt P bs.cur)) ^ 2) ≤
              (d : ℝ) * DeletionTree.avgL (fun ℓ =>
                if P.bareLiveP (t + 1) (ext w ℓ) then edgeTy P η (t + 1) (ext w ℓ) else 0) +
                4 * (d : ℝ) * dieNext P.bareLiveP t w := by
            have h1 := DeletionTree.am_avgL_mono hpt
            rw [DeletionTree.am_avgL_add, DeletionTree.am_avgL_smul] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hd0.le
            dsimp [dieNext]; linarith
          have hh_nn : 0 ≤ 4 * ((d : ℝ) + 1) * hFun P bs.cur := by
            have := hFun_nonneg P bs.cur; positivity
          rw [hsum_split, hin_eq, hout_avg]; linarith
      · have hdef : P.GS.degree bs.cur < d + 1 := lt_of_le_of_ne (P.GS_degree_le bs.cur) hfull
        have hh1 : 1 ≤ hFun P bs.cur := one_le_hFun_of_def P hdef
        have hsum_le : ∑ u' ∈ P.GS.neighborFinset bs.cur,
            (Tpow η (AH.biasAt P u') + Tpow η (AH.biasAt P bs.cur)) ^ 2 ≤ 4 * ((d : ℝ) + 1) := by
          calc ∑ u' ∈ P.GS.neighborFinset bs.cur,
                (Tpow η (AH.biasAt P u') + Tpow η (AH.biasAt P bs.cur)) ^ 2
              ≤ ∑ _u' ∈ P.GS.neighborFinset bs.cur, (4 : ℝ) := by
                refine sum_le_sum fun u' _ => ?_
                have h1 : |Tpow η (AH.biasAt P u')| ≤ 1 := by
                  rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
                have h2 : |Tpow η (AH.biasAt P bs.cur)| ≤ 1 := by
                  rw [Tpow_abs]; exact Real.rpow_le_one (abs_nonneg _) (biasAt_abs_le_one hd P _) (by linarith)
                have h3 : |Tpow η (AH.biasAt P u') + Tpow η (AH.biasAt P bs.cur)| ≤ 2 :=
                  (abs_add_le _ _).trans (by linarith)
                have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
                rw [sq_abs] at hsq; linarith
            _ = (P.GS.degree bs.cur : ℝ) * 4 := by
                rw [sum_const, P.GS.card_neighborFinset_eq_degree, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 1) * 4 := by
                have : (P.GS.degree bs.cur : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast P.GS_degree_le bs.cur
                linarith
            _ = 4 * ((d : ℝ) + 1) := by ring
        have hnn1 : 0 ≤ edgeTy P η t w := edgeTy_nonneg P η t w
        have hnn2 : 0 ≤ (d : ℝ) * DeletionTree.avgL (fun ℓ =>
            if P.bareLiveP (t + 1) (ext w ℓ) then edgeTy P η (t + 1) (ext w ℓ) else 0) :=
          mul_nonneg hd0.le (DeletionTree.am_avgL_nonneg fun ℓ => by
            split_ifs
            · exact edgeTy_nonneg P η (t + 1) (ext w ℓ)
            · exact le_rfl)
        have hnn3 : 0 ≤ 4 * (d : ℝ) * dieNext P.bareLiveP t w :=
          mul_nonneg (by positivity) (DeletionTree.am_avgL_nonneg fun ℓ => by split_ifs <;> norm_num)
        nlinarith
  have htot := unifRem_add (hBy3 V P) hnb_ur
  refine unifRem_mono (fun t w _ => ?_) htot
  unfold SCClkRows.curVal y2Cost
  cases P.bareRun w <;> simp

end N
end SCStatic
end CritFPTAS
