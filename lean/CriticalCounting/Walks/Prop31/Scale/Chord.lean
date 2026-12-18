import CriticalCounting.Walks.Prop31.Scale.Discard

/-!
# Walks/Prop31/Scale/Chord: exponential chords under the passing law (B1 S12)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "One scale"
(`paper/critical-counting-walks.tex`):

> Exponential chords now bound the expected lists. Fix `x` and put `y_j = (G A_j)(x)/P₀ ∈ [0,1]`.
> On the legal event `Σ_j y_j ≤ 3` [...] so the lower chord gives `Σ_j E y_j ≲ L²`; its existence
> bounds the accessibility of the fixed initial predecessors. The upper chord and a union over `x`
> give `b(D) ≤ P` for the full base draw except on mass `e^{-L⁴}`.

Blueprint `B1-sec4.md` S12 (chords = L2's A9 `E_exp_neg_sum_le`, `E_exp_sum_le`; conditioning =
L2's A8 `PW.cond`, `E_mul_ind_real`).

## Setting
A boundary tuple `b` with `π(b) > 0`, all pass probabilities positive, and a good legal witness of
unnormalized mass `E_{ν_b}[Π_a 1_{pass_a} 1_W] ≥ e^{-L²}`; `passPW` = the passing law `ν^{pass}_b`.

## Results
* **S12(a)** `chord_fix`: `b_{S_*}(D_fix(b)) ≤ P₀`.
* **S12(b)** `chord_mean`: `b_{S_*}(Σ_a E A_a) ≤ 2(L²+3) P₀`.
* **S12(c)** `chord_draw`: `ν^{pass}_b(b_{S_*}(𝔇) > (1 + λ_L) P₀) ≤ e^{-L⁴}`,
  `λ_L = L⁴ + 2(e−1)(L²+3) + L`, provided `|S_*| ≤ e^L`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {t : ℕ} (q : Part t) (hd : 0 < d) (st : HState V d) (u₀ : V)
  (P₀ : ℝ) (b : Fin (q.m + 1) → Option (Dart V d))

/-- The passing law `ν^{pass}_b` (L2's conditioning of the bridge product). -/
def passPW (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a) :
    Anova.PW (fun a : Fin q.m => Word d (q.len a)) :=
  (q.bridge P hd b).cond (passEv P q st u₀ P₀ b) hπ

variable {P q hd st u₀ P₀ b}

lemma passPW_p_ne (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a) {a : Fin q.m} {v : Word d (q.len a)}
    (h : (passPW P q hd st u₀ P₀ b hπ).p a v ≠ 0) :
    passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) v ∧ (q.bridge P hd b).p a v ≠ 0 := by
  classical
  simp only [passPW, Anova.PW.cond, passEv] at h
  by_cases h1 : passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) v
  · exact ⟨h1, fun h0 => h (by simp [h0])⟩
  · exact absurd (by simp [h1]) h

lemma passPW_wt_ne (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a) {u : ∀ a : Fin q.m, Word d (q.len a)}
    (h : (passPW P q hd st u₀ P₀ b hπ).wt u ≠ 0) :
    (∀ a, passW P st.S (insert u₀ st.S) P₀ (b a.castSucc) (u a)) ∧ (q.bridge P hd b).wt u ≠ 0 := by
  have hall : ∀ a, (passPW P q hd st u₀ P₀ b hπ).p a (u a) ≠ 0 := fun a ha =>
    h (prod_eq_zero (mem_univ a) ha)
  exact ⟨fun a => (passPW_p_ne hπ (hall a)).1,
    prod_ne_zero_iff.2 fun a _ => (passPW_p_ne hπ (hall a)).2⟩

lemma E_bridge_passInd (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (g : (∀ a : Fin q.m, Word d (q.len a)) → ℝ) :
    (q.bridge P hd b).E (fun u => passInd P q st u₀ P₀ b u * g u) =
      (∏ a, massA P q hd st u₀ P₀ b a) * (passPW P q hd st u₀ P₀ b hπ).E g :=
  Anova.PW.E_mul_ind_real _ _ hπ g

/-- `(𝒢_{S_*} A_a)(x)` for the word `v` of block `a`. -/
def Tx (x : V) (a : Fin q.m) (v : Word d (q.len a)) : ℝ :=
  ∑ z, gr G d (insert u₀ st.S) x z * nbhdListO P (b a.castSucc) v z

lemma Tx_nonneg (x : V) (a : Fin q.m) (v : Word d (q.len a)) :
    0 ≤ Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v :=
  sum_nonneg fun z _ => mul_nonneg (gr_nonneg G d _ x z) (nbhdListO_nonneg P _ v z)

lemma Tx_le (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a) {x : V} (hx : x ∈ insert u₀ st.S)
    {a : Fin q.m} {v : Word d (q.len a)} (hv : (passPW P q hd st u₀ P₀ b hπ).p a v ≠ 0) :
    Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v ≤ P₀ :=
  (passPW_p_ne hπ hv).1.2 x hx

/-- On a good legal witness, the lists of all words sum to at most `3 P₀` at every `x ∈ S_*`. -/
lemma sum_Tx_le (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    {x : V} (hx : x ∈ insert u₀ st.S) {u : ∀ a : Fin q.m, Word d (q.len a)}
    (hwu : (passPW P q hd st u₀ P₀ b hπ).wt u ≠ 0)
    (hA : AccLe G d (insert u₀ st.S) (Afull P q st u) P₀) :
    ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) ≤ 3 * P₀ := by
  have hbu := q.bdry_eq_of_pos P hd hb (passPW_wt_ne hπ hwu).2
  subst hbu
  unfold Tx
  rw [sum_comm]
  calc ∑ z, ∑ a, gr G d (insert u₀ st.S) x z *
        nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z
      = ∑ z, gr G d (insert u₀ st.S) x z *
        ∑ a, nbhdListO P (q.bdry P (some (st.x, st.inc)) u a.castSucc) (u a) z := by
        simp only [mul_sum]
    _ ≤ ∑ z, gr G d (insert u₀ st.S) x z * (3 * Afull P q st u z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_Aw_le P q st u₀ u hu z)
          (gr_nonneg G d _ x z)
    _ = 3 * ∑ z, gr G d (insert u₀ st.S) x z * Afull P q st u z := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ 3 * P₀ := by linarith [hA x hx]

/-- **S12(a)**: a good legal witness bounds the accessibility of the fixed predecessors. -/
theorem chord_fix (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (hW : 0 < (passPW P q hd st u₀ P₀ b hπ).E (Wind P q st u₀ P₀)) :
    AccLe G d (insert u₀ st.S) (indS (Dfix P q u₀ b)) P₀ := by
  classical
  obtain ⟨u, hu1⟩ : ∃ u, (passPW P q hd st u₀ P₀ b hπ).wt u ≠ 0 ∧ Wind P q st u₀ P₀ u ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hW.ne'
    unfold Anova.PW.E
    refine sum_eq_zero fun u _ => ?_
    by_cases h : (passPW P q hd st u₀ P₀ b hπ).wt u = 0
    · simp [h]
    · simp [hc u h]
  obtain ⟨hwu, hWu⟩ := hu1
  have hbu := q.bdry_eq_of_pos P hd hb (passPW_wt_ne hπ hwu).2
  have hA : (P.runF st t (q.concat u)).isSome ∧ AccLe G d (insert u₀ st.S) (Afull P q st u) P₀ := by
    unfold Wind at hWu; by_contra h; exact hWu (if_neg h)
  subst hbu
  exact hA.2.mono (indS_le_of_subset (nbhdList_nonneg P _ _)
    (fun z hz => one_le_Afull_of_mem_Dfix P q st u₀ u hu hz)) le_rfl

/-- `1/(1 - e^{-1}) ≤ 2`. -/
lemma chord_const : 0 < 1 - Real.exp (-1) ∧ 1 ≤ 2 * (1 - Real.exp (-1)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  constructor <;> linarith

/-- The lower chord: under a good legal witness of mass `≥ e^{-L²}`, the expected lists satisfy
`Σ_a E (𝒢 A_a)(x) ≤ 2(L²+3) P₀` at every `x ∈ S_*`. -/
lemma sum_E_Tx_le (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (hP₀ : 0 < P₀) {L : ℝ}
    (hW : Real.exp (-L ^ 2) ≤ (passPW P q hd st u₀ P₀ b hπ).E (Wind P q st u₀ P₀))
    {x : V} (hx : x ∈ insert u₀ st.S) :
    ∑ a, ∑ v, (passPW P q hd st u₀ P₀ b hπ).p a v *
      Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v ≤ 2 * (L ^ 2 + 3) * P₀ := by
  classical
  set ρ := passPW P q hd st u₀ P₀ b hπ
  set y : ∀ a : Fin q.m, Word d (q.len a) → ℝ := fun a v =>
    Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v / P₀
  have hy : ∀ a v, ρ.p a v ≠ 0 → 0 ≤ y a v ∧ y a v ≤ 1 := fun a v hv =>
    ⟨div_nonneg (Tx_nonneg (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v) hP₀.le,
      (div_le_one hP₀).2 (Tx_le hπ hx hv)⟩
  have hchord := ρ.E_exp_neg_sum_le y hy
  -- on the witness the sum of the `y` is at most 3
  have hlow : Real.exp (-3) * ρ.E (Wind P q st u₀ P₀) ≤
      ρ.E (fun u => Real.exp (-∑ a, y a (u a))) := by
    simp only [Anova.PW.E, smul_eq_mul, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases hwu : ρ.wt u = 0
    · simp [hwu]
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.wt_nonneg u)
      unfold Wind
      split_ifs with hA
      · rw [mul_one]
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := sum_Tx_le hs hu hb hπ hx hwu hA.2
        simp only [y, ← sum_div]
        rw [div_le_iff₀ hP₀]; linarith
      · rw [mul_zero]; exact (Real.exp_pos _).le
  have h1 : Real.exp (-3 - L ^ 2) ≤
      Real.exp (-(1 - Real.exp (-1)) * ∑ a, ∑ v, ρ.p a v * y a v) := by
    refine le_trans ?_ (hlow.trans hchord)
    rw [show -3 - L ^ 2 = -3 + -L ^ 2 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
  have h2 := Real.exp_le_exp.1 h1
  obtain ⟨hc0, hc2⟩ := chord_const
  have hS : ∑ a, ∑ v, ρ.p a v * y a v ≤ 2 * (L ^ 2 + 3) := by
    have hS0 : 0 ≤ ∑ a, ∑ v, ρ.p a v * y a v := sum_nonneg fun a _ => sum_nonneg fun v _ => by
      by_cases hv : ρ.p a v = 0
      · simp [hv]
      · exact mul_nonneg (ρ.nonneg a v) (hy a v hv).1
    nlinarith
  have heq : ∑ a, ∑ v, ρ.p a v * Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v =
      P₀ * ∑ a, ∑ v, ρ.p a v * y a v := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
    simp only [y]; field_simp
  rw [heq]
  nlinarith

/-- **S12(b)**: the expected lists have accessibility at most `2(L²+3) P₀`. -/
theorem chord_mean (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (hP₀ : 0 < P₀) {L : ℝ}
    (hW : Real.exp (-L ^ 2) ≤ (passPW P q hd st u₀ P₀ b hπ).E (Wind P q st u₀ P₀)) :
    AccLe G d (insert u₀ st.S) (fun z => ∑ a, ∑ v, (passPW P q hd st u₀ P₀ b hπ).p a v *
      nbhdListO P (b a.castSucc) v z) (2 * (L ^ 2 + 3) * P₀) := by
  intro x hx
  refine le_trans (le_of_eq ?_) (sum_E_Tx_le hs hu hb hπ hP₀ hW hx)
  simp only [Tx, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring

/-- `λ_L = L⁴ + 2(e−1)(L²+3) + L`. -/
def lamL (L : ℝ) : ℝ := L ^ 4 + 2 * (Real.exp 1 - 1) * (L ^ 2 + 3) + L

open scoped Classical in
/-- **S12(c)**: the full base draw has accessibility at most `(1 + λ_L) P₀` except on passing
mass `e^{-L⁴}`. -/
theorem chord_draw (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    (hb : 0 < q.bLaw P (some (st.x, st.inc)) b) (hπ : ∀ a, 0 < massA P q hd st u₀ P₀ b a)
    (hP₀ : 0 < P₀) {L : ℝ}
    (hW : Real.exp (-L ^ 2) ≤ (passPW P q hd st u₀ P₀ b hπ).E (Wind P q st u₀ P₀))
    (hcard : ((insert u₀ st.S).card : ℝ) ≤ Real.exp L) :
    (passPW P q hd st u₀ P₀ b hπ).E (fun u =>
      if AccLe G d (insert u₀ st.S) (indS (DD P q u₀ b u)) ((1 + lamL L) * P₀) then 0 else 1) ≤
      Real.exp (-L ^ 4) := by
  classical
  set ρ := passPW P q hd st u₀ P₀ b hπ
  have hW0 : 0 < ρ.E (Wind P q st u₀ P₀) := lt_of_lt_of_le (Real.exp_pos _) hW
  have hfix := chord_fix hs hu hb hπ hW0
  set Sst := insert u₀ st.S
  -- per `x`: Markov with the upper chord
  have hx_bound : ∀ x ∈ Sst, ρ.E (fun u => if lamL L * P₀ <
      ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0) ≤
      Real.exp (-L ^ 4 - L) := by
    intro x hx
    set y : ∀ a : Fin q.m, Word d (q.len a) → ℝ := fun a v =>
      Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v / P₀
    have hy : ∀ a v, ρ.p a v ≠ 0 → 0 ≤ y a v ∧ y a v ≤ 1 := fun a v hv =>
      ⟨div_nonneg (Tx_nonneg (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v) hP₀.le, (div_le_one hP₀).2 (Tx_le hπ hx hv)⟩
    have hup := ρ.E_exp_sum_le y hy
    have hmean := sum_E_Tx_le hs hu hb hπ hP₀ hW hx
    have hSy : ∑ a, ∑ v, ρ.p a v * y a v ≤ 2 * (L ^ 2 + 3) := by
      have : ∑ a, ∑ v, ρ.p a v * y a v =
          (∑ a, ∑ v, ρ.p a v * Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a v) / P₀ := by
        rw [sum_div]; refine sum_congr rfl fun a _ => ?_
        rw [sum_div]; refine sum_congr rfl fun v _ => ?_
        simp only [y]; ring
      rw [this, div_le_iff₀ hP₀]; exact hmean
    have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc ρ.E (fun u => if lamL L * P₀ <
          ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0)
        ≤ ρ.E (fun u => Real.exp (-lamL L) * Real.exp (∑ a, y a (u a))) := by
          refine Anova.PW.E_mono _ fun u => ?_
          split_ifs with h
          · rw [← Real.exp_add]
            have : lamL L < ∑ a, y a (u a) := by
              simp only [y, ← sum_div]; rw [lt_div_iff₀ hP₀]; exact h
            exact Real.one_le_exp (by linarith)
          · positivity
      _ = Real.exp (-lamL L) * ρ.E (fun u => Real.exp (∑ a, y a (u a))) := by
          simp only [Anova.PW.E, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun u _ => by ring
      _ ≤ Real.exp (-lamL L) * Real.exp ((Real.exp 1 - 1) * (2 * (L ^ 2 + 3))) :=
          mul_le_mul_of_nonneg_left (hup.trans (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left hSy he1))) (Real.exp_pos _).le
      _ = Real.exp (-L ^ 4 - L) := by
          rw [← Real.exp_add]; congr 1; unfold lamL; ring
  -- the union bound
  have hpt : ∀ u, ρ.wt u ≠ 0 →
      (if AccLe G d Sst (indS (DD P q u₀ b u)) ((1 + lamL L) * P₀) then (0 : ℝ) else 1) ≤
        ∑ x ∈ Sst, if lamL L * P₀ <
          ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0 := by
    intro u hwu
    have hall := (passPW_wt_ne hπ hwu).1
    split_ifs with hacc
    · exact sum_nonneg fun x _ => by split_ifs <;> norm_num
    · unfold AccLe at hacc
      push Not at hacc
      obtain ⟨x, hx, hlt⟩ := hacc
      have hle : ∑ z, gr G d Sst x z * indS (DD P q u₀ b u) z ≤
          P₀ + ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) := by
        have hpt' : ∀ z, indS (DD P q u₀ b u) z ≤
            indS (Dfix P q u₀ b) z + ∑ a, nbhdListO P (b a.castSucc) (u a) z := by
          intro z
          have e : DD P q u₀ b u = Dfix P q u₀ b ∪
              univ.biUnion (fun a => wErase P (b a.castSucc) (u a)) := rfl
          have h1 := indS_union_le (Dfix P q u₀ b)
            (univ.biUnion (fun a => wErase P (b a.castSucc) (u a))) z
          have h2 := indS_biUnion_le univ (fun a => wErase P (b a.castSucc) (u a)) z
          have h3 : ∑ a, indS (wErase P (b a.castSucc) (u a)) z ≤
              ∑ a, nbhdListO P (b a.castSucc) (u a) z := by
            refine sum_le_sum fun a _ => ?_
            obtain ⟨⟨y, q', hy, -⟩, -⟩ := hall a
            rw [hy]
            exact indS_wErase_le P y (u a) z
          rw [e]
          linarith
        calc ∑ z, gr G d Sst x z * indS (DD P q u₀ b u) z
            ≤ ∑ z, gr G d Sst x z * (indS (Dfix P q u₀ b) z +
                ∑ a, nbhdListO P (b a.castSucc) (u a) z) :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt' z) (gr_nonneg G d _ x z)
          _ = ∑ z, gr G d Sst x z * indS (Dfix P q u₀ b) z +
                ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) := by
              simp only [mul_add, sum_add_distrib, Tx, mul_sum]
              rw [sum_comm (s := univ) (t := univ)]
          _ ≤ _ := by linarith [hfix x hx]
      have : lamL L * P₀ < ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) := by
        have : (1 + lamL L) * P₀ = P₀ + lamL L * P₀ := by ring
        linarith
      calc (1 : ℝ) = if lamL L * P₀ <
            ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0 := by
            rw [if_pos this]
        _ ≤ _ := single_le_sum (f := fun x => if lamL L * P₀ <
            ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then (1 : ℝ) else 0)
            (fun x _ => by split_ifs <;> norm_num) hx
  calc ρ.E (fun u =>
        if AccLe G d Sst (indS (DD P q u₀ b u)) ((1 + lamL L) * P₀) then 0 else 1)
      ≤ ρ.E (fun u => ∑ x ∈ Sst, if lamL L * P₀ <
          ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0) :=
        PW_E_le_of_supp ρ hpt
    _ = ∑ x ∈ Sst, ρ.E (fun u => if lamL L * P₀ <
          ∑ a, Tx (P := P) (q := q) (st := st) (u₀ := u₀) (b := b) x a (u a) then 1 else 0) :=
        Anova.PW.E_sum _ _ _
    _ ≤ ∑ _x ∈ Sst, Real.exp (-L ^ 4 - L) := sum_le_sum hx_bound
    _ = (Sst.card : ℝ) * Real.exp (-L ^ 4 - L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp L * Real.exp (-L ^ 4 - L) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (-L ^ 4) := by rw [← Real.exp_add]; congr 1; ring

end CriticalCounting.Walks.Prop31.Scale
