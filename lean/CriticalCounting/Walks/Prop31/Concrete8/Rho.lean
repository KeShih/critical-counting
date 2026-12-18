import CriticalCounting.Walks.Prop31.Concrete8.Pairs

/-!
# Concrete8/Rho: nonzero-stop probabilities of the comparisons (B3 S8.12, S8.13(a,b), I-51(b))

Lane L15. Paper (§8, tex 640–681):

> Hence (eq:back) bounds each individual summand by `C‖u‖²` … `P(reach z_j before D^{(j)}) +
> e^{-10L⁴} ≤ h_j + e^{-10L⁴}` … a path reaching `z_j` first is a simple path `y → z_j` in
> `V ∖ D^{(j)}` … the auxiliary cutoff has probability `≤ e^{-10L⁴}` by Lemma 5.1.

## Statements (concrete comparisons of `Pairs.lean`; `εw = (n+1) e^{-c₀L⁴}`)
* `rho_generic`: for a pair `(Y^{D₁}, Y^{D₂})` stopped by `hstop (baseCmp c n B)`, `D₁ ⊆ D₂`,
  `D₁ ⊆ B ⊆ D₁ ∪ T`, from a row whose strict prefixes are unstopped, the expected nonzero stop is
  `≤ cp n (Hit T D₁ ∨ Cut c)` (optional stopping, `tE_le_cp`, + `nzStop_cases`).
* **`rho1_C`** (L8-repaired `hρ1`), **`rho2_C`** (`hρ2`, `j ∈ I`), **`pc_C`** (`hPc`: the outer cutoff
  mass `≤ εw`), **`sjh_C`** (`hsjh`: `s_j(root) ≤ G_{V∖D^{(j)}}(y, z_j)`), `st2_C` (`hst2`).

## Hypotheses carried
`hthr`: L3's path-bound threshold `pathConst(c₀+2)L⁵ + cmax ≤ S` (the polynomial `S` dominates the
path allowance, B2/B3 (Std)); `hloc`: `b(N[y]) ≤ S` (single overshoot); `|V| ≤ n`.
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

section Generic

variable (P : PortNumbering G d) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st : HState V d)
  (keep : List (Fin d) → Bool) (sl : ℕ) (Sst : Finset V)

/-- **Generic nonzero-stop bound** (optional stopping + classification). -/
theorem rho_generic [NeZero d] (hst : P.Good st) {n : ℕ} (hn : Fintype.card V ≤ n) {c : ℝ}
    {D₁ D₂ B T : Finset V} (h12 : D₁ ⊆ D₂) (h1B : D₁ ⊆ B) (hBT : B ⊆ D₁ ∪ T)
    (stop' : List (Fin d) → Bool) {y : List (Fin d)}
    (hy : ∀ k < y.length, ¬ baseCmp P st Sst c n B (y.take k)) :
    tE (hstop (baseCmp P st Sst c n B)) (nzStop (cmpOf P Dw st D₁ D₂ keep stop' sl)) y
        (n - y.length) ≤ cp n (fun ω => Hit P st T D₁ ω ∨ Cut P st Sst c ω) y := by
  refine tE_le_cp fun x hreach hterm => ?_
  have hpre : ∀ k < (y ++ x).length, ¬ baseCmp P st Sst c n B ((y ++ x).take k) := by
    intro k hk
    by_cases hky : k < y.length
    · rw [List.take_append_of_le_length hky.le]; exact hy k hky
    · have hk' : k - y.length < x.length := by simp at hk; omega
      rw [take_append_ge (by omega)]
      have := (hstop_false_iff.mp (hreach (k - y.length) hk')) _ le_rfl
      rwa [List.take_length] at this
  have hbase : baseCmp P st Sst c n B (y ++ x) := by
    rcases hterm with h | h
    · obtain ⟨k, hk, hB⟩ := hstop_true_iff.mp h
      rcases lt_or_eq_of_le hk with hk | rfl
      · exact absurd hB (hpre k hk)
      · rwa [List.take_length] at hB
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hnz : nzStop (cmpOf P Dw st D₁ D₂ keep stop' sl) (y ++ x) = 0
  · rw [hnz]; exact cp_nonneg _ _ _
  · obtain ⟨s, hs, hx1, hT⟩ := nzStop_cases P Dw st keep sl hst hn h12 hBT stop' hbase hnz
    have hall : ∀ x', Hit P st T D₁ (y ++ x ++ x') ∨ Cut P st Sst c (y ++ x ++ x') := by
      rcases hT with hT | hC
      · exact fun x' => Or.inl (hit_of_row P st (fun k hk hV =>
          hpre k hk (Or.inr (Or.inl (VIn_mono P st h1B hV)))) hs hT hx1 x')
      · exact fun x' => Or.inr (cut_of_row P st hs hC x')
    rw [cp_of_all hall]
    unfold nzStop; split_ifs <;> norm_num

/-- `tE` of a `{0,1}` function is at most `1`. -/
lemma tE_nzStop_le_one [NeZero d] (stop : List (Fin d) → Bool) (Pc : CmpData d (Lift.AsgS Ω sl))
    (y : List (Fin d)) (m : ℕ) : tE stop (nzStop Pc) y m ≤ 1 := by
  have h := tE_mono (stop := stop) (g := nzStop Pc) (g' := fun _ => (1 : ℝ)) (v := y) (n := m)
    (fun x _ _ => by unfold nzStop; split_ifs <;> norm_num)
  rwa [tE_const] at h

end Generic

section Concrete

variable (P : PortNumbering G d) (st : HState V d) (Sst : Finset V) (S a : ℝ) (n b : ℕ)
  (pd : PartData V) (X : List V) (E X' : ℕ → Finset V) (z : ℕ → V) (Dc : Finset V)
  {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (sl : ℕ)

/-- Rows unstopped for `stopP j` have no prefix satisfying the base of `stop1C j`. -/
lemma pre_free1 (hS : 0 ≤ S) (j : Fin X.length) {y : List (Fin d)}
    (hy : stopP P st Sst S a n X E X' z Dc j y = false) :
    ∀ k ≤ y.length, ¬ baseCmp P st Sst (6 * S) n (Djp X E X' z Dc j) (y.take k) := by
  intro k hk hB
  have := hstop_false_iff.mp hy k hk
  apply this
  rcases hB with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (CutAt_mono P st Sst (by linarith) h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

/-- An unstopped row is live and has list cost `≤ 2S`. -/
lemma live_of_unstopped (j : Fin X.length) {y : List (Fin d)}
    (hy : stopP P st Sst S a n X E X' z Dc j y = false) :
    (∃ sy, runL P st y = some sy) ∧ AccLe G d Sst (Geom.nbW G (rowList P st y)) (2 * S) := by
  have h := hstop_false_iff.mp hy y.length le_rfl
  rw [List.take_length] at h
  refine ⟨?_, ?_⟩
  · rcases hs : runL P st y with _ | sy
    · exact absurd (Or.inl (Or.inl hs)) h
    · exact ⟨sy, rfl⟩
  · by_contra hc
    exact h (Or.inl (Or.inr (Or.inr (Or.inl hc))))

variable {P st Sst S a n X E X' z Dc}

/-- The cutoff mass from an unstopped row (I-51(b)). -/
lemma cut_from_unstopped (hd : 2 ≤ d) (hinj : PortInj P) (hst : P.Good st) {u₀ : V}
    (hu : P.nbr st.x st.inc = some u₀) (hstS : st.S ⊆ Sst) {L c₀ : ℝ}
    (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (j : Fin X.length)
    {y : List (Fin d)} (hy : stopP P st Sst S a n X E X' z Dc j y = false) {c : ℝ}
    (hc : 3 * S ≤ c) :
    cp n (Cut P st Sst c) y ≤ ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by
  obtain ⟨⟨sy, hsy⟩, hc₁⟩ := live_of_unstopped P st Sst S a n X E X' z Dc j hy
  refine (cp_cut_le P hd hinj hst hu hstS hsy hc₁ (by linarith) hL hc₀).trans ?_
  have : ((n - y.length : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have := Real.exp_pos (-(c₀ * L ^ 4))
  nlinarith

variable (P st Sst S a n X E X' z Dc)

/-- **`hρ1` (repaired form)**: from a row unstopped by the comparison of target `j`, the
nonzero-stop probability of the target pair is `≤ s_j + εw`. -/
theorem rho1_C (hd : 2 ≤ d) (hinj : PortInj P) (hst : P.Good st) {u₀ : V}
    (hu : P.nbr st.x st.inc = some u₀) (hstS : st.S ⊆ Sst) (hn : Fintype.card V ≤ n)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (hS : 0 ≤ S)
    (j : Fin X.length) (y : List (Fin d)) (hy : stopP P st Sst S a n X E X' z Dc j y = false) :
    tE (stop1C P st Sst S n X E X' z Dc j)
        (nzStop (cmpW (PC P st Sst S a n X E X' z Dc Dw sl j) (stop1C P st Sst S n X E X' z Dc j)))
        y (n - y.length) ≤
      cp n (Hit P st {z j} (Dj X E X' Dc j)) y + ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by
  have : NeZero d := ⟨by omega⟩
  have hfree := pre_free1 P st Sst S a n X E X' z Dc hS j hy
  have h := rho_generic P Dw st (keepC P st Sst S) sl Sst hst hn (Dj_sub_Djp X E X' z Dc j)
    (Dj_sub_Djp X E X' z Dc j) (T := {z j}) (fun v hv => by
      rcases mem_insert.mp hv with rfl | h
      · exact mem_union_right _ (mem_singleton_self _)
      · exact mem_union_left _ h) (stop1C P st Sst S n X E X' z Dc j)
    (fun k hk => hfree k hk.le)
  refine (h.trans (cp_or_le _)).trans (add_le_add le_rfl ?_)
  exact cut_from_unstopped hd hinj hst hu hstS hthr hL hc₀ j hy (by linarith)

/-- **`hρ2` (repaired form, `j ∈ I`)**: from a row unstopped by the comparison of `j`, the
nonzero-stop probability of the reference pair on `I` is `≤ s(I) + εw`. -/
theorem rho2_C (hd : 2 ≤ d) (hinj : PortInj P) (hst : P.Good st) {u₀ : V}
    (hu : P.nbr st.x st.inc = some u₀) (hstS : st.S ⊆ Sst) (hn : Fintype.card V ≤ n)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (hS : 0 ≤ S)
    (j : Fin X.length) (I : Finset (Fin X.length)) (hj : j ∈ I) (y : List (Fin d))
    (hy : stopP P st Sst S a n X E X' z Dc j y = false) :
    tE (stop2C P st Sst S a n X E X' z Dc j I)
        (nzStop (refC (stageC P st Sst S a n b pd X E X' z Dc Dw sl)
          (PC P st Sst S a n X E X' z Dc Dw sl j) (stop1C P st Sst S n X E X' z Dc j)
          (stop2C P st Sst S a n X E X' z Dc j) (.inter I)))
        y (n - y.length) ≤
      cp n (Hit P st (NK G X I) ∅) y + ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by
  have : NeZero d := ⟨by omega⟩
  have hε : 0 ≤ ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by positivity
  have hstop2 : stop2C P st Sst S a n X E X' z Dc j I =
      hstop (baseCmp P st Sst (6 * S) n (Dref X E Dc I ∪ NK G X I)) := by
    simp only [stop2C, if_pos hj]
  rw [hstop2]
  by_cases hA : ∃ k ≤ y.length, VIn P st (NK G X I) (y.take k)
  · -- a prefix of `y` already visited `N_I`: `s(I)(y) = 1`
    obtain ⟨k, hk, hV⟩ := hA
    have h1 : cp n (Hit P st (NK G X I) ∅) y = 1 := cp_of_all fun x =>
      ⟨k, by simp; omega, by rwa [List.take_append_of_le_length hk],
        fun k' _ => by rintro ⟨v, -, hv⟩; simp at hv⟩
    rw [h1]
    have := tE_nzStop_le_one sl (hstop (baseCmp P st Sst (6 * S) n (Dref X E Dc I ∪ NK G X I)))
      (refC (stageC P st Sst S a n b pd X E X' z Dc Dw sl)
          (PC P st Sst S a n X E X' z Dc Dw sl j) (stop1C P st Sst S n X E X' z Dc j)
          (stop2C P st Sst S a n X E X' z Dc j) (.inter I)) y (n - y.length)
    linarith
  · simp only [not_exists, not_and] at hA
    have hfree := pre_free1 P st Sst S a n X E X' z Dc hS j hy
    have hfree2 : ∀ k < y.length,
        ¬ baseCmp P st Sst (6 * S) n (Dref X E Dc I ∪ NK G X I) (y.take k) := by
      intro k hk hB
      rcases hB with h | h | h | h
      · exact hfree k hk.le (Or.inl h)
      · obtain ⟨v, hv, hm⟩ := h
        rcases mem_union.mp hm with h' | h'
        · exact hfree k hk.le (Or.inr (Or.inl ⟨v, hv, Dj_sub_Djp X E X' z Dc j
            (Dref_sub_Dj X E X' Dc hj h')⟩))
        · exact hA k hk.le ⟨v, hv, h'⟩
      · exact hfree k hk.le (Or.inr (Or.inr (Or.inl h)))
      · exact hfree k hk.le (Or.inr (Or.inr (Or.inr h)))
    have h := rho_generic P Dw st (keepC P st Sst S) sl Sst hst hn (D₂ := Dj X E X' Dc j)
      (T := NK G X I) (Dref_sub_Dj X E X' Dc hj) subset_union_left subset_rfl
      (hstop (baseCmp P st Sst (6 * S) n (Dref X E Dc I ∪ NK G X I))) hfree2
    refine (h.trans (cp_or_le _)).trans (add_le_add (cp_mono fun ω hH => ?_) ?_)
    · obtain ⟨k, hk, hV, -⟩ := hH
      exact ⟨k, hk, hV, fun k' _ => by rintro ⟨v, -, hv⟩; simp at hv⟩
    · exact cut_from_unstopped hd hinj hst hu hstS hthr hL hc₀ j hy (by linarith)

/-- **`hst2`**: a reference stop is a comparison stop or a crossing (`s(I) ≥ a`). -/
theorem st2_C [NeZero d] (hS : 0 ≤ S) (ha1 : a ≤ 1) (j : Fin X.length) (I : Finset (Fin X.length))
    (y : List (Fin d)) (h : stop2C P st Sst S a n X E X' z Dc j I y = true) :
    stopP P st Sst S a n X E X' z Dc j y = true ∨ a ≤ cp n (Hit P st (NK G X I) ∅) y := by
  unfold stop2C at h
  split_ifs at h with hj
  · obtain ⟨k, hk, hB⟩ := hstop_true_iff.mp h
    rcases hB with h' | h' | h' | h'
    · exact Or.inl (hstop_true_iff.mpr ⟨k, hk, Or.inl (Or.inl h')⟩)
    · obtain ⟨v, hv, hm⟩ := h'
      rcases mem_union.mp hm with h'' | h''
      · exact Or.inl (hstop_true_iff.mpr ⟨k, hk, Or.inl (Or.inr (Or.inl ⟨v, hv,
          Dj_sub_Djp X E X' z Dc j (Dref_sub_Dj X E X' Dc hj h'')⟩))⟩)
      · right
        rw [cp_of_all fun x => ⟨k, by simp; omega, by
          rw [List.take_append_of_le_length hk]; exact ⟨v, hv, h''⟩,
          fun k' _ => by rintro ⟨v, -, hv⟩; simp at hv⟩]
        exact ha1
    · exact Or.inl (hstop_true_iff.mpr ⟨k, hk, Or.inl (Or.inr (Or.inr (Or.inl
        (CutAt_mono P st Sst (by linarith) h'))))⟩)
    · exact Or.inl (hstop_true_iff.mpr ⟨k, hk, Or.inl (Or.inr (Or.inr (Or.inr h')))⟩)
  · exact Or.inl h

/-- **`hsjh`**: `s_j(root) ≤ G_{V ∖ D^{(j)}}(y, z_j)` (B3 S8.13(a)). -/
theorem sjh_C [NeZero d] (hinj : PortInj P) (j : Fin X.length) :
    cp n (Hit P st {z j} (Dj X E X' Dc j)) [] ≤ Join.resG G d (univ \ Dj X E X' Dc j) st.x (z j) := by
  have h := cp_hit_le P hinj (n := n) (T := {z j}) (B := Dj X E X' Dc j) (y := [])
    (fun k hk => by simp at hk) (runL_nil P st)
  rwa [sum_singleton] at h

/-- **`hPc`**: the probability of a nonzero non-target stop (necessarily an outer cutoff) is
`≤ εw`. -/
theorem pc_C (hd : 2 ≤ d) (hinj : PortInj P) (hst : P.Good st) {u₀ : V}
    (hu : P.nbr st.x st.inc = some u₀) (hstS : st.S ⊆ Sst) (hn : Fintype.card V ≤ n)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (ha1 : a ≤ 1)
    (j : Fin X.length) :
    tE (stopP P st Sst S a n X E X' z Dc j) (ctC P st Sst S a n X E X' z Dc Dw sl j) [] n ≤
      ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by
  have : NeZero d := ⟨by omega⟩
  have h := tE_le_cp (F := Cut P st Sst (2 * S)) (n := n) (y := [])
    (stop := stopP P st Sst S a n X E X' z Dc j) (g := ctC P st Sst S a n X E X' z Dc Dw sl j)
    (fun x hreach hterm => ?_)
  · simp only [List.length_nil, Nat.sub_zero] at h
    refine h.trans ?_
    have h2 := cp_cut_le P hd hinj hst hu hstS (y := []) (runL_nil P st) (c₁ := S)
      (by simpa using hloc) (by linarith) hL hc₀ (n := n) (c := 2 * S)
    simpa using h2
  · simp only [List.nil_append] at hreach hterm ⊢
    have hpre : ∀ k < x.length, ¬ baseP P st Sst S a n X E X' z Dc j (x.take k) := by
      intro k hk
      have := (hstop_false_iff.mp (hreach k hk)) _ le_rfl
      rwa [List.take_length] at this
    have hbase : baseP P st Sst S a n X E X' z Dc j x := by
      rcases hterm with h | h
      · obtain ⟨k, hk, hB⟩ := hstop_true_iff.mp h
        rcases lt_or_eq_of_le hk with hk | rfl
        · exact absurd hB (hpre k hk)
        · rwa [List.take_length] at hB
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    unfold ctC
    by_cases hc : tgtC P st a n X E X' z Dc j x = 0 ∧
        nzStop (PC P st Sst S a n X E X' z Dc Dw sl j) x = 1
    · rw [ind_pos hc]
      obtain ⟨htg, hnz⟩ := hc
      have hlt : ¬ a ≤ cp n (Hit P st {z j} (Dj X E X' Dc j)) x := by
        intro h'; unfold tgtC at htg; rw [ind_pos h'] at htg; norm_num at htg
      rcases hbase with hB | hB
      · obtain ⟨s, hs, hx1, hT⟩ := nzStop_cases P Dw st (keepC P st Sst S) sl hst hn
          (Dj_sub_Djp X E X' z Dc j) (T := {z j}) (fun v hv => by
            rcases mem_insert.mp hv with rfl | h
            · exact mem_union_right _ (mem_singleton_self _)
            · exact mem_union_left _ h) (stopP P st Sst S a n X E X' z Dc j) hB
            (by simp only [PC] at hnz; rw [hnz]; norm_num)
        rcases hT with hT | hC
        · exfalso; apply hlt
          rw [cp_of_all fun x' => hit_of_row P st (fun k hk hV => hpre k hk
            (Or.inl (Or.inr (Or.inl (VIn_mono P st (Dj_sub_Djp X E X' z Dc j) hV))))) hs hT hx1 x']
          exact ha1
        · rw [cp_of_all fun x' => cut_of_row P st hs hC x']
      · exact absurd hB hlt
    · rw [ind_neg hc]; exact cp_nonneg _ _ _

end Concrete

end CriticalCounting.Walks.Prop31.Concrete8
