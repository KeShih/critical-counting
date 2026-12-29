import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.SCProjFinal
import CritFPTAS.SCShortN_s4_fourier_tail

/-!
# P7. Bounded measurable rows on the uncut hidden space

Adapt the tree, finite separation and cube arguments of CA1V2_P8_Interval,
CA1V2_P8_Weights and CA1V2_P8_Rows locally for P7's D8 dependency.
We only need analyticity at zero, for the Taylor coefficients used inside
the Walsh remainder. At evaluation the whole row, including the changing
cap gate, is bounded and measurable for every fixed complex argument.
-/

/-! ## Tree interpolation on the real segment -/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Regularity
open Finset SC.Proj SCShort Probe2Layout Probe2Layout.PTree SCAn.Poisson SCAng
set_option maxHeartbeats 1400000
variable {n : ℕ} {u : ℂ}

private def Input (u : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f u ∧ ∃ r : ℝ, f u = r ∧ 0 ≤ r ∧ r ≤ 1 ∧
    (r = 1 → ∀ w, f w = 1)

private theorem fixed {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) : Input u (fun _ => (r : ℂ)) :=
  ⟨analyticAt_const, r, rfl, hr.1, hr.2, fun h _ => by simp [h]⟩

private theorem strict (hd : 2 ≤ n + 1) (q : Fin (n+1) → ℝ)
    (hq : ∀ i, q i ≤ 1) : fwdV (lamc (n+1)) q < 1 := by
  have hp := mul_nonneg (lamc_pos hd).le
    (prod_nonneg (s := univ) (f := fun i => 1 - q i) fun i _ => sub_nonneg.mpr (hq i))
  unfold fwdV
  rw [div_lt_one (by linarith)]
  linarith

private theorem update (hd : 2 ≤ n+1) (q : ℂ → Fin (n+1) → ℂ)
    (hq : ∀ i, Input u (fun w => q w i)) :
    AnalyticAt ℂ (fun w => psiK (q w)) u ∧
    ∃ r : ℝ, psiK (q u) = r ∧ 0 ≤ r ∧ r < 1 := by
  choose r hr hr0 hr1 _ using fun i => (hq i).2
  have hp : 0 ≤ lamc (n+1) * ∏ i, (1 - r i) :=
    mul_nonneg (lamc_pos hd).le (prod_nonneg fun i _ => sub_nonneg.mpr (hr1 i))
  have eq : q u = fun i => (r i : ℂ) := funext hr
  constructor
  · have ha : AnalyticAt ℂ (fun w => (lamc (n+1) : ℂ) * ∏ i, (1 - q w i)) u :=
      analyticAt_const.mul (univ.analyticAt_fun_prod fun i _ => analyticAt_const.sub (hq i).1)
    unfold psiK
    apply ha.div (analyticAt_const.add ha)
    simp only [Pi.add_apply, eq]
    exact_mod_cast (show (1 + lamc (n+1) * ∏ i, (1 - r i)) ≠ 0 by linarith)
  · refine ⟨fwdV (lamc (n+1)) r, ?_,
      (Bridge.fwdV_mem01 (lamc_pos hd).le (fun i => ⟨hr0 i,hr1 i⟩)).1, strict hd r hr1⟩
    rw [eq]
    simp [psiK, fwdV]

private theorem block (hd : 2 ≤ n+1) (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hf : ∀ s, Input u (fun w => f w s)) : Input u (fun w => fullV h (f w)) := by
  induction h generalizing f with
  | zero => exact hf []
  | succ h ih =>
    obtain ⟨ha,r,he,hr,hl⟩ := update hd
      (fun w i => fullV h (fun z => f w (i :: z)))
      (fun i => ih _ fun z => hf (i :: z))
    exact ⟨ha,r,he,hr,hl.le,fun e => (hl.ne e).elim⟩

private theorem divVac {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f u) (hg : Input u g) :
    AnalyticAt ℂ (fun w => f w / (1 - g w)) u := by
  obtain ⟨ha,r,he,_,_,hc⟩ := hg
  by_cases h : r = 1
  · simp only [hc h,sub_self,div_zero]
    exact analyticAt_const
  · exact hf.div (analyticAt_const.sub ha) (by rw [he,sub_ne_zero]; exact_mod_cast Ne.symm h)

private theorem likelihood (hd : 2 ≤ n+1) (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hf : ∀ s, Input u (fun w => f w s)) (τ : Pos n → Bool) (i : Fin (n+1)) :
    AnalyticAt ℂ (fun w => hK h (f w) τ i) u ∧
      ∃ a : ℝ, hK h (f u) τ i = a ∧ 0 ≤ a := by
  have hg := block hd h (fun w z => f w (i :: z)) (fun z => hf _)
  unfold hK
  refine ⟨divVac analyticAt_const hg, ?_⟩
  have hb : ∀ s : Pos n, Input u (fun _ => bK (𝕜 := ℂ) (τ (i :: s))) := by
    intro s
    unfold bK
    split
    · simpa using (fixed (u := u) (r := 1) (by norm_num))
    · simpa using (fixed (u := u) (r := 0) (by norm_num))
  obtain ⟨r,he,_,hr,_⟩ := hg.2
  obtain ⟨s,hs,_,hs',_⟩ := (block hd h (fun _ z => bK (τ (i :: z))) hb).2
  refine ⟨(1-s)/(1-r), ?_, div_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hr)⟩
  simp only [he, hs, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]

private theorem transfer (hd : 2 ≤ n+1) (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hf : ∀ s, Input u (fun w => f w s)) (τ : Pos n → Bool) (j : Fin (n+1)) (s : Pos n) :
    AnalyticAt ℂ (fun w => k2F h (f w) τ j s) u := by
  have hc := block hd h (fun w z => f w (j :: z)) (fun z => hf _)
  obtain ⟨ha,r,he,hr,hl⟩ := update hd (fun w i => fullV h (fun z => f w (i :: z)))
    (fun i => block hd h _ fun z => hf (i :: z))
  change AnalyticAt ℂ (fun w => fullV (h+1) (f w)) u at ha
  change fullV (h+1) (f u) = (r : ℂ) at he
  unfold k2F
  refine ((divVac (ha.mul (analyticAt_const.sub ha)) hc).neg.mul
    (Finset.analyticAt_fun_prod _ fun i _ => (likelihood hd h f hf τ i).1)).div
    ((analyticAt_const.sub ha).add (ha.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      (likelihood hd h f hf _ i).1))) ?_
  choose a ea pa using fun i => (likelihood hd h f hf (Function.update τ s true) i).2
  simp only [he,ea]
  exact_mod_cast (add_pos_of_pos_of_nonneg (sub_pos.mpr hl)
    (mul_nonneg hr (prod_nonneg (s := univ) (f := a) fun i _ => pa i))).ne'

private theorem coeffA (hd : 2 ≤ n+1) (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hf : ∀ s, Input u (fun w => f w s)) (τ : Pos n → Bool) (s : Pos n) :
    AnalyticAt ℂ (fun w => blkA h (f w) τ s) u := by
  induction h generalizing f τ s with
  | zero => simp only [blkA]; exact analyticAt_const
  | succ h ih =>
    cases s with
    | nil => simp only [blkA]; exact analyticAt_const
    | cons j s =>
      simp only [blkA]
      exact (transfer hd h f hf τ j _).mul (ih _ (fun z => hf (j :: z)) _ _)

private theorem coeffC (hd : 2 ≤ n+1) (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hf : ∀ s, Input u (fun w => f w s)) (σ : Pos n → Bool) (z : Pos n) :
    AnalyticAt ℂ (fun w => blkC h (f w) σ z) u := by
  let S := blkFree h σ
  let W := fun (w : ℂ) (I : hcΩ (tG n) S) => blkW h (f w) σ I.val
  have hw : AnalyticAt ℂ W u := by
    refine analyticAt_pi_iff.mpr fun I => ?_
    unfold blkW
    refine ((block hd h f hf).1.sub analyticAt_const).sub
      (Finset.analyticAt_fun_sum _ fun s _ => (coeffA hd h f hf _ s).mul ?_)
    exact ((hf s).1.mul analyticAt_const).sub analyticAt_const
  let T := poissonSolve (𝕜 := ℂ) (hcWt (tG n) S (fun _ => lamc (n+1))) (hcAgree (tG n) S) S
  have ht : AnalyticAt ℂ (fun w => T (W w)) u :=
    (T.toContinuousLinearMap.analyticAt _).comp hw
  have hg (J : Finset (Pos n)) : AnalyticAt ℂ (fun w => gExt (tG n) (T (W w)) J) u := by
    unfold gExt
    split
    · exact analyticAt_pi_iff.mp ht _
    · exact analyticAt_const
  exact (hg _).sub (hg _)


private theorem cut_not_leaf {T : PTree n} {r a : Pos n} (ht : T.sub r ≠ some leaf)
    (hne : r ≠ a) : (cutAt T a).sub r ≠ some leaf := by
  induction T generalizing r a with
  | leaf => cases r <;> cases a <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
    cases a with
    | nil => cases r <;> simp_all [cutAt, PTree.sub]
    | cons j a =>
      cases r with
      | nil => simp [cutAt]
      | cons i r =>
        rw [sub_cons] at ht
        rw [cutAt, sub_cons]
        split
        · next h => subst j; exact ih i ht (by simpa using hne)
        · exact ht

private theorem occ_strict (hd : 2 ≤ n+1) {T : PTree n} {r : Pos n}
    (ht : T.sub r ≠ some leaf) {s : Pos n → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    Bridge.occ T s r < 1 := by
  cases e : T.sub r with
  | none => simp [Bridge.occ, e]
  | some y =>
    cases y with
    | leaf => contradiction
    | node c =>
      rw [Bridge.occ_node e]
      exact strict hd _ fun _ => (Bridge.occ_mem hd T hs _).2

private theorem orig_node {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {T : PTree n}
    {f : Pos n → Bool} (st : Pos n → Bool) {r : Pos n} (hr : isRegOf L b T f r) :
    (promAt T st).sub r ≠ some leaf := by
  have h : isRegOf L b T (fun _ => false) r := by
    unfold isRegOf SC.Phi.Layout2.inheritLayout at *
    simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at hr
    obtain ⟨⟨q,k⟩, ⟨hk,_⟩, he⟩ := hr
    split at he
    · simp at he
    · cases he
      simp [hk]
  have hs : ∀ t : PTree n, shortAt b t (fun _ => false) = t := by
    intro t
    induction t with
    | leaf => rfl
    | node c ih => simp [shortAt, ih]
  obtain ⟨s,he,hm⟩ := layout_pieces_ok hL hb T _ (by intro _ h; cases h) st r h
  rw [actT, hs] at he
  rw [he]
  intro h
  cases Option.some.inj h
  simp at hm

private theorem spin_mem (σ : Pos n → Bool) (r : Pos n) :
    0 ≤ sp σ r ∧ sp σ r ≤ 1 := by unfold sp bv; split <;> simp

private theorem interpolate {t a : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a ∧ a < 1) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f t ∧ ∃ r : ℝ, f t = r ∧ 0 ≤ r ∧ r < 1) :
    Input t (fun w => (a : ℂ) + w * (f w - a)) := by
  obtain ⟨hf,r,hr,h0,h1⟩ := hf
  have hl : a + t * (r-a) < 1 := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ha.2),
        mul_nonneg ht.1 (sub_nonneg.mpr h1.le)]
    · rw [h]; linarith
  refine ⟨analyticAt_const.add (analyticAt_id.mul (hf.sub analyticAt_const)),
    a+t*(r-a), by simp [hr], ?_, hl.le, fun e => (hl.ne e).elim⟩
  nlinarith [mul_nonneg ht.1 h0, mul_nonneg (sub_nonneg.mpr ht.2) ha.1]

variable {L b : ℕ} (hd : 2 ≤ n+1) (hL : 1 ≤ L) (hb : 2 ≤ b)
  (T : PTree n) (f st σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
  (ho : ∀ a p, ov = some (a,p) → p = pN n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)

include hd hL hb ho ht in
private theorem inputs (r : Pos n) : Input t (fun w => z4f L b T f st ov σ w r) := by
  have hp := (pN_pos hd).le
  have hp' := (pN_lt_one hd).le
  have hs (a : Pos n) (z : Pos n) :
      0 ≤ (if z = a then pN n else sp σ z) ∧ (if z = a then pN n else sp σ z) ≤ 1 := by
    split
    · exact ⟨hp,hp'⟩
    · exact spin_mem σ z
  have hm : ∀ r, 0 ≤ tf (actT b T f st) σ ov r ∧ tf (actT b T f st) σ ov r ≤ 1 := by
    intro v
    cases ov with
    | none => exact Bridge.occ_mem hd _ (spin_mem σ) _
    | some ap =>
      rcases ap with ⟨a,p⟩
      rw [ho a p rfl]
      exact Bridge.occ_mem hd _ (hs a) _
  unfold z4f
  generalize T.mx + 1 = fuel
  induction fuel generalizing r with
  | zero => exact fixed (hm r)
  | succ k ih =>
    have hh := update hd (u := t)
      (fun w i => fullV (L-1) (fun z => z4fAux L b T f st ov σ w k (r ++ (i :: z))))
      (fun i => block hd _ _ fun z => ih _)
    have hu : AnalyticAt ℂ (fun w => fullV L (fun z => z4fAux L b T f st ov σ w k (r ++ z))) t ∧
        ∃ v : ℝ, fullV L (fun z => z4fAux L b T f st ov σ t k (r ++ z)) = (v : ℂ) ∧
          0 ≤ v ∧ v < 1 := by
      cases L with
      | zero => omega
      | succ l => exact hh
    cases ov with
    | none =>
      simp only [z4fAux]
      split
      · next hr =>
        exact interpolate ht ⟨(Bridge.occ_mem hd _ (spin_mem σ) _).1,
          occ_strict hd (orig_node hL hb st hr) (spin_mem σ)⟩ hu
      · exact fixed (hm r)
    | some ap =>
      rcases ap with ⟨a,p⟩
      have h := ho a p rfl
      subst p
      simp only [z4fAux]
      split
      · exact fixed ⟨hp,hp'⟩
      · next hne =>
        split
        · next hr =>
          exact interpolate ht ⟨(Bridge.occ_mem hd _ (hs a) _).1,
            occ_strict hd (cut_not_leaf (orig_node hL hb st hr) hne) (hs a)⟩ hu
        · exact fixed (hm r)

include hd hL hb ho ht in
private theorem routeA (a : Bool) (r s : Pos n) :
    AnalyticAt ℂ (fun w => z4bA L b T f st ov a σ w r s) t := by
  unfold z4bA
  split
  · exact analyticAt_const
  · exact coeffA hd L _ (fun γ => inputs hd hL hb T f st σ ov ho ht (r ++ γ)) _ _

include hd hL hb ho ht in
private theorem routeC (a : Bool) (z : Pos n) :
    AnalyticAt ℂ (fun w => z4C L b T f st ov a σ w z) t := by
  unfold z4C
  split
  · generalize z.length + 1 = fuel
    generalize ([] : Pos n) = r
    induction fuel generalizing r with
    | zero => simp only [z4expC]; exact analyticAt_const
    | succ k ih =>
      simp only [z4expC,z4bC]
      split_ifs
      all_goals first
        | exact analyticAt_const
        | exact coeffC hd L _ (fun γ => inputs hd hL hb T f st σ ov ho ht (r ++ γ)) _ _
        | exact (routeA hd hL hb T f st σ ov ho ht a r _).mul (ih _)
  · exact analyticAt_const

include hd hL hb ho ht in
private theorem routeQ (a : Bool) (z : Pos n) :
    AnalyticAt ℂ (fun w => z4Q L b T f st ov a σ w z) t := by
  unfold z4Q
  generalize z.length + 1 = fuel
  generalize ([] : Pos n) = r
  induction fuel generalizing r with
  | zero => simp only [z4expQ]; exact analyticAt_const
  | succ k ih =>
    simp only [z4expQ]
    split_ifs
    all_goals first
      | exact analyticAt_const
      | exact (routeA hd hL hb T f st σ ov ho ht a r _).mul (ih _)

include hd hL hb ht in
theorem real_forecast :
    AnalyticAt ℂ (z4DO_f L b T f st σ) t :=
  (inputs hd hL hb T f st σ none (by simp) ht []).1.sub analyticAt_const

include hd hL hb ht in
theorem real_heat (B : ℕ) (ω : ℝ) (g : Option ℕ) (J : ℕ → Fin (n+1)) (a : Bool)
    (z : Pos n) :
    AnalyticAt ℂ (fun w => z4K L b B ω g T J f st a σ w z) t := by
  have h := routeC hd hL hb T f st σ none (by simp) ht a z
  cases g with
  | none => exact h
  | some g =>
    simp only [z4K]
    cases SC.Phi.K4.k4case2 L b B ω g T J (fun p => f p = true) with
    | a => exact analyticAt_const
    | b | d => exact h
    | c => exact routeC hd hL hb T f st σ (some (k4a L B ω g J,pN n)) (by simp) ht a z

include hd hL hb ht in
theorem real_link (B : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n+1)) (a : Bool) :
    AnalyticAt ℂ (z4U L b B ω g T J f st a σ) t := by
  have h := (inputs hd hL hb T f st σ none (by simp) ht []).1
  change AnalyticAt ℂ (fun w => z4U L b B ω g T J f st a σ w) _
  unfold z4U
  cases SC.Phi.K4.k4case2 L b B ω g T J (fun p => f p = true) with
  | a => exact (h.mul analyticAt_const).sub analyticAt_const
  | b | d => exact analyticAt_const
  | c =>
    let r := k4a L B ω g J
    have h' := (inputs hd hL hb T f st σ (some (r,pN n)) (by simp) ht []).1
    have hq := routeQ hd hL hb T f st σ (some (r,pN n)) (by simp) ht a r
    exact ((h.sub h').mul analyticAt_const).add (hq.mul analyticAt_const)

end CritFPTAS.CA1V2J.P7.Regularity
end
/-! ## Finite separation and the common dictionary -/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Regularity
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

def BM {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M

lemma BM.const {α : Type*} [MeasurableSpace α] (c : ℂ) :
    BM (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, norm_nonneg c, fun _ => le_rfl⟩

lemma BM.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℂ} {g : α → β} (hf : BM f) (hg : Measurable g) :
    BM (fun x => f (g x)) :=
  ⟨hf.1.comp hg, let ⟨M, h0, hM⟩ := hf.2; ⟨M, h0, fun x => hM (g x)⟩⟩

lemma BM.of_fintype {α β : Type*} [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : β → ℂ) {g : α → β}
    (hg : Measurable g) : BM (fun x => f (g x)) :=
  ⟨(measurable_of_finite f).comp hg, ∑ b : β, ‖f b‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (g x))⟩

lemma BM.add {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  exact ⟨hfm.add hgm, Mf + Mg, add_nonneg hMf0 hMg0,
    fun x => (norm_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

lemma BM.mul {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg0, hMg⟩ := hg
  refine ⟨hfm.mul hgm, Mf * Mg, mul_nonneg hMf0 hMg0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hMf x) (hMg x) (norm_nonneg _) hMf0

lemma BM.div_const {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : BM f) (c : ℂ) : BM (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (BM.const c⁻¹)

lemma BM.ite {α : Type*} [MeasurableSpace α] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) {f g : α → ℂ} (hf : BM f) (hg : BM g) :
    BM (fun x => if P x then f x else g x) := by
  obtain ⟨hfm, Mf, hMf0, hMf⟩ := hf
  obtain ⟨hgm, Mg, _, hMg⟩ := hg
  refine ⟨Measurable.ite hP hfm hgm, max Mf Mg, hMf0.trans (le_max_left _ _), fun x => ?_⟩
  dsimp only
  split_ifs
  · exact (hMf x).trans (le_max_left _ _)
  · exact (hMg x).trans (le_max_right _ _)

lemma BM.sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, BM (f i)) :
    BM (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BM.const (0 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

lemma BM.prod {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    {f : ι → α → ℂ} (h : ∀ i ∈ S, BM (f i)) :
    BM (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BM.const (1 : ℂ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi] using h1.mul h2

lemma BM.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : BM f) : Integrable f μ := by
  obtain ⟨hm, M, _, hM⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)


section
variable {α β : Type} [MeasurableSpace α] {f g : α → ℂ}

lemma BM.sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((BM.const (-1)).mul hg)

lemma BM.listProd (s : List β) {F : β → α → ℂ} (hf : ∀ i, BM (F i)) :
    BM (fun x => (s.map fun i => F i x).prod) := by
  induction s with
  | nil => exact BM.const 1
  | cons i s ih => simpa only [List.map_cons, List.prod_cons] using (hf i).mul ih

inductive Sep (u : ℂ) : (α → ℂ → ℂ) → Prop
  | atom {a : α → ℂ} {b : ℂ → ℂ} (ha : BM a) (hb : AnalyticAt ℂ b u) :
      Sep u (fun η v => a η * b v)
  | add {F G} (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v + G η v)

namespace Sep
variable {u : ℂ} {F G : α → ℂ → ℂ}

lemma mul (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v * G η v) := by
  induction hf with
  | add _ _ ih il => simp_rw [add_mul]; exact ih.add il
  | @atom a b ha hb =>
    induction hg with
    | add _ _ ih il => simp_rw [mul_add]; exact ih.add il
    | @atom c d hc hd =>
      convert atom (ha.mul hc) (hb.mul hd) using 1
      funext η v
      exact mul_mul_mul_comm _ _ _ _

lemma left (hf : BM f) : Sep u (fun η _ => f η) := by
  simpa using atom hf (show AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u from analyticAt_const)

lemma const (c : ℂ) : Sep u (fun _ : α => fun _ => c) := left (BM.const c)

lemma right {b : ℂ → ℂ} (hb : AnalyticAt ℂ b u) : Sep u (fun _ : α => b) := by
  simpa using atom (BM.const (α := α) 1) hb

lemma neg (hf : Sep u F) : Sep u (fun η v => -F η v) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

lemma sub (hf : Sep u F) (hg : Sep u G) : Sep u (fun η v => F η v - G η v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum (s : Finset β) {A : β → α → ℂ → ℂ} (ha : ∀ i ∈ s, Sep u (A i)) :
    Sep u (fun η v => ∑ i ∈ s, A i η v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) (u := u) 0
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih fun _ h => ha _ (mem_insert_of_mem h))

lemma eval (hf : Sep u F) (v : ℂ) : BM (fun η => F η v) := by
  induction hf with
  | atom ha _ => exact ha.mul (BM.const _)
  | add _ _ ih il => exact ih.add il

lemma analytic (hf : Sep u F) (η : α) : AnalyticAt ℂ (F η) u := by
  induction hf with
  | atom _ hb => exact analyticAt_const.mul hb
  | add _ _ ih il => exact ih.add il

lemma taylor (hf : Sep 0 F) (n : ℕ) : BM (fun η => taylorCoef n (F η)) := by
  induction hf with
  | @atom a b ha hb =>
    simp only [taylorCoef,iteratedDeriv_const_mul_field]
    exact (BM.const _).mul (ha.mul (BM.const _))
  | @add f g h k ih il =>
    have e (η : α) : taylorCoef n (fun v => f η v + g η v) =
        taylorCoef n (f η) + taylorCoef n (g η) := by
      unfold taylorCoef
      rw [iteratedDeriv_fun_add (n := n) (h.analytic η).contDiffAt (k.analytic η).contDiffAt,
        mul_add]
    simp_rw [e]
    exact ih.add il

lemma select [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {s : α → β} (hs : Measurable s) {A : β → α → ℂ → ℂ} (ha : ∀ i, Sep u (A i)) :
    Sep u (fun η v => A (s η) η v) := by
  classical
  have h (i : β) := (left (BM.of_fintype (fun j => if i = j then 1 else 0) hs)).mul (ha i)
  simpa [ite_mul] using sum univ (fun i _ => h i)

end Sep
end

open SCShort D8
open scoped ContDiff

open private thTail_contDiff thTail_eq_zero_of_one_le from CritFPTAS.SCShortN_s4_fourier_tail

lemma bounded_density {d : ℕ} (L : Plan d) (hρ : ThDensOK L.block.thDens) :
    BM (density L) := by
  let ρ := L.block.thDens
  let χ : ℝ → ℝ := fun x => Real.smoothTransition (x + 1)
  let gR : ℝ → ℝ := fun x => χ x * thTail ρ x
  let g : ℝ → ℂ := fun x => (gR x : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hgR_smooth : ContDiff ℝ ∞ gR := hχ_smooth.mul (thTail_contDiff hρ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hgR_smooth
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    have hgR_ne : gR t ≠ 0 := by
      intro h0
      exact ht (by simp [g, h0])
    constructor
    · exact le_of_not_gt fun hlt => hgR_ne (by
        have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [gR, hχ0])
    · exact le_of_not_gt fun hgt => hgR_ne (by
        have ht0 : thTail ρ t = 0 := thTail_eq_zero_of_one_le hρ hgt.le
        simp [gR, ht0])

  let G := FourierTransform.fourier (hg_supp.toSchwartzMap hg_smooth)
  have eq : density L = fun ξ => ((Real.pi * (1 + ξ^2) : ℝ) : ℂ) * G ξ := by
    unfold G
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [eq]
  refine ⟨((Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.add (continuous_id.pow 2)))).mul G.continuous).measurable,
    Real.pi * (SchwartzMap.seminorm ℝ 0 0 G + SchwartzMap.seminorm ℝ 2 0 G),
    by positivity, fun ξ => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * (1 + ξ^2)),
    mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply add_le_add (SchwartzMap.norm_le_seminorm ℝ G ξ)
  simpa only [Real.norm_eq_abs,sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ G 2 ξ

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def basePoint : Ω L p x :=
  ((∅, ∅, fun _ => false, fun _ => (false, 0), fun _ => 0, fun _ => 0, fun _ => 0),
    (fun _ => (0, 0)), (fun _ _ => 0), (fun _ => 0),
    (fun _ => ⟨0, Nat.succ_pos _⟩), (fun _ => ⟨0, Nat.succ_pos _⟩))

lemma collision (q : Dart x) : BM (fun η => matrixW L p x η q) := by
  unfold matrixW
  dsimp only
  split
  · unfold D7.W D7.collisions
    apply BM.of_fintype (wV (D7.occurrences L p x))
    fun_prop
  · exact BM.const _

lemma bounded_read (n : ℕ) : BM (fun η => D8.read L p x η n) := by
  simp only [D8.read]
  split
  · exact BM.of_fintype (SC.Z12.readProd _ _ _ _)
      (show Measurable (fun η : Ω L p x => η.1.2.2.2.1) from measurable_fst.snd.snd.snd.fst)
  · exact BM.const _

lemma freq (n : ℕ) (neg : Mask d) (z : SC.Proj.Pos (d-1)) :
    Measurable (fun η => frequency L p x η n neg z) := by
  simp only [frequency]
  split
  · split
    · have ht : Measurable Real.tan := by
        simp_rw [show Real.tan = fun t => Real.sin t / Real.cos t from funext Real.tan_eq_sin_div_cos]
        fun_prop
      apply ht.comp
      unfold D7.fourier
      fun_prop
    · exact measurable_const
  · exact measurable_const

lemma tests (hr : ThDensOK L.block.thDens) (a : Request x) (A : Mask d) (b : ℕ) :
    BM (fun η => testProduct L p x η a A b) := by
  unfold testProduct
  refine BM.sum _ fun neg _ => ((BM.const _).mul (bounded_read L p x _)).mul ?_
  exact BM.prod _ fun z _ => (bounded_density L hr).comp (freq L p x _ neg z)


section Dictionary
variable {α β : Type} [MeasurableSpace α]
private abbrev Entry := ℕ × (ℕ → ℂ)
private inductive Table : (α → List Entry) → Prop
  | nil : Table (fun _ => [])
  | cons (n : ℕ) {f : α → ℕ → ℂ} (h : ∀ j, BM (fun η => f η j))
      {s} (t : Table s) : Table (fun η => (n,f η) :: s η)

private lemma Table.append {s r : α → List Entry} (hs : Table s) (hr : Table r) :
    Table (fun η => s η ++ r η) := by
  induction hs with
  | nil => exact hr
  | cons n h _ ih => exact cons n h ih

private lemma Table.flat (s : List β) {f : β → α → List Entry} (hf : ∀ i, Table (f i)) :
    Table (fun η => s.flatMap fun i => f i η) := by
  induction s with
  | nil => exact nil
  | cons i s ih => exact (hf i).append ih

private lemma Table.map (s : List β) (n : β → ℕ) {f : β → α → ℕ → ℂ}
    (hf : ∀ i j, BM (fun η => f i η j)) : Table (fun η => s.map fun i => (n i, f i η)) := by
  induction s with
  | nil => exact nil
  | cons i s ih => exact cons (n i) (hf i) ih

private lemma Table.find {s : α → List Entry} (hs : Table s) (n j : ℕ) :
    BM (fun η => (((s η).find? fun e => e.1 == n).map Prod.snd).getD (fun _ => 1) j) := by
  induction hs with
  | nil => exact BM.const 1
  | cons k h _ ih =>
    by_cases hk : k = n
    · simp only [List.find?_cons, hk, beq_self_eq_true]
      exact h j
    · simp only [List.find?_cons, show (k == n) = false by simp [hk]]
      exact ih

private lemma table_entries (a : Request x) : Table (fun η => entries L p x η a) := by
  simp only [entries]
  apply Table.append
  · refine Table.flat _ fun b => Table.flat _ fun A => Table.map _ _ fun neg j => ?_
    unfold lowPhase
    refine BM.prod _ fun z _ => ⟨?_, 1, zero_le_one, fun η => ?_⟩
    · exact Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (freq L p x _ neg z))).mul measurable_const)
    · simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · exact Table.map _ _ fun _ _ => BM.const _

lemma bounded_phase (a : D7.ReadAddr L p x) (j : ℕ) :
    BM (fun η => phaseAt L p x η a j) := by
  apply Table.find
  unfold dictionary
  refine Table.flat _ fun u => Table.flat _ fun I => Table.flat _ fun q => ?_
  split
  · exact Table.flat _ fun i => table_entries L p x _
  · exact Table.nil

end Dictionary

private lemma one_trial {α : Type} [MeasurableSpace α] {K : ℕ} (q : ℝ)
    {f : α → ℂ} (hf : BM f) {g : α → SC.Z12.Out K} (hg : Measurable g) :
    BM (fun η => SC.Z12.z12Emit q (f η) (g η)) := by
  have hm : MeasurableSet {η | (g η).1 = true} := hg.fst (measurableSet_singleton true)
  exact ((BM.of_fintype SC.Z12.z12X hg).mul
    (BM.ite (P := fun η => (g η).1 = true) hm hf (BM.const 1))).div_const _

private lemma emit_aux {A α : Type} [Fintype A] [MeasurableSpace α]
    (B : ℝ) (J : A → Finset ℕ) (ℓ : A → ℕ) (D : Finset ℕ)
    (f : α → A → ℕ → ℂ) (hf : ∀ a j, BM (fun η => f η a j))
    (g : α → SC.Z12.Omega B J ℓ) (hg : Measurable g) :
    BM (fun η => SC.Z12.emitProd B J ℓ (f η) D (g η)) := by
  classical
  unfold SC.Z12.emitProd
  refine BM.prod _ fun a _ => BM.prod _ fun j _ => ?_
  exact one_trial _ (hf a j) ((measurable_pi_apply a).comp hg)

lemma bounded_emit (I : Part d x.t) : BM (fun η => emit L p x w η I) :=
  emit_aux (D6.Grid L p x).BZ12 (Hid2.JA (D6.hidden x L p).toV2)
    (Hid2.ℓA (D6.hidden x L p).toV2) (((emissions x I).map (D5.emEnc x w)).toFinset)
    (phaseAt L p x) (bounded_phase L p x) (fun η => η.1.2.2.2.1) measurable_fst.snd.snd.snd.fst

end CritFPTAS.CA1V2J.P7.Regularity
end
/-! ## Cube, depth gates and the active rows -/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Regularity
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

open D8 SC.Proj
set_option maxRecDepth 4096

section Field
variable {V : Type} [Fintype V] [DecidableEq V]

-- Primitive argument as in ConcreteCA1L_PROJ.
private theorem primitive_C2 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 2 (fun x => ∫ s in (0 : ℝ)..x, g s) := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g x) x :=
    fun x => (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv (fun x => ∫ s in (0 : ℝ)..x, g s) = g := funext fun x => (hd x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, fun h => ?_, by rw [hderiv]; exact hg⟩
  exact absurd h (by simp)


private lemma smoothField (K : PhiConst2) (hh : ContDiff ℝ 2 K.hProm)
    (Q : Finset (V × V)) (y : V) (T : Finset V) (q : V × V) :
    ContDiff ℝ 2 (@SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) (WqT K y T) (fqT y) q) := by
  have hw (p : V × V) : ContDiff ℝ 2 (WqT K y T p) := by
    unfold WqT
    split
    · exact contDiff_const.sub hh
    · exact contDiff_const
  have hf (p : V × V) : ContDiff ℝ 2 (fqT y p) := by
    unfold fqT
    split
    · exact N2.thBump.contDiff_normed
    · exact minusBump.contDiff_normed
  have hl (p : V × V) : ContDiff ℝ 2 (SCCube.Lq (WqT K y T) (fqT y) p) :=
    contDiff_const.mul (hf p)
  have hg : ContDiff ℝ 2 (SCCube.Gq (WqT K y T) (fqT y) q) :=
    primitive_C2 (((hw q).sub (hl q)).of_le (by norm_num))
  unfold SCCube.k8Field
  split
  · refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
    exact ((contDiff_prod fun i _ => (hl i).comp (contDiff_apply ℝ (fun _ => ℝ) i)).mul
      (hg.comp (contDiff_apply ℝ (fun _ => ℝ) q))).mul
        (contDiff_prod fun i _ => (hw i).comp (contDiff_apply ℝ (fun _ => ℝ) i))
  · exact contDiff_const

private lemma field_mul (Q : Finset (V × V)) (W f : V × V → ℝ → ℝ) (c : ℂ) (q : V × V)
    (u : V × V → ℝ) :
    @SCCube.k8Field (V × V) _ ordVV Q (fun _ => c) W f q u =
      c * @SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) W f q u := by
  unfold SCCube.k8Field
  split <;> simp

private lemma mat_mul (Q : Finset (V × V)) (W f : V × V → ℝ → ℝ) (c : ℂ) (q e : V × V)
    (u : V × V → ℝ) :
    SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (V × V) _ ordVV Q (fun _ => c) W f) () q e u =
      c * (-SCCube.pderiv (@SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) W f q) e u) := by
  simp only [SCCube.Bmat, SCCube.pderiv]
  conv_lhs => enter [1,1,x]; rw [field_mul]
  rw [deriv_const_mul_field,mul_neg]

end Field

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private lemma cube_bound {F : (Dart x → ℝ) → ℂ} (hf : Continuous F) :
    BM (fun η => F (cube L p x η)) := by
  have h : Measurable (cube L p x) := by unfold cube Hid2.cube; fun_prop
  have hm (η) : cube L p x η ∈ Set.Icc 0 1 :=
    ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : Dart x → ℝ) 1) hf.continuousOn
  exact ⟨hf.measurable.comp h, max 0 M, le_max_left _ _,
    fun η => (hM _ (hm η)).trans (le_max_right _ _)⟩

private lemma phases_bound (q : Dart x) : BM (fun η => phase L p x η q) := by
  unfold phase Hid2.phases Hid2.phaseVal
  apply (BM.const _).mul
  exact ⟨by fun_prop, 1, zero_le_one, fun _ => by simp [Complex.norm_exp,Complex.mul_re]⟩

variable {u : ℂ}

private lemma output_sep (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm)
    (r : RowD) (D : SlotD x.V d) (pins : Mask d) (z : Pos (d-1)) (pm : Dart x → Bool)
    (R : ℂ → (Dart x → Bool) → ℂ) (hr : ∀ s, AnalyticAt ℂ (fun v => R v s) u) :
    Sep u (fun η v => output L p x η r D pins z pm (R v)) := by
  have hB (q e : Dart x) (Q : Finset (Dart x)) (y : x.V) (T : Finset x.V) :=
    cube_bound L p x (SCCube.continuous_pderiv (smoothField _ hh Q y T q) e).neg
  have hD (e : Dart x) :
      BM (fun η => -((deriv (D6.Grid L p x).hProm (cube L p x η e) : ℝ) : ℂ)) :=
    cube_bound L p x (F := fun u => -((deriv (D6.Grid L p x).hProm (u e) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((hh.continuous_deriv (by norm_num)).comp (continuous_apply e))).neg
  have hR (Q : Finset (Dart x)) (y : x.V) (T : Finset x.V) :
      BM (fun η => ((∏ i ∈ Q, SCCube.Lq (WqT (D6.Grid L p x) y T) (fqT y) i
        (cube L p x η i) : ℝ) : ℂ)) := by
    have hf (i : Dart x) : ContDiff ℝ 2 (fqT y i) := by
      unfold fqT
      split
      · exact N2.thBump.contDiff_normed
      · exact minusBump.contDiff_normed
    apply cube_bound L p x (F := fun u =>
      ((∏ i ∈ Q, SCCube.Lq (WqT (D6.Grid L p x) y T) (fqT y) i (u i) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      continuous_const.mul ((hf i).continuous.comp (continuous_apply i)))
  simp only [output]
  split
  · unfold SCCube.k8Rt
    exact (Sep.right (hr pm)).mul (Sep.left (hR _ _ _))
  · simp only [mat_mul]
    exact (Sep.left ((phases_bound L p x _).sub (BM.const _))).mul
      ((Sep.right (hr pm)).mul (Sep.left (hB _ _ _ _ _)))
  · refine (Sep.left ((phases_bound L p x _).mul (collision L p x _))).mul ?_
    split
    · simp only [mat_mul]
      exact (Sep.right (hr pm)).mul (Sep.left (hB _ _ _ _ _))
    · split
      · refine (Sep.left (hD _)).mul ?_
        conv => enter [2,η,v]; rw [field_mul]
        exact (Sep.right ((hr _).sub (hr _))).mul
          (Sep.left (cube_bound L p x (smoothField _ hh _ _ _ _).continuous))
      · exact Sep.const _
  · exact Sep.const _


/-- Regularity of a single shortened layout, before the finite terminal
and spin choices. -/
def Good (D : SlotD x.V d) (sp : Stops d) (v : ℂ) : Prop :=
  let K := D6.Grid L p x
  ∀ st σ : Stops d,
    AnalyticAt ℂ (SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp st σ) v ∧
    ∀ a : Bool, (∀ g z, AnalyticAt ℂ (fun w =>
      SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 g (T0D D) D.J sp st a σ w z) v) ∧
    (∀ g, AnalyticAt ℂ (SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 g
      (T0D D) D.J sp st a σ) v)

lemma good_real (hd : 2 ≤ d) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
    (D : SlotD x.V d) (sp : Stops d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Good L p x D sp t := by
  intro st σ
  have hd' : 2 ≤ d-1+1 := by omega
  exact ⟨real_forecast hd' hL hb _ _ _ _ ht, fun a =>
    ⟨fun g z => real_heat hd' hL hb _ _ _ _ ht _ _ _ _ _ _,
      fun g => real_link hd' hL hb _ _ _ _ ht _ _ _ _ _⟩⟩

private abbrev State := Finset x.V × Finset x.V × ((D6.hidden x L p).toV2.St → Bool)
private def state (η : Ω L p x) : State L p x := (η.1.1,η.1.2.1,η.1.2.2.1)
private def fixState (s : State L p x) (η : Ω L p x) : Ω L p x :=
  ((s.1,s.2.1,s.2.2,η.1.2.2.2),η.2)

private lemma byState {F : Ω L p x → ℂ → ℂ}
    (hf : ∀ s, Sep u (fun η => F (fixState L p x s η))) : Sep u F :=
  Sep.select (s := state L p x) (by unfold state; fun_prop)
    (A := fun s η => F (fixState L p x s η)) hf

private lemma pull {F : Ω L p x → ℂ → ℂ} (s : State L p x) (hf : Sep u F) :
    Sep u (fun η => F (fixState L p x s η)) := by
  induction hf with
  | atom ha hb => exact Sep.atom (ha.comp (by unfold fixState; fun_prop)) hb
  | add _ _ ih il => exact ih.add il

private lemma endpoint_sep (r : RowD) {F : Option ℕ → Ω L p x → ℂ → ℂ}
    (hf : ∀ g, Sep u (F g)) : Sep u (fun η v => endpoint x w r fun g => F g η v) := by
  unfold endpoint
  split
  · exact hf _
  · dsimp only
    split_ifs
    · exact (hf _).sub (hf _)
    · exact ((hf _).sub (hf _)).neg
    · exact Sep.const _


variable (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm)

private lemma heat_sep (D : SlotD x.V d) (o : Option (Stops d))
    (ho : ∀ sp, o = some sp → Good L p x D sp u) (pins : Mask d) (σ : Finset x.V)
    (g : Option ℕ) (z : Pos (d-1)) (pm : Dart x → Bool) :
    AnalyticAt ℂ (fun v => heat x (D6.Grid L p x) D (o.map (·, v)) pins σ g z pm) u := by
  cases o with
  | none => simp only [Option.map_none]; exact analyticAt_const
  | some sp =>
    simp only [heat, Option.map_some]
    exact (((ho sp rfl _ _).2 _).1 _ _).mul analyticAt_const

include hh in
private lemma depth (s : State L p x) (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (n : ℕ) (o : Option (Stops d)) (ho : ∀ sp, o = some sp → Good L p x (slot x w i n) sp u) :
    Sep u (fun η v => atDepth L p x w (fixState L p x s η) I r i n (o.map (·,v))) := by
  let e := fixState L p x s (basePoint L p x)
  have hd (η) : D6.observed x L p (fixState L p x s η).1 = D6.observed x L p e.1 := rfl
  have hs (η) : status L p x w (fixState L p x s η) i = status L p x w e i := rfl
  have hv (η) : vacancy L p x w (fixState L p x s η) r.pos = vacancy L p x w e r.pos := rfl
  have hl (v : ℂ) : layout x (D6.Grid L p x) (slot x w i n) (o.map (·, v)) =
      layout x (D6.Grid L p x) (slot x w i n) (o.map (·, 0)) := by cases o <;> rfl
  have hp (v : ℂ) : terminals x (D6.Grid L p x) (slot x w i n) (o.map (·, v)) =
      terminals x (D6.Grid L p x) (slot x w i n) (o.map (·, 0)) := by cases o <;> rfl
  simp only [atDepth,hd,hs,hv,hl,hp]
  split
  · apply Sep.right
    cases o with
    | none => simp only [Option.map_none]; exact analyticAt_const
    | some sp =>
      simp only [Option.map_some]
      split
      · exact analyticAt_const
      · exact analyticAt_const.mul (analyticAt_const.sub (ho sp rfl _ _).1)
  · apply Sep.right
    cases o with
    | none => simp only [Option.map_none]; exact analyticAt_const
    | some sp => exact ((ho sp rfl _ _).2 _).2 _
  · refine Sep.sum _ fun z _ => ?_
    split
    · refine endpoint_sep L p x w r fun g => ?_
      exact pull L p x s (output_sep L p x hh r _ _ _ _
        (fun v => heat x _ _ (o.map (·, v)) _ _ _ _) (heat_sep L p x _ o ho _ _ _ _))
    · exact Sep.const _


section Split
variable {α : Type} [MeasurableSpace α]
private lemma chooseConst (c : Prop) [Decidable c] {F G : α → ℂ → ℂ}
    (hf : Sep u F) (hg : Sep u G) :
    Sep u (fun η v => if c then F η v else G η v) := by
  split <;> assumption

private lemma u2 {A : ℕ → α → ℂ → ℂ} (hA : ∀ i, Sep u (A i))
    (ρ S ℓ N R : ℕ) (t : CTerm) :
    Sep u (fun η v =>
      (SC.KID.RowSplitKind.u2 (fun i => A i η v) ρ S ℓ N R).termVal 0 t) := by
  cases t <;> simp only [SC.KID.RowSplitKind.termVal]
  all_goals repeat' first | exact Sep.const _ | exact hA _ | apply Sep.sub | apply chooseConst

private lemma u4 {A : ℕ → α → ℂ → ℂ} (hA : ∀ i, Sep u (A i))
    (ρ ℓ R : ℕ) (t : CTerm) :
    Sep u (fun η v =>
      (SC.KID.RowSplitKind.u4 (fun i => A i η v) ρ ℓ R).termVal 0 t) := by
  cases t with
  | u4E g j =>
    cases g <;> simp only [SC.KID.RowSplitKind.termVal]
    all_goals repeat' first | exact Sep.const _ | exact hA _ | apply Sep.sub | apply chooseConst
  | _ => first | exact Sep.const _ | exact hA _
end Split

include hh in
private lemma before_sep (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    Sep u (fun η _ => before L p x w η I r i) := by
  refine byState L p x fun s => ?_
  let e := fixState L p x s (basePoint L p x)
  have hd (η) : D6.observed x L p (fixState L p x s η).1 = D6.observed x L p e.1 := rfl
  have hv (η) : vacancy L p x w (fixState L p x s η) r.pos = vacancy L p x w e r.pos := rfl
  have hf (η) : first L p x w (fixState L p x s η) = first L p x w e := rfl
  have hA (n : ℕ) := depth L p x w (u := u) hh s I r i n none (by simp)
  simp only [before,hd,hv,hf]
  split
  · exact Sep.const _
  · split
    · exact chooseConst _ (u4 hA _ _ _ _) (Sep.const _)
    · exact u4 hA _ _ _ _
    · exact Sep.const _
  · split
    · exact chooseConst _ (hA _) (Sep.const _)
    · split
      · exact chooseConst _ (u2 hA _ _ _ _ _ _) (Sep.const _)
      · exact u2 hA _ _ _ _ _ _

include hh in
lemma change_sep (a : Request x) (B : Mask d)
    (hg : Good L p x (tree x a) (stopped L x a B) u) :
    Sep u (fun η => D8.change L p x η a B) := by
  refine byState L p x fun s => ?_
  exact (depth L p x a.path hh s a.recd a.inc.1 a.idx a.inc.1.rho
    (some (stopped L x a B)) (by rintro _ h; cases h; exact hg)).sub
    (depth L p x a.path hh s a.recd a.inc.1 a.idx a.inc.1.rho none (by simp))

/-- Only the masks used with nonzero probability in a Walsh response
require regularity at the evaluation point. Taylor coefficients for the
low orders always use the separate real-point argument at zero. -/
def EffectiveAt (v : ℂ) : Prop :=
  ∀ a : Request x, possible L x a → ∀ D : Labels x, ∀ B ∈ (roots L x a).powerset,
    stoppedProb L x a D B ≠ 0 → Good L p x (tree x a) (stopped L x a B) v

variable (hd : 2 ≤ d) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
  (hr : SCShort.ThDensOK L.block.thDens) (he : EffectiveAt L p x u)

include hd hL hb in
lemma effective_real {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EffectiveAt L p x t :=
  fun _ _ _ _ _ _ => good_real L p x hd hL hb _ _ ht

include hh hd hL hb in
private lemma coeff (a : Request x) (B : Mask d) (b : ℕ) :
    BM (fun η => taylorCoef b (D8.change L p x η a B)) := by
  have hg := good_real L p x hd hL hb (tree x a) (stopped L x a B)
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [Complex.ofReal_zero] at hg
  exact (change_sep L p x hh a B hg).taylor b

include hh hd hL hb hr in
private lemma low_sep (a : Request x) : Sep u (fun η => low L p x η a) := by
  unfold low
  refine Sep.sum _ fun b _ => (Sep.right (analyticAt_id.pow b)).mul (Sep.left ?_)
  refine BM.sum _ fun A _ => BM.mul ?_ (tests L p x hr a A b)
  unfold difference
  exact BM.sum _ fun B _ => (BM.const _).mul (coeff L p x hh hd hL hb a B b)

include hh hd hL hb he in
private lemma high_sep (a : Request x) (ha : possible L x a) :
    Sep u (fun η => high L p x η a) := by
  have hresp (D : Labels x) : Sep u (fun η => response L p x η a D) := by
    unfold response
    refine Sep.sum _ fun B hB => ?_
    by_cases hz : stoppedProb L x a D B = 0
    · simp only [hz, Complex.ofReal_zero,zero_mul]
      exact Sep.const _
    · unfold remainder
      refine (Sep.const _).mul ((change_sep L p x hh a B (he a ha D B hB hz)).sub ?_)
      exact Sep.sum _ fun b _ => Sep.atom (coeff L p x hh hd hL hb a B b) (analyticAt_id.pow b)
  unfold high
  simp only [div_eq_mul_inv]
  refine Sep.sum _ fun A _ => (Sep.left (bounded_read L p x _)).mul (Sep.mul ?_ (Sep.const _))
  exact Sep.sum _ fun D _ => (Sep.const _).mul (hresp D)

include hh hd hL hb hr he in
lemma deformation_sep (a : Request x) : Sep u (fun η => deformation L p x η a) := by
  refine byState L p x fun s => ?_
  classical
  let draw := D6.observed x L p (fixState L p x s (basePoint L p x)).1
  let rp := D6.actual x a.path L draw.status
  change Sep u (fun η v =>
    if a.inc.1.rho = D6.cap x a.path L rp a.idx ∧ possible L x a then
      low L p x (fixState L p x s η) a v + high L p x (fixState L p x s η) a v else 0)
  split
  · next ha =>
    exact pull L p x s ((low_sep L p x hh hd hL hb hr a).add
      (high_sep L p x hh hd hL hb he a ha.2))
  · exact Sep.const _

include hh hd hL hb hr he in
private lemma row_sep (I : IRec2 d) (q : D4.Inc d) :
    Sep u (fun η => row L p x w η I q) := by
  unfold row
  split
  · exact Sep.const _
  · refine (Sep.const _).mul ?_
    split
    · exact deformation_sep L p x hh hd hL hb hr he _
    · exact before_sep L p x w hh _ _ _

section Plan
variable (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem row_bound (I : IRec2 d) (q : D4.Inc d) (v : ℂ) :
    BM (fun η => row L₀ p x w η I q v) := by
  have h₁ : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have h₂ : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  obtain ⟨_,_,_,_,_,_,hProm,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  have he := effective_real L₀ p x hd h₁ h₂
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  exact (row_sep L₀ p x w (hProm 2) hd h₁ h₂ ⟨h1,h2,h3,h4⟩ he I q).eval v

end Plan

end CritFPTAS.CA1V2J.P7.Regularity
end
