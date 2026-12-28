import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P25. Regularity at the Taylor centre

The Walsh remainder is priced at zero for every stop mask, including
masks whose stopping probability is zero. The block proof below adapts
CA1V2_P8_Interval.lean and CA1V2_P7_Regularity.lean:17–347 within the
P25 imports. The output area only needs pointwise analyticity. Its
cube derivatives commute with multiplication by the heat coefficient.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Regularity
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

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

open D8 SC.Proj
set_option maxRecDepth 4096

section Field
variable {V : Type} [Fintype V] [DecidableEq V]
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
variable (η : Ω L p x)

private lemma output_at
    (r : RowD) (D : SlotD x.V d) (pins : Mask d) (z : Pos (d-1)) (pm : Dart x → Bool)
    (R : ℂ → (Dart x → Bool) → ℂ) (hr : ∀ s, AnalyticAt ℂ (fun v => R v s) 0) :
    AnalyticAt ℂ (fun v => output L p x η r D pins z pm (R v)) 0 := by
  simp only [output]
  split
  · unfold SCCube.k8Rt
    exact (hr pm).mul analyticAt_const
  · simp only [mat_mul]
    exact analyticAt_const.mul ((hr pm).mul analyticAt_const)
  · refine analyticAt_const.mul ?_
    split
    · simp only [mat_mul]
      exact (hr pm).mul analyticAt_const
    · split
      · refine analyticAt_const.mul ?_
        conv => enter [2,v]; rw [field_mul]
        exact ((hr _).sub (hr _)).mul analyticAt_const
      · exact analyticAt_const
  · exact analyticAt_const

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

private lemma endpoint_at (r : RowD) (F : Option ℕ → ℂ → ℂ)
    (hf : ∀ g, AnalyticAt ℂ (F g) 0) :
    AnalyticAt ℂ (fun v => endpoint x w r fun g => F g v) 0 := by
  unfold endpoint
  split
  · exact hf _
  · dsimp only
    split_ifs
    · exact (hf _).sub (hf _)
    · exact ((hf _).sub (hf _)).neg
    · exact analyticAt_const

private theorem depth_at (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (n : ℕ) (sp : Stops d) (ho : Good L p x (slot x w i n) sp 0) :
    AnalyticAt ℂ (fun v => atDepth L p x w η I r i n (some (sp,v))) 0 := by
  have hl (v : ℂ) : layout x (D6.Grid L p x) (slot x w i n) (some (sp,v)) =
      layout x (D6.Grid L p x) (slot x w i n) (some (sp,0)) := rfl
  have hp (v : ℂ) : terminals x (D6.Grid L p x) (slot x w i n) (some (sp,v)) =
      terminals x (D6.Grid L p x) (slot x w i n) (some (sp,0)) := rfl
  simp only [atDepth,hl,hp]
  split
  · split
    · exact analyticAt_const
    · exact analyticAt_const.mul (analyticAt_const.sub (ho _ _).1)
  · exact ((ho _ _).2 _).2 _
  · refine Finset.analyticAt_fun_sum _ fun z _ => ?_
    split
    · refine endpoint_at x w r (fun g v => output L p x η r _ _ z _
        (heat x _ _ (some (sp,v)) _ _ g z)) fun g => ?_
      refine output_at L p x η r _ _ _ _ _ fun s => ?_
      simp only [heat]
      exact (((ho _ _).2 _).1 _ _).mul analyticAt_const
    · exact analyticAt_const

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem change_at (η : Ω L₀ p x) (a : D8.Request x) (B : D8.Mask d) :
    AnalyticAt ℂ (D8.change L₀ p x η a B) 0 := by
  have hL : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hb : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hg : Good L₀ p x (tree x a) (stopped L₀ x a B) 0 := by
    simpa only [Complex.ofReal_zero] using good_real L₀ p x hd hL hb (tree x a)
      (stopped L₀ x a B) (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  exact (depth_at L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho _ hg).sub analyticAt_const

end CritFPTAS.CA1V2J.P25.Regularity
end
