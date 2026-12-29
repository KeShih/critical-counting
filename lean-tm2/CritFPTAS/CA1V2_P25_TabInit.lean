import CritFPTAS.CA1V2_P25_TabMove
import CritFPTAS.CA1V2_P12_alt_codex_Input
import CritFPTAS.CA1V2_P16_Replay

/-!
# CA-1 v2, P25. The initial restricted layer

A restricted source is again a D2 source. Its initial tables carry the
priority factors of P16_Replay. Each factor is at most 2 per axis label.
The spin part is the codex bound 3 per degree (CA1V2_P12_alt_codex_Input.lean:230).
Spans of one closure are separated, so their degrees add up to at most
the degree of the source.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.Tab
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 ConcreteCA1.L
open P12 P12.altCodex P3 P3.Cut
open private P12.altCodex.armBound P12.altCodex.sideChoiceBound P12.altCodex.sideRowBound
  P12.altCodex.spanInitBound P12.altCodex.armBound_nonneg P12.altCodex.sideRowBound_nonneg
  P12.altCodex.armWeight_le P12.altCodex.sideProduct_le P12.altCodex.pivotBounds
  P12.altCodex.side_cap P12.altCodex.arm_cap P12.altCodex.transitions_le
  from CritFPTAS.CA1V2_P12_alt_codex_Input
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m t : ℕ}

def total (a : A3) : ℕ := a.1 + a.2.1 + a.2.2

/-! ## Restricted sources -/

theorem source_congr {a a' : Bool} {f f' : Transitions t} {e e' : Fin t → Ends}
    {v v' : Sides d t} {C C' : Finset (Fin t)} (h1 : a = a') (h2 : f = f') (h3 : e = e')
    (h4 : v = v') (h5 : C = C') : source a f e v C = source a' f' e' v' C' := by
  subst h1 h2 h3 h4 h5; rfl

theorem restrict_mem {s : Source d t} (hs : s ∈ sources d t) (z : D2.Span) :
    D4.restrictSource s z ∈ sources d t := by
  rw [← Recipe.all_map] at hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have hv := Recipe.mem_all.mp hr
  let ins := fun k : Fin t => D4.inside z k.val
  let r' : Recipe d t :=
    ⟨r.pin && D4.inside z 0, fun k => if ins k then r.arm k else none,
     fun k => if ins k then r.ends k else (false,false),
     fun k => if ins k then r.side k else fun _ => (false,none),
     r.cen.filter fun k => ins k⟩
  have hv' : r'.Valid := by
    refine ⟨?_,?_,?_,?_⟩
    · intro k
      by_cases h : ins k
      · simp only [r',h,if_true]; exact hv.allowed k
      · simp only [r',h,if_false,Bool.false_eq_true]
        unfold selOpts; split <;> simp
    · intro i j hij hi hj
      by_cases h₁ : ins i
      · by_cases h₂ : ins j
        · simp only [r',h₁,h₂,if_true] at hi hj ⊢
          exact hv.long i j hij hi hj
        · simp [r',h₂,isLong] at hj
      · simp [r',h₁,isLong] at hi
    · intro k
      by_cases h : ins k
      · simp only [r',h,if_true]; exact hv.flags k
      · simp [r',h,endOpts]
    · intro k hk
      obtain ⟨hk,hi⟩ := mem_filter.mp hk
      have := hv.center hk
      simp only [priorityTimes,mem_filter,mem_univ,true_and] at this ⊢
      simp only [r',hi,if_true]
      exact this
  have he : D4.restrictSource r.src z = r'.src := by
    have hends0 : ∀ (e : Ends) (v : D2.Row d), (decide ((D2.branch e v)[0]? = some 1),
        decide ((D2.branch e v)[1]? = some 1)) = e := by
      intro e v
      rcases e with ⟨a,b⟩
      cases a <;> cases b <;> simp [D2.branch]
    have hends : ∀ k : Fin t, (decide ((D2.branch (r.ends k) (r.side k))[0]? = some 1),
        decide ((D2.branch (r.ends k) (r.side k))[1]? = some 1)) = r.ends k :=
      fun k => hends0 _ _
    unfold D4.restrictSource Recipe.src
    apply source_congr
    · rfl
    · funext k; rfl
    · funext k
      by_cases hk : D4.inside z k.val = true
      · simp only [r',ins,hk,if_true]; exact hends k
      · simp only [r',ins,hk,if_false,Bool.false_eq_true]
    · funext k
      by_cases hk : D4.inside z k.val = true
      · simp only [r',ins,hk,if_true]; exact row_source _ _ _ _ _ k
      · simp only [r',ins,hk,if_false,Bool.false_eq_true]
    · rfl
  rw [he]
  exact hv'.mem

/-! ## Priority factors -/

theorem priority_le (Q : Quadrature d m) (v : D2.Row d) (e : Letter d × Fin m) :
    |D2.priority Q v e| ≤ 1 := by
  have hn := Q.node_mem e.2
  have hp := p0_pos d
  have hp1 : p0 d ≤ 1 := by unfold p0; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold D2.priority
  rw [abs_mul,abs_pow,Finset.abs_prod]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩))
    (prod_nonneg fun _ _ => abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) ?_)
  intro j _
  unfold markOf
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_le (hd : 2 ≤ d) (Q : Quadrature d m) (v : D2.Row d) (J : Fin d) :
    |D2.priorityMean Q v J| ≤ 1 := by
  unfold D2.priorityMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← AH.N.RD8S.piS_sum (by omega) Q (fun _ : Fin 1 => J) 0]
  refine sum_le_sum fun e _ => ?_
  rw [abs_mul,abs_of_nonneg (AH.N.RD8S.piS_nonneg Q _ _ _)]
  exact mul_le_of_le_one_right (AH.N.RD8S.piS_nonneg Q _ _ _) (priority_le Q v e)

theorem raw_le (hd : 2 ≤ d) (Q : Quadrature d m) (s : Source d t) (e : D3.Draw d m t)
    (k : Fin t) :
    |P16.rawFactor Q s e k| ≤
      2 ^ ((axisLabels (row s k) false).card + (axisLabels (row s k) true).card) := by
  by_cases h0 : (axisLabels (row s k) false).card + (axisLabels (row s k) true).card = 0
  · have hf : axisLabels (row s k) false = ∅ := card_eq_zero.mp (by omega)
    have ht : axisLabels (row s k) true = ∅ := card_eq_zero.mp (by omega)
    have hone : ∀ e, D2.priority Q (row s k) e = 1 := by
      intro e; simp [D2.priority,hf,ht]
    have hmean : ∀ J, D2.priorityMean Q (row s k) J = 1 := by
      intro J
      simp only [D2.priorityMean,hone,mul_one]
      exact AH.N.RD8S.piS_sum (by omega) Q _ _
    rw [h0,pow_zero]
    unfold P16.rawFactor
    split
    · simp [D9.residual,hone,hmean]
    · unfold D9.meanFactor
      split
      · split
        · rw [hmean]; simp
        · simp
      · simp
  · have h2 : (2:ℝ) ≤ 2 ^ ((axisLabels (row s k) false).card + (axisLabels (row s k) true).card) :=
      le_self_pow₀ (by norm_num) h0
    unfold P16.rawFactor
    split
    · unfold D9.residual
      refine (abs_sub _ _).trans ?_
      linarith [priority_le Q (row s k) (e k), mean_le hd Q (row s k) (AH.N.RD8S.slotL (e k).1)]
    · unfold D9.meanFactor
      split
      · split
        · linarith [mean_le hd Q (row s k) ⟨0,by omega⟩]
        · simp only [abs_zero]; positivity
      · simp only [abs_one]; linarith

theorem span_le (hd : 2 ≤ d) (Q : Quadrature d m) (R : ℕ) (s : Source d t) (e : D3.Draw d m t)
    (z : D2.Span) :
    |∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), P16.rawFactor Q s e k| ≤
      2 ^ ((degreeAt R s z).2.1 + (degreeAt R s z).2.2) := by
  rw [Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => raw_le hd Q s e k).trans ?_
  rw [prod_pow_eq_pow_sum,sum_add_distrib]
  rfl

/-! ## Initial tables -/

theorem word_table (hd : 2 ≤ d) (Q : Quadrature d m) {R : ℕ} (hr : 1 ≤ R)
    {s : Source d t} (hs : s ∈ sources d t) (e : D3.Draw d m t) (a : D2.Span) (ha : a.1 ≠ 0) :
    let w := freeWord R s a
    Bounded (initialTable Q s e (w.s,w.e) (keptSides w.st) (keptForward w.st)) (6 ^ w.deg) := by
  intro w σ hσ
  rw [P16.initial_factor,abs_mul]
  have h1 := span_le hd Q R s e (w.s,w.e)
  have h2 := initial_norm hd hr hs a ha σ hσ
  have hdeg : w.deg = (degreeAt R s a).1 + (degreeAt R s a).2.1 + (degreeAt R s a).2.2 := rfl
  have hp : (2:ℝ) ^ ((degreeAt R s (w.s,w.e)).2.1 + (degreeAt R s (w.s,w.e)).2.2) ≤ 2 ^ w.deg := by
    apply pow_le_pow_right₀ (by norm_num)
    change _ ≤ (degreeAt R s a).1 + _ + _
    change (degreeAt R s a).2.1 + (degreeAt R s a).2.2 ≤ _
    omega
  calc _ ≤ (2:ℝ) ^ w.deg * 3 ^ w.deg :=
        mul_le_mul (h1.trans hp) h2 (abs_nonneg _) (by positivity)
    _ = 6 ^ w.deg := by rw [← mul_pow]; norm_num

private theorem init_le (hd : 2 ≤ d) (s : Source d t) {σ : Spins d} (hσ : UnitSpins σ) :
    |if (0:ℕ) = 0 then initialVal d (σ.a 0) s.initial else 1| ≤ 1 := by
  obtain ⟨hp,_,_,_⟩ := P12.altCodex.pivotBounds hd
  have hp0 := p0_pos d
  have ha := hσ.1 0
  simp only [if_true]
  unfold initialVal
  split
  · rw [abs_div,abs_of_pos (by linarith : (0:ℝ) < 1 - p0 d),div_le_one (by linarith)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp

theorem fixed_table (hd : 2 ≤ d) (Q : Quadrature d m) {R : ℕ} (hr : 1 ≤ R)
    {s : Source d t} (hs : s ∈ sources d t) (e : D3.Draw d m t) (a : D2.Span) :
    Bounded (initialTable Q s e a [] []) (6 ^ total (degreeAt R s a)) := by
  intro σ hσ
  rw [P16.initial_factor,abs_mul]
  have h1 := span_le hd Q R s e a
  let S := univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2
  have harm : ∏ k ∈ S, P12.altCodex.armBound s k ≤ (3:ℝ) ^ (degreeAt R s a).1 := by
    refine (prod_le_prod₀ (fun k _ => P12.altCodex.armBound_nonneg hd s k) (fun k _ => P12.altCodex.arm_cap hd s k)).trans ?_
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ (by norm_num) (P12.altCodex.transitions_le hr hs a)
  have hside : ∏ k ∈ S, P12.altCodex.sideRowBound (row s k) ≤
      (3:ℝ) ^ (degreeAt R s a).2.1 * 3 ^ (degreeAt R s a).2.2 := by
    have hh := prod_le_prod₀ (s:=S) (fun k _ => P12.altCodex.sideRowBound_nonneg hd (row s k))
      (fun k _ => P12.altCodex.side_cap hd (row s k))
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum] at hh
    exact hh
  have hinit : |(if a.1 = 0 then initialVal d (σ.a 0) s.initial else 1)| ≤ 1 := by
    split
    · have := init_le hd s hσ
      simpa using this
    · simp
  have h2 : |D9.spinTable s a [] [] σ| ≤ 3 ^ total (degreeAt R s a) := by
    unfold D9.spinTable
    simp only [abs_mul,Finset.abs_prod]
    have ha : ∏ k ∈ S, |armWeight s [] σ k| ≤ ∏ k ∈ S, P12.altCodex.armBound s k :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => P12.altCodex.armWeight_le hd s _ hσ k
    have hb : ∏ k ∈ S, |D9.sideProduct s [] σ k| ≤ ∏ k ∈ S, P12.altCodex.sideRowBound (row s k) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ =>
        P12.altCodex.sideProduct_le hd s _ hσ k (fun x hx => by simp at hx)
    calc _ ≤ 1 * (3 ^ (degreeAt R s a).1) * (3 ^ (degreeAt R s a).2.1 * 3 ^ (degreeAt R s a).2.2) :=
          mul_le_mul (mul_le_mul hinit (ha.trans harm) (prod_nonneg fun _ _ => abs_nonneg _)
            zero_le_one) (hb.trans hside) (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by unfold total; rw [one_mul,← pow_add,← pow_add,add_assoc]
  have hp : (2:ℝ) ^ ((degreeAt R s a).2.1 + (degreeAt R s a).2.2) ≤ 2 ^ total (degreeAt R s a) :=
    pow_le_pow_right₀ (by norm_num) (by unfold total; omega)
  calc _ ≤ (2:ℝ) ^ total (degreeAt R s a) * 3 ^ total (degreeAt R s a) :=
        mul_le_mul (h1.trans hp) h2 (abs_nonneg _) (by positivity)
    _ = 6 ^ total (degreeAt R s a) := by rw [← mul_pow]; norm_num

/-! ## Degrees of separated spans -/

private theorem sum_disj {α : Type} [DecidableEq α] (f : α → ℕ) :
    ∀ (zs : List (Finset α)) (A : Finset α), zs.Pairwise Disjoint → (∀ z ∈ zs, z ⊆ A) →
      (zs.map fun z => ∑ k ∈ z, f k).sum ≤ ∑ k ∈ A, f k := by
  intro zs
  induction zs with
  | nil => intro A _ _; simp
  | cons z zs ih =>
    intro A hp hs
    obtain ⟨hz,hp⟩ := List.pairwise_cons.mp hp
    have hsub := hs z List.mem_cons_self
    have hrest : ∀ y ∈ zs, y ⊆ A \ z := by
      intro y hy k hk
      exact mem_sdiff.mpr ⟨hs y (List.mem_cons_of_mem _ hy) hk,
        fun h => disjoint_left.mp (hz y hy) h hk⟩
    have := ih (A \ z) hp hrest
    rw [List.map_cons,List.sum_cons,← sum_sdiff hsub]
    omega

theorem total_source {R : ℕ} (pin : Bool) (f : Transitions t) (e : Fin t → Ends) (v : Sides d t)
    (C : Finset (Fin t)) (z : D2.Span) :
    total (degreeAt R (source pin f e v C) z) =
      ((D2.raw R (source pin f e v C)).filter fun q => q - R ∈ Icc z.1 z.2).card +
      (∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), (axisLabels (v k) false).card) +
      ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), (axisLabels (v k) true).card := by
  simp only [total,degreeAt,row_source]

private theorem sum_three {α : Type} (a b c : α → ℕ) (zs : List α) :
    (zs.map fun z => a z + b z + c z).sum = (zs.map a).sum + (zs.map b).sum + (zs.map c).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem degree_sum {R : ℕ} {s : Source d t} (hs : s ∈ sources d t) (zs : List D2.Span)
    (hz : zs.Pairwise fun x y => x.2 < y.1) :
    (zs.map fun z => total (degreeAt R s z)).sum ≤ total (s.degree R) := by
  classical
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
  have hdisj : ∀ a b : D2.Span, a.2 < b.1 → Disjoint (Icc a.1 a.2) (Icc b.1 b.2) := by
    intro a b h
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Icc.mp hx).2
    have := (mem_Icc.mp hy).1
    omega
  have h1 : (zs.map fun z => ((D2.raw R (source pin f e v C)).filter
      fun q => q - R ∈ Icc z.1 z.2).card).sum ≤ (D2.raw R (source pin f e v C)).card := by
    have := sum_disj (fun _ => 1) (zs.map fun z => (D2.raw R (source pin f e v C)).filter
        fun q => q - R ∈ Icc z.1 z.2) (D2.raw R (source pin f e v C))
      (by
        rw [List.pairwise_map]
        refine hz.imp fun {a b} h => ?_
        rw [disjoint_left]
        intro q ha hb
        exact disjoint_left.mp (hdisj a b h) (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      (by intro y hy; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy; exact filter_subset _ _)
    simpa only [List.map_map,Function.comp_def,Finset.sum_const,smul_eq_mul,mul_one] using this
  have hown : (zs.map fun z => univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2).Pairwise
      Disjoint := by
    rw [List.pairwise_map]
    refine hz.imp fun {a b} h => ?_
    rw [disjoint_left]
    intro k ha hb
    exact disjoint_left.mp (hdisj a b h) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h2 := sum_disj (fun k => (axisLabels (v k) false).card) _ univ hown
    (fun _ _ => subset_univ _)
  have h3 := sum_disj (fun k => (axisLabels (v k) true).card) _ univ hown
    (fun _ _ => subset_univ _)
  simp only [List.map_map,Function.comp_def] at h2 h3
  simp only [total_source]
  rw [sum_three]
  change _ ≤ (D2.raw R (source pin f e v C)).card + (∑ k, (axisLabels (v k) false).card) +
    ∑ k, (axisLabels (v k) true).card
  omega

end CritFPTAS.CA1V2J.P25.Tab
end
