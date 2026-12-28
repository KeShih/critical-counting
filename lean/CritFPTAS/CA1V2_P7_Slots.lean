import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_P7_Frontier

/-!
# P7. Exact joint resolution of terminal incidences

Decompose a D3 layer before replacing the side or forward spins by
the integrals of their rows. The unexposed tables and all tests at
one pivot use the same permutation (words.md:61,134).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 AH.N.RD8S
variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (s : Source d x.t) (σ : Finset x.V)
set_option maxHeartbeats 800000

def slotSpin (a : Side d) (v : Option ℕ) : ℝ :=
  if hi : a.piv < x.t then
    let i : Fin x.t := ⟨a.piv, hi⟩
    yInc d (spinV σ (pivAt x.P w i))
      (match v with
       | some n => if h : n < d then spinO σ (slotAt x.P w i ⟨n,h⟩) else 0
       | none => 0)
  else yInc d 0 0

theorem slotSpin_image (β : Beta d x.t) (a : Side d) :
    slotSpin x w σ a (D8.imageSlot x w s β a) = (physical x w s β σ).side a := by
  by_cases h : a.piv < x.t <;> simp [slotSpin,D8.imageSlot,h,Spins.side,physical]

/-- A directional exposure at a pivot sums the entire array even
when the side labels of that pivot have been permuted. -/
theorem forward_image (β : Beta d x.t) (z : ℕ × FM) :
    (physical x w s β σ).forward z = (physical x w s 1 σ).forward z := by
  rcases z with ⟨n,_|_⟩
  · rfl
  simp only [Spins.forward]
  have hf : (physical x w s β σ).a = (physical x w s 1 σ).a := rfl
  rw [hf]
  apply congrArg (· - _)
  by_cases h : n < x.t
  · let i : Fin x.t := ⟨n,h⟩
    by_cases hc : i ∈ s.centered
    · simp [Spins.side,physical,h,show (⟨n,h⟩ : Fin x.t) ∈ s.centered from hc]
    · refine Eq.trans ?_ (Equiv.sum_comp (β i) (fun j => (physical x w s 1 σ).side ⟨n,j⟩))
      refine sum_congr rfl fun j _ => ?_
      simp [Spins.side,physical,h,show (⟨n,h⟩ : Fin x.t) ∉ s.centered from hc,i]
  · simp [Spins.side,physical,h]

def leaves (ws : List (WWord d)) := ws.flatMap fun v => keptSides v.st

def forwardList (ws : List (WWord d)) := ws.flatMap fun v => keptForward v.st

def slotTest (ws : List (WWord d)) (js : List (Option ℕ)) : ℝ :=
  ((leaves ws).zipWith (slotSpin x w σ) js).prod *
  ((forwardList ws).map (physical x w s 1 σ).forward).prod

def joint (ws : List (WWord d)) (β : Beta d x.t) :=
  (leaves ws).map (D8.imageSlot x w s β)

private theorem test_images (ws : List (WWord d)) (β : Beta d x.t) :
    slotTest x w s σ ws (joint x w s ws β) =
      ((leaves ws).map (physical x w s β σ).side).prod *
      ((forwardList ws).map (physical x w s β σ).forward).prod := by
  have hs (as : List (Side d)) :
      List.zipWith (slotSpin x w σ) as (as.map (D8.imageSlot x w s β)) =
        as.map (physical x w s β σ).side := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [slotSpin_image,ih]
  have hf := funext (forward_image x w s σ β)
  unfold slotTest joint
  rw [hs,hf]

private theorem expose_test (l : Layer d) (ws : List (WWord d)) (β : Beta d x.t) :
    (ws.map fun v => (expose v.st (l.free v)).eval (physical x w s β σ)).prod =
    (ws.map fun v => l.free v (physical x w s β σ)).prod *
      slotTest x w s σ ws (joint x w s ws β) := by
  rw [test_images]
  induction ws with
  | nil => simp [leaves,forwardList]
  | cons a ws ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    simp only [leaves,forwardList,List.flatMap_cons,List.map_append,List.prod_append,
      expose,Factor.eval]
    ac_rfl

def atSlots (l : Layer d) (ws : List (WWord d)) (js : List (Option ℕ)) : ℝ :=
  (∑ β : Beta d x.t, if joint x w s ws β = js then
    let θ := physical x w s β σ
    (ws.map fun v => l.free v θ).prod * (l.frozen.map fun a => a.2 θ).prod
    else 0) / Fintype.card (Beta d x.t)

def images (ws : List (WWord d)) : Finset (List (Option ℕ)) :=
  univ.image (joint x w s ws)

theorem average_slots (l : Layer d) :
    average x w s l σ =
    ∑ js ∈ images x w s (words l.work),
      atSlots x w s σ l (words l.work) js * slotTest x w s σ (words l.work) js := by
  unfold average atSlots
  simp only [div_mul_eq_mul_div,← sum_div]
  apply congrArg (· / _)
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq,images,mem_image_of_mem,mem_univ,if_true]
  unfold Layer.eval
  rw [expose_test]
  ac_rfl

variable (Q : Quadrature d m) (ρ : Fin x.t → Fin m)

def jointWeight (a : Replay d x.t) (js : List (Option ℕ)) : ℂ :=
  match D4.localLayer Q L.block.g p.R (draw w ρ) a with
  | none => 0
  | some l => PhiIn.sgnC a.src.sign * (atSlots x w a.src σ l (words a.work) js : ℂ)

/-- Before splitting, resolve all formal names jointly. Every directional
slot sum is evaluated at the ordinary array. -/
theorem value_slots (hd : 2 ≤ d) {a : Replay d x.t}
    (ha : a ∈ finals L p x (permanents x.P w)) :
    value Q L p x w ρ a σ =
      ∑ js ∈ images x w a.src (words a.work),
        jointWeight L p x w σ Q ρ a js * slotTest x w a.src σ (words a.work) js := by
  obtain ⟨l,hl,_,hw,_⟩ := local_replay Q hd L p x _ (draw w ρ) a ha
  rw [local_value Q hd L p x w ρ ha σ]
  simp only [jointWeight,hl]
  rw [average_slots,hw]
  cases a.src.sign <;> simp [PhiIn.sgnC,Complex.ofReal_sum]

/-- No independence between the tables, exposures, or the two sides at
the same pivot is used here. This also holds for a restricted history. -/
theorem replayFactor_joint (η : Ω L p x) (I : Part d x.t)
    (hs : I.recd.base.sgn = I.hist.src.sign)
    (hk : leaves (words I.hist.work) = D8.sides I.hist) :
    D8.replayFactor L p x w η Q ρ I =
      jointWeight L p x w η.1.1 Q ρ I.hist ((D8.resolved I).map some) := by
  unfold D8.replayFactor jointWeight atSlots joint
  rw [hs,hk]
  cases D4.localLayer Q L.block.g p.R (draw w ρ) I.hist <;> rfl

theorem replayFactor_ob (hd : 2 ≤ d) (η : Ω L p x) (I : Part d x.t)
    (ha : I.hist ∈ finals L p x (permanents x.P w))
    (hs : I.recd.base.sgn = I.hist.src.sign) (hw : words I.hist.work = [])
    (he : D8.sides I.hist = []) (hr : D8.resolved I = []) :
    D8.replayFactor L p x w η Q ρ I = value Q L p x w ρ I.hist η.1.1 := by
  rw [replayFactor_joint L p x w Q ρ η I hs (by rw [hw,he]; rfl),
    value_slots L p x w η.1.1 Q ρ hd ha,hw,hr]
  have h : images x w I.hist.src [] = {[]} := by
    ext js
    simp [images,joint,leaves,eq_comm]
  simp [h,leaves,slotTest,forwardList]

section Stretch
open D4
private def Stopped (ws : List (WWord d)) := ∀ v ∈ ws, keptSides v.st = []

private theorem group_stopped (g : ℕ) (a : Replay d t) (xs : List (Item d))
    (ws : List (WWord d)) (hw : Stopped ws) :
    ∀ bs ∈ group g a xs ws, ∀ b ∈ bs, Stopped b.stretch := by
  have hn : Stopped (d := d) [] := by simp [Stopped]
  induction xs generalizing ws with
  | nil =>
    rw [group]
    split <;> simp
  | cons y ys ih =>
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb|hb
      · unfold wallBlocks at hb
        split at hb
        · contradiction
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hw
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
        exact hn
      exact ih [] hn l hl b hb
    | wd v =>
      rw [group]
      split
      · simp
      have close : ∀ bs ∈ (group g a ys []).map (⟨ws,.wd v⟩ :: ·),
          ∀ b ∈ bs, Stopped b.stretch := by
        intro bs hbs b hb
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl|hb
        · exact hw
        exact ih [] hn l hl b hb
      split
      · rename_i hc
        have hv : keptSides v.st = [] := by
          cases h : v.st <;> simp [h,WSt.cdPiv,keptSides] at hc ⊢
        have h : Stopped (ws ++ [v]) := by
          intro u hu
          rcases List.mem_append.mp hu with hm|hm
          · exact hw u hm
          rwa [List.mem_singleton.mp hm]
        exact fun bs hbs => (List.mem_append.mp hbs).elim (close bs) (ih _ h bs)
      exact close

private theorem leaves_restrict (g R : ℕ) (a : Replay d t) (b : Block d)
    (hb : Stopped b.stretch) :
    leaves (words (restrictTo g R a b).work) = D8.sides (restrictTo g R a b) := by
  simp only [D8.sides,D4.terminal,restrictTo,Block.work,words,List.filterMap_append,
    leaves,List.flatMap_append,List.getLast?_append]
  cases b.terminal <;> simp <;> exact hb

theorem component_mem {α β : Type} {f : α → List β} {l : List α} {r : List β}
    (hr : r ∈ product (l.map f)) {b : β} (hb : b ∈ r) :
    ∃ a ∈ l, b ∈ f a := by
  induction l generalizing r with
  | nil =>
    simp [product] at hr
    subst r
    contradiction
  | cons a l ih =>
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨a,List.mem_cons_self ..,hu⟩
    obtain ⟨v,hv,h⟩ := ih ht hb
    exact ⟨v,List.mem_cons_of_mem _ hv,h⟩

/-- Each projected interval contributes its own determinant parity,
in addition to the sign of its restricted source. -/
def determinant (rs : List (Inc d)) (I : Part d t) : Bool :=
  (D4.rows I.recd).foldl (fun b q => b ^^ parity rs q) false

private theorem fold_sign (rs qs : List (Inc d)) (z : Bool) :
    qs.foldl (fun b q => b ^^ parity rs q) z =
    (z ^^ qs.foldl (fun b q => b ^^ parity rs q) false) := by
  induction qs generalizing z with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rw [ih,ih (false ^^ parity rs q)]
    simp

theorem split_data {a : Replay d x.t} {c : List (Part d x.t)} (hc : c ∈ split L p x a) :
    ∃ rs : List (Inc d), cyclesOK rs ∧
    ∀ I ∈ c, leaves (words I.hist.work) = D8.sides I.hist ∧
      I.recd.base.sgn = (I.hist.src.sign ^^ determinant rs I) := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · rw [List.mem_singleton.mp hc]
    exact ⟨[], by simp [cyclesOK], by simp⟩
  obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp hc
  have hm := Finset.mem_toList.mp (List.mem_filter.mp h).1
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hm
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · rename_i hcy
    cases he
    refine ⟨_,hcy,?_⟩
    intro I hi
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := component_mem hwire hG
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨r,hr,hF⟩ := component_mem hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    refine ⟨leaves_restrict _ _ _ b (group_stopped _ _ _ _ (by simp [Stopped]) _ hbs b hb),?_⟩
    exact fold_sign _ _ _
  · contradiction

end Stretch

open D4 in
theorem replayFactor_split {a : Replay d x.t} {c : List (Part d x.t)}
    (hc : c ∈ split L p x a) :
    ∃ rs : List (Inc d), cyclesOK rs ∧ ∀ I ∈ c, ∀ η : Ω L p x,
      D8.replayFactor L p x w η Q ρ I =
        PhiIn.sgnC (determinant rs I) *
        jointWeight L p x w η.1.1 Q ρ I.hist ((D8.resolved I).map some) := by
  obtain ⟨rs,hcy,h⟩ := split_data L p x hc
  refine ⟨rs,hcy,?_⟩
  intro I hi η
  obtain ⟨hk,hs⟩ := h I hi
  unfold D8.replayFactor jointWeight atSlots joint
  rw [hs,hk]
  have he : PhiIn.sgnC (I.hist.src.sign ^^ determinant rs I) =
      PhiIn.sgnC (determinant rs I) * PhiIn.sgnC I.hist.src.sign := by
    cases I.hist.src.sign <;> cases determinant rs I <;> simp [PhiIn.sgnC]
  rw [he]
  cases D4.localLayer Q L.block.g p.R (draw w ρ) I.hist with
  | none => rw [mul_zero]
  | some l => exact mul_assoc _ _ _

section Shuffle

private def trade {α : Type} (A : Finset (Fin t)) :
    Equiv.Perm ((Fin t → α) × (Fin t → α)) where
  toFun z := (fun k => if k ∈ A then z.1 k else z.2 k,
              fun k => if k ∈ A then z.2 k else z.1 k)
  invFun z := (fun k => if k ∈ A then z.1 k else z.2 k,
               fun k => if k ∈ A then z.2 k else z.1 k)
  left_inv z := by ext k <;> by_cases h : k ∈ A <;> simp [h]
  right_inv z := by ext k <;> by_cases h : k ∈ A <;> simp [h]

def betaMean (f : Beta d t → ℂ) :=
  (∑ β, f β) / Fintype.card (Beta d t)

def readsOnly (A : Finset (Fin t)) (f : Beta d t → ℂ) :=
  ∀ β γ, (∀ i ∈ A, β i = γ i) → f β = f γ

theorem beta_split {A : Finset (Fin t)} {f g : Beta d t → ℂ}
    (hf : readsOnly A f) (hg : readsOnly Aᶜ g) :
    betaMean f * betaMean g = betaMean (fun β => f β * g β) := by
  have e := Equiv.sum_comp (trade A) (fun z : Beta d t × Beta d t => f z.1 * g z.2)
  have h (z : Beta d t × Beta d t) :
      f ((trade A) z).1 * g ((trade A) z).2 = f z.1 * g z.1 := by
    rw [hf _ z.1 (fun i hi => by simp [trade,hi]),
        hg _ z.1 (fun i hi => by simp [trade,mem_compl.mp hi])]
  simp only [h,Fintype.sum_prod_type,← mul_sum,← sum_mul,Finset.sum_const,
    card_univ,nsmul_eq_mul] at e
  have hn : (Fintype.card (Beta d t) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold betaMean
  rw [div_mul_div_comm,← e]
  field_simp
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem beta_product {α : Type} (S : α → Finset (Fin t)) (f : α → Beta d t → ℂ)
    {l : List α} (hp : l.Pairwise (fun a b => Disjoint (S a) (S b)))
    (h : ∀ a ∈ l, readsOnly (S a) (f a)) :
    (l.map fun a => betaMean (f a)).prod = betaMean (fun β => (l.map fun a => f a β).prod) := by
  induction l with
  | nil =>
    simp [betaMean]
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hp
    simp only [List.map_cons,List.prod_cons]
    rw [ih hp (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    apply beta_split (h _ (List.mem_cons_self ..))
    intro β γ he
    refine congrArg List.prod (List.map_congr_left fun b hb => h b (List.mem_cons_of_mem _ hb) β γ ?_)
    intro i hi
    exact he i (mem_compl.mpr fun hx => disjoint_left.mp (ha b hb) hx hi)

def rawReplay (I : Part d x.t) (β : Beta d x.t) : ℂ :=
  match D4.localLayer Q L.block.g p.R (draw w ρ) I.hist with
  | none => 0
  | some l =>
    let a := I.hist
    let θ := physical x w a.src β σ
    if joint x w a.src (words a.work) β = (D8.resolved I).map some then
      PhiIn.sgnC a.src.sign *
        (((words a.work).map fun v => l.free v θ).prod * (l.frozen.map fun z => z.2 θ).prod : ℝ)
    else 0

theorem joint_mean (I : Part d x.t) :
    jointWeight L p x w σ Q ρ I.hist ((D8.resolved I).map some) =
    betaMean (rawReplay L p x w σ Q ρ I) := by
  unfold jointWeight betaMean rawReplay
  cases D4.localLayer Q L.block.g p.R (draw w ρ) I.hist with
  | none => simp
  | some l =>
    simp only [atSlots,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,
      mul_div_assoc',mul_sum]
    apply congrArg (· / _)
    refine sum_congr rfl fun β _ => ?_
    split <;> simp

/-- Resolve every incidence simultaneously. The determinant signs stay
outside the permutation expectation. -/
theorem joint_product {a : Replay d x.t} {c : List (Part d x.t)} (hc : c ∈ split L p x a)
    (S : Part d x.t → Finset (Fin x.t))
    (hp : c.Pairwise (fun I J => Disjoint (S I) (S J))) (η : Ω L p x)
    (hu : ∀ I ∈ c, readsOnly (S I) (rawReplay L p x w η.1.1 Q ρ I)) :
    ∃ rs : List (D4.Inc d), D4.cyclesOK rs ∧
      (c.map (D8.replayFactor L p x w η Q ρ)).prod =
        (c.map fun I => PhiIn.sgnC (determinant rs I)).prod *
        betaMean (fun β => (c.map fun I => rawReplay L p x w η.1.1 Q ρ I β).prod) := by
  obtain ⟨rs,hr,he⟩ := replayFactor_split L p x w Q ρ hc
  refine ⟨rs,hr,?_⟩
  rw [← beta_product S _ hp hu,← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro I hi
  rw [he I hi,joint_mean]

end Shuffle

end CritFPTAS.CA1V2J.P7
