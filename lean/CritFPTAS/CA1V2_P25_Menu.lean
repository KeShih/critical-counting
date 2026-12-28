import CritFPTAS.CA1V2_P25_Supply

/-!
# CA-1 v2, P25. Counting D4 menus with their multiplicities

Use the row charge to sum choices directly in the lists. At the
two-leg matrix output the same undirected edge can pay for both legs.
Each leg can end with a repeated pin, but its prefix is simple.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Menu
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 ConcreteC
open private Volume.vertices Volume.vertex_card Volume.all_vertices
  from CritFPTAS.CA1V2_P25_Volume
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {α β : Type} {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def mass (xs : List α) (f : α → ℝ) := (xs.map f).sum

@[simp] theorem nil (f : α → ℝ) : mass [] f = 0 := rfl
@[simp] theorem cons (a : α) (xs : List α) (f : α → ℝ) :
    mass (a :: xs) f = f a + mass xs f := rfl
@[simp] theorem append (xs ys : List α) (f : α → ℝ) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by simp [mass]
@[simp] theorem map (xs : List α) (g : α → β) (f : β → ℝ) :
    mass (xs.map g) f = mass xs (fun a => f (g a)) := by simp [mass,Function.comp_def]
theorem flat (xs : List α) (g : α → List β) (f : β → ℝ) :
    mass (xs.flatMap g) f = mass xs (fun a => mass (g a) f) := by
  induction xs <;> simp_all

theorem mono {xs : List α} {f g : α → ℝ} (h : ∀ a ∈ xs, f a ≤ g a) :
    mass xs f ≤ mass xs g := List.sum_le_sum h

theorem mul (xs : List α) (a : ℝ) (f : α → ℝ) :
    mass xs (fun u => a * f u) = a * mass xs f := by
  induction xs <;> simp_all [mul_add]

theorem const {xs : List α} {f : α → ℝ} {b : ℝ} (h : ∀ a ∈ xs, f a ≤ b) :
    mass xs f ≤ xs.length * b := by
  refine (mono (g := fun _ => b) h).trans ?_
  simp [mass]

theorem opt {xs : List α} {g : α → Option β} {f : β → ℝ} {k : α → ℝ}
    (h : ∀ a ∈ xs, 0 ≤ k a) (hg : ∀ a ∈ xs, ∀ r, g a = some r → f r ≤ k a) :
    mass (xs.filterMap g) f ≤ mass xs k := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    specialize ih (fun b hb => h b (by simp [hb])) (fun b hb => hg b (by simp [hb]))
    rw [List.filterMap_cons,cons]
    cases he : g a with
    | none => exact ih.trans (le_add_of_nonneg_left (h _ List.mem_cons_self))
    | some b => exact add_le_add (hg _ List.mem_cons_self _ he) ih

def base (d : ℕ) : ℝ := 16 * (d+2:ℝ)
def b (d : ℕ) := (base d)⁻¹
def rate (d : ℕ) := b d ^ 16
theorem pos (d : ℕ) : 0 < b d := by unfold b base; positivity
theorem small (d : ℕ) : b d ≤ 1/32 := by
  unfold b base
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
theorem one (d : ℕ) : b d ≤ 1 := (small d).trans (by norm_num)
theorem inv (d : ℕ) : (d+2:ℝ)*b d = 1/16 := by
  unfold b base
  field_simp

theorem rpos (d : ℕ) : 0 < rate d := pow_pos (pos _) _
theorem rsmall (d : ℕ) : rate d ≤ 1/2 :=
  (pow_le_of_le_one (pos d).le (one d) (by decide : 16 ≠ 0)).trans ((small _).trans (by norm_num))

private theorem nb (z : x.V) : ((x.P.GS.neighborFinset z).toList.length : ℝ) * b d ≤ 1/16 := by
  rw [length_toList,SimpleGraph.card_neighborFinset_eq_degree,← inv d]
  have hd := x.P.GS_degree_le z
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show x.P.GS.degree z ≤ d+2 by omega))
    (pos d).le

private theorem tags (z : x.V) :
    ((SC.Cover.incTags x.P.GS z).toList.length : ℝ) * b d ≤ 1/8 := by
  let N := x.P.GS.neighborFinset z
  have hs : SC.Cover.incTags x.P.GS z ⊆ N.image (z,·) ∪ N.image (·,z) := by
    rintro ⟨u,v⟩ h
    obtain ⟨ha,he⟩ := (mem_filter.mp h).2
    change u = z ∨ v = z at he
    rcases he with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨v,(SimpleGraph.mem_neighborFinset ..).mpr ha,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨u,(SimpleGraph.mem_neighborFinset ..).mpr ha.symm,rfl⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  have hn := nb x z
  rw [length_toList] at hn ⊢
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pos d).le).trans ?_
  rw [Nat.cast_add,add_mul]
  unfold N
  linarith

private def pathW (vs : List x.V) := b d ^ vs.length

private theorem route_mass (pin : Bool) (n : ℕ) (pre : List x.V) (z : x.V) :
    mass (routes x pin n pre z) (pathW x) ≤ b d ^ pre.length := by
  have hp := pos d
  have h := small d
  have step (t : List x.V) (v : x.V) : pathW x (t ++ [v]) = b d ^ t.length * b d := by
    simp [pathW,pow_succ]
  induction n generalizing pre z with
  | zero =>
    rw [routes,cons,nil,add_zero,step]
    exact mul_le_of_le_one_right (by positivity) (one d)
  | succ n ih =>
    rw [routes]
    rw [cons,flat,step]
    refine (add_le_add_right (const (b := b d ^ (pre ++ [z]).length) ?_) _).trans ?_
    · intro y hy
      split
      · split
        · rw [cons,nil,add_zero,step]
          exact mul_le_of_le_one_right (by positivity) (one d)
        · exact pow_nonneg hp.le _
      · apply ih
    · rw [List.length_append,List.length_singleton,pow_succ,mul_left_comm]
      have e := mul_le_mul_of_nonneg_left (nb x z) (pow_nonneg hp.le pre.length)
      have e' := mul_le_mul_of_nonneg_left h (pow_nonneg hp.le pre.length)
      linarith [pow_nonneg hp.le pre.length]

private theorem arm_mass (i : ℕ) (s : Fin d) (pin : Bool) :
    mass (arms x w i s pin) (pathW x) ≤ 1 := by
  unfold arms
  split
  · exact zero_le_one
  · exact (route_mass ..).trans (pow_le_one₀ (pos d).le (one d))

private theorem route_simple (pin : Bool) (n : ℕ) (pre : List x.V) (z : x.V)
    (hp : pre.length ≤ pre.toFinset.card) {vs : List x.V}
    (hm : vs ∈ routes x pin n pre z) :
    vs.length ≤ vs.toFinset.card + 2 := by
  have aux (l : List x.V) (u : x.V) : l.toFinset.card ≤ (l ++ [u]).toFinset.card :=
    card_le_card (by simp)
  suffices ∀ (n : ℕ) (pre : List x.V) (z : x.V),
      (pre ++ [z]).length ≤ (pre ++ [z]).toFinset.card + 1 →
      vs ∈ routes x pin n pre z → vs.length ≤ vs.toFinset.card + 2 by
    apply this n pre z _ hm
    rw [List.length_append,List.length_singleton]
    exact Nat.add_le_add_right (hp.trans (aux pre z)) 1
  intro n
  induction n with
  | zero =>
    intro pre z ht hm
    cases List.mem_singleton.mp hm
    omega
  | succ n ih =>
    intro pre z ht hm
    rw [routes] at hm
    rcases List.mem_cons.mp hm with he|he
    · subst vs
      omega
    obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp he
    split at he
    · split at he
      · cases List.mem_singleton.mp he
        rw [List.length_append,List.length_singleton]
        exact Nat.add_le_add_right (ht.trans (Nat.add_le_add_right (aux _ v) 1)) 1
      · contradiction
    · rename_i hn
      apply ih _ _ _ he
      let t := pre ++ [z]
      change (t ++ [v]).length ≤ (t ++ [v]).toFinset.card + 1
      have hne : v ∉ t.toFinset := List.mem_toFinset.not.mpr hn
      rw [List.length_append,List.length_singleton,List.toFinset_append,show [v].toFinset = {v} by simp,
        show t.toFinset ∪ {v} = insert v t.toFinset by ext; simp,
        card_insert_of_notMem hne]
      exact Nat.add_le_add_right ht 1

private theorem arm_len (i : ℕ) (s : Fin d) (pin : Bool) (vs : List x.V)
    (hm : vs ∈ arms x w i s pin) (r : RowD) (hv : vs.map vEnc ∈ r.legs) :
    vs.length ≤ r.legs.length + 2 * legsEdgeCount r + 2 := by
  have hs : vs.length ≤ vs.toFinset.card + 2 := by
    unfold arms at hm
    split at hm
    · contradiction
    · exact route_simple x pin _ [_] _ (by simp) hm
  refine hs.trans (Nat.add_le_add_right (le_trans ?_ (Volume.vertex_card r)) 2)
  refine card_le_card_of_injOn vEnc ?_ (Function.LeftInverse.injective (vDec_vEnc x.P)).injOn
  intro u hu
  exact Volume.all_vertices r _ hv _ (List.mem_map_of_mem (List.mem_toFinset.mp hu))

private def rawW (d : ℕ) (r : RowD) := rate d ^ (legsEdgeCount r + 1)

private theorem single (i : ℕ) (s : Fin d) (vs : List x.V) (hv : vs ∈ arms x w i s false)
    (r : RowD) (hr : r.legs = [vs.map vEnc]) :
    rawW d r ≤ b d ^ 8 * pathW x vs := by
  have hl := arm_len x w i s false vs hv r (by simp [hr])
  rw [hr,List.length_singleton] at hl
  rw [rawW,rate,pathW,← pow_add,← pow_mul]
  apply pow_le_pow_of_le_one (pos d).le (one d)
  omega

private theorem double (i : ℕ) (s : Fin d) (vs : List x.V) (hv : vs ∈ arms x w i s false)
    (us : List x.V) (hu : us ∈ arms x w i s true)
    (r : RowD) (hr : r.legs = [vs.map vEnc, us.map vEnc]) :
    rawW d r ≤ (b d ^ 8 * pathW x vs) * pathW x us := by
  have h₁ := arm_len x w i s false vs hv r (by simp [hr])
  have h₂ := arm_len x w i s true us hu r (by simp [hr])
  simp only [hr,List.length_cons,List.length_nil] at h₁ h₂
  rw [rawW,rate,pathW,pathW,← pow_add,← pow_add,← pow_mul]
  apply pow_le_pow_of_le_one (pos d).le (one d)
  omega

private theorem input_mass (i : ℕ) (s : Fin d) (z : x.V) (vs : List x.V)
    (hv : vs ∈ arms x w i s false)
    (f : Dart x.V × List (List ℕ) → Option RowD)
    (hf : ∀ e r, f e = some r → r.legs = vs.map vEnc :: e.2) :
    mass ((inputs x w i s z).filterMap f) (rawW d) ≤ b d ^ 7 * pathW x vs := by
  let P := pathW x vs
  have hp : 0 ≤ P := pow_nonneg (pos d).le _
  have hn := pos d
  rw [inputs,List.filterMap_append,append,List.filterMap_map,List.filterMap_filterMap]
  have h₁ := tags x z
  refine (add_le_add (le_trans (opt (k := fun _ => b d ^ 8 * P) (by intros; positivity) ?_)
    (const (b := b d ^ 8 * P) (fun _ _ => le_rfl)))
    (opt (k := fun us => (b d ^ 8 * P) * pathW x us) ?_ ?_)).trans ?_
  · intro e he r hr
    exact single x w i s vs hv r (hf (e,[]) r hr)
  · intro u _
    exact mul_nonneg (by positivity) (pow_nonneg hn.le _)
  · intro u hu r hr
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    split at ha
    · split at ha
      · contradiction
      · cases ha
        exact double x w i s vs hv u hu r (hf _ r hr)
    · contradiction
  · rw [mul]
    have hm := mul_le_mul_of_nonneg_left (arm_mass x w i s true)
      (show 0 ≤ b d ^ 8 * P by positivity)
    have ha := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ b d ^ 7 * P by positivity)
    have hb := mul_le_mul_of_nonneg_right (small d) (show 0 ≤ b d ^ 7 * P by positivity)
    change _ ≤ b d ^ 7 * P
    linarith [show 0 ≤ b d ^ 7 * P by positivity]

theorem outputs_mass (i : ℕ) (s : Fin d) :
    mass (outputs x w i s) (rawW d) ≤ b d ^ 6 := by
  have hn := pos d
  rw [outputs,flat]
  refine (mono (g := fun vs => b d ^ 6 * pathW x vs) ?_).trans ?_
  · intro vs hv
    let P := pathW x vs
    let z := vs.getLast?.getD x.P.root
    have hp : 0 ≤ P := pow_nonneg hn.le _
    dsimp only
    rw [cons,flat]
    refine (add_le_add (single x w i s vs hv _ rfl)
      (const (b := b d ^ 8 * P + b d ^ 7 * P) ?_)).trans ?_
    · intro q _
      rw [cons]
      refine add_le_add (single x w i s vs hv _ rfl) (input_mass x w i s z vs hv _ ?_)
      rintro ⟨e,test⟩ r he
      split at he
      · contradiction
      · cases he
        rfl
    · have ha := mul_le_mul_of_nonneg_right (tags x z) (show 0 ≤ b d ^ 6 * P by positivity)
      have hb := mul_le_mul_of_nonneg_right (tags x z) (show 0 ≤ b d ^ 7 * P by positivity)
      have ht := mul_le_mul_of_nonneg_right (small d) (show 0 ≤ b d ^ 6 * P by positivity)
      have hl := mul_le_mul_of_nonneg_right (small d) (show 0 ≤ b d ^ 7 * P by positivity)
      change b d ^ 8 * P + ((SC.Cover.incTags x.P.GS z).toList.length : ℝ) * _ ≤ b d ^ 6 * P
      linarith [show 0 ≤ b d ^ 6 * P by positivity]
  · rw [mul]
    exact mul_le_of_le_one_right (by positivity) (arm_mass ..)

/-! ## The discrete choices of alternative, correction and change -/

theorem rone (d : ℕ) : rate d ≤ 1 := (rsmall d).trans (by norm_num)

private theorem geom (a n : ℕ) : mass (List.range' a n) (fun j => rate d ^ j) ≤ 2 * rate d ^ a := by
  have hp := rpos d
  induction n generalizing a with
  | zero => simpa using (show 0 ≤ 2 * rate d ^ a by positivity)
  | succ n ih =>
    rw [List.range'_succ,cons]
    have hh := ih (a+1)
    rw [pow_succ] at hh
    linarith [mul_le_mul_of_nonneg_left (rsmall d) (pow_nonneg hp.le a)]

private theorem range_le (a n : ℕ) {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ j, f j ≤ C * rate d ^ j) :
    mass (List.range' a n) f ≤ 2*C := by
  refine (mono (g := fun j => C * rate d ^ j) (fun j _ => hf j)).trans ?_
  rw [mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((geom a n).trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (rpos d).le (rone d)))) hc

private def altCost (r : RowD) : ℕ :=
  match r.alt with
  | some (j,_) => 1+j
  | none => 0

private def labelW (d : ℕ) (r : RowD) := rate d ^ (legsEdgeCount r + altCost r + 1)
private def rowW (d : ℕ) (r : RowD) := rate d ^ (r.kappa + 1)

private theorem alts (N : ℕ) (dir : Bool) (r : RowD) :
    mass (alternatives N dir r) (labelW d) ≤ 5 * rawW d r := by
  have hm := rpos d
  have hp : 0 ≤ rawW d r := pow_nonneg hm.le _
  have hh : labelW d r ≤ rawW d r := by
    unfold labelW rawW
    exact pow_le_pow_of_le_one hm.le (rone d) (by omega)
  rw [alternatives,cons]
  split
  · rw [flat]
    refine (add_le_add hh (range_le (d:=d) _ _ (C := 2*rawW d r) (by positivity) ?_)).trans
      (by linarith)
    intro j
    rw [cons,cons,nil,add_zero,mul_assoc,two_mul]
    apply add_le_add <;> rw [labelW,rawW,← pow_add] <;>
      apply pow_le_pow_of_le_one hm.le (rone d) <;>
      change legsEdgeCount r + 1 + j ≤ legsEdgeCount r + (1+j) + 1 <;> omega
  · rw [nil]
    linarith

private theorem terms_mass (s : Fin d) (dir : Bool) (g : ℕ) (u : RowD) :
    mass (terms L x w s dir g u) (rowW d) ≤ 8 * labelW d u := by
  let r := {u with traj := legsEdgeCount u}
  let C := labelW d u
  have ht := rpos d
  have hc : 0 ≤ C := pow_nonneg ht.le _
  have plain (t : RowD) (he : t.traj = legsEdgeCount u) (ha : t.alt = u.alt) :
      rowW d t ≤ C := by
    unfold rowW C labelW RowD.kappa altCost
    rw [he,ha]
    apply pow_le_pow_of_le_one ht.le (rone d)
    cases e : u.alt <;> simp only <;> omega
  have h₀ := plain r rfl rfl
  have hchange (N : ℕ) : mass ((if dir then [N] else List.range (N+1)).map
      (fun k => {r with term := .z4, rho := k})) (rowW d) ≤ 2*C := by
    rw [map]
    split
    · rw [cons,nil,add_zero]
      exact (plain {r with term := .z4, rho := N} rfl rfl).trans (by linarith)
    · rw [List.range_eq_range']
      apply range_le _ _ hc (d:=d)
      intro j
      rw [rowW]
      unfold C labelW
      rw [← pow_add]
      apply pow_le_pow_of_le_one ht.le (rone d)
      simp only [RowD.kappa,altCost,r]
      cases e : u.alt <;> simp only <;> omega
  have hc₁ (N : ℕ) : mass
      ((if dir then [] else [{r with term := .shortJ}]) ++
      ((List.range N).flatMap fun j => [{r with term := .n16A j}, {r with term := .n16E j}]))
      (rowW d) ≤ 5*C := by
    rw [append,flat,List.range_eq_range']
    refine (add_le_add (b := C) ?_ (range_le (d:=d) _ _ (C:=2*C) (by positivity) ?_)).trans
      (by linarith)
    · split
      · exact hc
      · rw [cons,nil,add_zero]
        exact plain _ rfl rfl
    · intro j
      rw [cons,cons,nil,add_zero,mul_assoc,two_mul]
      unfold C labelW
      rw [← pow_add]
      apply add_le_add <;> rw [rowW] <;> apply pow_le_pow_of_le_one ht.le (rone d) <;>
        simp only [RowD.kappa,altCost,r] <;> cases e : u.alt <;> simp only <;> omega
  have hc₂ (N : ℕ) : mass ((List.range N).map fun j => {r with term := .u4E g j})
      (rowW d) ≤ 5*C := by
    rw [map,List.range_eq_range']
    refine (range_le (d:=d) _ _ hc ?_).trans (by linarith)
    intro j
    unfold C labelW
    rw [rowW,← pow_add]
    apply pow_le_pow_of_le_one ht.le (rone d)
    simp only [RowD.kappa,altCost,r]
    cases e : u.alt <;> simp only <;> omega
  have hc₃ (n N : ℕ) : mass ({r with term := .u2lo, qry := n} ::
      ((List.range' n (N - n)).map fun j => {r with term := .u2hi j})) (rowW d) ≤ 5*C := by
    rw [cons,map]
    refine (add_le_add (plain {r with term := .u2lo, qry := n} rfl rfl) (range_le (d:=d) _ _ hc ?_)).trans (by linarith)
    intro j
    unfold C labelW
    rw [rowW,← pow_add]
    apply pow_le_pow_of_le_one ht.le (rone d)
    simp only [RowD.kappa,altCost,r]
    cases e : u.alt <;> simp only <;> omega
  rw [terms]
  rw [cons,append]
  refine (add_le_add h₀ (add_le_add (b := 5*C) ?_ (hchange _))).trans (by change _ ≤ 8*C; linarith)
  split
  · apply hc₁
  · apply hc₂
  all_goals apply hc₃

private def incW (q : Inc d) : ℝ := rowW d q.1

theorem stopped_mass (ij : Span) : mass (stopped L x w ij) incW ≤ 1 := by
  unfold stopped
  dsimp only
  split
  · rw [map]
    refine (terms_mass L x w _ _ _ _).trans ?_
    have he (i : ℕ) (s : Fin d) : labelW d (vacant i s .stop) ≤ b d := by
      rw [labelW,rate,← pow_mul]
      exact pow_le_of_le_one (pos d).le (one d) (by omega)
    linarith [he ij.1 (AH.N.RD8S.slotL (letterAt w ⟨ij.1,by assumption⟩)), small d]
  · exact zero_le_one

theorem slot_mass (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    mass (atSlot L x w wd i name s) incW ≤ b d ^ 2 := by
  have hp := pos d
  rw [atSlot]
  rw [map,flat]
  refine (mono (g := fun r => 8 * labelW d r) (fun r _ => terms_mass L x w _ _ _ r)).trans ?_
  rw [mul,flat]
  refine (mul_le_mul_of_nonneg_left (mono (g := fun r => 5 * rawW d r)
    (fun r _ => alts _ _ r)) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [mul,cons]
  have hm : rawW d (vacant i s .fore) ≤ b d ^ 6 := by
    rw [rawW,rate,← pow_mul]
    exact pow_le_pow_of_le_one hp.le (one d) (by omega)
  have hq := pow_le_pow_left₀ hp.le (small d) 4
  have hh := mul_le_mul_of_nonneg_right hq (pow_nonneg hp.le 2)
  linarith [outputs_mass x w i s,pow_nonneg hp.le 2]

/-! ## Products of menus -/



private theorem prod_nn {α : Type} {f : α → ℝ} (hp : ∀ a, 0 ≤ f a) (xs : List α) :
    0 ≤ (xs.map f).prod := by
  apply List.prod_nonneg
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact hp a

private theorem product_mass (f : α → ℝ) (hp : ∀ a, 0 ≤ f a) (xs : List (List α))
    (h : ∀ l ∈ xs, mass l f ≤ 1) :
    mass (D4.product xs) (fun l => (l.map f).prod) ≤ 1 := by
  induction xs with
  | nil => simp [D4.product]
  | cons l xs ih =>
    rw [D4.product,flat]
    refine le_trans (mono (g:=f) ?_) (h l List.mem_cons_self)
    intro a ha
    rw [map]
    simp only [List.map_cons,List.prod_cons]
    rw [mul]
    exact mul_le_of_le_one_right (hp a) (ih fun l hl => h l (List.mem_cons_of_mem _ hl))

private theorem nn (q : Inc d) : 0 ≤ incW q := pow_nonneg (rpos d).le _

private theorem side_mass (r : Replay d x.t) (u : WWord d) (R : Role) (a : Side d) :
    mass (sideMenu L x w r u R a) incW ≤ 1 := by
  rw [sideMenu]
  split
  · try dsimp only
    rw [flat]
    refine (const (b := b d ^ 2) (fun _ _ => slot_mass L x w _ _ _ _)).trans ?_
    have hp := pos d
    have aux (n : ℕ) (hn : n ≤ d+2) : (n:ℝ) * b d ^ 2 ≤ 1 := by
      rw [sq,← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (one d)).trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ (d:ℝ)+2)
          hp.le).trans ((inv d).le.trans (by norm_num)))
    apply aux
    split <;> simp
    omega
  · exact zero_le_one

private theorem terminal_mass (r : Replay d x.t) (s : Fin d) :
    mass (terminalRows L x w r s) (fun qs => (qs.map incW).prod) ≤ if D4.kind (terminal r) = .D then b d else 1 := by
  unfold terminalRows
  cases he : terminal r with
  | ob => simp [D4.kind]
  | wd u =>
    simp only [D4.kind]
    split
    · rename_i i hi
      simp only [hi,kindOf]
      simp only [map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        ite_true]
      exact (slot_mass L x w _ _ _ _).trans (pow_le_of_le_one (pos d).le (one d) (by decide))
    · rename_i a ha
      simp only [ha,kindOf,ite_false,reduceCtorEq]
      simp only [map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact side_mass L x w r u .p a
    · rename_i a c hac
      simp only [hac,kindOf,ite_false,reduceCtorEq]
      rw [flat]
      refine (mono (g:=incW) ?_).trans (side_mass L x w r u .oA a)
      intro q hq
      refine le_trans (opt (k := fun v => incW q * incW v)
        (fun v _ => mul_nonneg (nn _) (nn _)) ?_) ?_
      · intro v _ t ht
        split at ht
        · cases ht
          simp
        · contradiction
      · rw [mul]
        exact mul_le_of_le_one_right (nn _) (side_mass L x w r u .oB c)

    · rw [nil]
      change 0 ≤ if kindOf u.st = .D then b d else 1
      by_cases h : kindOf u.st = .D
      · rw [if_pos h]; exact (pos d).le
      · rw [if_neg h]; exact zero_le_one

open private Volume.row_project Volume.keep Volume.fee from CritFPTAS.CA1V2_P25_Supply

private def frameW (F : Frame d x.t) := ((D4.rows F.recd).map incW).prod

theorem frame_mass (r : Replay d x.t) : mass (frames L p x w r) (frameW x) ≤ 1 := by
  rw [frames,flat]
  refine le_trans (const (b := if D4.kind (terminal r) = .D then b d else 1) ?_) ?_
  · intro s _
    rw [flat]
    let I := skeleton p.R r s
    let T := if D4.kind (terminal r) = .D then b d else 1
    have ht : 0 ≤ T := by unfold T; split; exact (pos _).le; exact zero_le_one
    refine le_trans (mono (g := fun front => T * (front.map incW).prod) ?_) ?_
    · intro front _
      rw [map]
      simp only [frameW,Volume.row_project,List.map_append,List.prod_append]
      rw [mul,mul_comm T]
      exact mul_le_mul_of_nonneg_left (terminal_mass L x w r s) (prod_nn nn _)
    · rw [mul]
      refine mul_le_of_le_one_right ht (product_mass incW nn _ ?_)
      intro l hl
      obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hl
      exact stopped_mass ..
  · unfold slots
    split
    · rw [List.length_finRange]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        (pos d).le).trans ((inv d).le.trans (by norm_num))
    · rw [List.length_take,mul_one]
      exact_mod_cast min_le_left 1 _

theorem frames_mass (hs : List (Replay d x.t)) :
    mass (D4.product (hs.map (frames L p x w))) (fun fs => (fs.map (frameW x)).prod) ≤ 1 := by
  refine product_mass _ (fun _ => prod_nn nn _) _ ?_
  intro xs hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact frame_mass ..

private theorem frame_charge {ds : List (Declaration x.V)} {rs : List (Inc d)}
    {F G : Frame d x.t} (hw : G ∈ D4.wire x w ds rs F) (ms : List (Inc d)) :
    rate d ^ (D4.emit L x w ms G).cost ≤ frameW x F := by
  obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hl,hf,_⟩ := Volume.keep x w hv
  have e (qs : List (Inc d)) :
      (qs.map incW).prod = rate d ^ (qs.length + (qs.map Volume.fee).sum) := by
    induction qs with
    | nil => simp
    | cons a qs ih =>
      rw [List.map_cons,List.prod_cons,ih,List.length_cons,List.map_cons,List.sum_cons,
        incW,rowW,← pow_add]
      unfold Volume.fee
      congr 1
      omega
  rw [frameW,e,← hl,← hf]
  apply pow_le_pow_of_le_one (rpos d).le (rone d)
  change _ ≤ (project F.recd.base vs).base.cost L.block.toV1
  unfold IRec.cost
  simp only [project,List.length_map,List.map_map]
  change vs.length + (vs.map (RowD.kappa ∘ Prod.fst)).sum ≤ _
  omega

private theorem frame_product {ds : List (Declaration x.V)} {rs : List (Inc d)}
    {fs gs : List (Frame d x.t)} (hw : gs ∈ D4.product (fs.map (D4.wire x w ds rs)))
    (ms : List (Inc d)) :
    rate d ^ D8.zGrade (gs.map (D4.emit L x w ms)) ≤ (fs.map (frameW x)).prod := by
  induction fs generalizing gs with
  | nil =>
    simp only [List.map_nil,D4.product,List.mem_singleton] at hw
    simp [hw,D8.zGrade]
  | cons F fs ih =>
    rw [List.map_cons,D4.product] at hw
    obtain ⟨G,hG,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨gs,hgs,rfl⟩ := List.mem_map.mp hw
    simp only [D8.zGrade,List.map_cons,List.sum_cons,pow_add,List.prod_cons]
    exact mul_le_mul (frame_charge L x w hG ms) (ih hgs)
      (pow_nonneg (rpos d).le _) (prod_nn nn _)

private theorem filtered {xs : List α} {P : α → Bool} {q : ℕ} {f : α → ℝ}
    (hp : ∀ a, 0 ≤ f a) (hf : ∀ a, P a = true → rate d ^ q ≤ f a) :
    ((xs.filter P).length : ℝ) * rate d ^ q ≤ mass xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons,cons]
    split
    · rename_i h
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add (hf _ h) ih
    · exact ih.trans (le_add_of_nonneg_left (hp _))

/-- One whole family of D4 menus, conditional only on its list of
restricted histories. No distinctness assumption is made on the list. -/
theorem active_bound (U : Finset x.V) (q : ℕ) (hs : List (Replay d x.t)) :
    ((active L p x w (test L p x w U q) hs).length : ℝ) ≤ (base d ^ 16)^q := by
  have h : (rate d)^q = ((base d ^ 16)^q)⁻¹ := by simp [rate,b]
  have hp := pow_pos (rpos d) q
  rw [h] at hp
  rw [← inv_mul_le_one₀ (inv_pos.mp hp),mul_comm,← h]
  refine le_trans (filtered (f := fun fs => (fs.map (frameW x)).prod)
    (fun _ => prod_nn (fun F => prod_nn nn _) _) ?_) (frames_mass L p x w hs)
  intro fs he
  obtain ⟨c,hw,hc⟩ := List.any_eq_true.mp he
  simp only [test,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    exact (pow_le_pow_of_le_one (rpos d).le (rone d) hc.1.1.2.1).trans
      (frame_product L x w hgs (matrix gs))
  · contradiction

end CritFPTAS.CA1V2J.P25.Menu
end
