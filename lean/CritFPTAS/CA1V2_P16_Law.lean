import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P14
import CritFPTAS.SCB25Final
import CritFPTAS.SCStaticN_y3

/-!
# CA-1 v2, P16. The generating law with permanent departures fixed

The resampling preserves the live support, exterior weight and mass.
For a P interval disjoint from the permanent sites, its conditional
expectation at this law is the window sum of P14.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

section Paths
variable (P : DirectedProblem V d) {w w' : Word d t}

def Same (w w' : Word d t) : Prop :=
  (∀ j, slotL (w j) = slotL (w' j)) ∧
  ∀ j : Fin t, (Fin.rev j).val ∈ permBare P w → w j = w' j

lemma perm_eq (hs : ∀ j, slotL (w j) = slotL (w' j)) : permBare P w = permBare P w' := by
  have hv : bareVtx P w = bareVtx P w' := by
    funext s
    unfold bareVtx
    split
    · rename_i h
      rw [bareRun_slots P (wordPref w s h) (wordPref w' s h) (fun i => hs _)]
    · rfl
  unfold permBare missBare
  rw [hv]

lemma same_symm (h : Same P w w') : Same P w' w := by
  refine ⟨fun j => (h.1 j).symm, fun j hj => (h.2 j ?_).symm⟩
  rwa [perm_eq P h.1]

/-- An extra deletion in the unvisited suffix would give a chord,
hence a permanent site (words.md:15, Process.lean:55). -/
lemma live_of_same (h : Same P w w') (hw : P.live w) : P.live w' := by
  have cur (k : ℕ) (hk : k ≤ t) (st : WalkState V)
      (hs : P.run (wordPref w k hk) = some st) : bareVtx P w k = st.cur := by
    obtain ⟨b,hb,hc,_⟩ := P.live_bare _ st hs
    unfold bareVtx
    rw [dif_pos hk, hb]
    exact hc
  have step (k : ℕ) (hk : k ≤ t) (st : WalkState V)
      (hs : P.run (wordPref w k hk) = some st) :
      ∃ r, P.run (wordPref w' k hk) = some r ∧ r.cur = st.cur ∧ r.pred = st.pred ∧
        ∀ i, k < i → i ≤ t → bareVtx P w i ∈ st.R → bareVtx P w i ∈ r.R := by
    induction k generalizing st with
    | zero =>
      rw [wordPref_zero, P.run_root, Option.some.injEq] at hs
      subst st
      rw [wordPref_zero]
      exact ⟨_,P.run_root,rfl,rfl,fun _ _ _ hi => hi⟩
    | succ k ih =>
      have hs' := hs
      rw [wordPref_succ, P.run_ext] at hs'
      obtain ⟨s,hs₀,hs₁⟩ := Option.bind_eq_some_iff.mp hs'
      obtain ⟨u,hu,huR,rfl⟩ := P.step_eq_some hs₁
      obtain ⟨r,hr,hc,hp,hrR⟩ := ih (by omega) s hs₀
      have hnew : bareVtx P w (k+1) = u := cur _ _ _ hs
      have huR' : u ∈ r.R := by
        rw [← hnew]
        exact hrR _ (by omega) hk (hnew.symm ▸ huR)
      let a : Fin t := ⟨k,hk⟩
      have hu' : P.slots r.cur r.pred (slotL (letterAt w' a)) = some u := by
        rw [hc,hp, show slotL (letterAt w' a) = slotL (letterAt w a) from
          (h.1 (Fin.rev a)).symm]
        exact hu
      refine ⟨⟨(r.R.erase r.cur) \ P.earlier r (letterAt w' a).1 (letterAt w' a).2,
          u,some r.cur⟩,?_,rfl,congrArg some hc,?_⟩
      · rw [wordPref_succ,P.run_ext,hr]
        change P.step r (letterAt w' a) = _
        unfold DirectedProblem.step
        unfold slotL at hu'
        rw [hu']
        simp [huR']
      intro i hi hit hv
      obtain ⟨hv,he⟩ := mem_sdiff.mp hv
      obtain ⟨hne,hm⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hc.symm ▸ hne,hrR i (by omega) hit hm⟩,?_⟩
      intro he'
      obtain ⟨j,hj,hslot⟩ := P.mem_earlier.mp he'
      rw [hc,hp] at hslot
      have hadj : P.GS.Adj (bareVtx P w k) (bareVtx P w i) := by
        rw [cur k _ s hs₀]
        have hinv := P.run_inv _ s hs₀
        exact ⟨(P.slot_adj _ _ _ _ hslot).1,hinv.sub hinv.cur_mem,hinv.sub hm⟩
      have hperm : k ∈ permBare P w :=
        mem_permBare_of_ident P w (by omega) hit
          ⟨by omega,Or.inl ⟨Or.inl (by omega),hadj⟩⟩
      have hlet : letterAt w a = letterAt w' a :=
        h.2 (Fin.rev a) (by rw [Fin.rev_rev]; exact hperm)
      apply he
      change bareVtx P w i ∈ P.earlier s (letterAt w a).1 (letterAt w a).2
      rw [hlet]
      exact P.mem_earlier.mpr ⟨j,hj,hslot⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨r,hr,_⟩ := step t le_rfl s (by rwa [wordPref_self])
  rw [wordPref_self] at hr
  exact Option.isSome_iff_exists.mpr ⟨r,hr⟩

lemma exterior_eq (h : Same P w w') (hw : P.live w)
    (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) :
    SC.KID.extFull P Dp rb bexp n T t w = SC.KID.extFull P Dp rb bexp n T t w' := by
  have hw' := live_of_same P h hw
  unfold SC.KID.extFull
  rw [maskV_eq_maskBare_of_live _ _ _ _ hw,maskV_eq_maskBare_of_live _ _ _ _ hw',
    maskBare_slots P n T w w' h.1,SCStatic.Y3.dampU_eq_bareU _ _ _ _ _ hw,
    SCStatic.Y3.dampU_eq_bareU _ _ _ _ _ hw',
    SCStatic.Y3.bareU_congr P Dp rb bexp (show SCStatic.Y3.chosenSeq w =
      SCStatic.Y3.chosenSeq w' from funext h.1)]

end Paths

abbrev Pair (d m : ℕ) := Letter d × Fin m
abbrev Draw (d m t : ℕ) := Fin t → Pair d m

section Law
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

/-- Conditional order at a fixed chosen slot (ahm2bN_rd8_S.lean:146–165). -/
def orderLaw (j : Fin t) (l : Letter d) : ℝ :=
  if (Fin.rev j).val ∈ permBare P w then if l = w j then 1 else 0
  else if slotL l = slotL (w j) then (d : ℝ) * mass d 1 else 0

def move (w' : Word d t) := ∏ j, orderLaw P w j (w' j)

def law (j : Fin t) (e : Pair d m) :=
  orderLaw P w j e.1 * Q.post (e.1.2 : ℕ) e.2

lemma order_nonneg (j : Fin t) (l : Letter d) : 0 ≤ orderLaw P w j l := by
  unfold orderLaw mass
  split_ifs <;> positivity

lemma law_nonneg (j : Fin t) (e : Pair d m) : 0 ≤ law P Q w j e :=
  mul_nonneg (order_nonneg P w j e.1) (Q.post_nonneg _ _)

lemma order_sum (hd : 2 ≤ d) (j : Fin t) : ∑ l, orderLaw P w j l = 1 := by
  by_cases h : (Fin.rev j).val ∈ permBare P w
  · simp only [orderLaw,h,↓reduceIte]; simp
  have he (l : Letter d) : orderLaw P w j l =
      (d : ℝ) * mass d 1 * (if slotL l = slotL (w j) then 1 else 0) := by
    simp only [orderLaw,h,↓reduceIte]; simp
  simp_rw [he]
  rw [← Finset.mul_sum,card_slot]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  unfold mass
  push_cast
  field_simp

lemma move_sum (hd : 2 ≤ d) : ∑ w', move P w w' = 1 := by
  unfold move
  rw [← Fintype.prod_sum (orderLaw P w)]
  exact prod_eq_one fun j _ => order_sum P w hd j

lemma law_sum (hd : 2 ≤ d) (j : Fin t) : ∑ e, law P Q w j e = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (order_sum P w hd j)
  refine sum_congr rfl fun l _ => ?_
  unfold law
  dsimp only
  rw [← Finset.mul_sum, Q.post_sum (by omega) (by have := l.2.isLt; omega), mul_one]

lemma law_free (j : Fin t) (hj : (Fin.rev j).val ∉ permBare P w) :
    law P Q w j = piS Q (fun _ : Fin 1 => slotL (w j)) 0 := by
  funext e
  unfold law orderLaw piS
  rw [if_neg hj,genLaw_eq_post]
  split <;> simp [mul_assoc]

lemma same_of_move {w' : Word d t} (hne : move P w w' ≠ 0) : Same P w w' := by
  have hn (j : Fin t) : orderLaw P w j (w' j) ≠ 0 :=
    fun h => hne (prod_eq_zero (mem_univ j) h)
  have hf (j : Fin t) (hj : (Fin.rev j).val ∈ permBare P w) : w j = w' j := by
    by_contra h
    exact hn j (by simp only [orderLaw,hj,Ne.symm h,↓reduceIte])
  refine ⟨fun j => ?_,hf⟩
  by_cases hj : (Fin.rev j).val ∈ permBare P w
  · rw [hf j hj]
  by_contra h
  exact hn j (by simp only [orderLaw,hj,Ne.symm h,↓reduceIte])

lemma move_symm (w' : Word d t) : move P w w' = move P w' w := by
  by_cases hs : ∀ j, slotL (w j) = slotL (w' j)
  · refine prod_congr rfl fun j _ => ?_
    simp only [orderLaw,perm_eq P hs,hs j,show w j = w' j ↔ w' j = w j from eq_comm]
  have h₁ : move P w w' = 0 := by
    by_contra h
    exact hs (same_of_move P w h).1
  have h₂ : move P w' w = 0 := by
    by_contra h
    exact hs (same_symm P (same_of_move P w' h)).1
  rw [h₁,h₂]

def prob (e : Draw d m t) := ∏ j, law P Q w j (e j)

lemma prob_nonneg (e : Draw d m t) : 0 ≤ prob P Q w e :=
  prod_nonneg fun j _ => law_nonneg P Q w j (e j)

lemma disintegrate (F : Word d t → (Fin t → Fin m) → ℝ) :
    (∑ e, prob P Q w e * F (fun j => (e j).1) (fun j => (e j).2)) =
    ∑ w', move P w w' * ∑ ρ, postW Q w' ρ * F w' ρ := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun e => ?_
  unfold prob law
  rw [prod_mul_distrib]
  rfl

/-- Support is on exactly the same raw letters at the permanent
departures, also when some posterior weights vanish. -/
lemma supported {e : Draw d m t} (he : prob P Q w e ≠ 0) :
    Same P w (fun j => (e j).1) := by
  refine same_of_move P w ?_
  unfold prob law at he
  rw [prod_mul_distrib] at he
  exact left_ne_zero_of_mul he

end Law



section Windows
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t) (W : Finset ℕ)

def drawWord (e : Draw d m t) : Word d t := fun j => (e j).1
def drawNodes (e : Draw d m t) : Fin t → Fin m := fun j => (e j).2

def outside (e f : Draw d m t) : Prop :=
  ∀ j, (Fin.rev j).val ∉ W → f j = e j

def refreshWt (e : Draw d m t) (j : Fin t) (a : Pair d m) : ℝ :=
  if (Fin.rev j).val ∈ W then law P Q w j a else if a = e j then 1 else 0

def kernel (e f : Draw d m t) := ∏ j, refreshWt P Q w W e j (f j)

lemma fixed_outside {e f : Draw d m t} (h : kernel P Q w W e f ≠ 0) :
    outside W e f := by
  intro j hj
  by_contra hne
  exact h (prod_eq_zero (mem_univ j) (by rw [refreshWt,if_neg hj,if_neg hne]))

lemma balance (e f : Draw d m t) :
    prob P Q w e * kernel P Q w W e f = prob P Q w f * kernel P Q w W f e := by
  unfold prob kernel
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : (Fin.rev j).val ∈ W
  · simp only [refreshWt,hj,if_true,mul_comm]
  by_cases he : e j = f j
  · simp only [refreshWt,hj,if_false,he]
  simp only [refreshWt,hj,he,Ne.symm he,if_false,mul_zero]

lemma kernel_sum (hd : 2 ≤ d) (e : Draw d m t) : ∑ f, kernel P Q w W e f = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (refreshWt P Q w W e)]
  refine prod_eq_one fun j _ => ?_
  by_cases hj : (Fin.rev j).val ∈ W
  · simpa only [refreshWt,hj,if_true] using law_sum P Q w hd j
  simp only [refreshWt,if_neg hj]
  simp

open Classical in
/-- P14 uses chronological windows and keeps the entire draw off
the window. Inside it the product is at the selected slot. -/
lemma kernel_window (hw : Disjoint W (permBare P w)) {e : Draw d m t}
    (he : prob P Q w e ≠ 0) (f : Draw d m t) :
    (kernel P Q w W e f : ℂ) =
      if (∀ i, slotChron (drawWord e) i = slotChron (drawWord f) i) ∧
          (∀ k : Fin t, k.val ∉ W → letterAt (drawWord e) k = letterAt (drawWord f) k ∧
            drawNodes e (Fin.rev k) = drawNodes f (Fin.rev k))
      then ((∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ W),
        (d : ℝ) * genLaw Q (letterAt (drawWord f) k) (drawNodes f (Fin.rev k)) : ℝ) : ℂ)
      else 0 := by
  have hs (j : Fin t) : slotL (w j) = slotL (drawWord e j) := (supported P Q w he).1 j
  have ht (j : Fin t) (hj : (Fin.rev j).val ∈ W) :
      refreshWt P Q w W e j (f j) =
        if slotL (drawWord f j) = slotL (drawWord e j)
        then d * genLaw Q (drawWord f j) (drawNodes f j) else 0 := by
    rw [refreshWt,if_pos hj,law_free P Q w j (disjoint_left.mp hw hj),hs]
    rfl
  split
  · rename_i h
    apply congrArg Complex.ofReal
    unfold kernel
    rw [← Equiv.prod_comp Fin.revPerm,prod_filter]
    refine prod_congr rfl fun k _ => ?_
    change refreshWt P Q w W e (Fin.rev k) (f (Fin.rev k)) = _
    by_cases hk : k.val ∈ W
    · rw [ht _ (by simpa using hk),if_pos (((slotChron_eq_iff _ _).mp h.1 _).symm),if_pos hk]
      rfl
    · have hf : e (Fin.rev k) = f (Fin.rev k) := Prod.ext (h.2 k hk).1 (h.2 k hk).2
      simp [refreshWt,hk,hf]
  · rename_i h
    suffices kernel P Q w W e f = 0 by rw [this,Complex.ofReal_zero]
    by_contra hn
    have hout := fixed_outside P Q w W hn
    refine h ⟨(slotChron_eq_iff _ _).mpr ?_,fun k hk => ?_⟩
    · intro j
      by_cases hj : (Fin.rev j).val ∈ W
      · by_contra hdiff
        exact hn (prod_eq_zero (mem_univ j) ((ht j hj).trans (if_neg (Ne.symm hdiff))))
      · simp [drawWord,hout j hj]
    · exact Prod.mk.inj (hout (Fin.rev k) (by simpa using hk)).symm

/-- A factor outside a window may be pulled out of the centered
average. This also allows indicators fixing every permanent priority. -/
lemma window_zero (hd : 2 ≤ d) (F : Draw d m t → RPol) (G : Draw d m t → ℂ)
    (hout : ∀ e f, outside W e f → G e = G f)
    (hz : ∀ e, prob P Q w e ≠ 0 → ∑ f, (kernel P Q w W e f : ℂ) • F f = 0) :
    ∑ e, ((prob P Q w e : ℂ) * G e) • F e = 0 := by
  calc
    _ = ∑ f, ∑ e, (kernel P Q w W f e : ℂ) • (((prob P Q w f : ℂ) * G f) • F f) := by
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_smul,← Complex.ofReal_sum,kernel_sum P Q w W hd,Complex.ofReal_one,one_smul]
    _ = ∑ e, ((prob P Q w e : ℂ) * G e) • ∑ f, (kernel P Q w W e f : ℂ) • F f := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [Finset.smul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [smul_smul,smul_smul]
      have hbal := congrArg Complex.ofReal (balance P Q w W e f)
      rw [Complex.ofReal_mul,Complex.ofReal_mul] at hbal
      rw [mul_left_comm, mul_assoc (prob P Q w e : ℂ), mul_comm (G e) _,
        ← mul_assoc,← mul_assoc,← hbal]
      by_cases hk : kernel P Q w W e f = 0
      · simp [hk]
      rw [hout e f (fixed_outside P Q w W hk)]
    _ = 0 := sum_eq_zero fun e _ => by
      by_cases he : prob P Q w e = 0
      · simp [he]
      rw [hz e he,smul_zero]

end Windows

section Whole
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Center the installed P coefficient under the joint law whenever
its window misses permanent sites. This statement concerns the D9
coefficient. The signed D8 expansion still requires its own identity. -/
theorem whole_center (hx : OK (L₀).K ε p x) (n : Name L₀ p x) (hn : kind L₀ p x n = NKind.P)
    (η : Ω L₀ p x) (w : Word d x.t) (hw : Disjoint (iv L₀ p x n).times (permBare x.P w))
    (G : Draw d m x.t → ℂ) (hg : ∀ e f, outside (iv L₀ p x n).times e f → G e = G f) :
    ∑ e, ((prob x.P Q w e : ℂ) * G e) • coef Q L₀ p x (drawWord e) (drawNodes e) η n = 0 := by
  refine window_zero x.P Q w (iv L₀ p x n).times hd
    (fun e => coef Q L₀ p x (drawWord e) (drawNodes e) η n) G hg ?_
  intro e he
  have hz := out.pcent_proof hd Q ε h p x hx n (iv L₀ p x n) rfl hn (drawWord e) (drawNodes e) η
  rw [← Fintype.sum_prod_type'] at hz
  refine Eq.trans (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ ?_) hz
  intro f
  rw [kernel_window x.P Q w _ hw he]
  rfl

end Whole
end CritFPTAS.CA1V2J.P16
end
