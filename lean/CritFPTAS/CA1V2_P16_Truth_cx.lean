import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16
import CritFPTAS.CA1V2_P16_Priority

/-!
# P16. Evaluate the signed posterior before pricing stopped words

This file uses the installed D8 placements and P8 analytic identity.
The weights in a placement can have arbitrarily many owners at each
time. The posterior takes a single expectation of their product.
The remaining estimate is on the resulting signed sum.

* `live_eq` and `square_eq` evaluate the actual KBD expression.
* `energy_eq` computes its conditional two-copy estimate using one
  fixed list of placement indices and two independent posterior draws.
* `energy_support` decomposes this energy into nonnegative squared
  norms on order supports. `charge_perm` discards pinned coordinates.
* `kbdGoal_of_aggregate` and `kbdGoal_of_log` reduce P16 to
  `AggregateInterior` and `LogInterior`, respectively. Both estimates
  are open. The forecast, the D7 law and the B26 price stay unchanged.
* `kbdGoal_iff_reveal` uses integrated placement coefficients and
  exact support increments. This test is necessary and sufficient.
* `Signs.deletions` computes the exact mean square with one normalized
  random sign per site. Its empty deletion gives the original square.
* `matched_square` evaluates the change in the actual resampled square
  for any list of matched pairs sharing one free terminal.

For the binary stop test, the terminal row uses the x variable. At
rank zero the two choices of centering cancel even with all preceding
U4 corrections and all cost powers present. At rank one the sum is
one third times the common stripped value. `Match.free_square`
computes the second moment of this pair across resampled orders.
After the full hidden average, the diagonal multiplier is 1/18.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Truth
open Finset MeasureTheory AH AH.N.RD8S SCB25 ReadoutAsm CA2 ReplayScale
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

variable {d m t : ℕ}

section Posterior
variable (Q : Quadrature d m) (L : Plan d) (p : Par)

def atLetter (b : Letter d) (ys : List (Label d)) : ℝ :=
  ∑ l, Q.post b.2.val l * (ys.map (evalLabel Q (b,l))).prod

def factor (w : Word d t) (c : List (Part d t)) : ℝ :=
  ∏ j, atLetter Q (w j) (owners L p c j.rev)

/-- This is the posterior, as opposed to the generating law used to
center the rows in D9. The reversal is the one in D3.draw. -/
theorem factor_eq (w : Word d t) (c : List (Part d t)) :
    factor Q L p w c = ∑ ρ, postW Q w ρ * weights Q L p c (D3.draw w ρ) := by
  unfold factor atLetter
  rw [Fintype.prod_sum (fun j l => Q.post (w j).2.val l *
    ((owners L p c j.rev).map (evalLabel Q (w j,l))).prod)]
  refine sum_congr rfl fun ρ _ => ?_
  rw [prod_mul_distrib,at_owners]
  refine congrArg (postW Q w ρ * ·) ?_
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  simp only [D3.draw,letterAt,Fin.revPerm_apply,Fin.rev_rev]

variable (x : Instc d) (w : Word d x.t) (η : Ω L p x) (u : U3) (z v : ℂ)

def value (c : List (Part d x.t)) : ℂ :=
  (factor Q L p w c : ℂ) * (c.map fun I => stripped L p x w η I u z v).prod

theorem value_eq (c : List (Part d x.t)) :
    value Q L p x w η u z v c =
      ∑ ρ, (postW Q w ρ : ℂ) * (c.map fun I => full Q L p x w ρ η I u z v).prod := by
  simp only [value,factor_eq,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,
    list_factor,mul_assoc]

def total (cs : List (List (Part d x.t))) : ℂ :=
  (cs.map (value Q L p x w η u z v)).sum

lemma total_append (cs ds : List (List (Part d x.t))) :
    total Q L p x w η u z v (cs ++ ds) =
      total Q L p x w η u z v cs + total Q L p x w η u z v ds := by
  simp [total]

theorem total_eq (cs : List (List (Part d x.t))) :
    total Q L p x w η u z v cs =
      ∑ ρ, (postW Q w ρ : ℂ) *
        (cs.map fun c => (c.map fun I => full Q L p x w ρ η I u z v).prod).sum := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    change value Q L p x w η u z v c + total Q L p x w η u z v cs = _
    rw [value_eq,ih,← sum_add_distrib]
    simp only [List.map_cons,List.sum_cons,mul_add]

theorem shadow_eq :
    total Q L p x w η u z v (D8.placements L p x w) =
      ∑ ρ, (postW Q w ρ : ℂ) * shadow Q L p x w ρ η u z v :=
  total_eq ..

end Posterior

section Binary
variable (Q : Quadrature 2 m)

def rowX : D2.Row 2 := fun _ => (false,some false)

lemma x_active : (D2.labels rowX).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma priority_X (e : Letter 2 × Fin m) : D2.priority Q rowX e = Q.node e.2 - p0 2 := by
  simp [D2.priority,rowX,D2.axisLabels]

/-- Exact posterior moment of the unsplit priority, at either rank. -/
theorem x_moment (b : Letter 2) :
    ∑ l, Q.post b.2.val l * D2.priority Q rowX (b,l) = (b.2.val : ℝ) / 3 := by
  have h₀ := Q.exact 0 (by decide)
  have h₁ := Q.exact 1 (by decide)
  have h₂ := Q.exact 2 (by decide)
  norm_num at h₀ h₁ h₂
  have hr : b.2.val = 0 ∨ b.2.val = 1 := by omega
  rcases hr with hr|hr
  · calc
      _ = ∑ l, (8/3 * (Q.mass l * Q.node l) - 2 * (Q.mass l * Q.node l ^ 2)
          - 2/3 * Q.mass l) := by
          refine sum_congr rfl fun l _ => ?_
          norm_num [priority_X,Quadrature.post,hr,p0]
          ring
      _ = _ := by rw [hr,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]; norm_num; linarith
  · calc
      _ = ∑ l, (2 * (Q.mass l * Q.node l ^ 2) - 2/3 * (Q.mass l * Q.node l)) := by
          refine sum_congr rfl fun l _ => ?_
          norm_num [priority_X,Quadrature.post,hr,p0]
          ring
      _ = _ := by rw [hr,sum_sub_distrib,← mul_sum,← mul_sum]; norm_num; linarith

lemma atLetter_empty (b : Letter 2) : atLetter Q b [] = 1 := by
  simp only [atLetter,List.map_nil,List.prod_nil,mul_one]
  exact Q.post_sum (by decide) (by omega)

lemma atLetter_plain (b : Letter 2) :
    atLetter Q b [(false,rowX)] = D9.meanFactor Q rowX := by
  simp only [atLetter,List.map_singleton,List.prod_singleton,evalLabel,Bool.false_eq_true,if_false,
    ← sum_mul,Q.post_sum (by decide : 1 ≤ 2) (by omega : b.2.val ≤ 2 - 1),one_mul]

theorem atLetter_pair (b : Letter 2) :
    atLetter Q b [(true,rowX)] + atLetter Q b [(false,rowX)] = (b.2.val : ℝ) / 3 := by
  rw [← x_moment Q b,atLetter,atLetter,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [List.map_singleton,List.prod_singleton,evalLabel,Bool.false_eq_true,if_false,
    if_true,D9.residual,D9.meanFactor,if_pos x_active,dif_pos (by decide : 0 < 2)]
  rw [P3.mean_slot Q rowX (slotL b) ⟨0,by decide⟩]
  ring

variable (L : Plan 2) (p : Par) (w : Word 2 t)

def ownerAt (c : List (Part 2 t)) (i : Fin t) (b : Bool) : Prop :=
  ∀ j, owners L p c j = if j = i then [(b,rowX)] else []

theorem factor_one (c : List (Part 2 t)) (i : Fin t) (b : Bool)
    (hc : ownerAt L p c i b) :
    factor Q L p w c = atLetter Q (letterAt w i) [(b,rowX)] := by
  unfold factor
  rw [prod_eq_single i.rev]
  · rw [Fin.rev_rev,hc,if_pos rfl]; rfl
  · intro j _ hj
    have hn : j.rev ≠ i := fun he => hj (by rw [← he, Fin.rev_rev])
    rw [hc,if_neg hn,atLetter_empty]
  · simp

end Binary

section Pair
open SC.Phi SC.Words

variable (L : Plan 2) (p : Par) (x : Instc 2) (w : Word 2 x.t)
  (η : Ω L p x) (I J : Part 2 x.t)

/-- The binary relabelling has no effect on the physical spin
arguments. This uses only the number of side slots. -/
theorem physical_eq (s s' : Source 2 x.t) (β : D3.Beta 2 x.t) (σ : Finset x.V) :
    D3.physical x w s β σ = D3.physical x w s' β σ := by
  have he (i : Fin x.t) (j : Fin (2-1)) : β i j = j := by apply Fin.ext; omega
  simp only [D3.physical, he, ite_self]

/-- Conditions on the D4 tapes, with no assumptions on analytic values. -/
structure Match (i : Fin x.t) : Prop where
  marked : ownerAt L p [I] i true
  plain : ownerAt L p [J] i false
  recd : I.recd = J.recd
  intrinsic : I.intrinsic = J.intrinsic
  cost : I.cost = J.cost
  work : I.hist.work = J.hist.work
  fixed : I.hist.fixed = J.hist.fixed
  steps : I.hist.steps = J.hist.steps
  init : (D2.beginReplay L.block.g p.R (D4.blockers I.hist) I.hist.src).work =
    (D2.beginReplay L.block.g p.R (D4.blockers J.hist) J.hist.src).work
  initial : I.hist.src.initial = J.hist.src.initial
  transition : I.hist.src.transition = J.hist.src.transition
  branch : I.hist.src.branch = J.hist.src.branch
  sides : I.hist.src.sides = J.hist.src.sides

variable {L p x I J} {i : Fin x.t}

lemma Match.layer (h : Match L p x I J i) :
    D9.layer L p I.hist = D9.layer L p J.hist := by
  have ht : D9.spinTable I.hist.src = D9.spinTable J.hist.src := by
    funext a xs ys σ
    simp only [D9.spinTable,D9.sideProduct,D3.armWeight,D2.row,h.initial,h.transition,
      h.sides,h.branch]
  simp only [D9.layer,h.init,h.steps,h.fixed,ht]

lemma Match.replay (h : Match L p x I J i) :
    D9.replay L p x w η false I = D9.replay L p x w η false J := by
  have he (β : D3.Beta 2 x.t) (s : Source 2 x.t) (a : SC.Phi.Side 2) :
      D8.imageSlot x w s β a = D8.imageSlot x w J.hist.src β a := by
    have hb (j : Fin x.t) : β j a.lab = a.lab := by apply Fin.ext; omega
    simp only [D8.imageSlot,hb,ite_self]
  unfold D9.replay
  rw [h.layer]
  cases D9.layer L p J.hist with
  | none => rfl
  | some l =>
    have hi (β : D3.Beta 2 x.t) :
        D8.imageSlot x w I.hist.src β = D8.imageSlot x w J.hist.src β :=
      funext (he β _)
    simp only [h.recd,D8.resolved,D8.sides,D4.terminal,D9.evaluate,h.work,hi,
      physical_eq x w I.hist.src J.hist.src]
    rfl

theorem Match.stripped_eq (h : Match L p x I J i) (u : U3) (z v : ℂ) :
    stripped L p x w η I u z v = stripped L p x w η J u z v := by
  have hc : D8.coverFactor L p x w η I = D8.coverFactor L p x w η J := by
    unfold D8.coverFactor tags D4.tagSets D4.declarations D4.terminal
    rw [h.recd,h.work,h.fixed]
  have he : D8.emit L p x w η I = D8.emit L p x w η J := by
    unfold D8.emit emissions
    rw [h.recd]
  rw [stripped,stripped,h.intrinsic,h.cost,hc,he,h.recd,h.replay w η]

variable (Q : Quadrature 2 m)

theorem Match.sum (h : Match L p x I J i) (u : U3) (z v : ℂ) :
    value Q L p x w η u z v [I] + value Q L p x w η u z v [J] =
      ((((letterAt w i).2.val : ℝ) / 3 : ℝ) : ℂ) * stripped L p x w η J u z v := by
  simp only [value,List.map_singleton,List.prod_singleton,h.stripped_eq w η,
    factor_one Q L p w _ _ _ h.marked,factor_one Q L p w _ _ _ h.plain]
  rw [← add_mul,← Complex.ofReal_add,atLetter_pair]

theorem Match.cancel (h : Match L p x I J i) (hr : (letterAt w i).2.val = 0)
    (u : U3) (z v : ℂ) :
    value Q L p x w η u z v [I] + value Q L p x w η u z v [J] = 0 := by
  rw [h.sum w η Q,hr]
  simp

/-- With two distinct occurrences in the actual list, deleting exactly
these two copies preserves the signed posterior. -/
theorem Match.erase (h : Match L p x I J i) (hr : (letterAt w i).2.val = 0)
    (u : U3) (z v : ℂ)
    (hi : [I] ∈ D8.placements L p x w) (hj : [J] ∈ D8.placements L p x w) :
    ∃ cs, (D8.placements L p x w).Perm ([I] :: [J] :: cs) ∧
      ∀ y : Ω L p x, total Q L p x w y u z v (D8.placements L p x w) =
        total Q L p x w y u z v cs := by
  have hne : [J] ≠ [I] := by
    intro e
    have hp := h.plain i
    rw [e,h.marked i] at hp
    simp at hp
  obtain ⟨as,bs,hab⟩ := List.append_of_mem hi
  have hj' : [J] ∈ as ++ bs := by
    rw [hab] at hj
    simpa [hne] using hj
  obtain ⟨ds,es,hde⟩ := List.append_of_mem hj'
  have hp : (D8.placements L p x w).Perm ([I] :: [J] :: (ds ++ es)) := by
    rw [hab]
    apply (List.perm_middle).trans
    rw [hde]
    exact List.Perm.cons _ List.perm_middle
  refine ⟨ds ++ es,hp,fun y => ?_⟩
  rw [total,(hp.map _).sum_eq,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    ← add_assoc,h.cancel w y Q hr,zero_add]
  rfl

end Pair

section Resample
variable {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (w : Word d t)

lemma move_one (hd : 2 ≤ d) (j : Fin t) (f : Letter d → ℝ) :
    ∑ w', move P w w' * f (w' j) = ∑ b, orderLaw P w j b * f b := by
  let g (k : Fin t) (b : Letter d) := orderLaw P w k b * (if k = j then f b else 1)
  calc
    _ = ∑ w' : Word d t, ∏ k, g k (w' k) := by
      refine sum_congr rfl fun w' _ => ?_
      unfold g
      rw [prod_mul_distrib]
      simp [move]
    _ = _ := by
      rw [← Fintype.prod_sum g,prod_eq_single j]
      · simp [g]
      · exact fun k _ hk => by simp [g,hk,order_sum P w hd]
      · simp

lemma free_centered (Q : Quadrature d m) (j : Fin t) (hj : j.rev.val ∉ permBare P w)
    (r : D2.Row d) :
    ∑ b, orderLaw P w j b * atLetter Q b [(true,r)] = 0 := by
  have he := D9.residual_mean Q r (slotL (w j))
  rw [← law_free P Q w j hj,Fintype.sum_prod_type] at he
  simpa only [atLetter,List.map_singleton,List.prod_singleton,evalLabel,if_true,law,
    Finset.mul_sum,mul_assoc] using he

end Resample

section TwinSquare
variable (L : Plan 2) (p : Par) (x : Instc 2) (w : Word 2 x.t) (η : Ω L p x)
  {I J : Part 2 x.t} {i : Fin x.t} (Q : Quadrature 2 m)

lemma rank_square {i : Fin x.t} (hi : i.val ∉ permBare x.P w) :
    ∑ w', move x.P w w' * (((w' i.rev).2.val : ℝ) / 3) ^ 2 =
      D9.meanFactor Q rowX / 3 := by
  let f (b : Letter 2) := ((b.2.val : ℝ) / 3) ^ 2
  have he (b : Letter 2) :
      f b = (atLetter Q b [(true,rowX)] + D9.meanFactor Q rowX) / 3 := by
    rw [← atLetter_plain Q b,atLetter_pair]
    rcases (show b.2.val = 0 ∨ b.2.val = 1 by omega) with hr | hr <;> norm_num [f,hr]
  have hf : ∑ w', move x.P w w' * f (w' i.rev) = D9.meanFactor Q rowX / 3 := by
    rw [move_one x.P w le_rfl]
    simp_rw [he,← mul_div_assoc,mul_add]
    rw [← Finset.sum_div,sum_add_distrib,free_centered x.P w Q i.rev (by rwa [Fin.rev_rev]),
      ← Finset.sum_mul,order_sum x.P w le_rfl,zero_add,one_mul]
  exact hf

/-- At a free terminal the two-copy average recovers a nonzero
diagonal. This formula applies even to an underlying word where
the posterior of the pair itself vanishes. -/
theorem Match.free_square (h : Match L p x I J i) (hi : i.val ∉ permBare x.P w)
    (u : U3) (z v : ℂ) :
    ∑ w', move x.P w w' *
        ‖value Q L p x w' η u z v [I] + value Q L p x w' η u z v [J]‖ ^ 2 =
      D9.meanFactor Q rowX / 3 * ‖stripped L p x w η J u z v‖ ^ 2 := by
  have hf := rank_square x w Q hi
  rw [← hf,Finset.sum_mul]
  refine sum_congr rfl fun w' _ => ?_
  by_cases hm : move x.P w w' = 0
  · simp [hm]
  rw [h.sum w' η Q,Slots.stripped L p x (same_of_move x.P w hm).1 η,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
  rfl

end TwinSquare

section Installed
open SC.Phi SCProb

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t
local notation "μ₀" => (D7.sampleLaw L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "M₀" => (make hd Q ε h p x)

variable (u : U3) (z v : ℂ)

def signed (w : Word d x.t) (η : Ω L₀ p x) :=
  total Q L₀ p x w η u z v (D8.placements L₀ p x w)

lemma signed_bm (w : Word d x.t) : P8.BM (signed hd Q ε h p x u z v w) := by
  unfold signed
  simp_rw [shadow_eq]
  exact P8.BM.sum _ fun ρ _ =>
    (P8.BM.const _).mul (shadow_bm hd Q ε h p x w ρ u z v)

def mean (w : Word d x.t) :=
  ∫ η, signed hd Q ε h p x u z v w η ∂μ L₀ p x

/-- The posterior in KBDBody with the exterior factor retained. -/
theorem live_eq (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (w : Word d x.t) (hw : x.P.live w) :
    ∑ ρ, (postW Q w ρ : ℂ) * (M₀).kit.model.base.phiAt w ρ u z v =
      (E₀ w : ℂ) * mean hd Q ε h p x u z v w := by
  have := CA1V2J.prob L₀ p x
  unfold mean signed
  simp_rw [shadow_eq]
  rw [integral_finsetSum _ (fun ρ _ =>
    (shadow_bm hd Q ε h p x w ρ u z v).integrable.const_mul _),Finset.mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [integral_const_mul,mul_left_comm (E₀ w : ℂ)]
  apply congrArg ((postW Q w ρ : ℂ) * ·)
  exact (analytic_proof hd Q ε h p x hx w hw ρ u z v ((P8.dom_tube hd Q ε h).2 hv)).2

def localSquare (w : Word d x.t) :=
  ∑ w', move x.P w w' * ‖mean hd Q ε h p x u z v w'‖ ^ 2

/-- Exact resampling after the posterior. In particular the two
priorities in a squared modulus are averaged independently. -/
theorem square_eq (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    ∑ w : Word d x.t, liveMass (x.P.toTree hd) w *
      ‖∑ ρ, (postW Q w ρ : ℂ) * (M₀).kit.model.base.phiAt w ρ u z v‖ ^ 2 =
    ∑ w, pathWt hd x.P x.Dr p.rb p.bexp x.n x.T w * localSquare hd Q ε h p x u z v w := by
  unfold localSquare
  rw [stationary hd x.P x.Dr p.rb p.bexp x.n x.T
    (fun w => ‖mean hd Q ε h p x u z v w‖ ^ 2)]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : x.P.live w
  · rw [live_eq hd Q ε h p x u z v hx hv w hw,pathWt,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  have h0 : liveMass (x.P.toTree hd) w = 0 :=
    if_neg (show ¬ (x.P.toTree hd).live w from hw)
  simp [pathWt,h0]

end Installed

section Log

/-- A square budget after grouping the two copies. A support J is
charged only once. The upper bound A includes the cost of restoring
any extracted normalization. -/
theorem of_log_load {ι κ : Type} [Fintype ι] [Fintype κ]
    (π : ι → ℝ) (f : ι → ℂ) (c : Finset κ → ℝ) (q : κ → ℝ)
    (A l loss : ℝ)
    (hs : ∑ i, π i * ‖f i‖ ^ 2 ≤ ∑ J, c J)
    (hc : ∀ J, c J ≤ 2 * Real.exp A * ∏ j ∈ J, q j ^ 2)
    (hl : A + ∑ j, Real.log (1 + q j ^ 2) ≤ 2 * l + 2 * loss) :
    ∑ i, π i * ‖f i‖ ^ 2 ≤ 2 * Real.exp (2 * l + 2 * loss) := by
  classical
  refine hs.trans ((sum_le_sum (fun J _ => hc J)).trans ?_)
  rw [← Finset.mul_sum,← powerset_univ,← prod_one_add (f := fun j => q j ^ 2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (Real.exp_le_exp.mpr hl)
  rw [Real.exp_add,Real.exp_sum]
  exact le_of_eq (congrArg (_ * ·) (prod_congr rfl fun j _ =>
    (Real.exp_log (show 0 < 1 + q j ^ 2 by positivity)).symm))

end Log

section Paid
open SC.Phi SCProb Witness
set_option maxHeartbeats 1600000

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "a₀" => (coverWt L₀ p x)
local notation "U₀" => (D0.u7 hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "g₀" => (D0.layout hd ε)
local notation "B₀" => (D0.base0 hd ε h)
local notation "C₀" => (D0.obstacle hd ε)

variable (D : Data hd Q ε h p x)
local notation "Φ₀" => (carrier hd Q ε h p x D)
local notation "E₀" => (scoreB26 K₀ x.P X₀ D.eu C₀)

local notation "ν₀" => (D7.sampleLaw L₀ p x)
local notation "M₀" => (make hd Q ε h p x)
local notation "ext₀" => SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t
local notation "f₀" => (mean hd Q ε h p x)

lemma move_nn (w w' : Word d x.t) : 0 ≤ move x.P w w' :=
  prod_nonneg fun j _ => order_nonneg x.P w j (w' j)

/-- Contract private draws after summing the signed occurrences. -/
def fibre (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (w' : Word d x.t) : ℂ :=
  direct L₀ p x (signed hd Q ε h p x u z v w') η a

def projection (w : Word d x.t) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) : ℂ :=
  project (move x.P w) (f₀ u z v) (fibre hd Q ε h p x η a u z v)

lemma projection_bm (w : Word d x.t) (a : A₀) (u : U3) (z v : ℂ) :
    P8.BM (fun η => projection hd Q ε h p x w η a u z v) :=
  project_bm _ _ (g := fun η => fibre hd Q ε h p x η a u z v)
    fun w' => direct_bm L₀ p x (signed_bm hd Q ε h p x u z v w') a

lemma projection_int (w : Word d x.t) (u : U3) (z v : ℂ) :
    (∫ η, ∑ a, (a₀ a : ℂ) * projection hd Q ε h p x w η a u z v ∂ν₀) =
      (rms (move x.P w) (f₀ u z v) : ℂ) := by
  have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  exact project_integral (move_nn x w) a₀
    (fun η a => fibre hd Q ε h p x η a u z v)
    (fun a w' => direct_bm L₀ p x (signed_bm hd Q ε h p x u z v w') a) _
    (fun w' _ => direct_integral L₀ p x hd (grid_ok hd Q ε h p x)
      (signed_bm hd Q ε h p x u z v w'))

local notation "proj₀" => (projection hd Q ε h p x)

open Classical in
def liveCarrier (G : H₀ → Prop) (hgood : ∀ᵐ (η : H₀) ∂ν₀, G η) :
    PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T where
  Hid0 := H₀
  μ0 := ν₀
  probH0 := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
  A20 := A₀
  a20Law := a₀
  a20_nonneg := fun _ => measureReal_nonneg
  a20_sum := cover_sum L₀ p x (grid_ok hd Q ε h p x)
  Phi := fun w _ u z v => if x.P.live w then
    (ext₀ w : ℂ) * (rms (move x.P w) (f₀ u z v) : ℂ) else 0
  Zdirect := fun w _ η a u z v =>
    if x.P.live w ∧ G η then proj₀ w η a u z v else 0
  phi_eq := by
    intro w ρ u z v
    by_cases hw : x.P.live w
    · rw [if_pos hw,← projection_int hd Q ε h p x w u z v]
      unfold SC.KID.extFull
      refine congrArg (_ * ·) (integral_congr_ae ?_)
      filter_upwards [hgood] with η hη
      exact sum_congr rfl fun a _ => by rw [if_pos (show x.P.live w ∧ G η from ⟨hw,hη⟩)]
    simp [hw]
  Zdirect_int := by
    have := D7.sampleLaw_prob L₀ p x hd (grid_ok hd Q ε h p x)
    intro w ρ u z v
    by_cases hw : x.P.live w
    · have hb (a : A₀) := projection_bm hd Q ε h p x w a u z v
      constructor
      · refine (integrable_finsetSum univ fun a _ =>
          (hb a).integrable.const_mul (a₀ a : ℂ)).congr ?_
        filter_upwards [hgood] with η hη
        exact sum_congr rfl fun a _ => by rw [if_pos (show x.P.live w ∧ G η from ⟨hw,hη⟩)]
      · refine (integrable_finsetSum univ fun a _ =>
          (bm_norm_sq (hb a)).const_mul (a₀ a)).congr ?_
        filter_upwards [hgood] with η hη
        exact sum_congr rfl fun a _ => by rw [if_pos (show x.P.live w ∧ G η from ⟨hw,hη⟩)]
    simp [hw]
  score := E₀
  score_ge_one := (Φ₀).score_ge_one
  lpred := D.lp
  b29_int := D.exp_int

/-- The surviving moment condition. It concerns an expansion of a
single signed fibre on each resampled word, with the same reference
predictor and score for every signature. The unresampled hidden draw
may be restricted to a full measure set. -/
def Moment (G : H₀ → Prop) (u : U3) (z v : ℂ) : Prop :=
  ∀ (w : Word d x.t) (η : H₀) (a : A₀),
    (x.P.bareRun w).isSome → maskBare x.P x.n x.T w ≠ 0 →
    variation (D.lp η a u z v) w ≤ (τ₀).ξ * E₀ w η a ∧
    (x.P.live w → G η → ∃ F : Sig (permBare x.P w) → Word d x.t → ℂ,
      (∀ w', move x.P w w' ≠ 0 → fibre hd Q ε h p x η a u z v w' =
        ∑ s, (wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * F s w') ∧
      ∀ s, ∑ w', move x.P w w' * ‖F s w'‖ ^ 2 ≤
        2 * Real.exp (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a))

theorem point_moment (G : H₀ → Prop) (hG : ∀ᵐ (η : H₀) ∂ν₀, G η)
    (u : U3) (z v : ℂ) (hc : Moment hd Q ε h p x D G u z v) :
    B25PointHyps x.P Q x.Dr p.rb p.bexp x.n x.t x.T (liveCarrier hd Q ε h p x D G hG) u z v (g₀).g
      (D0.padding hd ε) (cPiB25 d) B₀ (τ₀).ρ (τ₀).χ (τ₀).χ' (τ₀).ξ := by
  classical
  constructor
  · exact fun η a w hb hm => b28_of_variation _ _ (hc w η a hb hm).1
  intro w η a hb hm
  have hdec : ∃ b : Sig (permBare x.P w) → ℂ,
      (∀ ρ, ((liveCarrier hd Q ε h p x D G hG)).Zdirect w ρ η a u z v =
        ∑ s, (wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * b s) ∧
      ∀ s, ‖b s‖^2 ≤ 2 * Real.exp
        (2 * linear (D.lp η a u z v) w + 2 * (τ₀).χ * E₀ w η a) := by
    by_cases hw : x.P.live w ∧ G η
    · obtain ⟨F,hF,hb'⟩ := (hc w η a hb hm).2 hw.1 hw.2
      let π := move x.P w
      let b := fun s => project π (f₀ u z v) (F s)
      refine ⟨b,fun ρ => ?_,fun s => ?_⟩
      · simp only [liveCarrier,if_pos hw]
        change project π (f₀ u z v) (fibre hd Q ε h p x η a u z v) =
          ∑ s, (wt (permBare x.P w) B₀ (τ₀).ρ s : ℂ) * project π (f₀ u z v) (F s)
        rw [← project_sum π (f₀ u z v) (wt (permBare x.P w) B₀ (τ₀).ρ) F]
        unfold project
        refine sum_congr rfl fun w' _ => ?_
        by_cases he : move x.P w w' = 0
        · simp [π,he]
        rw [hF w' he]
      · refine (pow_le_pow_left₀ (norm_nonneg _)
          (norm_project_le (move_nn x w) (f₀ u z v) (F s)) 2).trans ?_
        rw [rms_sq (move_nn x w)]
        exact hb' s
    · refine ⟨fun _ => 0,fun _ => by simp only [liveCarrier,if_neg hw,mul_zero,sum_const_zero],
        fun s => ?_⟩
      simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  obtain ⟨b,he,hb'⟩ := hdec
  have hE := scoreB26_ge_one K₀ x.P X₀ D.eu D.nonneg (obstacle_ge hd ε) w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hb).2.2 _
      (scoreB26_ge _ _ _ _ D.nonneg (obstacle_ge hd ε) w η a)
  have hχ : 0 < (τ₀).χ' := (D0.kbdSpec hd ε h).2.2.1
  have hχ' : (τ₀).χ' ≤ 1/2 := (D0.kbdSpec hd ε h).2.2.2.1
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hw : 1 ≤ D0.padding hd ε := by unfold D0.padding; omega
  let P := permBare x.P w
  let k := fun s : Sig P => s.val.card
  refine ⟨E₀ w η a,Sig P,inferInstance,fun s => contracted d m x.t (b s),
    wt P B₀ (τ₀).ρ,k,k,fun _ => 0,zero_le_one.trans hE,le_rfl,hπ,
    fun s => (price P hB hr s).le,?_,fun s => edge _,?_,?_,?_,strat _ _ _ hw hB.le hr.le⟩
  · intro ρ
    exact (he ρ).trans (sum_congr rfl fun s _ => congrArg (_ * ·) (Witness.eval _ ρ).symm)
  · exact fun s => p4 Q w (b s) (hb' s)
  · exact fun s => ⟨ties (b s) (half_pos hχ) (by linarith only [hχ']) hE,
      mul_nonneg (by positivity) (zero_le_one.trans hE)⟩
  · exact fun s => (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hw)

theorem square_of_moment (hx : OK (L₀).K ε p x) (D : Data hd Q ε h p x) (G : H₀ → Prop) (hG : ∀ᵐ (η : H₀) ∂ν₀, G η)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (hs : Moment hd Q ε h p x D G u z v) :
    SquareBound hd Q ε h p x u z v := by
  classical
  unfold SquareBound
  rw [square_eq hd Q ε h p x u z v hx hv]
  let Φ := liveCarrier hd Q ε h p x D G hG
  have hp := point_moment hd Q ε h p x D G hG u z v hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,hD,hT,_⟩ := hx
  have hK := (D0.kbdSpec hd ε h).2.2.2.2.2.2.2.2 x.P Q
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_))
    (hK x.Dr (x.P.sdl_sandwich_bounds hD) p.rb p.bexp x.n x.t x.T hT
      (fun w ρ _ _ _ => Φ.Phi w ρ u z v) (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB
      le_rfl ⟨fixed Φ u z v,rfl,?_,fun y _ r _ s _ =>
        fixed_point Φ u z v hp y r s⟩ u hu z hz v hv)
  · by_cases hw : x.P.live w
    · simp only [Φ,liveCarrier,if_pos hw]
      unfold pathWt localSquare
      rw [← rms_sq (move_nn x w) (f₀ u z v)]
      rw [← sum_mul,← Complex.ofReal_sum,postW_sum Q hd,Complex.ofReal_one,one_mul,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_abs,mul_assoc]
    · have h0 : liveMass (x.P.toTree hd) w = 0 :=
        if_neg (show ¬ (x.P.toTree hd).live w from hw)
      simp [pathWt,h0]
  · -- Apply B26 on the induced problem and transport the walk to x.P.
    have h26 := (D0.b26 hd ε h).choose_spec.choose_spec.choose_spec.2.2.2.2 (D7.PS x) Q
    have hk := grid_ok hd Q ε h p x
    have hB := h26 x.n x.T x.t hn K₀ hk (X₀).toV2 (fun _ => le_max_left 1 _)
      a₀ (fun _ => measureReal_nonneg) (cover_sum L₀ p x hk).le D.eu
      (fun w _ => D.nonneg w)
      (fun w hw τ a => by
        rw [D7.bareRun_PS] at hw
        rw [D7.zWord_PS, D7.biasBare_PS]
        exact D.moment w hw τ a) D.meas
    unfold SCB26.B26IntIface at hB ⊢
    simp only [D7.bareE_PS, D7.rObs_PS] at hB
    exact hB

def InteriorMoment : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (D : Data hd Q ε h p x) (G : H₀ → Prop), (∀ᵐ (η : H₀) ∂ν₀, G η) ∧
      Moment hd Q ε h p x D G u z v

theorem kbd_of_moment (hx : OK (L₀).K ε p x) (hl : InteriorMoment hd Q ε h p x) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨D',G',hG',hs⟩ := hl (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact square_of_moment hd Q ε h p x hx D' G' hG' hu hz hv hs
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

theorem kbdGoal_of_moment
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → InteriorMoment hd Q ε h p x) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_moment hd Q ε h p x hx (hs hd Q ε h p x hx)

/-- The W9 weights can also be spent as a single budget on the signed
sum. In this direction a constant expansion across signatures suffices. -/
theorem split_budget {ι κ : Type} [Fintype ι] [Fintype κ] (π : ι → ℝ) (b : κ → ℝ)
    (f : ι → ℂ) (R : ℝ) (hb : 0 < ∑ s, b s)
    (hm : ∑ i, π i * ‖f i‖ ^ 2 ≤ (∑ s, b s) ^ 2 * R) :
    ∃ F : κ → ι → ℂ, (∀ i, π i ≠ 0 → f i = ∑ s, (b s : ℂ) * F s i) ∧
      ∀ s, ∑ i, π i * ‖F s i‖ ^ 2 ≤ R := by
  let B := ∑ s, b s
  have hp : 0 < B := hb
  refine ⟨fun _ i => f i / (B : ℂ),fun i _ => ?_,fun _ => ?_⟩
  · rw [← sum_mul,← Complex.ofReal_sum]
    change f i = (B : ℂ) * (f i / (B : ℂ))
    have hB : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
  · simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,
      ← mul_div_assoc,← Finset.sum_div]
    exact (div_le_iff₀ (pow_pos hp 2)).mpr (hm.trans_eq (mul_comm _ _))

open Predict

def Aggregate (G : H₀ → Prop) (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (u : U3) (z v : ℂ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₀, G η → ∀ a : A₀,
    ∑ w', move x.P w w' * ‖fibre hd Q ε h p x η a u z v w'‖ ^ 2 ≤
      (∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s) ^ 2 *
        (2 * Real.exp (2 * linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w
          + 2 * (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a))

theorem moment_of_aggregate (G : H₀ → Prop) (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (hf : Nonneg hd Q ε h p x f) (hp : Paid hd Q ε h p x f)
    (u : U3) (z v : ℂ) (hs : Aggregate hd Q ε h p x G f r u z v) :
    Moment hd Q ε h p x (data hd Q ε h p x f r hf hp) G u z v := by
  intro w η a hb hm
  refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hb,hm⟩ η a,fun hw hη => ?_⟩
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  let P := permBare x.P w
  have hne : (univ : Finset (Sig P)).Nonempty :=
    ⟨⟨∅,mem_powerset.mpr (empty_subset P)⟩,mem_univ _⟩
  exact split_budget (move x.P w) (wt P B₀ (τ₀).ρ) (fibre hd Q ε h p x η a u z v) _
    (sum_pos (fun s _ => price P hB hr s) hne) (hs w hw hm η hη a)

def AggregateInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (G : H₀ → Prop), (∀ᵐ (η : H₀) ∂ν₀, G η) ∧
      Aggregate hd Q ε h p x G (adjust hd Q ε h p x f) r u z v

theorem kbdGoal_of_aggregate
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → AggregateInterior hd Q ε h p x) :
    P16.KbdGoal := by
  apply kbdGoal_of_moment
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨f,r,G,hG,ha⟩ := hs hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  exact ⟨_,G,hG,moment_of_aggregate hd Q ε h p x G _ r
    (adjust_nonneg hd Q ε h p x f) (adjust_paid hd Q ε h p x f) u z v ha⟩

section Gram
open scoped ComplexConjugate

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (w : Word d x.t)

local notation "cs₀" => (D8.placements L₀ p x w)
local notation "C₁" => (P16.core hd Q ε h p x η a u z v w)

/-- On a resampled word the same list of placements and the same
private coefficients apply. Only the posterior factors change. -/
lemma fibre_eq {w' : Word d x.t} (hw : move x.P w w' ≠ 0) :
    fibre hd Q ε h p x η a u z v w' =
      ∑ i, C₁ i * (factor Q L₀ p w' ((cs₀).get i) : ℂ) := by
  have hs : ∀ j, slotL (w' j) = slotL (w j) :=
    fun j => ((same_of_move x.P w hw).1 j).symm
  rw [fibre]
  unfold signed
  simp_rw [shadow_eq]
  rw [direct_sum L₀ p x (fun ρ y => (postW Q w' ρ : ℂ) * shadow Q L₀ p x w' ρ y u z v)
    (fun ρ => (P8.BM.const _).mul (shadow_bm hd Q ε h p x w' ρ u z v))]
  have he (ρ : Fin x.t → Fin m) :
      direct L₀ p x (fun y => (postW Q w' ρ : ℂ) * shadow Q L₀ p x w' ρ y u z v) η a =
      (postW Q w' ρ : ℂ) * ∑ i, C₁ i *
        (weights Q L₀ p ((cs₀).get i) (D3.draw w' ρ) : ℂ) := by
    rw [direct_const]
    refine congrArg (_ * ·) ?_
    let e : Draw d m x.t := fun j => (w' j,ρ j)
    refine (Copies.joint_expand hd Q ε h p x η a u z v e).trans ?_
    have h₁ : drawWord e = w' := rfl
    have h₂ : drawNodes e = ρ := rfl
    rw [h₁,h₂]
    unfold P16.core
    simp_rw [Slots.stripped L₀ p x hs]
    rw [Slots.placements L₀ p x hs]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [factor_eq,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun ρ _ => by rw [Complex.ofReal_mul,mul_left_comm]

/-- Two independent posterior draws given the same resampled letter.
Both permanents and repeated owners are retained. -/
def kernel (c c' : List (CA2.Part d x.t)) : ℝ :=
  ∏ j, ∑ b, orderLaw x.P w j b *
    (atLetter Q b (owners L₀ p c j.rev) * atLetter Q b (owners L₀ p c' j.rev))

lemma kernel_eq (c c' : List (CA2.Part d x.t)) :
    kernel hd Q ε h p x w c c' =
      ∑ w', move x.P w w' * (factor Q L₀ p w' c * factor Q L₀ p w' c') := by
  unfold kernel
  rw [Fintype.prod_sum (fun j b => orderLaw x.P w j b *
    (atLetter Q b (owners L₀ p c j.rev) * atLetter Q b (owners L₀ p c' j.rev)))]
  exact sum_congr rfl fun w' _ => by rw [prod_mul_distrib,prod_mul_distrib]; rfl

/-- Signed energy on one fixed list of D8 occurrences. -/
def energy : ℝ :=
  (∑ i, ∑ i', C₁ i * conj (C₁ i') *
    (kernel hd Q ε h p x w ((cs₀).get i) ((cs₀).get i') : ℂ)).re

private lemma swapGram {ι α : Type} (S : Finset ι) (U : Finset α) (g : ι → ι → α → ℂ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ b ∈ U, g i j b) =
      ∑ b ∈ U, ∑ i ∈ S, ∑ j ∈ S, g i j b := by
  rw [sum_comm (s := U)]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma sum_square {ι : Type} [Fintype ι] (C : ι → ℂ) (F : ι → ℝ) (r : ℝ) :
    ((r * ‖∑ i, C i * (F i : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, C i * conj (C j) * ((r * (F i * F j) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

private theorem resampled_gram (C : Fin (cs₀).length → ℂ) (F : Word d x.t → ℂ)
    (hf : ∀ b, move x.P w b ≠ 0 →
      F b = ∑ i, C i * (factor Q L₀ p b ((cs₀).get i) : ℂ)) :
    ∑ b, move x.P w b * ‖F b‖ ^ 2 =
      (∑ i, ∑ i', C i * conj (C i') *
        (kernel hd Q ε h p x w ((cs₀).get i) ((cs₀).get i') : ℂ)).re := by
  suffices he : (∑ w', ((move x.P w w' * ‖F w'‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i, ∑ i', C i * conj (C i') *
        (kernel hd Q ε h p x w ((cs₀).get i) ((cs₀).get i') : ℂ) by
    rw [← he,← Complex.ofReal_sum,Complex.ofReal_re]
  simp_rw [kernel_eq,Complex.ofReal_sum,Finset.mul_sum]
  rw [swapGram univ univ]
  refine sum_congr rfl fun w' _ => ?_
  by_cases hm : move x.P w w' = 0
  · simp [hm]
  rw [hf w' hm]
  exact sum_square C (fun i => factor Q L₀ p w' ((cs₀).get i)) _

theorem energy_eq :
    ∑ w', move x.P w w' * ‖fibre hd Q ε h p x η a u z v w'‖ ^ 2 =
      energy hd Q ε h p x η a u z v w := by
  exact resampled_gram hd Q ε h p x w C₁ _ (fun _ => fibre_eq hd Q ε h p x η a u z v w)

/-! ## Exact support decomposition

The product decomposition here is the finite ANOVA decomposition
(CriticalCounting.Integration.Anova) applied to the order variables.
We work directly with the real letter factors and complex D8 coefficients.
A coordinate with several owners is centered once, after taking the
posterior of their product.
-/
section Support

variable {B : Type} [Fintype B]

def partAt (π : B → ℝ) (f : B → ℝ) (J : Finset (Fin t)) (j : Fin t) (b : B) : ℝ :=
  let a := ∑ e, π e * f e
  if j ∈ J then f b - a else a

variable (π : Fin t → B → ℝ) (f g : Fin t → B → ℝ)

def onSet (J : Finset (Fin t)) (b : Fin t → B) :=
  ∏ j, partAt (π j) (f j) J j (b j)

lemma local_cov (μ : B → ℝ) (hμ : ∑ b, μ b = 1) (F G : B → ℝ) :
    let a := ∑ b, μ b * F b
    let a' := ∑ b, μ b * G b
    (∑ b, μ b * (F b * G b)) =
      (∑ b, μ b * ((F b - a) * (G b - a'))) + a * a' := by
  intro a a'
  have he (b : B) :
      μ b * ((F b - a) * (G b - a')) =
        μ b * (F b * G b) - μ b * F b * a' - μ b * G b * a + μ b * (a * a') := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,hμ]
  dsimp only [a,a']
  ring

theorem support_prod (hp : ∀ j, ∑ b, π j b = 1) :
    (∏ j, ∑ b, π j b * (f j b * g j b)) =
      ∑ J, ∑ b, (∏ j, π j (b j)) * (onSet π f J b * onSet π g J b) := by
  let M (F : Fin t → B → ℝ) (j : Fin t) := ∑ b, π j b * F j b
  let U (j : Fin t) := ∑ b, π j b * ((f j b - M f j) * (g j b - M g j))
  let V (j : Fin t) := M f j * M g j
  have hsplit (j : Fin t) : (∑ b, π j b * (f j b * g j b)) = U j + V j :=
    local_cov (π j) (hp j) (f j) (g j)
  simp_rw [hsplit]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun J _ => ?_
  let D (j : Fin t) (b : B) := π j b * (partAt (π j) (f j) J j b * partAt (π j) (g j) J j b)
  calc
    _ = ∏ j, ∑ b, D j b := by
      rw [← prod_mul_prod_compl J (fun j => ∑ b, D j b)]
      congr 1
      · exact prod_congr rfl fun j hj => by simp only [D,partAt,if_pos hj]; rfl
      · refine prod_congr rfl fun j hj => ?_
        simp only [D,partAt,if_neg (mem_compl.mp hj),← sum_mul,hp,one_mul]
        rfl
    _ = _ := by
      rw [Fintype.prod_sum D]
      refine sum_congr rfl fun b _ => ?_
      unfold D
      rw [prod_mul_distrib,prod_mul_distrib]
      rfl

end Support

def orderFactor (c : List (CA2.Part d x.t)) (j : Fin x.t) (b : Letter d) :=
  atLetter Q b (owners L₀ p c j.rev)

local notation "μ₁" => (orderLaw x.P w)
local notation "F₁" => (orderFactor hd Q ε h p x)

/-- The complete signed contribution on a specified support of free
orders. Indices remain distinct even for identical placements. -/
def charge (J : Finset (Fin x.t)) : ℝ :=
  ∑ w', move x.P w w' *
    ‖∑ i, C₁ i * (onSet μ₁ (F₁ ((cs₀).get i)) J w' : ℂ)‖ ^ 2

lemma charge_nn (J : Finset (Fin x.t)) : 0 ≤ charge hd Q ε h p x η a u z v w J :=
  sum_nonneg fun _ _ => mul_nonneg (move_nn x w _) (sq_nonneg _)

theorem charge_perm {J : Finset (Fin x.t)} {j : Fin x.t}
    (hj : j ∈ J) (hpin : j.rev.val ∈ permBare x.P w) :
    charge hd Q ε h p x η a u z v w J = 0 := by
  refine sum_eq_zero fun w' _ => ?_
  by_cases hm : move x.P w w' = 0
  · rw [hm,zero_mul]
  have he := (same_of_move x.P w hm).2 j hpin
  have h0 (F : Fin x.t → Letter d → ℝ) : onSet μ₁ F J w' = 0 := by
    refine prod_eq_zero (mem_univ j) ?_
    simp only [partAt,if_pos hj,orderLaw,if_pos hpin,← he]
    simp
  simp [h0]

def supportCharge (C : Fin (cs₀).length → ℂ) (J : Finset (Fin x.t)) : ℝ :=
  ∑ w', move x.P w w' *
    ‖∑ i, C i * (onSet μ₁ (F₁ ((cs₀).get i)) J w' : ℂ)‖ ^ 2

private theorem gram_support (C : Fin (cs₀).length → ℂ) :
    (∑ i, ∑ i', C i * conj (C i') *
        (kernel hd Q ε h p x w ((cs₀).get i) ((cs₀).get i') : ℂ)).re =
      ∑ J, supportCharge hd Q ε h p x w C J := by
  have hK (c c' : List (CA2.Part d x.t)) :
      kernel hd Q ε h p x w c c' =
        ∑ J, ∑ w', move x.P w w' * (onSet μ₁ (F₁ c) J w' * onSet μ₁ (F₁ c') J w') :=
    support_prod μ₁ (F₁ c) (F₁ c') (order_sum x.P w hd)
  unfold supportCharge
  suffices he : (∑ J, ∑ w', ((move x.P w w' *
      ‖∑ i, C i * (onSet μ₁ (F₁ ((cs₀).get i)) J w' : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i, ∑ i', C i * conj (C i') *
        (kernel hd Q ε h p x w ((cs₀).get i) ((cs₀).get i') : ℂ) by
    simp only [← he,Complex.re_sum,Complex.ofReal_re]
  simp_rw [hK,Complex.ofReal_sum,Finset.mul_sum]
  rw [swapGram (univ : Finset (Fin (cs₀).length)) univ]
  refine sum_congr rfl fun J _ => ?_
  rw [swapGram (univ : Finset (Fin (cs₀).length)) univ]
  refine sum_congr rfl fun w' _ => ?_
  exact sum_square C (fun i => onSet μ₁ (F₁ ((cs₀).get i)) J w') _

theorem energy_support :
    energy hd Q ε h p x η a u z v w = ∑ J, charge hd Q ε h p x η a u z v w J := by
  exact gram_support hd Q ε h p x w C₁

end Gram

/-- A sufficient estimate on the exact support charges. Only free letters
need a nontrivial bound. The exponential A accounts for payments
shared by all the support classes. -/
def LogCharge (G : H₀ → Prop) (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (u : U3) (z v : ℂ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ∀ η : H₀, G η → ∀ a : A₀,
    let B := ∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s
    let l := linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w
    let E := scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a
    ∃ (q : Fin x.t → ℝ) (A : ℝ),
      (∀ J : Finset (Fin x.t), (∀ j ∈ J, j.rev.val ∉ permBare x.P w) →
        charge hd Q ε h p x η a u z v w J ≤ 2 * Real.exp A * ∏ j ∈ J, q j ^ 2) ∧
      A + ∑ j, Real.log (1 + q j ^ 2) ≤ 2 * (Real.log B + l) + 2 * ((τ₀).χ * E)

theorem aggregate_of_log (G : H₀ → Prop) (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (u : U3) (z v : ℂ) (hs : LogCharge hd Q ε h p x G f r u z v) :
    Aggregate hd Q ε h p x G f r u z v := by
  intro w hw hm η hη a
  obtain ⟨q,A,hq,hl⟩ := hs w hw hm η hη a
  let B := ∑ s, wt (permBare x.P w) B₀ (τ₀).ρ s
  let l := linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w
  let E := scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f) C₀ w η a
  have hne : (univ : Finset (Sig (permBare x.P w))).Nonempty :=
    ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩,mem_univ _⟩
  have hr := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB : 0 < B := sum_pos (fun s _ => price _
    (zero_lt_one.trans_le (D0.base0_ge hd ε h)) hr s) hne
  let c := charge hd Q ε h p x η a u z v w
  have hc (J) : c J ≤ 2 * Real.exp A * ∏ j ∈ J, q j ^ 2 := by
    by_cases hj : ∀ j ∈ J, j.rev.val ∉ permBare x.P w
    · exact hq J hj
    push Not at hj
    obtain ⟨j,hj,hpin⟩ := hj
    unfold c
    rw [charge_perm hd Q ε h p x η a u z v w hj hpin]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => sq_nonneg _)
  have he := (energy_eq hd Q ε h p x η a u z v w).trans (energy_support hd Q ε h p x η a u z v w)
  refine (of_log_load (move x.P w) (fibre hd Q ε h p x η a u z v) c q A
    (Real.log B + l) ((τ₀).χ * E) he.le hc hl).trans_eq ?_
  change _ = B ^ 2 * (2 * Real.exp (2 * l + 2 * (τ₀).χ * E))
  rw [show 2 * (Real.log B + l) + 2 * ((τ₀).χ * E) =
    (Real.log B + Real.log B) + (2 * l + 2 * (τ₀).χ * E) by ring,
    Real.exp_add,Real.exp_add (Real.log B),Real.exp_log hB]
  ring

def LogInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    ∃ (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (G : H₀ → Prop), (∀ᵐ (η : H₀) ∂ν₀, G η) ∧
      LogCharge hd Q ε h p x G (adjust hd Q ε h p x f) r u z v

theorem kbdGoal_of_log
    (hs : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → LogInterior hd Q ε h p x) :
    P16.KbdGoal := by
  apply kbdGoal_of_aggregate
  intro d m hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  obtain ⟨f,r,G,hG,ha⟩ := hs hd Q ε h p x hx ht hn hm u hu hu' z hz hz' v hv
  exact ⟨f,r,G,hG,aggregate_of_log hd Q ε h p x G _ r u z v ha⟩

/-! ## Support charges after averaging

A large charge at a single hidden sample need not give a large term
of the actual square. Here the coefficient of each list occurrence
is averaged under the full D7 law before taking a norm.
-/
section Integrated
variable (u : U3) (z v : ℂ) (w : Word d x.t)
local notation "cs₂" => (D8.placements L₀ p x w)
local notation "pw₂" => (pathWt hd x.P x.Dr p.rb p.bexp x.n x.T)

def coefficient (c : List (CA2.Part d x.t)) : ℂ :=
  ∫ y, (c.map fun I => stripped L₀ p x w y I u z v).prod ∂μ L₀ p x

lemma product_bm (c : List (CA2.Part d x.t)) :
    P8.BM (fun y => (c.map fun I => stripped L₀ p x w y I u z v).prod) := by
  refine P8.BM.listProd c (F := fun I y => stripped L₀ p x w y I u z v) fun I => ?_
  have hr : P8.BM (fun y => D9.replay L₀ p x w y false I) :=
    P8.BM.of_fintype (fun s => D9.replay L₀ p x w
      ((s, (P8.basePoint L₀ p x).1.2), (P8.basePoint L₀ p x).2) false I)
      (show Measurable (fun y : Ω L₀ p x => y.1.1) from measurable_fst.fst)
  unfold stripped
  exact (P8.BM.const _).mul (((hr.mul (P8.cover L₀ p x w I)).mul
    (P8.bounded_emit L₀ p x w I)).mul (P8.BM.listProd _
      (F := fun q y => D8.row L₀ p x w y I.recd q v) fun q =>
        P7.Regularity.row_bound p x w hd Q ε h I.recd q v))

def coeffAt (i : Fin (cs₂).length) := coefficient hd Q ε h p x u z v w ((cs₂).get i)
local notation "C₂" => (coeffAt hd Q ε h p x u z v w)

theorem mean_eq {w' : Word d x.t} (hw : move x.P w w' ≠ 0) :
    mean hd Q ε h p x u z v w' =
      ∑ i, C₂ i * (factor Q L₀ p w' ((cs₂).get i) : ℂ) := by
  have := CA1V2J.prob L₀ p x
  have hs : ∀ j, slotL (w' j) = slotL (w j) :=
    fun j => ((same_of_move x.P w hw).1 j).symm
  unfold mean signed total
  rw [Slots.placements L₀ p x hs]
  simp_rw [sum_idx,value,Slots.stripped L₀ p x hs]
  rw [integral_finsetSum _ (fun i _ =>
    (product_bm hd Q ε h p x u z v w ((cs₂).get i)).integrable.const_mul _)]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,mul_comm]; rfl

def integratedCharge := supportCharge hd Q ε h p x w C₂

theorem localSquare_support :
    localSquare hd Q ε h p x u z v w =
      ∑ J, integratedCharge hd Q ε h p x u z v w J :=
  (resampled_gram hd Q ε h p x w C₂ _ (fun _ => mean_eq hd Q ε h p x u z v w)).trans
    (gram_support hd Q ε h p x w C₂)

def pathCharge (J : Finset (Fin x.t)) : ℝ :=
  ∑ b : Word d x.t, pw₂ b * integratedCharge hd Q ε h p x u z v b J

theorem pathCharge_nonneg (J : Finset (Fin x.t)) :
    0 ≤ pathCharge hd Q ε h p x u z v J :=
  sum_nonneg fun b _ => mul_nonneg (mul_nonneg (liveMass_nonneg _ _) (sq_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg (move_nn x b _) (sq_nonneg _))

theorem kbd_support (hx : OK (L₀).K ε p x) (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    ∑ b : Word d x.t, liveMass (x.P.toTree hd) b *
      ‖∑ ρ, (postW Q b ρ : ℂ) * (M₀).kit.model.base.phiAt b ρ u z v‖ ^ 2 =
    ∑ J, pathCharge hd Q ε h p x u z v J := by
  rw [square_eq hd Q ε h p x u z v hx hv]
  simp_rw [localSquare_support,Finset.mul_sum]
  exact sum_comm

end Integrated

section Reveal

variable (c : Finset (Fin t) → ℝ)

/-- Earlier letters in the order of the raw word. -/
def prefixSet (t k : ℕ) := (univ : Finset (Fin t)).filter fun i => i.val < k

/-- The unit offset permits vanishing initial or intermediate energy. -/
def previous (k : ℕ) := 1 + ∑ J ∈ (prefixSet t k).powerset, c J

def added (j : Fin t) := ∑ J ∈ (prefixSet t j.val).powerset, c (insert j J)

def ratio (j : Fin t) := added c j / previous c j.val

lemma next (j : Fin t) : previous c (j.val + 1) = previous c j.val + added c j := by
  have hs : prefixSet t (j.val + 1) = insert j (prefixSet t j.val) := by
    ext k
    simp only [prefixSet,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have hj : j ∉ prefixSet t j.val := by simp [prefixSet]
  rw [previous,hs,sum_powerset_insert hj,previous,added,add_assoc]

lemma previous_pos (hc : ∀ J, 0 ≤ c J) (k : ℕ) : 0 < previous c k :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => hc _)

lemma ratio_nonneg (hc : ∀ J, 0 ≤ c J) (j : Fin t) : 0 ≤ ratio c j :=
  div_nonneg (sum_nonneg fun _ _ => hc _) (previous_pos c hc _).le

/-- For the newly exposed order, the numerator consists of all
supports with this last coordinate, regardless of earlier overlaps. -/
theorem exact_log (hc : ∀ J, 0 ≤ c J) :
    Real.log (1 + ∑ J, c J) =
      Real.log (1 + c ∅) + ∑ j, Real.log (1 + ratio c j) := by
  have hstep (j : Fin t) : Real.log (1 + ratio c j) =
      Real.log (previous c (j.val+1)) - Real.log (previous c j.val) := by
    rw [← Real.log_div (previous_pos c hc _).ne' (previous_pos c hc _).ne',next c j,
      add_div,div_self (previous_pos c hc _).ne',ratio]
  have he : previous c t = 1 + ∑ J, c J := by
    have : prefixSet t t = univ := by ext; simp [prefixSet]
    simp [previous,this]
  have h0 : previous c 0 = 1 + c ∅ := by simp [previous,prefixSet]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.log (previous c (k+1)) - Real.log (previous c k)),
    sum_range_sub (fun k => Real.log (previous c k)),he,h0,add_sub_cancel]

/-- It suffices to bound one aggregate ratio per letter. There is no
product bound for a specified multi-letter support in this hypothesis. -/
def RevealBound (B : ℝ) : Prop :=
  ∃ q : Fin t → ℝ, (∀ j, added c j ≤ q j ^ 2 * previous c j.val) ∧
    Real.log (1 + c ∅) + ∑ j, Real.log (1 + q j ^ 2) ≤ Real.log (1 + B)

theorem reveal_iff (hc : ∀ J, 0 ≤ c J) {B : ℝ} (hb : 0 ≤ B) :
    RevealBound c B ↔ ∑ J, c J ≤ B := by
  have hl : 0 < 1 + ∑ J, c J := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun J _ => hc J)
  have hr : 0 < 1 + B := by positivity
  rw [← add_le_add_iff_left (1 : ℝ),← Real.log_le_log_iff hl hr,exact_log c hc]
  constructor
  · rintro ⟨q,hq,hs⟩
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) hs
    exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (ratio_nonneg c hc j))
      (add_le_add le_rfl ((div_le_iff₀ (previous_pos c hc j.val)).mpr (hq j)))
  · intro hs
    refine ⟨fun j => Real.sqrt (ratio c j),fun j => ?_,?_⟩
    · rw [Real.sq_sqrt (ratio_nonneg c hc j),ratio,div_mul_cancel₀ _ (previous_pos c hc _).ne']
    · simp only [fun j => Real.sq_sqrt (ratio_nonneg c hc j)]
      exact hs

end Reveal

def limitSq := ((L₀).K.CB * (2 * (x.n : ℝ) + 2) ^ (L₀).K.CB * Real.exp ((L₀).K.CB * x.T)) ^ 2

theorem reveal_iff_square (hx : OK (L₀).K ε p x) (u : U3) (z v : ℂ)
    (hv : v ∈ InterpLog.tube (L₀).K.rv) :
    RevealBound (pathCharge hd Q ε h p x u z v) (limitSq hd Q ε h x) ↔
      SquareBound hd Q ε h p x u z v := by
  rw [reveal_iff _ (pathCharge_nonneg hd Q ε h p x u z v) (show 0 ≤ limitSq hd Q ε h x from sq_nonneg _),
    SquareBound,kbd_support hd Q ε h p x u z v hx hv]
  rfl

/-- An obstruction may use any subfamily of supports. It must include
every placement on each selected support, with its sign. -/
theorem not_kbd_of_supports (hx : OK (L₀).K ε p x)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (hv : v ∈ InterpLog.tube (L₀).K.rv) (S : Finset (Finset (Fin x.t)))
    (hs : limitSq hd Q ε h x < ∑ J ∈ S, pathCharge hd Q ε h p x u z v J) :
    ¬ P16.KbdGoal := by
  intro hk
  have he : SquareBound hd Q ε h p x u z v := hk hd Q ε h p x hx u hu z hz v hv
  rw [SquareBound,kbd_support hd Q ε h p x u z v hx hv] at he
  exact hs.not_ge ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun J _ _ =>
    pathCharge_nonneg hd Q ε h p x u z v J)).trans he)

def RevealInterior : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
    RevealBound (pathCharge hd Q ε h p x u z v) (limitSq hd Q ε h x)

theorem kbd_of_reveal (hx : OK (L₀).K ε p x) (hl : RevealInterior hd Q ε h p x) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  by_cases ht : x.t ≤ (L₀).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    have hs := hl (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact (reveal_iff_square hd Q ε h p x hx u z v hv).mp hs
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w,hw,he⟩

/-- Exact test for P16, including the short, masked and zero-input cases. -/
theorem kbdGoal_iff_reveal :
    P16.KbdGoal ↔ ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → RevealInterior hd Q ε h p x := by
  constructor
  · intro hk d m hd Q ε h p x hx _ _ _ u _ hu z _ hz v hv
    exact (reveal_iff_square hd Q ε h p x hx u z v hv).mpr (hk hd Q ε h p x hx u hu z hz v hv)
  · exact fun hs {_ _} hd Q ε h p x hx => kbd_of_reveal hd Q ε h p x hx (hs hd Q ε h p x hx)

end Paid
section Matched
open SC.Phi
open scoped ComplexConjugate
local notation "hd₂" => (le_rfl : 2 ≤ (2 : ℕ))
variable (Q : Quadrature 2 m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc 2)
  (y : U3) (z v : ℂ) (w : Word 2 x.t)
local notation "L₂" => (plan hd₂ Q ε h)
local notation "P₂" => (CA2.Part 2 x.t)
local notation "c₂" => (coefficient hd₂ Q ε h p x y z v w)

/-- Generating mean, as in the binary plain-wall test. -/
lemma binary_mean : D9.meanFactor Q rowX = 1/6 := by
  let J : Fin 2 := ⟨0,by decide⟩
  have hm (l : Fin m) : ∑ M, ((2:ℝ) * SCInterp.genW Q J l M) = Q.mass l := by
    simpa [show ∀ b : ℝ, b + (1-b) = 1 from fun _ => by ring] using
      Priority.bit_sum Q J l (fun _ _ => 1)
  have h₀ := Q.exact 0 (by decide)
  have h₁ := Q.exact 1 (by decide)
  norm_num at h₀ h₁
  rw [D9.meanFactor,if_pos x_active,dif_pos (by decide),D2.priorityMean]
  simp_rw [priority_X]
  refine (Priority.conditional Q le_rfl J (fun l _ => Q.node l - p0 2)).trans ?_
  simp only [Nat.cast_ofNat,← sum_mul,hm,mul_sub,sum_sub_distrib,h₁,h₀,p0]
  norm_num

def twinLists (ps : List (P₂ × P₂)) : List (List P₂) :=
  ps.flatMap fun e => [[e.1],[e.2]]

def twinSum (ps : List (P₂ × P₂)) := (ps.map fun e => c₂ [e.2]).sum

def residualSum (cs : List (List P₂)) (b : Word 2 x.t) :=
  (cs.map fun c => c₂ c * (factor Q L₂ p b c : ℂ)).sum

local notation "T₂" => (twinSum Q ε h p x y z v w)
local notation "R₂" => (residualSum Q ε h p x y z v w)

def rankPart (i : Fin x.t) (b : Word 2 x.t) : ℝ := ((b i.rev).2.val : ℝ) / 3

theorem matched_eval (i : Fin x.t) (ps : List (P₂ × P₂))
    (hp : ∀ e ∈ ps, Match L₂ p x e.1 e.2 i) (b : Word 2 x.t) :
    R₂ (twinLists x ps) b = (rankPart x i b : ℂ) * T₂ ps := by
  induction ps with
  | nil => simp [residualSum,twinLists,twinSum]
  | cons e ps ih =>
    have he := hp e (by simp)
    have hc : c₂ [e.1] = c₂ [e.2] := by
      simp only [coefficient,List.map_singleton,List.prod_singleton,he.stripped_eq w]
    have hf : factor Q L₂ p b [e.1] + factor Q L₂ p b [e.2] = rankPart x i b := by
      rw [factor_one Q L₂ p b _ _ _ he.marked,factor_one Q L₂ p b _ _ _ he.plain]
      exact atLetter_pair Q _
    change c₂ [e.1] * _ + (c₂ [e.2] * _ + R₂ (twinLists x ps) b) =
      (rankPart x i b : ℂ) * (c₂ [e.2] + T₂ ps)
    rw [hc,ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)),← add_assoc,
      ← mul_add,← Complex.ofReal_add,hf,mul_add,mul_comm (c₂ [e.2])]

/-- All the hidden randomness has been integrated out, independently
in the two copies. The remaining cross term only sees the part of
the other placements on which the free rank is one. -/
theorem matched_square (i : Fin x.t) (hi : i.val ∉ permBare x.P w)
    (ps : List (P₂ × P₂)) (hp : ∀ e ∈ ps, Match L₂ p x e.1 e.2 i)
    (cs : List (List P₂)) (hc : (D8.placements L₂ p x w).Perm (twinLists x ps ++ cs)) :
    localSquare hd₂ Q ε h p x y z v w =
      (1/18 : ℝ) * ‖T₂ ps‖ ^ 2 +
      (∑ b, move x.P w b * ‖R₂ cs b‖ ^ 2) +
      ∑ b, move x.P w b * (2 * rankPart x i b * (T₂ ps * conj (R₂ cs b)).re) := by
  have hr : ∑ b, move x.P w b * rankPart x i b ^ 2 = 1/18 := by
    have he := rank_square x w Q hi
    rw [binary_mean] at he
    exact he.trans (by norm_num)
  rw [← hr,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : move x.P w b = 0
  · simp [hb]
  have he : mean hd₂ Q ε h p x y z v b = (rankPart x i b : ℂ) * T₂ ps + R₂ cs b := by
    rw [← matched_eval Q ε h p x y z v w i ps hp b,mean_eq hd₂ Q ε h p x y z v w hb]
    let f (c : List P₂) := c₂ c * (factor Q L₂ p b c : ℂ)
    exact (sum_idx _ f).symm.trans (((hc.map f).sum_eq).trans (by
      rw [List.map_append,List.sum_append]; rfl))
  rw [he,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_assoc (rankPart x i b : ℂ),Complex.re_ofReal_mul]
  ring

end Matched

/-! ## Two-copy normalization by independent signs

Give every placement a set of sites. A site with scale b ≥ 1 contributes
the same random sign divided by b to all placements using it. The mean
of the sign is 1/b. In a pair, using the site on just one side has
the same average factor 1/b² as using it on both. Thus after multiplying
by the total price, we get the original square plus nonnegative squares
of sums with selected sites forbidden. The signs are auxiliary to the
proof. They do not change any of the D7 random variables.
-/
namespace Signs
open scoped ComplexConjugate
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]

def coin (r : ℝ) (s : Bool) : ℝ := (1 + (if s then r⁻¹ else -r⁻¹)) / 2
def bit (r : ℝ) (s : Bool) : ℝ := if s then r⁻¹ else -r⁻¹

variable (b : κ → ℝ) (F : ι → Finset κ)

def law (s : κ → Bool) : ℝ := ∏ j, coin (b j) (s j)
def mark (S : Finset κ) (s : κ → Bool) : ℝ := ∏ j ∈ S, bit (b j) (s j)
def bill : ℝ := ∏ j, b j ^ 2
def extra (A : Finset κ) : ℝ := ∏ j ∈ A, (b j ^ 2 - 1)
def keep (A S : Finset κ) : ℝ := if Disjoint A S then 1 else 0

omit [DecidableEq κ] in
lemma law_nn (hb : ∀ j, 1 ≤ b j) (s : κ → Bool) : 0 ≤ law b s := by
  apply prod_nonneg
  intro j _
  have hp := zero_lt_one.trans_le (hb j)
  have hi := inv_le_one_of_one_le₀ (hb j)
  unfold coin
  split <;> linarith [inv_pos.mpr hp]

lemma law_sum : ∑ s, law b s = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun j s => coin (b j) s)]
  refine prod_eq_one fun j _ => ?_
  simp [coin]
  ring

omit [Fintype κ] [DecidableEq κ] in
lemma extra_nn (hb : ∀ j, 1 ≤ b j) (A : Finset κ) : 0 ≤ extra b A :=
  prod_nonneg fun j _ => sub_nonneg.mpr (one_le_pow₀ (hb j))

private lemma local_pair (r : ℝ) (hr : 1 ≤ r) (k l : Prop) [Decidable k] [Decidable l] :
    r^2 * (∑ s, coin r s * ((if k then bit r s else 1) * (if l then bit r s else 1))) =
      1 + (r^2 - 1) * ((if ¬ k then 1 else 0) * (if ¬ l then 1 else 0)) := by
  have hr' := (zero_lt_one.trans_le hr).ne'
  by_cases hk : k <;> by_cases hl : l <;>
    simp [hk,hl,coin,bit] <;> field_simp <;> ring

omit [Fintype κ] in
private lemma keep_eq (A S : Finset κ) :
    keep A S = ∏ j ∈ A, (if j ∉ S then 1 else 0 : ℝ) := by
  rw [prod_boole,keep]
  by_cases h : Disjoint A S
  · rw [if_pos h, if_pos (show ∀ j ∈ A, j ∉ S from fun _ hj => disjoint_left.mp h hj)]
  rw [if_neg h, if_neg (show ¬ ∀ j ∈ A, j ∉ S from fun h' => h (disjoint_left.mpr fun {j} => h' j))]

theorem pair (hb : ∀ j, 1 ≤ b j) (S T : Finset κ) :
    bill b * ∑ s, law b s * (mark b S s * mark b T s) =
      ∑ A, extra b A * (keep A S * keep A T) := by
  let f := fun (U : Finset κ) (j : κ) (s : Bool) => if j ∈ U then bit (b j) s else 1
  have he (U : Finset κ) (s : κ → Bool) : mark b U s = ∏ j, f U j (s j) :=
    (Fintype.prod_ite_mem U (fun j => bit (b j) (s j))).symm
  simp_rw [he,law,← prod_mul_distrib]
  rw [bill,← Fintype.prod_sum (fun j s => coin (b j) s * (f S j s * f T j s)),
    ← prod_mul_distrib]
  unfold f
  simp_rw [local_pair _ (hb _)]
  rw [prod_one_add,powerset_univ]
  exact sum_congr rfl fun A _ => by rw [prod_mul_distrib,prod_mul_distrib,keep_eq,keep_eq]; rfl

private lemma gram {α : Type} [Fintype α] (p : α → ℝ) (c : ι → ℂ) (g : ι → α → ℝ) :
    ((∑ s, p s * ‖∑ i, c i * (g i s : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) * ((∑ s, p s * (g i s * g j s) : ℝ) : ℂ) := by
  simp_rw [Complex.ofReal_sum,Finset.mul_sum]
  rw [swapGram univ univ]
  exact sum_congr rfl fun s _ => sum_square c (fun i => g i s) _

/-- Full identity, retaining all cross terms, for any finite list of
occurrences indexed by ι and any assignment of issuing sets. -/
theorem deletions (hb : ∀ j, 1 ≤ b j) (c : ι → ℂ) :
    bill b * ∑ s, law b s * ‖∑ i, c i * (mark b (F i) s : ℂ)‖ ^ 2 =
      ∑ A, extra b A * ‖∑ i, c i * (keep A (F i) : ℂ)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,gram (law b) c (fun i => mark b (F i)),
    gram (extra b) c (fun i A => keep A (F i)),Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,← Complex.ofReal_mul,pair b hb]

theorem restore (hb : ∀ j, 1 ≤ b j) (c : ι → ℂ) :
    ‖∑ i, c i‖ ^ 2 ≤ bill b * ∑ s, law b s * ‖∑ i, c i * (mark b (F i) s : ℂ)‖ ^ 2 := by
  rw [deletions b F hb]
  refine le_trans ?_ (single_le_sum (fun A _ => mul_nonneg (extra_nn b hb A) (sq_nonneg _))
    (mem_univ (∅ : Finset κ)))
  simp [extra,keep]

end Signs
end CritFPTAS.CA1V2J.P16.Truth
end
