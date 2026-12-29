import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P1
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P13

/-!
# CA-1 v2, P14. Locality and the generating mean

CA1V2JSelected.lean:164–165 and readout.md:57–72. Arrival uses the
totalized prefix even if a continuation fails. At fixed slots the sign
and the replay multiplier are constant. The priority average can then
be taken separately at every chronological departure.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH CA2 ReadoutAsm

variable {d m t H' : ℕ}

namespace P14

open SCLevels ConcreteD

variable (x : Instc d) {w w' : Word d x.t}

private theorem vertex_trace (w : Word d x.t) (j : ℕ) :
    D6.vertex x w j = (trace x w j).getD x.P.root := by
  by_cases hj : j ≤ x.t
  · simp only [D6.vertex, SCB25.bareVtx, trace, dif_pos hj]
    cases x.P.bareRun (SCB25.wordPref w j hj) <;> rfl
  · simp [D6.vertex, SCB25.bareVtx, trace, hj]

/-- The slot test and the level search at a directional pivot depend only
on the arriving dart (levels.md:198–203). -/
private theorem dir_baseline (hd : 2 ≤ d) (L : Plan d) (η : D6.Draw x)
    (j : Fin (x.t+1)) (k : Fin d)
    (hv : D6.vertex x w j = D6.vertex x w' j)
    (hp : D6.vertex x w (j.val-1) = D6.vertex x w' (j.val-1)) :
    D6.baseline x w L η (.inr (j,k)) = D6.baseline x w' L η (.inr (j,k)) := by
  let i : D6.Index d x.t := .inr (j,k)
  have hi : D6.physical x w i = some (j.val,k) := rfl
  have hi' : D6.physical x w' i = some (j.val,k) := rfl
  have hr : D4.slotRoot x w j k = D4.slotRoot x w' j k := by
    unfold D6.vertex at hv hp
    simp only [D4.slotRoot, hv, hp]
  have hw : D6.weight x w i (some (j.val,k)) = D6.weight x w' i (some (j.val,k)) := by
    simp only [D6.weight, i, hr]
  have hc : D6.cut x w i (some (j.val,k)) = D6.cut x w' i (some (j.val,k)) := by
    simp only [D6.cut, hw, hv, hr]
    simp only [i, D6.tree, hv, hr]
  have he : D6.previous x w j = D6.previous x w' j := by
    simp only [D6.previous, hp]
  have hm : D6.promote x w η.status (some (j.val,k)) =
      D6.promote x w' η.status (some (j.val,k)) := by
    simp only [D6.promote, hv, he]
  have ht : D6.testAt x w hd (D6.physical x w) η.status i (bv η.redraw) =
      D6.testAt x w' hd (D6.physical x w') η.status i (bv η.redraw) := by
    funext r
    simp only [D6.testAt, rowS, LvRows.apre, D6.frame, hi, hi', D6.site, hc, hm,
      if_true, Option.map_some, Option.getD_some, hv, he]
  have hf : D6.first x w hd (D6.physical x w) η.status i (bv η.redraw) =
      D6.first x w' hd (D6.physical x w') η.status i (bv η.redraw) := by
    simp only [D6.first, ht, LvRows.R, D6.frame, hi, hi', hw]
  change D6.baseline x w L η i = D6.baseline x w' L η i
  have hj (u : Word d x.t) : D6.explicitJ x (D6.actual x u L η.status) i = false := rfl
  simp only [D6.baseline, hj, Bool.false_eq_true, ↓reduceIte]
  simp only [D6.atDepth, D6.actual, D6.represent, ellC, dif_pos hd, hf, rowT, LvRows.R,
    LvRows.apre, D6.frame, hi, hi', hw, hc, hm, if_true, Option.map_some,
    Option.getD_some, D6.direct, hv, hr]

/-- Full slots determine every physical side, the N2 markings and the
retained level for every row, including absent requests. -/
private theorem baseline_slots (L : Plan d) (η : D6.Draw x)
    (ht : trace x w = trace x w') (hs : ∀ j, slotChron w j = slotChron w' j) :
    D6.baseline x w L η = D6.baseline x w' L η := by
  have hv : D6.vertex x w = D6.vertex x w' := by
    funext j
    rw [vertex_trace, vertex_trace, ht]
  have hr : D4.slotRoot x w = D4.slotRoot x w' := by
    unfold D6.vertex at hv
    funext j k
    simp only [D4.slotRoot, hv]
  have hside : D6.sides x w = D6.sides x w' := by
    have he : D6.realSide x w = D6.realSide x w' := by
      funext j k
      simp only [D6.realSide, D6.departure, D6.previous, hr, hv, ht, hs]
    funext j
    ext k
    simp only [D6.sides, mem_filter, he]
  have hphy : D6.physical x w = D6.physical x w' := by
    funext i
    cases i <;> simp only [D6.physical, D6.request, hside]
  have hcmp : D6.comparisons x w = D6.comparisons x w' := by
    funext i a b
    have he : D6.tree x w = D6.tree x w' := by
      funext c
      simp only [D6.tree, hr, hv]
    have hcp : D6.counterparts x w i a = D6.counterparts x w' i a := by
      ext c
      simp only [D6.counterparts, mem_erase, mem_filter, hside]
    simp only [D6.comparisons, D6.protect, he, hv, hcp]
    rfl
  have hw : D6.weight x w = D6.weight x w' := by
    funext i l
    simp only [D6.weight, D6.markSum, D6.tree, hr, hv, hcmp]
  have hc : D6.cut x w = D6.cut x w' := by
    funext i l
    simp only [D6.cut, D6.tree, D6.marked, hr, hv, hw, hcmp]
  have hfr : D6.frame x w = D6.frame x w' := by
    have hp : D6.promote x w = D6.promote x w' := by
      funext s l
      cases l <;> simp only [D6.promote, D6.previous, hv]
    funext l s
    simp only [D6.frame, hc, hw, hp]
  have hf : D6.first x w = D6.first x w' := by
    have he : D6.testAt x w = D6.testAt x w' := by
      funext hd l s i σ r
      cases hl : l i <;> simp only [D6.testAt, hl, D6.site, D6.previous, hv, hfr]
      rfl
    funext hd l s i σ
    simp only [D6.first, he, hfr]
  have hsh : D6.short x w = D6.short x w' := by
    funext L' i l
    cases i <;> cases l <;> simp only [D6.short, D4.depth, hr]
    rfl
  have hact : D6.actual x w L η.status = D6.actual x w' L η.status := by
    simp only [D6.actual, D6.represent, hsh, hw, hf, hfr, hphy]
  funext i
  simp only [D6.baseline, D6.atDepth, D6.direct, hact, hphy, hv, hr]

private theorem forecasts (L : Plan d) (p : Par) (η : Ω L p x)
    (ht : trace x w = trace x w') (hs : ∀ j, slotChron w j = slotChron w' j) :
    (∀ n, fore L p x w η n = fore L p x w' η n) ∧
    (∀ a b, env L p x w η a b = env L p x w' η a b) := by
  have he := baseline_slots x L (D6.observed x L p η.1) ht hs
  constructor
  · intro n
    have hside : D9.side L p x w η n = D9.side L p x w' η n := by
      funext role leaf
      simp only [D9.side, he]
    simp only [fore, hside, D6.Bsl, he]
  · intro a b
    simp only [env, D6.Wenv, he]

private theorem addr_congr (L : Plan d) (p : Par) (n : Name L p x)
    (ht : trace x w (procTime (iv L p x n)) = trace x w' (procTime (iv L p x n))) :
    D9.address L p x w n = D9.address L p x w' n := by
  have hv : D6.vertex x w (procTime (iv L p x n)) = D6.vertex x w' (procTime (iv L p x n)) := by
    rw [vertex_trace, vertex_trace, ht]
  exact congrArg (fun v => D7.address L p x v n) hv

private theorem coef_congr (Q : Quadrature d m) (L : Plan d) (p : Par)
    (ρ ρ' : Fin x.t → Fin m) (η : Ω L p x) (n : Name L p x)
    (ht : trace x w (procTime (iv L p x n)) = trace x w' (procTime (iv L p x n)))
    (hs : ∀ i : ℕ, ((iv L p x n).cls = true → i < (procTime (iv L p x n)).val) →
      slotChron w i = slotChron w' i)
    (he : ∀ k : Fin x.t, k.val ∈ (iv L p x n).times → (iv L p x n).cls ≠ true →
      letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    coef Q L p x w ρ η n = coef Q L p x w' ρ' η n := by
  have ha := addr_congr x L p n ht
  have hu := D9.slots_congr (iv L p x n) hs
  unfold coef
  refine sum_congr rfl fun j _ => ?_
  let I := (fiber L p x n).get j
  have hf := ((D9.mem_fiber L p x n I).mp (List.get_mem _ j)).2
  obtain ⟨_, _, _, _, _, htimes, _, hdir⟩ := hf
  have hp : D9.priorityFactor Q I.hist.src w ρ = D9.priorityFactor Q I.hist.src w' ρ' := by
    apply D9.priority_congr
    intro k hk
    refine he k (htimes k hk) fun hc => ?_
    exact notMem_empty k (hdir hc ▸ hk)
  simp only [D9.scalar, ha, hu, I, hp]

end P14

section Locality

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

open CritFPTAS.CA1V2J.P14

set_option maxHeartbeats 700000 in
/-- The five locality clauses of the packed engine (CA1V2JSelected.lean:164). -/
theorem out.locl_proof (hx : OK (L₀).K ε p x) : FieldLocl M₀ := by
  dsimp only [FieldLocl, Engine.model, CA2.pack, Engine.tpl, kit]
  intro w w' ρ ρ' η
  have ht (j : ℕ) (hs : ∀ i < j, slotChron w i = slotChron w' i) :
      trace x w j = trace x w' j := by
    by_cases hj : j ≤ x.t
    · exact pref_proof hd Q ε h p x hx w w' j hj hs
    · simp [trace, hj]
  have hf (hs : ∀ i, slotChron w i = slotChron w' i) :=
    forecasts x L₀ p η (funext fun j => ht j fun i _ => hs i) hs
  refine ⟨fun hs => (hf hs).1, fun hs => (hf hs).2, ?_, ?_, ?_⟩
  · intro j hs k
    have hv (l : ℕ) (hl : l ≤ j) : D6.vertex x w l = D6.vertex x w' l := by
      rw [vertex_trace, vertex_trace, ht l fun i hi => hs i (hi.trans_le hl)]
    change bs L₀ p x w η j k = bs L₀ p x w' η j k
    unfold bs D6.Bsl
    split
    · exact congrArg Complex.ofReal (dir_baseline x hd L₀ (D6.observed x L₀ p η.1)
        ⟨j, by assumption⟩ k (hv j le_rfl) (hv (j-1) (Nat.sub_le _ _)))
    · rfl
  · intro n a ha _ hs he
    cases Option.some.inj ha
    exact coef_congr x (w := w) (w' := w') Q L₀ p ρ ρ' η n
      (ht (procTime (iv L₀ p x n)) fun i _ => hs i) (fun i _ => hs i)
      (fun k hk _ => he k hk)
  · intro n a ha hc he
    have hj := ((CA1V2J.names_proof hd Q ε h p x hx n).1 a ha).2.2.2 hc
    cases Option.some.inj ha
    have hs : ∀ i < (procTime (iv L₀ p x n)).val, slotChron w i = slotChron w' i := by
      intro i hi
      have hi' := hi.trans hj
      simp only [slotChron, dif_pos hi', (he ⟨i,hi'⟩ hi).1]
    exact coef_congr x (w := w) (w' := w') Q L₀ p ρ ρ' η n (ht _ hs) (fun i hi => hs i (hi hc))
      (fun _ _ hn => (hn hc).elim)

alias locl_proof := out.locl_proof
end Locality

namespace P14
open AH.N.RD8S (slotL piS slotChron_eq_iff)

section Generating
variable (Q : Quadrature d m) (a : SchedInterval (t+1) H') (w : Word d t)
  (ρ : Fin t → Fin m)

open Classical in
private def windowWeight (w' : Word d t) (ρ' : Fin t → Fin m) : ℂ :=
  if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
      (∀ k : Fin t, k.val ∉ a.times → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k))
    then ((∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ a.times),
      (d : ℝ) * genLaw Q (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0

/-- Use the generating law inside the window and fix the pair everywhere
else (pivots.md:133–137). -/
private def pairWeight (k : Fin t) (e : Letter d × Fin m) : ℝ :=
  if k.val ∈ a.times then piS Q (fun _ : Fin 1 => slotL (letterAt w k)) 0 e
  else if e = D3.draw w ρ k then 1 else 0

private theorem weight_prod (w' : Word d t) (ρ' : Fin t → Fin m) :
    windowWeight Q a w ρ w' ρ' =
      ((∏ k, pairWeight Q a w ρ k (D3.draw w' ρ' k) : ℝ) : ℂ) := by
  classical
  unfold windowWeight
  split
  · next h =>
      rw [prod_filter]
      apply congrArg Complex.ofReal
      apply prod_congr rfl
      intro k _
      have he : slotL (letterAt w' k) = slotL (letterAt w k) :=
        ((slotChron_eq_iff w w').mp h.1 (Fin.rev k)).symm
      by_cases hk : k.val ∈ a.times
      · simp only [pairWeight, hk, if_true, piS, D3.draw, he]
      · have hdraw : D3.draw w' ρ' k = D3.draw w ρ k :=
          Prod.ext (h.2 k hk).1.symm (h.2 k hk).2.symm
        simp only [pairWeight, if_neg hk, hdraw, if_true]
  · next h =>
      suffices hz : ∏ k, pairWeight Q a w ρ k (D3.draw w' ρ' k) = 0 by
        rw [hz, Complex.ofReal_zero]
      by_contra hn
      have hne (k : Fin t) : pairWeight Q a w ρ k (D3.draw w' ρ' k) ≠ 0 :=
        fun hz => hn (prod_eq_zero (mem_univ k) hz)
      have hout (k : Fin t) (hk : k.val ∉ a.times) : D3.draw w' ρ' k = D3.draw w ρ k := by
        by_contra hdiff
        exact hne k (by simp only [pairWeight, if_neg hk, if_neg hdiff])
      apply h
      constructor
      · apply (slotChron_eq_iff w w').mpr
        intro j
        have he : slotL (letterAt w' (Fin.rev j)) = slotL (letterAt w (Fin.rev j)) := by
          by_cases hj : (Fin.rev j).val ∈ a.times
          · by_contra hdiff
            apply hne (Fin.rev j)
            simp only [pairWeight, hj, if_true, piS, D3.draw]
            exact if_neg hdiff
          · exact congrArg (fun z => slotL z.1) (hout _ hj)
        simpa only [letterAt, Fin.rev_rev] using he.symm
      · intro k hk
        exact Prod.mk.inj (hout k hk).symm

/-- Reversing the raw clock sends the pair of functions to chronological
draws, with one independent factor at each position. -/
private theorem sum_draw_prod (f : Fin t → Letter d × Fin m → ℝ) :
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m, ∏ k, f k (D3.draw w' ρ' k) =
      ∏ k, ∑ e, f k e := by
  let E : Word d t × (Fin t → Fin m) ≃ D3.Draw d m t :=
    (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Letter d) (fun _ => Fin m)).symm.trans
      (Equiv.arrowCongr Fin.revPerm (Equiv.refl _))
  rw [← Fintype.sum_prod_type', Fintype.prod_sum]
  exact Fintype.sum_equiv E _ _ fun _ => rfl

private theorem priority_zero (s : Source d t)
    (ht : ∀ k ∈ s.centered, k.val ∈ a.times) (hn : s.centered.Nonempty) :
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      windowWeight Q a w ρ w' ρ' * (D9.priorityFactor Q s w' ρ' : ℂ) = 0 := by
  let f (k : Fin t) (e : Letter d × Fin m) := pairWeight Q a w ρ k e *
    (if k ∈ s.centered then D9.residual Q (D2.row s k) e else 1)
  have hz : ∏ k, ∑ e, f k e = 0 := by
    obtain ⟨k,hk⟩ := hn
    apply prod_eq_zero (mem_univ k)
    simp only [f, pairWeight, ht k hk, hk, if_true]
    exact D9.residual_mean Q (D2.row s k) (slotL (letterAt w k))
  let c := ∏ k ∈ univ \ s.centered, D9.meanFactor Q (D2.row s k)
  calc
    _ = (((∑ w' : Word d t, ∑ ρ' : Fin t → Fin m, ∏ k, f k (D3.draw w' ρ' k)) * c : ℝ) : ℂ) := by
      simp only [sum_mul, Complex.ofReal_sum]
      refine sum_congr rfl fun w' _ => sum_congr rfl fun ρ' _ => ?_
      rw [weight_prod, ← Complex.ofReal_mul]
      simp only [f, prod_mul_distrib, prod_ite_mem_eq, D9.priorityFactor, c, mul_assoc]
    _ = 0 := by rw [sum_draw_prod, hz, zero_mul, Complex.ofReal_zero]

end Generating

/-- At given slots the address and the entire normalized replay can be
held fixed, including the physical sign (packets.md:108–110). -/
private theorem scalar_zero (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (n : Name L p x) (hP : kind L p x n = NKind.P) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (ht : ∀ w' : Word d x.t, (∀ j, slotChron w j = slotChron w' j) →
      trace x w (procTime (iv L p x n)) = trace x w' (procTime (iv L p x n)))
    (I : Part d x.t) (hi : I ∈ fiber L p x n) :
    ∑ w' : Word d x.t, ∑ ρ' : Fin x.t → Fin m,
      windowWeight Q (iv L p x n) w ρ w' ρ' * D9.scalar Q L p x w' η ρ' n I = 0 := by
  have hk : n.val.key.kind = .P := by
    unfold kind at hP
    cases he : n.val.key.kind <;> simp [he, RD4L.toNKind] at hP ⊢
  obtain ⟨_, _, _, _, _, htimes, hcent, _⟩ := ((D9.mem_fiber L p x n I).mp hi).2
  let a := iv L p x n
  let c := (1 + D7.sign L p x η (D9.address L p x w n)) *
    D9.multiplier L p x (D9.slots a w) η a.cls I
  calc
    _ = (∑ w' : Word d x.t, ∑ ρ' : Fin x.t → Fin m,
        windowWeight Q a w ρ w' ρ' * (D9.priorityFactor Q I.hist.src w' ρ' : ℂ)) * c := by
      simp only [sum_mul]
      refine sum_congr rfl fun w' _ => sum_congr rfl fun ρ' _ => ?_
      by_cases he : ∀ j, slotChron w j = slotChron w' j
      · have ha := addr_congr x L p n (ht w' he)
        have hu : D9.slots a w = D9.slots a w' := D9.slots_congr a (fun i _ => he i)
        dsimp only [a] at hu
        simp only [D9.scalar, c, ← ha, ← hu, a]
        ac_rfl
      · simp [windowWeight, he, a]
    _ = 0 := by rw [priority_zero Q a w ρ I.hist.src htimes (hcent hk), zero_mul]

/-- Commute the draw sum with a sum indexed by occurrences, preserving
multiplicity as in ReadoutAsm4N_pcent_model4.lean:49–85. -/
private theorem sum_coefficients {ι : Type} [Fintype ι]
    (b : Word d t → (Fin t → Fin m) → ℂ)
    (v : Word d t → (Fin t → Fin m) → ι → ℂ) (F : ι → RPol)
    (hv : ∀ i, ∑ w, ∑ ρ, b w ρ * v w ρ i = 0) :
    ∑ w, ∑ ρ, b w ρ • (∑ i, MvPolynomial.C (v w ρ i) * F i) = 0 := by
  simp only [smul_sum, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul, ← map_sum, hv, map_zero, zero_mul]

end P14

section Centering
open CritFPTAS.CA1V2J.P14
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

set_option maxHeartbeats 700000 in
/-- Every P coefficient has zero conditional generating mean at each
fixed hidden draw (CA1V2JSelected.lean:165). -/
theorem out.pcent_proof (hx : OK (L₀).K ε p x) : FieldPcent M₀ := by
  dsimp only [FieldPcent, Engine.model, CA2.pack, Engine.tpl, kit]
  intro n a ha hP w ρ η
  cases Option.some.inj ha
  let f := fiber L₀ p x n
  let j := procTime (iv L₀ p x n)
  have ht (w' : Word d x.t) (hs : ∀ i, slotChron w i = slotChron w' i) :
      trace x w j = trace x w' j :=
    pref_proof hd Q ε h p x hx w w' j (Nat.le_of_lt_succ j.isLt) (fun i _ => hs i)
  exact sum_coefficients (windowWeight Q (iv L₀ p x n) w ρ)
    (fun w' ρ' i => D9.scalar Q L₀ p x w' η ρ' n (f.get i))
    (fun i => RD12L.d7Mono (f.get i).intrinsic (f.get i).cost 0 0)
    (fun i => scalar_zero Q L₀ p x n hP w ρ η ht (f.get i) (List.get_mem _ i))

alias pcent_proof := out.pcent_proof
end Centering

end CritFPTAS.CA1V2J
end
