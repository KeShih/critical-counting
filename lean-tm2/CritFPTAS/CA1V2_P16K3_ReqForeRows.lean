import CritFPTAS.CA1V2_P16K3_ReqForeRoot
import CritFPTAS.CA1V2_P16K3_ReqLift
import CritFPTAS.CA1V2_P16K3_ReqSelfPrice

/-! A forecast, whether directional or one named side of an ordinary
word, has no trajectory or finite alternative. The full recorded change
radius is summed with the same measure as a non-change label. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFore
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "V₀" => (root hd Q ε h p x w η)
local notation "F₀" => (foreTermPrice hd ε h)
local notation "Z₀" => (edgeCap hd Q ε h p x w)
local notation "P₀" => (offPrice hd Q ε h p x w η H)

def row (e : P7.Entry d) : ℝ :=
  P₀ e * (if e.2.1.term = .z4 then Z₀ e else 1)

def raise (q : RowD) := Real.exp
  (ν₀ * ((q.kappa:ℝ)+1) + 8 * σ₀ * ((q.suppWin.card:ℝ)+2) + s₀ * (2 + (q.traj:ℝ)))

def factor (k : ℕ) := Real.exp (ν₀ + 16 * σ₀ + 2*s₀) * Real.exp (3*s₀/2*k)
local notation "R₀" => (row hd Q ε h p x w η H)
local notation "A₀" => (factor hd ε h)

theorem row_nn (e : P7.Entry d) : 0 ≤ R₀ e :=
  mul_nonneg (offPrice_nn ..) (ite_nonneg (edgeCap_nn ..) zero_le_one)

theorem factor_pos (k : ℕ) : 0 < A₀ k := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem walk_zero {c : List (Part d x.t)} {hist : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L₀ p x w hist) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hf : e.2.1.ch = .fore) : walkCost e.2.1 = 0 := by
  obtain ⟨I,hI,q,hq,rfl⟩ := P7K.S4c.mem_ordered x he
  rw [show D4.rows I.recd = ReqLayout.front I ++ ReqLayout.back I
      from (List.take_append_drop _ _).symm] at hq
  rcases List.mem_append.mp hq with ha|ha
  · have hq' := front_ch hd Q ε h p x w c hc hI ha
    change q.1.ch = .fore at hf
    rw [hf] at hq'
    contradiction
  · exact (back_info hd Q ε h p x w c hc hI ha).2 hf

theorem raise_eq (q : RowD) (hq : walkCost q = 0) :
    raise hd ε h q = Real.exp (ν₀ + 16 * σ₀ + 2*s₀) * Real.exp (ν₀ * (q.kappa:ℝ)) := by
  have hq' : q.traj = 0 ∧ q.alt = none := by
    cases hx : q.alt <;> simp [walkCost,hx] at hq ⊢
    omega
  rw [raise,← Real.exp_add,RowD.suppWin,hq'.2,hq'.1]
  simp only [card_empty,Nat.cast_zero]
  congr 1
  ring

private theorem len_le (I : IRec2 d) (q : D4.Inc d) {k : D6.Index d x.t}
    (hi : D6.index x I q = some k) (w : Word d x.t) : k.len ≤ I.base.term.span := by
  let b : D8.Request x := ⟨w,I,q,k⟩
  by_cases hn : q.2.nm.isSome
  · obtain ⟨j,hj,_,hl,_⟩ := P7.ordinary_index x b hi hn
    change k = .inl j at hj
    rw [hj]
    exact hl.le
  · obtain ⟨j,s,hj,_⟩ := P7.directional_index x b hi (Option.not_isSome_iff_eq_none.mp hn)
    change k = .inr (j,s) at hj
    rw [hj]
    exact Nat.zero_le _

theorem regular (c : List (Part d x.t)) (o : P7.Occ x c)
    (hf : ((P7.ordered x c).get o).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get o).2.1.term ≠ .z4)
    (hw : walkCost ((P7.ordered x c).get o).2.1 = 0) :
    let e := (P7.ordered x c).get o
    Real.exp (ν₀ * e.2.1.kappa) * fixedForecast hd Q ε h p x w η c o ≤
      F₀ e.2 * Real.exp (3*s₀/2*e.1.base.term.span) := by
  dsimp only
  cases hi : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 with
  | none =>
    simp only [fixedForecast,hi,mul_zero]
    exact mul_nonneg (foreTermPrice_nn ..) (Real.exp_pos _).le
  | some k =>
    refine (mul_le_mul_of_nonneg_left
      (fixedForecast_le hd Q ε h p x w η c o k hi hf hz) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc,tilt_decay,hw,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,
      amplitude_span,← mul_assoc,foreTermPrice,if_neg hz]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (foreWeight_nn ..) (amplitude_nn ..))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (len_le x _ _ hi w))
      (div_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (by norm_num))

theorem tilted (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {c : List (Part d x.t)} (hc : c ∈ C₀) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hf : e.2.1.ch = .fore) (h0 : walkCost e.2.1 = 0) :
    Real.exp (ν₀ * e.2.1.kappa) * R₀ e ≤
      F₀ e.2 * Real.exp (3*s₀/2*e.1.base.term.span) * V₀ (ReqStop.issuer x e) := by
  by_cases hz : e.2.1.term = .z4
  · have hκ : e.2.1.kappa = 1 + e.2.1.rho := by
      cases ha : e.2.1.alt <;> simp [walkCost,ha,RowD.kappa,hz] at h0 ⊢
      all_goals omega
    have hR : R₀ e = Z₀ e := by simp only [row,offPrice,if_pos hz,one_mul]
    rw [hR,hκ,foreTermPrice,if_pos hz]
    refine (mul_le_mul_of_nonneg_left (edge_le hd Q ε h p x w η hr hc he hf)
      (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zWeight_nn ..)
      (Real.one_le_exp_iff.mpr (mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (by norm_num))
        (Nat.cast_nonneg _)))) (root_nn ..)
  · obtain ⟨o,rfl⟩ := List.mem_iff_get.mp he
    rw [row,if_neg hz,mul_one]
    refine (mul_le_mul_of_nonneg_left (fixed_le hd Q ε h p x w η H hr ht hw hc o hf hz)
      (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (regular hd Q ε h p x w η c o hf hz h0) (root_nn ..)

theorem actual (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {c : List (Part d x.t)} (hc : c ∈ C₀) {hist : List (Replay d x.t)}
    (hdc : c ∈ D4.decorate L₀ p x w hist) {e : P7.Entry d} (he : e ∈ P7.ordered x c)
    (hf : e.2.1.ch = .fore) :
    raise hd ε h e.2.1 * R₀ e ≤
      A₀ e.1.base.term.span * F₀ e.2 * V₀ (ReqStop.issuer x e) := by
  have h0 := walk_zero hd Q ε h p x w hdc he hf
  rw [raise_eq hd ε h e.2.1 h0,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (tilted hd Q ε h p x w η H hr ht hw hc he hf h0) (Real.exp_pos _).le).trans_eq ?_
  unfold factor
  ring

theorem self_place (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst) :
    ∃ j : P16K.Comp hd Q ε h p x w, ∃ I ∈ (C₀).get j.1, I.recd = u.core.recd := by
  obtain ⟨j,he,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hγ
  have hu' := List.mem_toFinset.mp (show u ∈ (((C₀).get j.1).map (canonPart L₀ p)).toFinset by
    rw [he]
    exact hu)
  obtain ⟨I,hI,hU⟩ := List.mem_map.mp hu'
  exact ⟨j,I,hI,congrArg (fun a => a.core.recd) hU⟩

private theorem ordered_mem {c : List (Part d x.t)} {I : Part d x.t} (hI : I ∈ c)
    {r : IRec2 d} (hU : I.recd = r) {q : D4.Inc d} (hq : q ∈ D4.rows r) :
    (r,q) ∈ P7.ordered x c := by
  subst r
  exact List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩

theorem component_actual (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (j : P16K.Comp hd Q ε h p x w) {e : P7.Entry d}
    (he : e ∈ P7.ordered x ((C₀).get j.1)) (hf : e.2.1.ch = .fore) :
    raise hd ε h e.2.1 * R₀ e ≤
      A₀ e.1.base.term.span * F₀ e.2 * V₀ (ReqStop.issuer x e) :=
  actual hd Q ε h p x w η H hx.1 ht (x.P.sdl_bareLive_of_live w hw)
    (c := (C₀).get j.1) (List.get_mem C₀ j.1)
    (hist := ((C₀).get j.1).map Part.hist)
    (ReqLayout.decorated hd Q ε h p x w hx j) (e := e) he hf

theorem self_actual (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    {q : D4.Inc d} (hq : q ∈ D4.rows u.core.recd) (hf : q.1.ch = .fore) :
    raise hd ε h q.1 * R₀ (u.core.recd,q) ≤
      A₀ u.core.recd.base.term.span * F₀ q * V₀ (ReqStop.issuer x (u.core.recd,q)) := by
  obtain ⟨j,I,hI,hU⟩ := self_place hd Q ε h p x w η hx hw hγ hu
  exact component_actual hd Q ε h p x w η H hx ht hw j (e := (u.core.recd,q))
    (ordered_mem x (c := (C₀).get j.1) (I := I) hI hU hq) hf

theorem edge_row (G : Finset (CanonPart d x.t)) (u : CanonPart d x.t)
    (e : P7.Entry d) (hu : unitFixedRow L₀ p x w hd η e ≠ 0) :
    P₀ e * (if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e
      then selfEdge hd Q ε h p x w G e u else 1) ≤ R₀ e := by
  rw [row,active_iff hd Q ε h p x w η hu]
  refine mul_le_mul_of_nonneg_left ?_ (offPrice_nn ..)
  split
  · unfold selfEdge
    split
    · exact min_le_right _ _
    · exact edgeCap_nn ..
  · exact le_rfl
end CritFPTAS.CA1V2J.P16.P16K3.ReqFore
end
