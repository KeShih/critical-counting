import CritFPTAS.CA1V2_P16K3_ReqMoment
import CritFPTAS.CA1V2_P16K3_ReqEdges
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! For one selected edge it suffices to drop the routes from its
coupling weight. The forecast term of Z8 applies at every label.
This estimate does not spend the uniform label bound. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ) (e : P7.Entry d)
local notation "a₂" => (aZ2 hd ε)
local notation "r₀" => (D0.small hd ε / 128)
local notation "L₀" => (plan hd Q ε h)
local notation "C₁" => (C_z4Row hd ε h)
local notation "C₂" => (factor hd ε * C_Z2_D0 hd ε h)

def limit : ℝ := 2 * C₁ * max 1 C₂

theorem limit_nn : 0 ≤ limit hd ε h :=
  mul_nonneg (mul_nonneg (by norm_num) (C_z4Row_nonneg hd ε h)) (le_trans zero_le_one (le_max_left ..))

local notation "A₀" => (P7.ask x w hd e)
local notation "F₀" => (fixed hd Q ε h p x ht w hw η b)
local notation "W₀" => (z4EdgeW hd Q ε h p x w e)

theorem fore_le (a : D8.Request x) (lab : D8.Label x) (l : ShortLabel (d - 1)) :
    edgeMass hd Q ε h x a lab l ≤ edgeMass hd Q ε h x a lab .forecast := by
  have he : epsZ8 hd ε ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold decRate
    rw [div_le_one (by positivity)]
    linarith)
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
  · unfold dpow
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos (d-1)) (neg_le_neg ?_)
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (sub_nonneg.mpr he)
    simp only [ShortLabel.routes, unionLen, List.foldr_cons, List.foldr_nil, union_empty]
    exact card_le_card subset_union_left
  · unfold D8.massAt
    split
    · exact le_rfl
    · unfold z1W
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> positivity)

theorem single_root (u : W2.CanonPart d x.t) :
    W₀ u ≤ C₁ * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) *
      P8.mass L₀ x A₀ (canonDeliveries x w u) [] := by
  let D := canonDeliveries x w u
  have hf := full_z8 hd Q ε h x A₀ D {ShortLabel.forecast}
    (allPos_slot_length_le hd x w (A₀).idx e.2.1.rho)
    (by simp [ShortLabel.routes,ShortLabel.gDist])
  have hz : W₀ u ≤ full hd Q ε h x A₀ D ShortLabel.forecast := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [hd'] : 0 ≤ (d : ℝ) - 1)) (Cz4All_nonneg hd ε h)
    unfold z4EdgeW
    dsimp only
    cases reqShortLabel hd Q ε h p x A₀ with
    | none => exact mul_nonneg hn (sum_nonneg fun _ _ => edgeMass_nonneg ..)
    | some l => exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => fore_le hd Q ε h x _ _ _) hn
  simp only [z8Sum, sum_singleton, ShortLabel.m0, ShortLabel.gDist,
    ShortLabel.routes, unionLen, List.foldr_nil, card_empty, Nat.cast_zero, zero_add, mul_zero,
    Real.exp_zero, one_mul] at hf
  exact hz.trans hf

theorem fixed_cap (hb : Fits hd Q ε h x w b) (i t : ℕ) (hi : i ≤ x.t) (ht' : t ≤ x.t) :
    F₀ i t ≤ max 1 C₂ * min 1 (F₀ i t) := by
  have hn := fixed_nn hd Q ε h p x ht w hw η b i t
  rcases le_total (F₀ i t) 1 with hl | hl
  · rw [min_eq_right hl]
    exact le_mul_of_one_le_left hn (le_max_left ..)
  · rw [min_eq_left hl,mul_one]
    exact ((single_le_sum (f := fun j => F₀ j t)
      (fun _ _ => fixed_nn ..) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (fixed_col hd Q ε h p x ht w hw η b hb t ht')).trans (le_max_right ..)

theorem emit_card {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) :
    (canonEmitPivots x (W2.canonPart L₀ p I)).card ≤ 2 := by
  have hd' := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨hf,_,_,_,_,hb⟩ := ReqLayout.front_spec hd' hI
  let f := fun q : D4.Inc d => q.2.nm.map fun _ => q.1.pos
  have hn : (ReqLayout.front I).filterMap f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro r hr
    obtain ⟨ij,_,hij⟩ := P7K.S3w.forall₂_mem hf hr
    simp only [D4.stopped] at hij
    split at hij
    · obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hij
      rfl
    · simp at hij
  have hle : (ReqLayout.back I).length ≤ 2 := by
    refine hb.trans ?_
    cases D4.terminal I.hist <;> simp [Item.free]
  have he : D4.rows I.recd = ReqLayout.front I ++ ReqLayout.back I :=
    (List.take_append_drop _ _).symm
  unfold canonEmitPivots
  refine (card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  change ((D4.rows I.recd).filterMap f).length ≤ 2
  rw [he,List.filterMap_append,hn,List.nil_append]
  exact (List.length_filterMap_le _ _).trans hle

/-- For a paid edge choose an emitting time with the same normalized kernel
as the full-menu bound. The scalar and matrix allocation policies both
use the raw Z4 inequality supplied as the final hypothesis. -/
theorem paid_one (hb : Fits hd Q ε h x w b) (hx : OK (L₀).K ε p x)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    (hactive : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e)
    (hmem : e ∈ P7.ordered x c) {u : W2.CanonPart d x.t}
    (htgt : ∃ I ∈ c, W2.canonPart L₀ p I = u)
    {E : ℝ} (hE : 0 < E) (hE' : E ≤ W₀ u) :
    ∃ t ∈ canonEmitPivots x u,
      Real.exp (-(charge hd Q ε h p x w η b
        ⟨min e.2.1.pos x.t,Nat.lt_succ_of_le (min_le_right ..)⟩)) * E ≤
      limit hd ε h *
        Real.exp (r₀ * (foreLen e.1 e.2 : ℝ) - 3 * a₂ / 4 * (e.2.1.rho : ℝ)) *
        min 1 (F₀ e.2.1.pos t) := by
  obtain ⟨idx,hi⟩ := Option.isSome_iff_exists.mp hactive.1
  have hp : e.2.1.pos = posOf x (A₀).idx := by
    simp only [P7.ask,hi,Option.getD_some]
    exact (valid_index hd Q ε h p x w c hx.1 hc hmem hi).2
  have hz : W₀ u ≠ 0 := (hE.trans_le hE').ne'
  obtain ⟨y,hy,lab,hl,_⟩ := z4EdgeW_support hd Q ε h p x w hz
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hj : e.2.1.pos ≤ x.t := by
    obtain ⟨I,hI,hI'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hI'
    rw [← hq']
    exact (P7.placement_info L₀ p x w hx.1 hg hc hI hq).2.1
  obtain ⟨ha,hc'⟩ : (∀ q ∈ D4.rows u.core.recd, q.2.nm.isSome → q.1.pos ≤ x.t) ∧
      (canonEmitPivots x u).card ≤ 2 := by
    obtain ⟨I,hI,rfl⟩ := htgt
    exact ⟨fun _ hq _ => (P7.placement_info L₀ p x w hx.1 hg hc hI hq).2.1,
      emit_card hd Q ε h p x w hc hI⟩
  obtain ⟨t,ht₁,ht₂,D,_,hD,hm⟩ := emit_time hd Q ε h x w A₀ u ⟨lab,hl⟩ hc' ha
  refine ⟨t,ht₁,?_⟩
  have hC := C_z4Row_nonneg hd ε h
  have hcost : E ≤ (2 * C₁) * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) *
      P8.mass L₀ x A₀ D [] := by
    refine (((hE'.trans (single_root hd Q ε h p x w e u)).trans
      (mul_le_mul_of_nonneg_left hm (mul_nonneg hC (Real.exp_pos _).le)))).trans_eq ?_
    ring
  have hh := root_discount_fore hd Q ε h p x ht w hw η b e hactive.1 hp hactive.2.2.1 hj
    t ht₂ D hD ⟨y,hy⟩ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hcost
  have hi₀ : (⟨min e.2.1.pos x.t,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (x.t + 1)) =
      ⟨e.2.1.pos,Nat.lt_succ_of_le hj⟩ := Fin.ext (min_eq_left hj)
  rw [hi₀]
  refine (hh.trans (mul_le_mul_of_nonneg_left
    (fixed_cap hd Q ε h p x ht w hw η b hb _ _ hj ht₂)
    (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.exp_pos _).le))).trans_eq ?_
  unfold limit
  rw [sub_eq_add_neg,add_comm (r₀ * (foreLen e.1 e.2 : ℝ))]
  ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
