import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K3_JointApply
import CritFPTAS.CA1V2_P16K3_JointFore

/-! The fixed template of a placement carries the remaining terminal prices
once the stopped rows have been paid for. Its row choices are independent
of scalar and matrix targets. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
  (hx : OK (plan hd Q ε h).K ε p x)
  (F : IRec2 d → Inc d → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)
local notation "β₀" => (D0.tube hd ε h)
local notation "I₀" => (Joint.owner hd Q ε h p x w)
local notation "P₀" => (Joint.pick hd Q ε h p x w)

local notation "s₀" => (D0.small hd ε)

def foreTermPrice (q : Inc d) :=
  if q.1.term = .z4 then zWeight hd ε h q.1.rho
  else foreWeight hd ε h q.1.term * amplitude hd ε h 0

theorem foreTermPrice_nn (q : Inc d) : 0 ≤ foreTermPrice hd ε h q :=
  ite_nonneg (zWeight_nn ..) (mul_nonneg (foreWeight_nn ..) (amplitude_nn ..))

theorem foreTermPrice_sum (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) :
    (∑ q ∈ (Joint.bucket (atSlot L x w wd i name s)).filter (fun q => q.1.ch = .fore),
      foreTermPrice hd ε h q) ≤ zMenu hd ε h + foreMenu hd ε h * amplitude hd ε h 0 := by
  refine Joint.fore_slot_sum L x w wd i name s (foreTermPrice hd ε h)
    (fun t => foreWeight hd ε h t * amplitude hd ε h 0) (zWeight hd ε h)
    ?_ (zLevel_sum hd ε h) (fun _ _ _ => le_rfl)
  intro T
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (foreWeight_sum hd ε h T) (amplitude_nn ..)

theorem amplitude_span (n : ℕ) :
    amplitude hd ε h n = amplitude hd ε h 0 * Real.exp (3 * s₀ / 2 * n) := by
  rw [show 3 * s₀ / 2 * n = s₀ * (n : ℝ) + s₀ * (n : ℝ) / 2 by ring,Real.exp_add]
  simp only [amplitude,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,one_mul]
  ring

theorem foreTermPrice_le (I : IRec2 d) (q : Inc d) (hw : walkCost q.1 = 0) :
    (if q.1.term = .z4 then zCode hd Q ε h p x w I q else foreCode hd ε h I q) ≤
      foreTermPrice hd ε h q * Real.exp (3 * s₀ / 2 * I.base.term.span) := by
  unfold foreTermPrice
  split
  · refine (zCode_le hd Q ε h p x w I q).trans ?_
    rw [hw,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    exact le_mul_of_one_le_right (zWeight_nn ..) (Real.one_le_exp_iff.mpr
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (by norm_num))
        (Nat.cast_nonneg _)))
  · rw [foreCode,hw,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,amplitude_span hd ε h,← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (foreWeight_nn ..) (amplitude_nn ..))
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (by norm_num))
    exact Nat.cast_le.mpr (by unfold foreLen; split <;> omega)

theorem walkCost_fore {L : Plan d} {x : Instc d} {w : Word d x.t} {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {q : Inc d}
    (hq : q ∈ Joint.bucket (atSlot L x w wd i name s)) (hf : q.1.ch = .fore) :
    walkCost q.1 = 0 := by
  rw [(Joint.bucket_fore hq hf).1]
  rfl


section Direct
open ReqLayout (front back listEntries)
variable (c : List (Part d x.t))

theorem back_info {hist : List (Replay d x.t)} (hc : c ∈ decorate L₀ p x w hist)
    {I : Part d x.t} (hI : I ∈ c) {q : Inc d} (hq : q ∈ back I) :
    q.1.ch ≠ .stop ∧ (q.1.ch = .fore → walkCost q.1 = 0) := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp (Joint.offered_mem hc hI)
  have hp : Joint.plain q ∈ b.map Joint.offered := by
    rw [he]
    exact List.mem_map_of_mem hq
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp hp
  obtain ⟨wd,i,name,s,hr⟩ := P7K.S1.atSlot_of_terminal hb r hr
  have hslot : Joint.plain q ∈ Joint.bucket (atSlot L₀ x w wd i name s) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,heq⟩)
  have hspec : (Joint.plain q).1.ch = q.1.ch ∧ walkCost (Joint.plain q).1 = walkCost q.1 := by
    simp only [Joint.plain,Joint.eraseMatrix,ReqLayout.scal,eraseRow]
    split_ifs <;> exact ⟨rfl,rfl⟩
  rw [← hspec.1,← hspec.2]
  refine ⟨?_,walkCost_fore hslot⟩
  intro hs
  have ha := Joint.bucket_channels hslot
  simp [demand,hs] at ha

theorem front_ch {hist : List (Replay d x.t)} (hc : c ∈ decorate L₀ p x w hist)
    {I : Part d x.t} (hI : I ∈ c) {q : Inc d} (hq : q ∈ front I) :
    q.1.ch = .stop := by
  obtain ⟨_,_,hs⟩ := P7K.S3w.forall₂_mem (ReqLayout.front_spec hc hI).1 hq
  exact (P7K.S2w.stopped_facts hs).2

theorem split_direct {hist : List (Replay d x.t)} (hc : c ∈ D4.decorate L₀ p x w hist) :
    ((P7.ordered x c).map (fun e => if e.2.1.ch = .stop then frontFee hd ε h e else F e.1 e.2)).prod =
      ((listEntries c).map (frontFee hd ε h)).prod *
        ((tailEntries c).map (fun e => F e.1 e.2)).prod := by
  let u := fun e : P7.Entry d => if e.2.1.ch = .stop then frontFee hd ε h e else F e.1 e.2
  let vf := fun e : P7.Entry d => F e.1 e.2
  let v := frontFee hd ε h
  have part (I : Part d x.t) (hI : I ∈ c) :
      (((D4.rows I.recd).map (I.recd,·)).map u).prod =
        (((front I).map (I.recd,·)).map v).prod * (((back I).map (I.recd,·)).map vf).prod := by
    have he : D4.rows I.recd = front I ++ back I := (List.take_append_drop _ _).symm
    rw [he,List.map_append,List.map_append,List.prod_append]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg List.prod (List.map_congr_left (fun e he => ?_))
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      simp only [u,v,if_pos (front_ch hd Q ε h p x w c hc hI hq)]
    · refine congrArg List.prod (List.map_congr_left (fun e he => ?_))
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      simp only [u,vf,if_neg (back_info hd Q ε h p x w c hc hI hq).1]
  suffices ∀ l ⊆ c, ((P7.ordered x l).map u).prod =
      ((listEntries l).map v).prod * ((tailEntries l).map vf).prod from this c (List.Subset.refl _)
  intro l
  induction l with
  | nil => intro _; simp [P7.ordered,listEntries,tailEntries]
  | cons I l ih =>
    intro hl
    specialize ih (fun J hJ => hl (List.mem_cons_of_mem _ hJ))
    simp only [P7.ordered,listEntries,tailEntries,List.flatMap_cons,List.map_append,
      List.prod_append] at ih ⊢
    rw [part I (hl List.mem_cons_self),ih]
    ring

local notation "e₀" => (List.get (P7.ordered x c))
local notation "K₀" => (capped hd Q ε h p x w η H c)
local notation "V₀" => (fun o => Real.exp (β₀ * (RowD.kappa (Prod.fst (Prod.snd (e₀ o))) : ℝ)) * K₀ o)

theorem stop_row_le (o : P7.Occ x c) (hs : (e₀ o).2.1.ch = .stop)
    (hw : walkCost (e₀ o).2.1 = 0) :
    (if decide ((e₀ o).2.1.ch = .stop) && ReqLayout.live (e₀ o)
      then 1 else V₀ o) ≤ frontFee hd ε h (e₀ o) := by
  by_cases hz : (e₀ o).2.1.term = .z4
  · simp only [frontFee,ReqLayout.live,hz,ne_eq,not_true_eq_false,
      decide_false,Bool.and_false,Bool.false_eq_true,if_false]
    split
    · refine (capped_z4 hd Q ε h p x w η H c o hz).trans_eq ?_
      rw [zCode_stop hd Q ε h p x w _ _ hs,hw]
      simp [ReqLayout.query]
    · rename_i hg
      have hb : (e₀ o).2.1.ch = .stop ∧ ¬D5.stopGap (e₀ o).1.base (e₀ o).2.1.pos ≤
          altAgyR2.CgZ4 hd ε + 2*(e₀ o).2.1.rho := ⟨hs,hg⟩
      simp only [capped,if_pos hz]
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (Real.exp_pos _).le).trans_eq ?_
      simp only [zRestricted,if_pos hb,zero_mul,mul_zero]
  · have hl : ReqLayout.live (e₀ o) = true := decide_eq_true hz
    rw [frontFee,if_pos hl,if_pos (by rw [hl,hs]; decide)]

theorem rest_direct {hist : List (Replay d x.t)} (hc : c ∈ decorate L₀ p x w hist)
    (hfore : ∀ (I : IRec2 d) (q : Inc d), q.1.ch = .fore → walkCost q.1 = 0 →
      foreTermPrice hd ε h q * Real.exp (3*s₀/2*I.base.term.span) ≤ F I q)
    (hF : ∀ o : P7.Occ x c, ∀ I ∈ c, ∀ q ∈ back I, e₀ o = (I.recd,q) →
      q.1.ch ≠ .stop → q.1.ch ≠ .fore → V₀ o ≤ F I.recd q) :
    (∏ o : P7.Occ x c, if decide ((e₀ o).2.1.ch = .stop) && ReqLayout.live (e₀ o)
      then 1 else V₀ o) ≤
      ((listEntries c).map (frontFee hd ε h)).prod *
        ((tailEntries c).map (fun e => F e.1 e.2)).prod := by
  rw [← split_direct hd Q ε h p x w F c hc, ← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  have hn (o : P7.Occ x c) : 0 ≤ V₀ o :=
    mul_nonneg (Real.exp_pos _).le (capped_nn ..)
  refine prod_le_prod₀ (fun o _ => ite_nonneg zero_le_one (hn o)) ?_
  intro o _
  change (if decide ((e₀ o).2.1.ch = .stop) && ReqLayout.live (e₀ o)
    then 1 else V₀ o) ≤
      (if (e₀ o).2.1.ch = .stop then frontFee hd ε h (e₀ o) else F (e₀ o).1 (e₀ o).2)
  obtain ⟨I,hI,he⟩ := List.mem_flatMap.mp (List.get_mem (P7.ordered x c) o)
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp he
  have he' : e₀ o = (I.recd,q) := heq.symm
  rw [show D4.rows I.recd = front I ++ back I from (List.take_append_drop ..).symm] at hq
  rcases List.mem_append.mp hq with hq|hq
  · have hs : (e₀ o).2.1.ch = .stop := by
      rw [he']
      exact front_ch hd Q ε h p x w c hc hI hq
    rw [if_pos hs]
    apply stop_row_le hd Q ε h p x w η H c o hs
    rw [he']
    change walkCost q.1 = 0
    obtain ⟨ij,_,hs'⟩ := P7K.S3w.forall₂_mem (ReqLayout.front_spec hc hI).1 hq
    unfold D4.stopped at hs'
    dsimp only at hs'
    split at hs'
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs'
      obtain ⟨_,_,_,rfl⟩ := P7K.S3w.terms_form hr
      rfl
    · simp at hs'
  obtain ⟨hs,hw⟩ := back_info hd Q ε h p x w c hc hI hq
  have hs' : (e₀ o).2.1.ch ≠ .stop := by rw [he']; exact hs
  rw [if_neg (by rw [decide_eq_false hs']; exact Bool.false_ne_true),if_neg hs']
  by_cases hf : (e₀ o).2.1.ch = .fore
  · have hw' : walkCost (e₀ o).2.1 = 0 := by rw [he'] at hf ⊢; exact hw hf
    refine le_trans ?_ ((foreTermPrice_le hd Q ε h p x w (e₀ o).1 (e₀ o).2 hw').trans (hfore _ _ hf hw'))
    split
    · exact capped_z4 hd Q ε h p x w η H c o (by assumption)
    · exact capped_fore hd Q ε h p x w η H c o hf (by assumption)
  rw [he'] at hf
  exact le_trans (hF o I hI q hq he' hs hf) (le_of_eq (by rw [he']))

end Direct

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
