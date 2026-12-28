import CritFPTAS.CA1V2_P16_Baseline
import CritFPTAS.CA1V2_P7

/-!
# P16. Integrating the readers before taking absolute values

Specialize the P7 joint change formula for a general argument v,
with the spin pair, status, grid sample and remaining hidden coordinates
fixed. This keeps cancellation of the low polynomial and the high
remainder inside the signed coefficient at every grade.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Readers
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7

set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₀" => (D6.Grid L p x)
local notation "Ω₁" => (Hid2.Z12Om K₀ X₀)
local notation "H₀" => (D6.Sample L p x)
local notation "A₀" => (D7.Cover L p x)
local notation "R₀" => (D7.Fourier L p x)
local notation "T₀" => (Tail L p x)

def atTail (η : H₀) (a : A₀) (t : T₀) : Ω L p x :=
  (η,a,(fun _ _ => 0),t)

theorem direct_eq {F : Ω L p x → ℂ} (hb : P8.BM F) (η : H₀) (a : A₀) :
    direct L p x F η a =
      ∫ t, ∫ r, ∑ ω, (Hid2.z12Law K₀ X₀ ω : ℂ) *
        F (withTrials L p x (withDraw L p x (atTail L p x η a t) r) ω)
          ∂D7.fourierLaw L p x ∂tailLaw L p x := by
  have := tail_prob L p x
  have := N2.unitLaw_prob
  have : IsProbabilityMeasure (D7.fourierLaw L p x) := by unfold D7.fourierLaw; infer_instance
  let B (ω : Ω₁) (b : Private L p x) := (Hid2.z12Law K₀ X₀ ω : ℂ) *
    F (refresh K₀ X₀ η ω,a,b)
  have hB (ω) : P8.BM (B ω) := (P8.BM.const _).mul
    (hb.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hi : Integrable (fun b => ∑ ω, B ω b) (privateLaw L p x) :=
    (P8.BM.sum univ fun ω _ => hB ω).integrable
  refine Eq.trans ?_ (integral_prod_symm (μ := D7.fourierLaw L p x) (ν := tailLaw L p x)
    (fun b => ∑ ω, B ω b) hi)
  rw [integral_finsetSum _ (fun ω _ => (hB ω).integrable)]
  exact sum_congr rfl fun ω _ => (integral_const_mul _ _).symm

section Trial
variable (w : Word d x.t) (c : List (Part d x.t)) (hd : 2 ≤ d)

def raw (v : ℂ) (η : Ω L p x) (I : Part d x.t) : ℂ :=
  D8.emit L p x w η I * ((D4.rows I.recd).map fun q => D8.row L p x w η I.recd q v).prod

private theorem indexed_prod {α : Type} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  rfl

private theorem ordered_prod (v : ℂ) (η : Ω L p x) :
    (c.map (raw L p x w v η)).prod =
      (∏ k : Fin c.length, D8.emit L p x w η (c.get k)) *
      ∏ j : Occ x c, let a := (ordered x c).get j
                     D8.row L p x w η a.1 a.2 v := by
  let f := fun a : Entry d => D8.row L p x w η a.1 a.2 v
  change _ = _ * ∏ j : Occ x c, f ((ordered x c).get j)
  rw [← indexed_prod,← indexed_prod]
  induction c with
  | nil => simp [ordered]
  | cons I c ih =>
    simp only [List.map_cons,List.prod_cons,raw,ih,ordered,List.flatMap_cons,
      List.map_append,List.prod_append,List.map_map,Function.comp_def,f] at *
    ac_rfl

open Classical in
private theorem row_at (v : ℂ) (η : Ω L p x) (a : Entry d) (r : D7.Fourier L p x) (ω : Ω₁) :
    D8.row L p x w (withTrials L p x (withDraw L p x η r) ω) a.1 a.2 v =
      fixedRow L p x w hd η a *
        if Active L p x w hd η a then rawChange L p x η r (ask x w hd a) v ω else 1 := by
  cases hi : D6.index x a.1 a.2 with
  | none => simp [fixedRow,D8.row,hi]
  | some i =>
    by_cases ht : a.2.1.term = .z4
    · let b : D8.Request x := ⟨w,a.1,a.2,i⟩
      have he : ask x w hd a = b := by simp [ask,hi,b]
      by_cases ha : Active L p x w hd η a
      · have h' := ha
        simp only [Active,he] at h'
        simp only [D8.row,fixedRow,hi,ht,ha,he,↓reduceIte,mul_one,deformation]
        exact congrArg (multiplier x w a.2 * ·) (if_pos h'.2.2)
      · have h' : ¬(a.2.1.rho =
            D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i ∧ possible L x b) :=
          fun h => ha (by unfold Active; rw [he]; exact ⟨by simp [hi],ht,h⟩)
        simp only [D8.row,fixedRow,hi,ht,ha,↓reduceIte,mul_one,deformation]
        exact congrArg (multiplier x w a.2 * ·) (if_neg h')
    · have ha : ¬ Active L p x w hd η a := fun h => ht h.2.1
      simp only [D8.row,fixedRow,hi,ht,ha,↓reduceIte,mul_one]
      rfl


variable (η : Ω L p x)

theorem trial (v : ℂ) (r : D7.Fourier L p x) (ω : Ω₁) :
    let y := withTrials L p x (withDraw L p x η r) ω
    (Hid2.z12Law K₀ X₀ ω : ℂ) * (c.map (raw L p x w v y)).prod =
      fixedProduct L p x w c hd η *
        (trialWeight L p x w (withDraw L p x η r) univ c.get ω *
          ∏ j ∈ activeReaders L p x w c hd η,
            rawChange L p x η r (reader x w c hd j) v ω) := by
  classical
  dsimp only
  rw [ordered_prod]
  simp_rw [row_at L p x w hd v η _ r ω]
  rw [prod_mul_distrib,activeReaders,prod_filter]
  unfold trialWeight fixedProduct reader
  ac_rfl


def stoppedRows (v : ℂ) :=
  fixedProduct L p x w c hd η *
    ∏ j ∈ activeReaders L p x w c hd η,
      ∑ B ∈ (roots L x (reader x w c hd j)).powerset,
        (stoppedProb L x (reader x w c hd j) (deliveries x w c) B : ℂ) *
        D8.change L p x η (reader x w c hd j) B v

theorem integrated (hk : (K₀).Ok) (hc : c ∈ placements L p x w)
    (he : Separated x w c) (hu : Distinct L p x w c hd η) (hm : Coherent L p x w c hd η)
    (v : ℂ) :
    (∫ r, ∑ ω, (Hid2.z12Law K₀ X₀ ω : ℂ) *
        (c.map (raw L p x w v (withTrials L p x (withDraw L p x η r) ω))).prod
        ∂D7.fourierLaw L p x) = stoppedRows L p x w c hd η v := by
  have hρ : SCShort.ThDensOK L.block.thDens := by
    obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := hk
    exact ⟨h1,h2,h3,h4⟩
  have hj := integrated_changes L p x η hk hρ hk.2.1 w univ c.get he
    (activeReaders L p x w c hd η) (reader x w c hd) (fun _ => sent x w c)
    (fun _ h => (reader_issued L p x w c hd hc η h).1)
    (fun _ _ => sent_inj x w c) hu hm v
  simp_rw [trial L p x w c hd η v,← mul_sum]
  rw [integral_const_mul,hj]
  rfl

end Trial
section Occurrence
variable (w : Word d x.t) (c : List (Part d x.t))

def outer (η : H₀) (a : A₀) : ℂ :=
  let y := atTail L p x η a (P8.basePoint L p x).2.2.2
  (c.map fun I => D9.replay L p x w y false I * coverFactor L p x w y I).prod

lemma remove_outer (η : H₀) (a : A₀) (v : ℂ) (ω : Ω₁) (b : Private L p x) :
    let y : Ω L p x := (refresh K₀ X₀ η ω,a,b)
    (c.map fun I => ReplayScale.stripped L p x w y I 1 1 v).prod =
      outer L p x w c η a * (c.map (raw L p x w v y)).prod := by
  let y : Ω L p x := (refresh K₀ X₀ η ω,a,b)
  have hh (I : Part d x.t) :
      ReplayScale.stripped L p x w y I 1 1 v =
      (D9.replay L p x w y false I * coverFactor L p x w y I) * raw L p x w v y I := by
    simp [ReplayScale.stripped,mon,raw,mul_assoc]
  change (c.map fun I => ReplayScale.stripped L p x w y I 1 1 v).prod =
    (c.map fun I => D9.replay L p x w y false I * coverFactor L p x w y I).prod *
    (c.map (raw L p x w v y)).prod
  simp_rw [hh]
  induction c with
  | nil => simp
  | cons i c ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

lemma direct_outer (η : H₀) (a : A₀) (v : ℂ) :
    direct L p x (fun y => (c.map fun I => ReplayScale.stripped L p x w y I 1 1 v).prod) η a =
      outer L p x w c η a * direct L p x (fun y => (c.map (raw L p x w v y)).prod) η a := by
  unfold direct trialsAvg privAvg
  simp_rw [remove_outer L p x w c η a v,integral_const_mul]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (placements L₀ p x w)

theorem raw_bm (v : ℂ) :
    P8.BM (fun y => (c.map (raw L₀ p x w v y)).prod) := by
  refine P8.BM.listProd c (F := fun I y => raw L₀ p x w v y I) fun I => ?_
  exact (P8.bounded_emit L₀ p x w I).mul (P8.BM.listProd _
    (F := fun q y => D8.row L₀ p x w y I.recd q v) fun q =>
      P7.Regularity.row_bound p x w hd Q ε h I.recd q v)

def averagedRows (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (v : ℂ) :=
  ∫ t, stoppedRows L₀ p x w c hd (atTail L₀ p x η a t) v ∂tailLaw L₀ p x

theorem raw_integral (hc : c ∈ C₀) (he : Separated x w c)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (v : ℂ)
    (hu : ∀ t, Distinct L₀ p x w c hd (atTail L₀ p x η a t))
    (hm : ∀ t, Coherent L₀ p x w c hd (atTail L₀ p x η a t)) :
    direct L₀ p x (fun y => (c.map (raw L₀ p x w v y)).prod) η a =
      averagedRows p x w c hd Q ε h η a v := by
  rw [direct_eq L₀ p x (raw_bm p x w c hd Q ε h v)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    integrated L₀ p x w c hd _ (P6.grid hd Q ε h p x).2.1 hc he (hu t) (hm t) v)

theorem core_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ)
    (i : Fin (C₀).length)
    (hm : ∀ t, Coherent L₀ p x w ((C₀).get i) hd (atTail L₀ p x η a t)) :
    let l := (C₀).get i
    core hd Q ε h p x η a u z v w i =
      mon (uGrade l) u * z^zGrade l *
        (outer L₀ p x w l η a * averagedRows p x w l hd Q ε h η a v) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := List.get_mem C₀ i
  dsimp only
  rw [term_grade]
  apply congrArg (mon (uGrade ((C₀).get i)) u * z^zGrade ((C₀).get i) * ·)
  exact (direct_outer L₀ p x w ((C₀).get i) η a v).trans
    (congrArg (outer L₀ p x w ((C₀).get i) η a * ·)
    (raw_integral p x w _ hd Q ε h hc (separate_emitters L₀ p x w hw hx.1 hg hc) η a v
      (fun _ => distinct_of_placement L₀ p x w _ hd hw hx.1 hg hc _) hm))

end Occurrence

end CritFPTAS.CA1V2J.P16.Readers
end
