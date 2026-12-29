import CritFPTAS.CA1V2_P7_alt_agy_R_Pure
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Blocks

/-! Which data a collapsed row reads. Source projection.md:134–169, placement.md:59. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : Ω L p x) {I J : IRec2 d} (q : D4.Inc d)
    (c : Option ℕ) (o : OutK) (rc : Option ℕ) (i : D6.Index d x.t)
    (D : D8.Labels x)
local notation "q'" => MP.wire c o rc q

theorem index_eq (ht : q.2.nm.isSome → I.base.term = J.base.term) :
    D6.index x I q' = D6.index x J q := by
  change D6.index x I q = _
  unfold D6.index
  cases he : q.2.nm with
  | none => rfl
  | some n => simp only [ht (by simp [he])]

theorem gap_eq (gap : Option ℕ) :
    P7.gapProbe L p x w η I i q'.2.wd q'.1 D 1 gap =
      P7.gapProbe L p x w η J i q.2.wd q.1 D 1 gap := by
  rfl

theorem depth_eq
    (hg : q.1.ch = .stop → D5.stopGap I.base q.1.pos = D5.stopGap J.base q.1.pos)
    (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x w η I (changeInc L p x w η i q').1 i n s =
      D8.atDepth L p x w η J (changeInc L p x w η i q).1 i n s := by
  change D8.atDepth L p x w η I (changeInc L p x w η i q).1 i n s = _
  unfold D8.atDepth
  have hh : (changeInc L p x w η i q).1.ch = q.1.ch := rfl
  have hp : (changeInc L p x w η i q).1.pos = q.1.pos := rfl
  cases hc : q.1.ch <;> simp only [hh,hp,hc]
  exact congrArg _ (hg hc)

def req (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) : D8.Request x :=
  ⟨w,I,changeInc L p x w η i q,i⟩

theorem prob_eq
    (he : q.2.nm.isSome → (D4.rows I).filterMap D5.emission = (D4.rows J).filterMap D5.emission)
    (B : D8.Mask d) :
    D8.stoppedProb L x (req L p x w η I q' i) D B =
      D8.stoppedProb L x (req L p x w η J q i) D B := by
  have hex : D8.exempt x (req L p x w η I q' i) = D8.exempt x (req L p x w η J q i) := by
    unfold D8.exempt
    change (if q.2.nm.isSome then ((D4.rows I).filterMap D5.emission).toFinset.image
      (D5.emEnc x w) else ∅) = (if q.2.nm.isSome then
      ((D4.rows J).filterMap D5.emission).toFinset.image (D5.emEnc x w) else ∅)
    split
    · rename_i h; rw [he h]
    · rfl
  exact (P7.R.altAgy.stoppedProb_congr L x (a₁ := req L p x w η I q' i) (a₂ := req L p x w η J q i) D rfl rfl rfl rfl hex).2.2.2 B

theorem law_eq
    (he : q.2.nm.isSome → (D4.rows I).filterMap D5.emission = (D4.rows J).filterMap D5.emission)
    (hg : q.1.ch = .stop → D5.stopGap I.base q.1.pos = D5.stopGap J.base q.1.pos) :
    P7.lawProbe L p x η (req L p x w η I q' i) D 1 =
      P7.lawProbe L p x η (req L p x w η J q i) D 1 := by
  unfold P7.lawProbe
  dsimp only
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [prob_eq L p x w η q c o rc i D he]
  exact congrArg (_ * ·) (depth_eq L p x w η q c o rc i hg _ _)

theorem val_eq (e : List (Part d x.t)) (gap : Option ℕ)
    (hd : P7.deliveries x w e = D)
    (ht : q.2.nm.isSome → I.base.term = J.base.term)
    (he : q.2.nm.isSome → (D4.rows I).filterMap D5.emission = (D4.rows J).filterMap D5.emission)
    (hg : q.1.ch = .stop → D5.stopGap I.base q.1.pos = D5.stopGap J.base q.1.pos)
    (hb : b22Row q → ∀ K : Option ℕ → ℂ,
      SC.KID.kAtFirstMark q.1.pos (x.t - q.1.pos) (P7.Stretch.allMarks (permanents x.P w) e)
        (fun n => K (some n)) (K none) = K gap)
    (hi : D6.index x I q' = some i) (hr : recombinable x w i q') :
    z4Val L p x w η e (I,q') = z4V L p x w D gap η (J,q) := by
  classical
  have hj := (index_eq x q c o rc ht).symm.trans hi
  have hr' : recombinable x w i q := hr
  have hb' : b22Row q' ↔ b22Row q := Iff.rfl
  have hmul : D8.multiplier x w q' = D8.multiplier x w q := rfl
  have hch : q'.1.ch = q.1.ch := rfl
  have hpos : q'.1.pos = q.1.pos := rfl
  have hcol : collapsedVal L p x w η e (I,q') = collapsedV L p x w D gap η (J,q) := by
    simp only [collapsedVal,collapsedV,hi,hj,hr,hr',if_true,hd,hmul,hb']
    refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
    by_cases h : b22Row q
    · rw [if_pos h, if_pos h]
      have hsucc : D8.successor x w q'.1 = D8.successor x w q.1 := rfl
      simp only [hpos,hsucc]
      split
      · exact (hb h (P7.gapProbe L p x w η I i q'.2.wd q'.1 D 1)).trans
          (gap_eq L p x w η q c o rc i D gap)
      · exact gap_eq L p x w η q c o rc i D none
    · rw [if_neg h, if_neg h]
      exact law_eq L p x w η q c o rc i D he hg
  unfold z4Val z4V
  simp only [hi,hj,hcol,hd,hmul,hb',hr,hr',hch,hpos]
  obtain ⟨s,_,hp⟩ := hr'
  simp only [hp]
  cases hs : D4.slotRoot x w q.1.pos s with
  | none => rfl
  | some y =>
    dsimp only
    split
    · rename_i h
      apply congrArg (D8.multiplier x w q * ·)
      refine Finset.sum_congr rfl fun B _ => ?_
      have hp' := prob_eq L p x w η q c o rc i D he B
      unfold req at hp'
      rw [hp']
      by_cases hf : q.1.ch = .fore
      · rw [if_pos hf,if_pos hf]; rfl
      · have hstop : q.1.ch = .stop := h.2.2.1.resolve_left hf
        rw [hg hstop]; rfl
    · rfl

end CritFPTAS.CA1V2J.P7K.S6.G.CX
