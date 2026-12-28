import CritFPTAS.CA1V2_P16K3_ArrowTime

/-! Time bound for records generated from separate empty-obstacle blocks.
Wiring is simultaneous, so we work before the wires and never require
the entire wired part to exist as a singleton. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

theorem Context.profile_data (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) :
    ∃ v : WWord d, D4.terminal I.hist = .wd v ∧ v.st = .CD I.recd.base.tmark ∧
    I.recd.base.term = v.toRec ∧
    I.recd.base.str = (D4.stretch I.hist).map WWord.toRec ∧
    I.recd.base.strPiv = (D4.stretch I.hist).map (fun u => u.st.cdPiv.getD 0) := by
  have hk := (ho I hI).1
  obtain ⟨fs,wired,hf,hw,-,he⟩ := S1.mem_decorate.mp (hc.decorate (List.ne_nil_of_mem hI))
  rw [he] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,hqs,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,-,front,-,back,-,rfl⟩ := S1.mem_frames.mp hfH
  change D4.kind (D4.terminal H) = .D at hk
  obtain ⟨v,ht⟩ : ∃ v, D4.terminal H = .wd v := by
    cases ht : D4.terminal H with
    | wd v => exact ⟨v,rfl⟩
    | ob => rw [ht] at hk; contradiction
  rw [ht] at hk
  obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
    cases hs : v.st <;> simp [D4.kind, kindOf, hs] at hk ⊢
  refine ⟨v,ht,?_,?_,rfl,rfl⟩
  · change v.st = .CD (D4.mark (D4.terminal H))
    simp [ht, D4.mark, hi, WSt.cdPiv]
  · change D4.termRec p.R H.src (D4.terminal H) = v.toRec
    rw [ht]; rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- Radius bound with the exact source witness provided by Inward.Allowed.source. -/
theorem Context.empty_radius (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hr : 1 ≤ p.R) (hI : I ∈ c)
    (hsrc : ∃ B : D4.Block d, ∃ idx : Slice.Grouped L₀ p x ∅ [B],
      I.hist = D4.restrictTo (L₀).block.g p.R (Path.replayAt L₀ p x ∅ idx.val) B)
    (hq : Terminal I.recd q)
    (i : Fin (x.t+1)) (hi : TimeHit L₀ i (canonPart L₀ p I)) :
    max (i.val - I.recd.base.tmark) (I.recd.base.tmark - i.val) ≤
      max (ETilt.pad hd ε I.recd.base) ((q.1.alt.map Prod.fst).getD 0) := by
  obtain ⟨B,idx,hidx⟩ := hsrc
  obtain ⟨v,ht,hcd,hterm,hstr,hpiv⟩ := hc.profile_data ho hI
  rw [hidx,S3w.restrict_terminal] at ht
  rw [hidx,S3w.restrict_stretch] at hstr hpiv
  let a := Path.replayAt L₀ p x ∅ idx.val
  have hg : 2 ≤ (L₀).block.g := two_le_plan_g hd Q ε h
  have ha : a ∈ finals L₀ p x ∅ := Slice.final_mem idx.property.1
  obtain ⟨hw,hs,-⟩ := P23.single_free hd L₀ p x hr hg ha idx.property.2 ht
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨hm,hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : (L₀).block.g + 2 ≤ (L₀).block.c1WL := by
    change (L₀).block.g + 2 ≤ 4 * (d + 1) + (L₀).block.g
    omega
  have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  have hsp := SC.Words.span_free hinit hg
    (P21.final_of_reach hinit hg hreach (Slice.done_mem idx.property.1))
  let K := D0.span d (D0.small hd ε) + 2 * (L₀).block.g + 4
  have bounds (u : WWord d) (hu : u ∈ B.stretch ++ [v]) :
      u.s ≤ u.st.cdPiv.getD 0 ∧ u.st.cdPiv.getD 0 ≤ u.e ∧ u.e ≤ u.s + K*u.deg + u.l := by
    have hm' : u ∈ SC.Phi.words a.work := hw.symm ▸ hu
    have hspan := hsp u hm'
    change u.e + 1 - u.s ≤ K*u.deg + u.l at hspan
    have hpos := (hin.pos u hm').2
    have his : u.st.cdPiv.isSome := by
      rcases List.mem_append.mp hu with hu|hu
      · exact hs u hu
      rw [List.mem_singleton.mp hu,hcd]
      rfl
    have hb : u.s ≤ u.st.cdPiv.getD 0 ∧ u.st.cdPiv.getD 0 ≤ u.e := by
      unfold WWord.StPos at hpos
      cases he : u.st <;> simp [he,WSt.cdPiv] at his hpos ⊢
      exact hpos
    exact ⟨hb.1,hb.2,by omega⟩
  have hv := bounds v (by simp)
  simp only [hcd,WSt.cdPiv,Option.getD_some] at hv
  have hk : I.recd.base.kDeg = (B.stretch.map (·.deg)).sum + v.deg := by
    rw [IRec.kDeg,hstr,hterm]
    simp [Function.comp_def]
  have hl : I.recd.base.lCont = (B.stretch.map (·.l)).sum + v.l := by
    rw [IRec.lCont,hstr,hterm]
    simp [Function.comp_def]
  have hfirst : I.recd.base.tmark ≤ I.recd.base.first + I.recd.base.Gst +
      K * I.recd.base.kDeg + I.recd.base.lCont := by
    cases hB : B.stretch with
    | nil =>
      rw [IRec.first,hstr,hterm,hB]
      change I.recd.base.tmark ≤ v.s + I.recd.base.Gst + K * I.recd.base.kDeg + I.recd.base.lCont
      rw [hB] at hk hl
      simp only [List.map_nil,List.sum_nil,zero_add] at hk hl
      rw [hk,hl]
      omega
    | cons y ys =>
      have hy := bounds y (by rw [hB]; simp)
      have hfirst : I.recd.base.first = y.s := by rw [IRec.first,hstr,hB]; rfl
      have hG : I.recd.base.Gst = I.recd.base.tmark - y.st.cdPiv.getD 0 := by
        rw [IRec.Gst,hpiv,hB]; rfl
      rw [hB] at hk hl
      simp only [List.map_cons,List.sum_cons] at hk hl
      have hmul := Nat.mul_le_mul_left K (show y.deg ≤ I.recd.base.kDeg by omega)
      omega
  have hlast : I.recd.base.last = v.e := by rw [IRec.last,hterm]
  have hmul := Nat.mul_le_mul_left K (show v.deg ≤ I.recd.base.kDeg by omega)
  change max (i.val - I.recd.base.tmark) (I.recd.base.tmark - i.val) ≤
    max (I.recd.base.Gst + K * I.recd.base.kDeg + I.recd.base.lCont + ((L₀).block.g+1) + 1)
      ((q.1.alt.map Prod.fst).getD 0)
  rcases hi with hi|hi|hi|hi
  · change i.val = min x.t I.recd.base.term.s at hi
    rw [hterm] at hi
    change i.val = min x.t v.s at hi
    have hj : I.recd.base.tmark < x.t :=
      (empty_single_cd_pivots hd L₀ p x hr hg idx.property.1 idx.property.2 ht hcd).2.1
    omega
  · have hmem := mem_Icc.mp hi
    change I.recd.base.first - 1 ≤ i.val ∧ i.val ≤ I.recd.base.last + (L₀).block.g - 1 at hmem
    omega
  · have hwin := hc.terminal_window ho hI hq hi
    omega
  · change i.val = I.recd.base.tmark at hi
    omega

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
