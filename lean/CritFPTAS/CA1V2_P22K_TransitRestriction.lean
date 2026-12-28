import CritFPTAS.CA1V2_P22K_TransitHistI

/-! Restricting a singleton grouping retains its entire source and all
its steps. Its blocker set is the permanent set clipped to its span. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21
open SC.Phi.N.lemmaB_inj_aux A22.Back
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d m t k g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {B C : D4.Block d} {P Q : Finset ℕ} {z : D2.Span}

private theorem chart_blockers (hc : Chart g t k z P Q) :
    (insert 0 (insert t Q)).filter (fun i => D4.inside (spanShift k z) i) =
    ((insert 0 (insert t P)).filter (fun i => D4.inside z i)).image (· + k) := by
  have hpin (i : ℕ) (hl : z.1 ≤ i) (hr : i ≤ z.2) :
      i ∈ insert 0 (insert t P) ↔ i+k ∈ insert 0 (insert t Q) := by
    have he := hc.room.interior
    have ht := hc.room.bound
    have hh := hc.pins i (by omega) (by omega)
    simp only [mem_insert,hh]
    by_cases hp : i+k ∈ Q
    · simp [hp]
    · simp only [hp,or_false]; omega
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨hm,hin⟩ := Finset.mem_filter.mp hn
    have hband : z.1+k ≤ n ∧ n ≤ z.2+k := of_decide_eq_true hin
    have e : n-k+k = n := by omega
    refine Finset.mem_image.mpr ⟨n-k,Finset.mem_filter.mpr ⟨?_,?_⟩,e⟩
    · apply (hpin (n-k) (by omega) (by omega)).mpr
      rwa [e]
    · exact decide_eq_true (show z.1 ≤ n-k ∧ n-k ≤ z.2 from by omega)
  · intro hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm,hin⟩ := Finset.mem_filter.mp hi
    have hband : z.1 ≤ i ∧ i ≤ z.2 := of_decide_eq_true hin
    refine Finset.mem_filter.mpr ⟨(hpin i hband.1 hband.2).mp hm,?_⟩
    exact decide_eq_true (show z.1+k ≤ i+k ∧ i+k ≤ z.2+k from by omega)

section
variable (hd : 2 ≤ d) (quad : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
include hd quad hr hg

private theorem whole_source (i : Gp L p x v [B]) :
    (piece L p x v i.val B).src = i.val.1.src := by
  have hc := grouped_confined hd quad hr hg i
  have ho : owns [B] = D4.inside B.span := by funext n; simp [owns]
  rw [ho] at hc
  have hv := ((Path.mem_indices L p x _).mp i.property.1).1
  change D4.restrictSource (Path.replayAt L p x (permanents x.P v) i.val).src B.span = _
  rw [Slice.source_eq,← SourceCut.mask_src,SourceCut.mask_self hv hc]

private theorem whole_fixed (i : Gp L p x v [B]) :
    (piece L p x v i.val B).fixed =
      (CA1V2J.start L p x (permanents x.P v) i.val.1.src).fixed.filter fun u =>
        D4.enclosed B.span u && !decide (Disjoint (D2.support p.R i.val.1.src) (Icc u.1 u.2)) := by
  have hf : (runAt L p x v i.val).fixed =
      (CA1V2J.start L p x (permanents x.P v) i.val.1.src).fixed :=
    (SourceCut.perform_data L.block.g (permanents x.P v)
      (CA1V2J.start L p x (permanents x.P v) i.val.1.src) i.val.2).2.1
  change ((runAt L p x v i.val).fixed.filter fun u => D4.enclosed B.span u &&
    !decide (Disjoint (D2.support p.R (piece L p x v i.val B).src) (Icc u.1 u.2))) = _
  rw [hf,whole_source hd quad hr hg i]

private theorem whole_steps (i : Gp L p x v [B]) :
    (piece L p x v i.val B).steps = (runAt L p x v i.val).steps := by
  change ((runAt L p x v i.val).steps.filter fun e => D4.inside B.span e.origin) = _
  apply List.filter_eq_self.mpr
  intro e he
  unfold runAt Path.replayAt at he
  rw [Path.perform_steps] at he
  simp only [show (CA1V2J.start L p x (permanents x.P v) i.val.1.src).steps = [] from rfl,
    List.nil_append] at he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨D,hD,hinside⟩ := grouped_covered hd quad hr hg i z hz
  rw [List.mem_singleton.mp hD] at hinside
  exact hinside

theorem shifted (i : Gp L p x v [B]) (j : Gp L p x w [C])
    (e : C.span = spanShift k B.span)
    (hc : Chart L.block.g x.t k B.span (permanents x.P v) (permanents x.P w))
    (hb : Bench L.block.g p.R k B.span
      (CA1V2J.start L p x (permanents x.P v) i.val.1.src)
      (CA1V2J.start L p x (permanents x.P w) j.val.1.src))
    (hw : C.work = B.work.map (shI k))
    (hs : List.Forall₂ (StepShift k) (runAt L p x v i.val).steps (runAt L p x w j.val).steps) :
    HistShift k (piece L p x v i.val B) (piece L p x w j.val C) := by
  refine ⟨?_,hw,?_,?_,?_⟩
  · rw [whole_source hd quad hr hg j,whole_source hd quad hr hg i]
    exact hb.1
  · rw [whole_fixed hd quad hr hg j,whole_fixed hd quad hr hg i,e]
    exact hb.2.2
  · unfold piece runAt
    rw [P7.blockers_restrict,P7.blockers_restrict,T3.blockers_replayAt,T3.blockers_replayAt,e]
    exact chart_blockers hc
  · rw [whole_steps hd quad hr hg i,whole_steps hd quad hr hg j]
    exact hs

end

#print axioms shifted
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
