import CritFPTAS.CA1V2_P16K3_InwardCoeff
import CritFPTAS.CA1V2_P16K2_P3dartS_cx
import CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-! Continuation decay for independent sentinel blocks. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21 P7K
open Classical P16K P16K.P3acx P16K2Skeptic.DartCX
open private altAgy.W2.block_bounds_of_group from CritFPTAS.CA1V2_P16_alt_agy_W2Decor
open private P16K2Skeptic.DartCX.layer_cont from CritFPTAS.CA1V2_P16K2_P3dartS_cx_Replay
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4096

variable {d m : ℕ}
section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {z : Tag d x.t} {I : Part d x.t}

theorem Allowed.terminal (hz : Allowed L p x w z) (I : Part d x.t) (hI : I ∈ z.2) :
    ∃ u, D4.terminal I.hist = .wd u := by
  obtain ⟨u,h,-⟩ := hz.frame hI
  exact ⟨u,h⟩

theorem Allowed.degree (hz : Allowed L p x w z) (hI : I ∈ z.2) :
    I.intrinsic = I.hist.src.degree p.R := by
  obtain ⟨fs,wired,hf,hw,-,hc⟩ := S1.mem_decorate.mp hz.decor
  rw [hc] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,-,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,-,front,-,back,-,rfl⟩ := S1.mem_frames.mp hfH
  rfl

private theorem Allowed.table_bound (hz : Allowed L p x w z) (hd : 2 ≤ d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ z.2)
    (σ : Finset x.V) (β : D3.Beta d x.t) :
    |Outer.table L p x w σ I.hist β| ≤ replayCost I := by
  obtain ⟨b,idx,hh⟩ := hz.source hI
  obtain ⟨v,hb⟩ := hz.terminal I hI
  rw [hh,RiskD9.terminal_restrict] at hb
  let a := P21.Path.replayAt L p x ∅ idx.val
  have ha : a ∈ finals L p x ∅ := P21.Slice.final_mem idx.property.1
  have hs : a ∈ P23.sentinel L p x (rounds L p x ∅) := ha
  obtain ⟨hw,-,hc,hcov⟩ := P23.single_free hd L p x hr hg ha idx.property.2 hb
  let r := D4.restrictTo L.block.g p.R a b
  have he : SC.Phi.words a.work = SC.Phi.words b.work := by
    simp [D4.Block.work, SC.Phi.words,hb] at hw ⊢
    exact hw
  have hi := (P23.sentinel_valid L p x hr hg hs).1
  obtain ⟨-,hbu,-⟩ := altAgy.W2.block_bounds_of_group a a.work []
    (P3.separated hi.gap hi.lohi) hi.lohi (fun u hu => (hi.pos u hu).2)
    (by simp) (by simp) (by simp) idx.property.2 b List.mem_cons_self
  have hin : ∀ u ∈ SC.Phi.words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
    rw [he]
    exact fun u hu => (hbu u hu).2
  have hs0 : a.src ∈ D2.sources d x.t := (P23.sentinel_reach L p x hs).1
  have hsrc : r.src = a.src := by
    apply P23.restrict_all hs0 (R := p.R)
    intro i h
    obtain ⟨u,hu,hi⟩ := hcov i h
    obtain ⟨h1,h2⟩ := hin u hu
    exact decide_eq_true ⟨h1.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h2⟩
  have hfix : r.fixed = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_
    obtain ⟨hx,ht⟩ := List.mem_filter.mp hf
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ht
    have hh := (P23.clean_steps hd L p x hr hg hs hc).2 f hx
    apply ht.2
    change Disjoint (D2.support p.R r.src) (Icc f.1 f.2)
    rw [hsrc]
    exact hh

  obtain ⟨hblk,l,hl,hwork,-⟩ := P23.local_clean L p x hd hr hg hs hc
  have hl' : D9.layer L p r = some l :=
    (P23.RiskD9.layer_restrict L p x hd hr hg ha hc hcov b hin).trans hl
  have hP : ∀ i ∈ D4.blockers r, i ≤ x.t := by
    intro i hi
    rw [P23.blockers_restrict,hblk] at hi
    have hm := (mem_filter.mp hi).1
    simp only [mem_insert,notMem_empty,or_false] at hm
    omega
  have hwl : (SC.Phi.words r.work).Sublist (SC.Phi.words l.work) := by
    rw [hwork,he]
    exact List.Sublist.refl _
  have hbound := P16K2Skeptic.DartCX.layer_cont hd L p (by omega) hr r (hsrc.symm ▸ hs0)
    hP (by rw [hfix]; simp) hl' hwl (P12.unit_physical x w r.src β σ)
  unfold Outer.table replayCost cont
  rw [hz.degree hI,hh,hl']
  exact hbound

private theorem Allowed.weight_bound (hz : Allowed L p x w z) (hd : 2 ≤ d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ z.2)
    (σ : Finset x.V) (a : List (Option ℕ)) :
    Outer.weight L p x w σ I.hist a ≤ replayCost I := by
  have hsum := Outer.total L p x w σ I.hist {a}
  rw [sum_singleton] at hsum
  refine hsum.trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := D3.Beta d x.t)))]
  calc
    _ ≤ ∑ _ : D3.Beta d x.t, replayCost I :=
      sum_le_sum fun β _ => hz.table_bound hd hr hg hI σ β
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

private theorem outer_bound (hr : 1 ≤ p.R) {z : Tag d x.t} (hz : Allowed L₀ p x w z)
    (σ : Finset x.V) (ys : List (Part d x.t)) (hys : ∀ I ∈ ys, I ∈ z.2) :
    (ys.map (Outer.price L₀ p x w σ)).prod ≤ outerBound hd Q ε h p x w ys := by
  have ha := (SCAn.A20.a20C_pos (Outer.eps_pos hd Q ε h p x)).le
  unfold outerBound
  induction ys with
  | nil => exact le_rfl
  | cons I ys ih =>
    simp only [List.map_cons,List.prod_cons]
    refine mul_le_mul ?_ (ih fun J hJ => hys J (List.mem_cons_of_mem _ hJ))
      (List.prod_nonneg ?_) (oneOuter_nn hd Q ε h p x w I)
    · exact mul_le_mul_of_nonneg_right
        (hz.weight_bound hd hr (padded hd Q ε h) (hys I List.mem_cons_self) σ _)
        (mul_nonneg (pow_nonneg ha _) (Real.exp_pos _).le)
    · intro v hv
      obtain ⟨J,_,rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (Outer.nonneg ..) (mul_nonneg (pow_nonneg ha _) (Real.exp_pos _).le)

theorem raw_le (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (hr : 1 ≤ p.R) {z : Tag d x.t} (hz : Allowed L₀ p x w z) :
    ‖rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) z.2‖ ≤
      outerBound hd Q ε h p x w z.2 * rowCost hd Q ε h p x w η z.2 := by
  have hout : ‖Readers.outer L₀ p x w z.2 η a‖ ≤ outerBound hd Q ε h p x w z.2 :=
    (Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) z.2).trans
        (outer_bound hd Q ε h p x w hr hz η.1 z.2 (fun _ hI => hI))
  have hind : ‖(if (P7.Matrix.darts x (P7.matrixRows x z.2)).Nodup then
      (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
  have hrow : ‖unitStoppedRows L₀ p x w z.2 hd η 0‖ = rowCost hd Q ε h p x w η z.2 := by
    have hact : P7.activeReaders L₀ p x w z.2 hd
        (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
      refine eq_empty_of_forall_notMem fun n hn => ?_
      have ht := (mem_filter.mp hn).2.2.1
      obtain ⟨I,hi,q,hq,he⟩ := S4c.mem_ordered x (List.get_mem _ n)
      rw [he] at ht
      exact (hz.opt I hi).2.2.2 q hq ht
    unfold rowCost unitStoppedRows unitFixedProduct
    rw [hact,prod_empty,mul_one,norm_prod]
  have hsc := Copies.scalar_bound Q L₀ p x.P w hd (firstOrder Q x.t) z.2
  unfold rawExact
  simp only [mon, Pi.one_apply, one_pow, one_mul, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) hsc).trans ?_
  exact mul_le_mul hout ((mul_le_of_le_one_left (norm_nonneg _) hind).trans_eq hrow)
    (by positivity) ((norm_nonneg _).trans hout)

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
