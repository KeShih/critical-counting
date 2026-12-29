import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx
import CritFPTAS.CA1V2_P7K_S3w_Valid
import CritFPTAS.CA1V2_P22K_B1_cx_Changes
import CritFPTAS.CA1V2_P7_Phases

/-!
# P22K. Window lengths in a dictionary record

Use P5's paid pads and the wired frame decomposition of P7. Stretch rows
pay only their own level. At most two terminal rows can charge the span.
The final estimate reserves part of the contour price for the walk and
the remaining fields of the B1 record.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open P7K.S3w B1.CX
open scoped Classical
open private P5.in_product P5.part_shape P5.Shape.cost P5.Shape.depends P5.pad_cost
  P5.depends_card P5.site_price P5.radius from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t}

def spanFee (q : D4.Inc d) : ℕ :=
  if q.1.ch = .stop then 0 else 1

theorem stop_term {q : D4.Inc d} {ij : D2.Span} (hq : q ∈ D4.stopped L x w ij) :
    q.1.term ≠ .shortJ := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    change y.term ≠ .shortJ
    simp only [D4.terms,D4.vacant,if_true,List.mem_cons,List.mem_append,
      List.mem_map] at hy
    rcases hy with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp
  · contradiction

theorem fee_frame {h : CA2.Replay d x.t} {F : D4.Frame d x.t} (hf : F ∈ D4.frames L p x w h) :
    ((D4.rows F.recd).map spanFee).sum ≤ 2 ∧
    ∀ q ∈ D4.rows F.recd, q.1.ch = .stop → q.2.nm = none ∧ q.1.term ≠ .shortJ := by
  obtain ⟨_,s,_,front,ht,back,hb,he⟩ := frame_shape hf
  rw [he,rows_project]
  have hfront (q) (hq : q ∈ front) : q.1.ch = .stop ∧ q.2.nm = none ∧ q.1.term ≠ .shortJ := by
    obtain ⟨ij,_,hz⟩ := forall₂_mem (product_map_iff.mp ht) hq
    have hh := stopped_facts hz
    exact ⟨hh.2.2.2.1,hh.2.1,stop_term hz⟩
  constructor
  · have h0 : front.map spanFee = front.map (fun _ => (0:ℕ)) :=
      List.map_congr_left fun q hq => if_pos (hfront _ hq).1
    have h1 : back.map spanFee = back.map (fun _ => (1:ℕ)) :=
      List.map_congr_left fun q hq => if_neg ((back_facts hb).row q hq).1
    rw [List.map_append,List.sum_append,h0,h1]
    simpa using (back_facts hb).len
  · intro q hq hc
    rcases List.mem_append.mp hq with hq|hq
    · exact (hfront _ hq).2
    · exact ((back_facts hb).row q hq).1 hc |>.elim

theorem fee_part (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts) :
    ((D4.rows I.recd).map spanFee).sum ≤ 2 ∧
    ∀ q ∈ D4.rows I.recd, q.1.ch = .stop → q.2.nm = none ∧ q.1.term ≠ .shortJ := by
  have hc := A1.P2.placement_of_records L p x hr
  have hd := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  obtain ⟨fs,hfs,hf⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hw,he⟩ := List.mem_filterMap.mp hf
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hi
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hw hG
    obtain ⟨z,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,hqs,rfl⟩ := wire_rows hG
    change ((D4.rows (D4.project F.recd.base qs)).map spanFee).sum ≤ 2 ∧
      ∀ q ∈ D4.rows (D4.project F.recd.base qs), _
    rw [rows_project]
    have hmap : qs.map spanFee = (D4.rows F.recd).map spanFee :=
      forall₂_map_eq (fun _ _ h => by unfold spanFee; rw [(arrows_same h).ch]) hqs
    rw [hmap]
    refine ⟨(fee_frame hF).1,?_⟩
    intro q hq he
    obtain ⟨b,hb,ha⟩ := forall₂_mem hqs hq
    have hs := arrows_same ha
    rw [hs.nm,hs.term]
    exact (fee_frame hF).2 b hb (hs.ch.symm.trans he)
  · contradiction

/-- The raw set adds no sites outside the declared dependency list. -/
theorem raw_eq (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hr : r ∈ D11.records L p x w)
    (hi : I ∈ r.parts) (he : I.depends = D4.depends L.block x.t I.recd) :
    D11.raw L x I = I.depends := by
  have hc := A1.P2.placement_of_records L p x hr
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x w).symm ▸ hc :
    r.parts ∈ (P21.Occurrence.placed L p x w).map Prod.snd)
  have hm := P16.altAgy.W2.inPad_of_placed hR hg
    (show (z.1,r.parts) ∈ P21.Occurrence.placed L p x w by rw [← hzc]; exact hz) hi
  unfold D11.raw
  apply union_eq_left.mpr
  intro k hk
  obtain ⟨hk,ht⟩ := mem_inter.mp hk
  rw [he]
  refine mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ ?_),ht⟩
  rcases mem_union.mp hk with h|h
  · exact h
  · exact mem_union_left _ (mem_union_left _ (hm.marks_sub _ h))


section Prices
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem part_bounds {R : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hr : R ∈ D11.records L₀ p x w)
    (hi : I ∈ R.parts) :
    I.cost = I.recd.base.cost (L₀).block.toV1 ∧
    (D11.raw L₀ x I).card ≤ ((L₀).site + 2) * I.cost ∧
    I.recd.base.term.span ≤ (L₀).site * I.cost := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := A1.P2.placement_of_records L₀ p x hr
  have hm : I ∈ parts L₀ p x := mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨_,(List.mem_filter.mp hc).1,hi⟩)⟩
  obtain ⟨v,n,a,B,ha,hB,hs⟩ := P5.part_shape p x L₀ hR hg hm
  have hp := (P5.pad_cost p x L₀ v hR hg (P5.site_price d (D0.small hd ε)) ha hB hs).2
  refine ⟨(P5.Shape.cost hs),?_,?_⟩
  · rw [raw_eq hR hg hr hi (P5.Shape.depends hs),(P5.Shape.depends hs)]
    apply (P5.depends_card _ _ _).trans
    rw [← (P5.Shape.cost hs),Nat.add_mul]
    exact Nat.add_le_add_right hp _
  · have hf := (A1.P2.coverLocalAll L₀ p x w R hR hg hr I hi).term
    apply le_trans _ hp
    simp only [IRec.pad,padIv,ell0,Nat.card_Icc,Rec.span,IRec.last]
    change _ ≤ I.recd.base.term.e + (L₀).block.g - 1 + 1 - (I.recd.base.first - 1)
    omega

theorem margin_card (hR : 1 ≤ p.R) (s : altKimi.Source L₀ p x) :
    (D11.margin L₀ p x s.v s.recd.parts s.recd.neg).card ≤
      ((L₀).site + 2) * s.charge * (2 * (L₀).block.g + 5) := by
  have hu : (s.recd.parts.flatMap fun I => (D11.raw L₀ x I).toList).toFinset.card ≤
      ((L₀).site + 2) * s.cost := by
    apply (List.toFinset_card_le _).trans
    rw [List.length_flatMap,altKimi.Source.cost,D8.zGrade,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro J hJ
    simpa using (part_bounds hd Q ε h hR s.mem hJ).2.1
  have hv : (s.recd.neg.biUnion fun a => D11.pad x s.v a.val).card ≤ s.signCost := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro a _
    simp [D11.pad]
  apply (card_biUnion_le_card_mul _ _ (2 * (L₀).block.g + 5) ?_).trans
  · apply Nat.mul_le_mul_right
    apply (card_union_le _ _).trans
    rw [altKimi.Source.charge,Nat.mul_add]
    exact Nat.add_le_add hu (hv.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · intro i _
    rw [D11.band,Nat.card_Icc]
    omega

end Prices


/-- Each stopped scalar is paid directly by its kappa. Span charges are confined
to terminal rows. -/
def units (I : IRec2 d) (q : D4.Inc d) :=
  1 + q.1.kappa + I.base.term.span * spanFee q

theorem units_le (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts)
    (he : I.cost = I.recd.base.cost L.block.toV1)
    (hs : I.recd.base.term.span ≤ L.site * I.cost) :
    ((D4.rows I.recd).map (units I.recd)).sum ≤ (2 * L.site + 1) * I.cost := by
  have hk : ((D4.rows I.recd).map (fun q => q.1.kappa)).sum ≤
      (I.recd.base.rows.map RowD.kappa).sum := by
    unfold D4.rows
    generalize I.recd.base.rows = rs
    generalize I.recd.rx = ys
    induction rs generalizing ys with
    | nil => simp
    | cons a rs ih =>
      cases ys with
      | nil => simp
      | cons b ys =>
        rw [List.zip_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        exact Nat.add_le_add_left (ih ys) _
  have hl : (D4.rows I.recd).length ≤ I.recd.base.rows.length := by
    rw [D4.rows,List.length_zip]; exact min_le_left _ _
  have ht : I.recd.base.rows.length + (I.recd.base.rows.map RowD.kappa).sum ≤ I.cost := by
    rw [he,IRec.cost]; omega
  have hf := Nat.mul_le_mul hs (fee_part hr hi).1
  rw [Nat.mul_comm (L.site * I.cost),← Nat.mul_assoc] at hf
  unfold units
  rw [List.sum_map_add,List.sum_map_add,List.sum_map_mul_left,Nat.add_mul,one_mul]
  simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one]
  omega

section Range
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)

theorem small_parameters :
    (L₀).M ≤ A ∧ D4.firstLevel L₀ ≤ A ∧ (L₀).block.Bbuf + 2 ≤ A ∧
    D6.shortScale L₀ ≤ 16 * A ∧ (L₀).site + 2 ≤ A ∧
    2 * (L₀).block.g + 5 ≤ D0.lengthPrice hd ε + 1 ∧
    2 * (L₀).site + 1 ≤ D0.lengthPrice hd ε + 1 := by
  have hg : (L₀).block.g ≤ (L₀).site := by
    have hh := P5.site_price d (D0.small hd ε)
    exact (Nat.le_add_right _ _).trans hh
  have hlen : D0.lengthPrice hd ε = 2 * ((L₀).site + (L₀).block.Bbuf + 4) + (L₀).block.Caux + 1 := rfl
  have hsize : 4 * (d+2) ≤ (L₀).site := by
    change D0.roles d ≤ D0.sitePrice d (D0.small hd ε)
    unfold D0.sitePrice
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have hfirst : D4.firstLevel L₀ = D0.firstTest hd + ((L₀).site + (L₀).block.Bbuf + 4) := by
    rw [D4.firstLevel,dif_pos hd]
  have hc : D6.shortScale L₀ = 97 + 8 * (D0.neighbourGap hd + D0.firstTest hd + d + 1) := by
    rw [D6.shortScale,dif_pos hd]; rfl
  have hm : (L₀).M = D0.stopSlope hd := rfl
  rw [hc,hfirst,hm]
  unfold D0.margin
  omega

private theorem traj_le (a : RowD) :
    a.traj + (a.alt.map Prod.fst).getD 0 ≤ a.kappa := by
  cases he : a.alt <;> simp [RowD.kappa,he] <;> omega

private theorem test_le (a : RowD) :
    ((D4.testAt a).map Prod.snd).getD 0 ≤ a.kappa := by
  cases he : a.term <;> simp [D4.testAt,RowD.kappa,he] <;> omega

theorem reach_le {J : IRec2 d} {q : D4.Inc d}
    (hs : q.1.ch = .stop → q.2.nm = none ∧ q.1.term ≠ .shortJ) :
    1 + D11.reach L₀ J q.1 + (if q.2.nm.isSome then J.base.term.span else 0) ≤
      18 * A * units J q := by
  obtain ⟨hm,hf,hb,hc,_⟩ := small_parameters hd Q ε h
  have hu : 1 + q.1.kappa ≤ units J q := Nat.le_add_right _ _
  have hw : units J q ≤ A * units J q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hp : A ≤ A * units J q := Nat.le_mul_of_pos_right _ (by omega)
  have hl : D4.lowRange L₀ q.1 ≤ 6 * (A * units J q) := by
    have ht := traj_le q.1
    simp only [D4.lowRange,SCStops.Ng,SCStops.gOf]
    have hm' := Nat.mul_le_mul hm (show
      1 + (1 + (q.1.traj + (q.1.alt.map Prod.fst).getD 0) + 3) ≤ 5 * units J q by omega)
    rw [Nat.mul_left_comm A 5] at hm'
    omega
  have ht (hh : q.1.ch ≠ .stop) : 1 + J.base.term.span ≤ units J q := by
    rw [units,spanFee,if_neg hh,mul_one]; omega
  have hsc (hh : q.1.ch ≠ .stop) :
      D6.shortScale L₀ * (1 + J.base.term.span) ≤ 16 * (A * units J q) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul hc (ht hh)
  have hn : (if q.2.nm.isSome then J.base.term.span else 0) ≤ units J q := by
    by_cases hy : q.1.ch = .stop
    · simp [(hs hy).1]
    · split <;> have := ht hy <;> omega
  have hr : D11.reach L₀ J q.1 ≤ 16 * (A * units J q) := by
    unfold D11.reach
    apply max_le
    · have ht' := test_le q.1
      cases he : q.1.term with
      | shortJ => exact hsc (fun hy => (hs hy).2 he)
      | z4 =>
        have hk : 1 + q.1.rho ≤ q.1.kappa := by rw [RowD.kappa,he]; simp
        dsimp only
        omega
      | _ => exact ht'.trans (by omega)
    · apply max_le
      · split <;> omega
      · split
        · rename_i hh
          exact hsc (by intro hy; simp [D4.short,hy] at hh)
        · exact Nat.zero_le _
  rw [Nat.mul_assoc]
  omega

end Range


/-- A uniform allowance for the binary rank contribution per full claim. -/
def rankRate : B1.CX.Rate := fun {d} _ => 128 * (d+2)^2

private theorem base_le (d n : ℕ) :
    baseBits d n ≤ 5 * (d+2)^2 * (1 + n) := by
  unfold baseBits capExponent
  split
  · subst n
    have h := Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) 2
    omega
  · dsimp only
    have h := Nat.mul_le_mul_right n (show d+2 ≤ (d+2)^2 by nlinarith)
    have k := Nat.mul_le_mul_right n (show 2 ≤ (d+2)^2 by nlinarith)
    have b : 4 ≤ (d+2)^2 := by nlinarith
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega

section Cost
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

theorem row_bound {J : IRec2 d} {q : D4.Inc d}
    (hs : q.1.ch = .stop → q.2.nm = none ∧ q.1.term ≠ .shortJ) :
    5 * baseBits d (D11.reach L₀ J q.1) + 3 * rowPrice rankRate L₀ J q ≤
      7362 * D * A * units J q := by
  let t := 1 + D11.reach L₀ J q.1 + if q.2.nm.isSome then J.base.term.span else 0
  have hb : baseBits d (D11.reach L₀ J q.1) ≤ 5 * D * t :=
    (base_le d _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  change 5 * _ + 3 * (128 * D * t) ≤ _
  calc
    _ ≤ 409 * D * t := by rw [Nat.mul_assoc] at hb; simp only [Nat.mul_assoc]; omega
    _ ≤ 409 * D * (18 * A * units J q) :=
      Nat.mul_le_mul_left _ (reach_le hd Q ε h hs)
    _ = _ := by ring

theorem window_price (hR : 1 ≤ p.R) (s : altKimi.Source L₀ p x) :
    windowCost s.v s.recd + allocation rankRate s ≤ 8192 * D * A * P * s.charge := by
  obtain ⟨_,_,_,_,hsite,hg,hsite'⟩ := small_parameters hd Q ε h
  have hm : (D11.margin L₀ p x s.v s.recd.parts s.recd.neg).card * baseBits d 2 ≤
      3 * D * A * P * s.charge := by
    have h2 : baseBits d 2 ≤ 3 * D := by
      simp only [baseBits,if_true]
      have : 4 ≤ D := by nlinarith
      omega
    refine (Nat.mul_le_mul ((margin_card hd Q ε h hR s).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hsite) hg)) h2).trans_eq ?_
    ring
  have hrows : rowSum s.recd (fun J q => 5 * baseBits d (D11.reach L₀ J q.1)) +
      allocation rankRate s ≤ 7362 * D * A * P * s.charge := by
    have hsp : s.cost ≤ s.charge := Nat.le_add_right _ _
    apply le_trans _ (Nat.mul_le_mul_left _ hsp)
    unfold allocation rowSum altKimi.Source.cost D8.zGrade
    rw [← List.sum_map_add,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro J hJ
    obtain ⟨he,_,hs⟩ := part_bounds hd Q ε h hR s.mem hJ
    rw [← List.sum_map_add,Nat.mul_assoc _ P J.cost]
    apply le_trans _ (Nat.mul_le_mul_left _
      ((units_le s.mem hJ he hs).trans (Nat.mul_le_mul_right _ hsite')))
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun _ hq => row_bound hd Q ε h ((fee_part s.mem hJ).2 _ hq)
  rw [windowCost,Nat.add_assoc]
  apply le_trans (Nat.add_le_add hm hrows)
  simp only [Nat.mul_assoc]
  omega

theorem contour_price : 4096 * (8192 * D * A * P) ≤ (L₀).charge := by
  let K := D0.layout hd ε
  have hlast : 36 ≤ K.Blast := by
    change 36 ≤ D0.last d (D0.small hd ε)
    unfold D0.last Probe2Layout.Blast D0.len
    omega
  have hk : 131072 ≤ K.Dstar d := by
    change 131072 ≤ d ^ (3 * K.Blast + 3)
    exact le_trans (by decide : 131072 ≤ 2^17)
      ((Nat.pow_le_pow_left hd 17).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hs : 524288 * D ≤ (d+2) * (D0.roles d + 1) * K.Dstar d + 1 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left (d+2)
      (show 4 * (d+2) ≤ D0.roles d + 1 from Nat.le_succ _)) hk
    exact le_trans (by ring_nf; exact le_rfl) (hh.trans (Nat.le_succ _))
  have hr : 2 * A ≤ D0.radius hd ε + 1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have hp : P ≤ P * (K.Caux + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e1 := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hs)).trans (Nat.le_succ _)
  have e2 := (Nat.mul_le_mul_left 2 hp).trans (Nat.le_succ _)
  exact le_trans (by ring_nf; exact le_rfl)
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 e1) e2).trans (Nat.le_succ _))

theorem windows_paid (hR : 1 ≤ p.R) (s : altKimi.Source L₀ p x) :
    4096 * (windowCost s.v s.recd + allocation rankRate s) ≤ (L₀).charge * s.charge := by
  apply (Nat.mul_le_mul_left _ (window_price hd Q ε h hR s)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (contour_price hd Q ε h)
end Cost


/-! ## Singletons are always available

For one code the other word from the global dictionary can be charged
at the entire cutoff H. No hypothesis on the ordering of D11.probes is
needed for this bound.
-/
section Single
open private B1.CX.row_size from CritFPTAS.CA1V2_P22K_B1_cx
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "N" => (18 * A * P * H p x)

theorem global_row {R : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hr : R ∈ D11.records L₀ p x w)
    (hi : I ∈ R.parts) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    D11.reach L₀ I.recd q.1 ≤ N ∧ I.recd.base.term.span ≤ N := by
  have hc := (Contour.record_data p x L₀ w R hr).1
  have hg : D8.zGrade R.parts ≤ H p x := (of_decide_eq_true (List.mem_filter.mp hc).2).1
  have hk : I.cost ≤ H p x := le_trans (List.le_sum_of_mem (List.mem_map_of_mem hi)) hg
  have hp := (small_parameters hd Q ε h).2.2.2.2.2.2
  obtain ⟨he,_,hs⟩ := part_bounds hd Q ε h hR hr hi
  have hu : units I.recd q ≤ P * H p x :=
    le_trans (List.le_sum_of_mem (List.mem_map_of_mem hq))
      ((units_le hr hi he hs).trans (Nat.mul_le_mul hp hk))
  have ht := reach_le (J := I.recd) hd Q ε h ((fee_part hr hi).2 _ hq)
  constructor
  · rw [Nat.mul_assoc (18 * A)]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hu)
  · have hsp : (L₀).site ≤ 18 * A * P :=
      le_trans (by omega : (L₀).site ≤ P) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 18) (Nat.succ_pos _)))
    exact hs.trans (Nat.mul_le_mul hsp hk)

theorem global_width (hx : OK (L₀).K ε p x) (a : D11.Probe x.V)
    (ha : a ∈ D11.probes L₀ p x) :
    512 * (112 * (D11.spelling L₀ p x a).length) ≤ cutL p.CQ x.n x.s := by
  have hh : 1 ≤ H p x := by
    have hc : 1 ≤ p.CH := hx.2.2.2.2.2.1
    have hl : 1 ≤ scaleL x.n x.s := AH.one_le_scaleL hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.1
    exact Nat.ceil_pos.mpr (mul_pos (by linarith : 0 < p.CH) (by linarith : 0 < scaleL x.n x.s))
  have hn : 2 ≤ N := by
    have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18
      (show 1 ≤ A from Nat.succ_pos _)) (show 1 ≤ P from Nat.succ_pos _)) hh
    exact le_trans (by decide : 2 ≤ 18 * 1 * 1 * 1) he
  have hr : a.radius ≤ N := by
    obtain ⟨v,r,c,_,hm,hc,rfl,_⟩ := altKimi.probe_spec a ha
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      exact hn
    · obtain ⟨J,hJ,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨q,hq,hc⟩ := List.mem_flatMap.mp hc
      rw [(B1.CX.row_size L₀ v J.recd q (x := x)).2.2 c hc]
      exact (global_row hd Q ε h hx.1 hm hJ hq).1
  have hδ := P7.delta_le hd Q ε h
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc : changeBits L₀ p x a ≤ (3*d+11)*N + d + 3 := by
    unfold changeBits
    split
    · exact Nat.zero_le _
    · rename_i hne
      apply (Nat.digits_length_le_iff (by decide) _).mpr
      refine lt_of_le_of_lt (Changes.changes_card hx.1 hg hδ a.center a.radius N hr _ ?_)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
      intro S hS
      obtain ⟨_,v,r,J,q,c,hv,hm,hJ,hq,_,hch,he,rfl⟩ :=
        extra_origin L₀ p x hx.1 hg a hne S hS
      have hmem : c.test ∈ B1.CX.group L₀ p x a := by
        rcases mem_union.mp he with he | he
        · exact (mem_filter.mp he).1
        · exact (mem_filter.mp (mem_toList.mp
            ((List.take_sublist _ _).subset (List.mem_toFinset.mp he)))).1
      obtain ⟨hu,ht,_⟩ := (mem_filter.mp hmem).2
      rw [← hu,← ht]
      exact Changes.small_of_change hv hm hJ hq hch
        (fun _ => (global_row hd Q ε h hx.1 hm hJ hq).2)
  have hl : (D11.spelling L₀ p x a).length ≤ 16 * (d+2)^2 * N := by
    apply (spelling_bound L₀ p x a).trans
    have hm := (base_le d _).trans (Nat.mul_le_mul_left (5 * (d+2)^2)
      (show 1 + a.radius ≤ 2 * N by omega))
    have hb : 3*d + 11 ≤ 4 * (d+2)^2 := by nlinarith
    have ht : d + 3 ≤ (d+2)^2 := by nlinarith [Nat.zero_le d]
    have hu := ht.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < N))
    have hh' := Nat.mul_le_mul_right N hb
    rw [Nat.mul_left_comm _ 2,Nat.mul_assoc 5] at hm
    rw [Nat.mul_assoc 4] at hh'
    rw [Nat.mul_assoc 16]
    omega
  have ht := (Nat.mul_le_mul_right (H p x) (contour_price hd Q ε h)).trans
    (fits_depth hd Q ε h p x hx)
  apply le_trans (Nat.mul_le_mul_left 512 (Nat.mul_le_mul_left 112 hl))
  apply le_trans _ ht
  simp only [Nat.mul_assoc,Nat.mul_left_comm ((d+2)^2) 18]
  omega

theorem single_available (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (u : Trace.Base L₀ p x) (D : Finset (D11.Des L₀ p x)) : AV1 w u D := by
  have hstep : 1 ≤ (L₀).stepRadius := by
    change 1 ≤ D0.radius hd ε
    unfold D0.radius
    exact Nat.succ_le_of_lt (by positivity)
  intro k b z _ hz
  have hc := global_width hd Q ε h hx z.a hz.2.1
  rw [(width_le hz).2] at hc
  obtain ⟨s,hs,hl⟩ := code_bound hw (Reports.time_le x k b) hz (by omega)
  obtain ⟨hn,hsep,_⟩ := syntax_of_code hd hs
  exact ⟨s,hs,hn,hsep,by omega,test hw hstep hz hs (by omega) hd _⟩

end Single

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
