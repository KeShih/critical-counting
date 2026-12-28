import CritFPTAS.CA1V2_P16K3_ReqLedger
import CritFPTAS.CA1V2_P16K3_ReqRoleFibreSum
import CritFPTAS.CA1V2_P16K3_ReqRoleQuote

/-! Tree costs on a fixed fibre of real roles. The primary span is
bounded using the attaining placement, before passing to a mode
which may also be counted outside the realized support. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 ReqLand
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m t : ℕ} {P : ReqSeries.Rates} {ν B : ℝ}

def Mode.treeFee (P : ReqSeries.Rates) (ν B : ℝ) (M : Mode) :=
  B * (ReqSeries.price P ν M.code / Real.exp (-(63*P.β) * M.m))

theorem Mode.treeFee_nn (hp : ReqSeries.Ready P) (hn : 0 ≤ ν) (hb : 0 ≤ B) (M : Mode) :
    0 ≤ M.treeFee P ν B :=
  mul_nonneg hb (div_nonneg (ReqSeries.price_nn hp hn _) (Real.exp_pos _).le)

theorem Mode.treeFee_decay (P : ReqSeries.Rates) (ν B : ℝ) (M : Mode) :
    M.treeFee P ν B * Real.exp (-(63*P.β) * M.m) = B * ReqSeries.price P ν M.code := by
  rw [Mode.treeFee,mul_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']

variable {ι : Type*} [Fintype ι]

theorem Mode.treeFee_product (P : ReqSeries.Rates) (ν B K : ℝ) (M : ι → Mode) :
    (∏ i, (M i).treeFee P ν B) * (K ^ Fintype.card ι *
        Real.exp (-(63*P.β) * ∑ i, ((M i).m : ℝ))) =
      ∏ i, (B*K) * ReqSeries.price P ν (M i).code := by
  have hc : K ^ Fintype.card ι = ∏ _i : ι, K := by simp
  rw [hc, mul_sum, Real.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_left_comm, Mode.treeFee_decay]
  ring

theorem Mode.treeFee_g10 (M : ι → Mode) {κ A y Z : ℝ}
    (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hk : 64 * P.β ≤ κ) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hn : Fintype.card ι ≠ 0)
    (hy : y ≤ A ^ Fintype.card ι * (1 + 2 * ∑ i, ((M i).m : ℝ))^4 *
      Real.exp (-κ * ∑ i, ((M i).m : ℝ)) * Z) :
    (∏ i, (M i).treeFee P ν B) * y ≤
      (∏ i, (B * (A * ReqLedger.loss P.β)) * ReqSeries.price P ν (M i).code) * Z := by
  have hu := hy.trans (ReqLedger.g10_power hp.hβ hk
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hA hZ hn)
  rw [← Mode.treeFee_product P ν B (A * ReqLedger.loss P.β) M, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu
    (prod_nonneg fun i _ => Mode.treeFee_nn hp hν hB (M i))

theorem Mode.treeFee_g5 (M : ι → Mode) {κ A y Z : ℝ}
    (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hk : 64 * P.β ≤ κ) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hn : Fintype.card ι ≠ 0)
    (hy : y ≤ (A ^ Fintype.card ι * (1 + 2 * ∑ i, ((M i).m : ℝ))^2 *
      Real.exp (-κ * ∑ i, ((M i).m : ℝ)))^2 * Z) :
    (∏ i, (M i).treeFee P ν B)^2 * y ≤
      (∏ i, (B * (A * ReqLedger.loss P.β)) * ReqSeries.price P ν (M i).code)^2 * Z := by
  have hu := hy.trans (ReqLedger.g5_power hp.hβ hk
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hA hZ hn)
  rw [← Mode.treeFee_product P ν B (A * ReqLedger.loss P.β) M, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg
    (prod_nonneg fun i _ => Mode.treeFee_nn hp hν hB (M i)) 2)

theorem Mode.column_le_treeFee (hp : ReqSeries.Ready P) (hn : 0 ≤ ν) (hb : 0 ≤ B)
    {u : Atom d t} (q : D4.Inc d) (k l G : ℕ) (hH : u.span ≤ P.K*k+l) :
    let M := mode u q k l G
    B * (Real.exp (P.σ * (ReqSeries.X P M.code : ℝ)) * M.columnFee P ν) ≤
      M.treeFee P ν B := by
  dsimp only [Mode.treeFee]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.exp_pos _)).mpr ?_) hb
  by_cases hh : u.hdr.isSome
  · have hH' := hH.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left P.K (show k ≤ k-1+1 by omega)) l)
    let n := if q.1.ch = .fore then 0 else MatJoint.length q.1
    let c : ReqRead.DemandCode := if q.1.ch = .fore then ((0,0),0,0) else ReqRead.slotCode q
    have hpr := ReqSeries.primary_le hp hn (k := k-1+1) (G := G) (m := n)
      (g := c.2.1) (r := c.2.2) (by omega) hH'
    simp only [Mode.columnFee,Mode.m,mode,if_pos hh,
      ReqSeries.primary,ReqSeries.X,Mode.indices]
    simpa only [ReqSeries.primary,Nat.add_sub_cancel] using hpr
  · simp only [Mode.columnFee,Mode.m,mode,if_neg hh,ReqSeries.secondary,ReqSeries.X,
      Mode.indices,ReqSeries.price,le_refl]

theorem Mode.tree_size (P : ReqSeries.Rates) {u : Atom d t} {q : D4.Inc d}
    (k l G : ℕ) (hq : u.row = some q) (hH : u.span ≤ P.K*k+l)
    (hG : u.hdr.isSome → stretchWidth u = G)
    (hf : q.1.ch = .fore → q.1.legs = [] ∧ q.1.alt = none) :
    receiverSize u ≤ ReqSeries.X P (mode u q k l G).code := by
  let n := if q.1.ch = .fore then 0 else MatJoint.length q.1
  let c : ReqRead.DemandCode := if q.1.ch = .fore then ((0,0),0,0) else ReqRead.slotCode q
  have hq' : MatJoint.length q.1 + q.1.suppWin.card +
      (if q.1.ch = .fore then 0 else ReqRead.depth q.1) ≤ 2 * n + c.2.1 + c.2.2 := by
    by_cases hc : q.1.ch = .fore
    · obtain ⟨he,hno⟩ := hf hc
      simp [n,c,hc,MatJoint.length,D4.mainLeg,D4.testLeg,he,RowD.suppWin,hno]
    · have hw : (ReqRead.slotCode q).2.1 = q.1.suppWin.card := by
        cases hq : q.1.alt <;> simp [ReqRead.slotCode,RowD.suppWin,hq,Nat.card_Icc]
      simp only [n,c,if_neg hc,hw]
      exact Nat.add_le_add_right (Nat.add_le_add_right (by omega) _) _
  simp only [receiverSize,hq,Option.map_some,Option.getD_some]
  by_cases hh : u.hdr.isSome
  · have hk := Nat.mul_le_mul_left P.K (show k ≤ k-1+1 by omega)
    rw [hG hh]
    simp only [mode,if_pos hh,ReqSeries.primary,ReqSeries.X,ReqSeries.size,ReqSeries.pad]
    dsimp only [n,c] at hq'
    omega
  · have he : u.hdr = none := by simpa using hh
    simp only [stretchWidth,he,Nat.add_zero,mode,Option.isSome_none,
      Bool.false_eq_true,if_false,ReqSeries.secondary,ReqSeries.X,ReqSeries.size]
    dsimp only [n,c] at hq'
    omega

theorem Mode.tree_sum (hp : ReqSeries.Ready P) (M : Mode)
    {S : Finset (Atom d t)} {V : Atom d t → ℝ} {μ W : ℝ}
    (hn : ∀ z ∈ S, 0 ≤ V z) (hsize : ∀ z ∈ S, receiverSize z ≤ ReqSeries.X P M.code)
    (hs : ∑ z ∈ S, V z ≤ B * M.columnFee P ν * μ * W) :
    ∑ z ∈ S, V z * Real.exp (P.σ * receiverSize z) ≤
      B * (Real.exp (P.σ * (ReqSeries.X P M.code : ℝ)) * M.columnFee P ν) * μ * W := by
  let E := Real.exp (P.σ * (ReqSeries.X P M.code : ℝ))
  refine le_trans (b := ∑ z ∈ S, V z * E) (sum_le_sum fun z hz =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hsize z hz)) hp.hσ.le)) (hn z hz)) ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hs (show 0 ≤ E from (Real.exp_pos _).le)).trans_eq
    (by dsimp only [E]; ring)

theorem tree_fore_slot {L : Plan d} {x : Instc d} {w : Word d x.t}
    {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd j name s) (hf : q.1.ch = .fore) :
    q.1.legs = [] ∧ q.1.alt = none := by
  constructor
  · rcases (P7K.S1.D1.atSlot_legs hq).2.2.2 with ⟨_,h⟩|⟨_,_,h⟩
    · exact h
    · simp [hf] at h
  · obtain ⟨ℓ,hℓ,t,ht,rfl⟩ := P7K.S1.mem_atSlot hq
    obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨_,_,_,rfl⟩ := P7K.S2w.terms_form ht
    obtain ⟨a,rfl,h⟩ := P7K.S1.mem_alternatives hv
    change a = none
    rcases h with he|⟨_,hs,_⟩
    · exact he.trans (P7K.S1.label_props hℓ).2.1
    · change ℓ.ch = .fore at hf
      simp [D4.short,hf] at hs

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)

theorem tree_span_size (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    {I : Part d x.t} {z : Atom d x.t} {q : D4.Inc d}
    (hc : c ∈ D8.placements L₀ p x w) (hi : I ∈ c) (ha : z ∈ atoms (canonPart L₀ p I))
    (hq : z.row = some q) :
    z.span ≤ (P₀).K * I.recd.base.kDeg + I.recd.base.lCont ∧
      receiverSize z ≤ ReqSeries.X P₀
        (mode z q I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst).code := by
  have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hn : I.recd.base.tkind ≠ .wall := fun hk =>
    Option.some_ne_none q (hq.symm.trans ((row_empty hdc hi ha).mpr hk))
  obtain ⟨_,_,hcopy⟩ := ReqWord.copy_of_actual hd Q hr (P1.g_two hd Q ε h) hc hi hn
  have he : z.span = I.recd.base.term.span := by
    rcases mem_atoms.mp ha with he|⟨r,_,he⟩
    · exact congrArg Atom.span he
    · exact congrArg Atom.span he.symm
  have hH := he.trans_le (hcopy.span hd Q ε h p x hr).2
  refine ⟨hH,Mode.tree_size P₀ _ _ _ hq hH ?_ ?_⟩
  · intro hh
    rcases mem_atoms.mp ha with he|⟨r,_,he⟩
    · exact (congrArg stretchWidth he).trans (primary_width hdc hi)
    · rw [← he] at hh
      contradiction
  · intro hf
    obtain ⟨r,hrb,rfl⟩ := row_of_atom ha hq
    change r.1.ch = .fore at hf
    obtain ⟨_,_,_,r',hr',he⟩ := P22.K.A2.CX.row_shape hc hi
      (List.mem_of_mem_drop hrb : r ∈ D4.rows I.recd) (by rw [hf]; decide)
    obtain ⟨hl,ha⟩ := tree_fore_slot hr' (he.ch.symm.trans hf)
    exact ⟨he.legs.trans hl,he.alt.trans ha⟩

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (quote hd Q ε h p x w η a v)

theorem localPrice_column (M : Mode) :
    ReqFine.localPrice hd ε h M = M.columnFee P₀ ν₀ := by
  unfold ReqFine.localPrice Mode.columnFee
  cases M.code <;> rfl

theorem quote_tree_fibre (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    (S : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t)
    (j : ℕ) (q : D4.Inc d) (M : Mode)
    (ha : ∀ z ∈ S, Eligible L₀ p x w W₀ (f z) z ∧ V z = Q₀ (f z) z)
    (hmark : ∀ z ∈ S, z.mark = j) (hrow : ∀ z ∈ S, z.row = some q)
    (hm : ∀ z ∈ S, mode z q (f z).recd.base.kDeg
      (f z).recd.base.lCont (f z).recd.base.Gst = M) :
    ∑ z ∈ S, V z * Real.exp ((P₀).σ * receiverSize z) ≤
      B₀ * (Real.exp ((P₀).σ * (ReqSeries.X P₀ M.code : ℝ)) * M.columnFee P₀ ν₀) *
        ReqFine.μ hd ε h (core q) * ReqFine.vtx hd Q ε h p x w η (core q) := by
  refine Mode.tree_sum (ReqFine.rates_ready hd ε h) M ?_ ?_ ?_
  · intro z hz
    rw [(ha z hz).2]
    exact quote_nn hd Q ε h p x w η a v (f z) z
  · intro z hz
    obtain ⟨⟨c,hc,hi⟩,_,he⟩ := (ha z hz).1
    rw [← hm z hz]
    exact (tree_span_size hd Q ε h p x w hx.1 hc hi he (hrow z hz)).2
  · rw [← localPrice_column hd ε h]
    exact quote_fibre hd Q ε h p x w η a v hx.1 (x.P.sdl_bareLive_of_live w hw)
      hs V S f j q M ha hmark hrow hm

theorem quote_project_fibre (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    (S : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t)
    (j : ℕ) (q : D4.Inc d) (M : Mode)
    (ha : ∀ z ∈ S, Eligible L₀ p x w W₀ (f z) z ∧ V z = Q₀ (f z) z)
    (hmark : ∀ z ∈ S, z.mark = j) (hrow : ∀ z ∈ S, z.row = some q)
    (hm : ∀ z ∈ S, mode z q (f z).recd.base.kDeg
      (f z).recd.base.lCont (f z).recd.base.Gst = M) :
    ∑ z ∈ S, V z * Real.exp ((P₀).σ * receiverSize z) ≤
      M.treeFee P₀ ν₀ B₀ * ReqFine.μ hd ε h (core q) *
        ReqFine.vtx hd Q ε h p x w η (core q) := by
  have hμ := ReqFine.μ_nn hd ε h (core q)
  have hV := ReqFine.vtx_nn hd Q ε h p x w η (core q)
  have hP := ReqFine.rates_ready hd ε h
  have hν := (D0.tube_pos hd ε h).le
  have hB := ReqFine.C0_nn hd ε h
  rcases S.eq_empty_or_nonempty with hs'|⟨z,hz⟩
  · rw [hs',sum_empty]
    exact mul_nonneg (mul_nonneg (M.treeFee_nn hP hν hB) hμ) hV
  obtain ⟨⟨c,hc,hi⟩,_,he⟩ := (ha z hz).1
  have hh := (tree_span_size hd Q ε h p x w hx.1 hc hi he (hrow z hz)).1
  refine (quote_tree_fibre hd Q ε h p x w η a v hx hw hs V S f j q M ha hmark hrow hm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hμ) hV)
  rw [← hm z hz]
  exact Mode.column_le_treeFee hP hν hB q _ _ _ hh

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
