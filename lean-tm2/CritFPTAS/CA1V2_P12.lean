import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P11
import CritFPTAS.CA1V2_P12_Reads
import CritFPTAS.CA1V2_P12_Price
import CritFPTAS.CA1V2_P12_Stretch
import CritFPTAS.CA1V2_P12_Spins
import CritFPTAS.CA1V2_P12_Route
import CritFPTAS.RD12LFinal

/-!
# CA-1 v2, P12. Static coefficient prices

Bound the contribution of the Z12 and A20 codes on each isolated
history, before summing the D9 fibres with their list multiplicities.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH AH.N.RD8S ReadoutAsm CA2 SC.Phi SC.Words
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d)

theorem single_inv (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I : Part d x.t} (hi : I ∈ D9.singles L p x) :
    ∃ a : Replay d x.t, Inv L.block.g a.work ∧ [I] ∈ split L p x a := by
  obtain ⟨a,ha,hc⟩ := (D9.mem_singles L p x I).mp hi
  exact ⟨a,(P23.sentinel_valid L p x (n:=rounds L p x ∅) hr hg ha).1,hc⟩

theorem no_demands (w : Word d x.t) (I : Part d x.t)
    (hi : I.recd.base.implicitShape = true) :
    ∀ e ∈ tags L x w I, e.1 = ∅ := by
  have hh : (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hq)
    simp only [IRec.implicitShape,Bool.and_eq_true] at hi
    have hs := List.all_eq_true.mp hi.1.1.2 r hr
    simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
    rcases hs.2 with he'|he' <;> simp [D4.tagOf,he'] at he
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  unfold D4.declarations at ha
  rcases List.mem_append.mp ha with h1|h2
  · split at h1
    · contradiction
    · obtain rfl := List.mem_singleton.mp h1
      rfl
  · split at h2
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h2
      rfl
    · obtain rfl := List.mem_singleton.mp h2
      exact hh

theorem cover_norm (w : Word d x.t) (η : Ω L p x) (I : Part d x.t)
    (hi : I.recd.base.implicitShape = true) :
    ‖D8.coverFactor L p x w η I‖ ≤ Real.exp ((D6.Grid L p x).ε0 *
        ((tags L x w I).map fun e => e.2.card).sum) := by
  have he := no_demands L x w I hi
  unfold D8.coverFactor
  generalize tags L x w I = es at he ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,norm_mul,he _ List.mem_cons_self,
      prod_empty,one_mul,Nat.cast_add,mul_add,Real.exp_add]
    refine mul_le_mul ?_ (ih fun a ha => he a (List.mem_cons_of_mem _ ha)) (norm_nonneg _) (by positivity)
    rw [norm_prod,mul_comm,Real.exp_nat_mul,← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
    unfold D8.tagValue
    split
    · exact (SCAn.A20.a20Y_mem _ _ _).le
    · rw [norm_zero]; positivity

theorem pad_len (n : Name L p x) (I : Part d x.t)
    (hp : D7.project (D6.Grid L p x) I = n.val) :
    (I.recd.base.pad L.block.toV1).card = (iv L p x n).len := by
  have hs := D7.scheduled_spec L p x n
  have ht : n.val.key.len = (iv L p x n).len := by
    unfold NameKey.schedIv at hs
    split at hs
    · rw [iv, ← Option.some.inj hs]; rfl
    · contradiction
  rw [← ht,← hp]
  change _ = I.recd.base.padLen L.block.toV1
  simp only [IRec.pad,padIv,Nat.card_Icc,IRec.padLen,IRec.padStart]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)


/-- Every word of an isolated fibre has a W3 description at the same
uniform span as a word in a live placement (P21.placement_provenance).
Here only the two end sentinels are present. -/
theorem fibre_word (hr : 1 ≤ p.R) {n : Name L₀ p x} {I : Part d x.t}
    (hi : I ∈ fiber L₀ p x n) {u : WWord d} (hu : u ∈ SC.Phi.words I.hist.work) :
    descOf u ∈ descriptions hd ε h u.deg u.l := by
  classical
  obtain ⟨hs,hf⟩ := List.mem_filter.mp hi
  have hi' : I.recd.base.implicitShape = true := (of_decide_eq_true hf).1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hi'
  obtain ⟨a,ha,hc⟩ := (D9.mem_singles L₀ p x I).mp hs
  obtain ⟨he,l,r,hseg⟩ := P21.split_segment hc List.mem_cons_self hi'.1.1.1
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : (L₀).block.g + 2 ≤ (L₀).block.c1WL := by
    change (L₀).block.g + 2 ≤ 4 * (d+1) + (L₀).block.g
    omega
  obtain ⟨hm,hreach⟩ := P23.sentinel_reach L₀ p x (n:=rounds L₀ p x ∅) ha
  have hinit := P21.initial_span hm hr (Nat.le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  apply (describes hd ε h).mpr
  refine ⟨_,a.work,u,hinit,P21.final_of_reach hinit hg hreach he,?_,rfl,rfl,rfl⟩
  rw [hseg]
  simp only [SC.Phi.words,List.filterMap_append,List.mem_append]
  exact Or.inl (Or.inr hu)
/-- All hidden code costs for one occurrence fit in one eighth of
the available exponential loss. This uses the row count, so a stop
need not be treated specially when its label agrees with a forecast. -/
theorem codes (hr : 1 ≤ p.R) (n : Name L₀ p x) (I : Part d x.t)
    (hi : I ∈ fiber L₀ p x n) (w : Word d x.t) (η : Ω L₀ p x) :
    ‖D8.coverFactor L₀ p x w η I‖ * ‖D8.emit L₀ p x w η I‖ ≤
      Real.exp (ε/8 * (iv L₀ p x n).len) := by
  classical
  obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
  have ht := of_decide_eq_true hf
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨a,ha,hc⟩ := single_inv L₀ p x hr hg hm
  obtain ⟨h1,h2⟩ := P6.split_bounds hd Q ε h p x w I ha hc ht.1
  rw [pad_len L₀ p x n I ht.2.2.1] at h1 h2
  have h3 : ((emissions x I).map (D5.emEnc x w)).toFinset.card ≤ 3 * (iv L₀ p x n).len := by
    apply le_trans (List.toFinset_card_le _)
    rw [List.length_map]
    apply le_trans (List.length_filterMap_le _ _)
    rw [D4.rows,List.length_zip]
    exact (min_le_left ..).trans h2
  refine (mul_le_mul (cover_norm L₀ p x w η I ht.1) (emit_norm p x hd Q ε h w η I)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp : 0 < (L₀).Ctag := D0.tagPrice_pos hd _
  have hs := D0.small_pos hd h
  have he : (D6.Grid L₀ p x).ε0 = D0.small hd ε / (2 * (L₀).Ctag) := rfl
  rw [he,Nat.cast_list_sum,List.map_map]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h3) hs.le)) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [show D0.small hd ε / (2 * (L₀).Ctag) * ((L₀).Ctag * ((iv L₀ p x n).len : ℝ)) =
    D0.small hd ε / 2 * (iv L₀ p x n).len by field_simp]
  have hb : D0.small hd ε / 2 + D0.small hd ε * 3 ≤ ε/8 := by
    linarith [D0.small_le hd h]
  rw [← mul_assoc (D0.small hd ε), ← add_mul]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

include hd in
theorem priority_one (v : D2.Row d) (e : Letter d × Fin m) :
    |D2.priority Q v e| ≤ 1 := by
  have hu := Q.node_mem e.2
  have hp := p0_lt_one (d:=d) (by omega)
  have hp' := p0_pos d
  rw [D2.priority,abs_mul,abs_pow,Finset.abs_prod]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩))
    (prod_nonneg fun _ _ => abs_nonneg _) ?_
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  unfold markOf
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

include hd in
theorem mean_one (v : D2.Row d) (j : Fin d) :
    |D2.priorityMean Q v j| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hπ := piS_sum (by omega : 1 ≤ d) Q (fun _ : Fin 1 => j) 0
  apply le_trans _ hπ.le
  apply sum_le_sum
  intro e _
  have hnn := piS_nonneg Q (fun _ : Fin 1 => j) 0 e
  rw [abs_mul,abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn (priority_one hd Q v e)

include hd in
theorem priority_norm (s : Source d t) (w : Word d t) (ρ : Fin t → Fin m) :
    |D9.priorityFactor Q s w ρ| ≤ (2:ℝ) ^ s.centered.card := by
  rw [D9.priorityFactor,abs_mul,Finset.abs_prod,Finset.abs_prod]
  refine le_trans (mul_le_of_le_one_right (prod_nonneg fun _ _ => abs_nonneg _) ?_) ?_
  · refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    unfold D9.meanFactor
    split_ifs <;> first | exact mean_one hd Q _ _ | norm_num
  · rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    exact (abs_sub _ _).trans ((add_le_add (priority_one hd Q _ _) (mean_one hd Q _ _)).trans
      (by norm_num))

open ConcreteCA1.L Probe2Layout SC.Proj

-- SCShortN_z4_no_stop.lean:19, a private lemma in the no-stop comparison.
private lemma short_none {n : ℕ} (b : ℕ) :
    ∀ T : PTree n, shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact short_none b (c i)

include h in
/-- D0 uses two different losses for α and ω. Monotonicity in
α gives the single-loss side condition of ConcreteCA1L_K0.lean:132. -/
theorem link_exponent :
    (1 - alphaK5T d (D0.small hd ε) * (1 - omegaT d (D0.early hd ε))) *
      Real.log d ≤ ε / 128 := by
  have hl := log_pos_of_two_le hd
  have he := D0.early_pos hd h
  have ht : D0.early hd ε ≤ ε/64 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb : D0.small hd ε ≤ D0.early hd ε :=
    (div_le_self (D0.beta_pos hd h).le
      (show (1:ℝ) ≤ 64 * ((D0.cap hd ε : ℝ) + 1) by
        linarith [Nat.cast_nonneg (α := ℝ) (D0.cap hd ε)])).trans (min_le_left _ _)
  have hω : omegaT d (D0.early hd ε) ≤ 1/8 := min_le_left _ _
  have ha : alphaK5T d (D0.early hd ε) ≤ alphaK5T d (D0.small hd ε) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hb (by positivity)) _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1 - omegaT d (D0.early hd ε))) _) hl.le).trans
      ((u5_side hd he).trans (by linarith))

/-- K5 at every possible retained depth, with the U5 arithmetic from
SCStopsN_u5_static.lean:23–36. -/
theorem link_norm (D : D8.SlotD x.V d) (st : D8.Stops d) (σ : Finset x.V) (g : ℕ) :
    ‖D8.link x (D6.Grid L₀ p x) D none st σ g‖ ≤
      |D0.proj5 hd ε| * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε / 128 * g) := by
  let α := alphaK5T d (D0.small hd ε)
  let ω := omegaT d (D0.early hd ε)
  let K := D6.Grid L₀ p x
  have hω : ω < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h5 := blocks_spec_k5 hd (D0.small_pos hd h) K.Lblk (le_max_right _ _)
    K.bblk le_rfl K.Bbuf ω (omegaT_pos hd (D0.early_pos hd h)).le hω
    g (D8.T0D D) (fun _ => false) (fun _ h => by simp at h)
    st D.J (decide (D.u ∈ σ)) (D8.sigTD D σ)
  have hh : ‖D8.link x K D none st σ g‖ ≤
      D0.proj5 hd ε * (d : ℝ) ^ (-(α * (1 - ω) * g)) := by
    simp only [D8.link,SCShort.z4UOrig,Complex.norm_real,Real.norm_eq_abs]
    simp only [Bool.false_eq_true,actT,short_none,dpow,show d-1+1=d by omega] at h5
    exact h5
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have e1 : ((d : ℝ) ^ g)⁻¹ = Real.exp (-(Real.log d) * g) := by
    rw [← inv_pow,← Real.rpow_natCast,Real.rpow_def_of_pos (inv_pos.2 hd0),Real.log_inv]
  rw [mul_assoc]
  refine hh.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
  rw [Real.rpow_def_of_pos hd0,e1,← Real.exp_add,Real.exp_le_exp]
  dsimp only [α,ω]
  nlinarith [mul_le_mul_of_nonneg_right (link_exponent hd ε h) (Nat.cast_nonneg (α:=ℝ) g)]

def rowPrice (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) : ℝ :=
  if q.1.ch = .stop then
    if D8.successor x w q.1 then
      let g := D5.stopGap I.base q.1.pos
      ((d : ℝ) - 1) * (|D0.proj5 hd ε| * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε / 128 * g))
    else 0
  else 1

theorem row_norm (w : Word d x.t) (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d)
    (hs : q.1.isStatic = true) :
    ‖D9.staticRow L₀ p x w η I q‖ ≤ rowPrice x hd ε w I q := by
  simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
  have ht := hs.1.1.1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d:ℝ) - 1 := by linarith
  rcases hs.2 with hc|hc
  · simp only [D9.staticRow,rowPrice,hc,D8.vacancy]
    simp [spinV]; split <;> simp
  · simp only [D9.staticRow,rowPrice,hc,if_true]
    split
    · unfold D8.row
      split
      · rw [norm_zero]; positivity
      · rw [if_neg (by simp [ht]),norm_mul]
        apply mul_le_mul _ _ (norm_nonneg _) hd1
        · unfold D8.multiplier
          split
          · rw [← norm_neg,neg_sub,← Complex.ofReal_natCast,← Complex.ofReal_one,
              ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd1]
          · rw [norm_one]; linarith
        · simp only [D8.before,hc,ht,SC.KID.RowSplitKind.termVal,D8.atDepth]
          exact link_norm p x hd Q ε h _ _ _ _
    · rw [norm_zero]

theorem rows_norm (w : Word d x.t) (η : Ω L₀ p x) (I : IRec2 d)
    (hs : I.base.implicitShape = true) :
    ‖((D4.rows I).map (D9.staticRow L₀ p x w η I)).prod‖ ≤
      ((D4.rows I).map (rowPrice x hd ε w I)).prod := by
  have hh : ∀ q ∈ D4.rows I, q.1.isStatic = true := by
    simp only [IRec.implicitShape,Bool.and_eq_true] at hs
    intro q hq
    exact List.all_eq_true.mp hs.1.1.2 q.1 (List.of_mem_zip hq).1
  generalize D4.rows I = qs at hh ⊢
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    have hb := row_norm p x hd Q ε h w η I q (hh q List.mem_cons_self)
    exact mul_le_mul hb (ih fun a ha => hh a (List.mem_cons_of_mem _ ha)) (norm_nonneg _)
      ((norm_nonneg _).trans hb)

/-- Only the spin table and matching of side slots depend on the hidden
sample in this price. The priority, sign, cover and issuer codes are gone. -/
def historyPrice (w : Word d x.t) (η : Ω L₀ p x) (n : Name L₀ p x) (I : Part d x.t) : ℝ :=
  let a := iv L₀ p x n
  2 ^ I.hist.src.centered.card * ‖D9.replay L₀ p x (D9.slots a w) η a.cls I‖ *
    ((D4.rows I.recd).map (rowPrice x hd ε (D9.slots a w) I.recd)).prod

theorem scalar_norm (hr : 1 ≤ p.R) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (η : Ω L₀ p x) (n : Name L₀ p x) (I : Part d x.t) (hi : I ∈ fiber L₀ p x n) :
    ‖D9.scalar Q L₀ p x w η ρ n I‖ ≤
      (2 * Real.exp (ε/8 * (iv L₀ p x n).len)) * historyPrice p x hd Q ε h w η n I := by
  classical
  have hs : ‖1 + D7.sign L₀ p x η (D9.address L₀ p x w n)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [D7.sign,norm_unitRoot,norm_one]
    norm_num
  let u := D9.slots (iv L₀ p x n) w
  have hi' : I.recd.base.implicitShape = true := (of_decide_eq_true (List.mem_filter.mp hi).2).1
  have hc := codes p x hd Q ε h hr n I hi u η
  have hb := rows_norm p x hd Q ε h u η I.recd hi'
  have hp := priority_norm hd Q I.hist.src w ρ
  have hx := mul_le_mul hs hp (abs_nonneg _) (by norm_num)
  have hy := mul_le_mul_of_nonneg_left hc
    (norm_nonneg (D9.replay L₀ p x u η (iv L₀ p x n).cls I))
  have hz := mul_le_mul hy hb (norm_nonneg _) (by positivity)
  have hw := mul_le_mul hx hz (by positivity) (by positivity)
  simp only [D9.scalar,D9.multiplier,historyPrice,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  dsimp only [u] at hw
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hw

def fibreMass (w : Word d x.t) (η : Ω L₀ p x) (n : Name L₀ p x) : ℝ :=
  let f := fiber L₀ p x n
  ∑ j : Fin f.length, historyPrice p x hd Q ε h w η n (f.get j)

theorem coef_norm (hr : 1 ≤ p.R) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (η : Ω L₀ p x) (n : Name L₀ p x) :
    l1Norm (coef Q L₀ p x w ρ η n) ≤
      (2 * Real.exp (ε/8 * (iv L₀ p x n).len)) * fibreMass p x hd Q ε h w η n := by
  let f := fiber L₀ p x n
  let c := fun j : Fin f.length => D9.scalar Q L₀ p x w η ρ n (f.get j)
  let mon := fun j : Fin f.length => RD12L.d7Mono (f.get j).intrinsic (f.get j).cost 0 0
  unfold fibreMass
  dsimp only
  rw [mul_sum]
  refine (RD12L.N.l1_sum univ (fun j => MvPolynomial.C (c j) * mon j)).trans ?_
  refine sum_le_sum fun j _ => ?_
  refine (AH.N2.fold_l1Norm_C_mul_le (c j) (mon j)).trans ?_
  have hm : l1Norm (mon j) ≤ 1 := RD12L.N.mono_l1 _ _ _ _
  exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans
    (scalar_norm p x hd Q ε h hr w ρ η n _ (List.get_mem f j))

open Classical in
def batch (a : SchedInterval (x.t+1) (H p x)) (k l G : ℕ) (kd : Option (Fin d)) :
    Finset (Name L₀ p x) :=
  ((M₀).base.namesOf a).filter fun n => shape L₀ p x n = (k,l,G) ∧
    match kd with
    | none => kind L₀ p x n = NKind.O ∨ kind L₀ p x n = NKind.P
    | some i => kind L₀ p x n = NKind.D i

/-- The remaining counting estimate for the spin replay with positive
input degree. Each list index is counted, even for repeated descriptions. -/
def ReplayPrice : Prop :=
  ∀ (w : Word d x.t) (η : Ω L₀ p x) (a : SchedInterval (x.t+1) (H p x))
    (k l G : ℕ) (kd : Option (Fin d)), 1 ≤ k →
    ∑ n ∈ batch p x hd Q ε h a k l G kd, fibreMass p x hd Q ε h w η n ≤
      descTotal hd ε h a.len k l G

theorem r18_of_replay_price (hr : 1 ≤ p.R) (hb : ReplayPrice p x hd Q ε h) :
    RD12L.R18Shape (M₀).base (L₀).K.Cε ε := by
  classical
  intro w ρ η a k l G kd
  let B := batch p x hd Q ε h a k l G kd
  let A := D0.staticPrice hd ε
  have hp : 0 ≤ A := D0.staticPrice_nonneg hd ε h
  have ht := (thetaW_pos hd).le
  change ∑ n ∈ B, l1Norm (coef Q L₀ p x w ρ η n) ≤
    A ^ k * Real.exp (ε * ((a.len:ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹
  by_cases he : B.Nonempty
  · obtain ⟨n,hn⟩ := he
    have hk : 1 ≤ k := by
      have ht' : shape L₀ p x n = (k,l,G) := (mem_filter.mp hn).2.1
      rw [← show (shape L₀ p x n).1 = k from congrArg Prod.fst ht']
      exact (D7.name_legal L₀ p x n).2.1
    calc
      _ ≤ ∑ n ∈ B, 2 * Real.exp (ε/8 * a.len) * fibreMass p x hd Q ε h w η n := by
          refine sum_le_sum fun j hj => ?_
          have hi : some (iv L₀ p x j) = some a := (mem_filter.mp (mem_filter.mp hj).1).2
          simpa only [Option.some.inj hi] using coef_norm p x hd Q ε h hr w ρ η j
      _ = 2 * Real.exp (ε/8 * a.len) * ∑ n ∈ B, fibreMass p x hd Q ε h w η n := by
        rw [mul_sum]
      _ ≤ 2 * Real.exp (ε/8 * a.len) * ((A / 2) ^ k *
          Real.exp (7 * ε / 8 * a.len + ε * (l + (G:ℝ))) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹) :=
        mul_le_mul_of_nonneg_left (((hb w η a k l G kd hk).trans
          (descTotal_le hd ε h _ _ _ _)).trans (skeleton_le hd ε h hk)) (by positivity)
      _ ≤ 2 ^ k * Real.exp (ε/8 * a.len) * ((A / 2) ^ k *
          Real.exp (7 * ε / 8 * a.len + ε * (l + (G:ℝ))) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹) := by
        have hu : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
        gcongr
      _ = _ := by
        rw [show ε * ((a.len:ℝ) + l + G) = ε/8 * a.len +
          (7 * ε / 8 * a.len + ε * (l + (G:ℝ))) by ring,Real.exp_add (ε/8 * a.len)]
        rw [show A ^ k = 2 ^ k * (A/2)^k from by rw [← mul_pow]; congr 1; ring]
        ring
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    positivity

theorem has_profile (hr : 1 ≤ p.R) {n : Name L₀ p x} {I : Part d x.t}
    (hi : I ∈ fiber L₀ p x n) {k l G : ℕ} (hs : shape L₀ p x n = (k,l,G)) :
    ∃ z ∈ profiles hd ε h k l G, FitsProfile I z := by
  classical
  have hf : D9.fits L₀ p x n I := of_decide_eq_true (List.mem_filter.mp hi).2
  have hp : D7.project (D6.Grid L₀ p x) I = n.val := hf.2.2.1
  have hk := hf.1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hk
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨a,ha,hc⟩ := single_inv L₀ p x hr hg (List.mem_filter.mp hi).1
  have he : (I.recd.base.kDeg,I.recd.base.lCont,I.recd.base.Gst) = (k,l,G) := by
    unfold shape at hs
    rw [← hp] at hs
    exact hs
  obtain ⟨rfl,rfl,rfl⟩ := (show I.recd.base.kDeg = k ∧ I.recd.base.lCont = l ∧
    I.recd.base.Gst = G by simpa only [Prod.mk.injEq] using he)
  exact fibre_profile ha hc hk.1.1.1 hd ε h (fun _ hv => fibre_word p x hd Q ε h hr hi hv)

open Classical in
def subMass (w : Word d x.t) (η : Ω L₀ p x) (n : Name L₀ p x) (z : Profile d) : ℝ :=
  let f := fiber L₀ p x n
  ∑ i : Fin f.length, if FitsProfile (f.get i) z then historyPrice p x hd Q ε h w η n (f.get i)
    else 0


open Classical in
/-- Each summation index records a raw D2 recipe, full final work and a
decorated split. The name of a retained singleton is uniquely determined. -/
def rawMass (w : Word d x.t) (η : Ω L₀ p x) (z : Profile d)
    (B : Finset (Name L₀ p x)) : ℝ :=
  ∑ e ∈ raw L₀ p x, pieceValue (atName L₀ p x B fun n I =>
    if FitsProfile I z then historyPrice p x hd Q ε h w η n I else 0) e.2.2

theorem subMass_raw (hr : 1 ≤ p.R) (w : Word d x.t) (η : Ω L₀ p x) (z : Profile d)
    (B : Finset (Name L₀ p x)) :
    (∑ n ∈ B, subMass p x hd Q ε h w η n z) = rawMass p x hd Q ε h w η z B := by
  classical
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  exact sum_raw L₀ p x hr hg B fun n I =>
    if FitsProfile I z then historyPrice p x hd Q ε h w η n I else 0

theorem pivot_window {g N : ℕ} {ys : List (Item d)} (ha : Inv g ys)
    (ht : ∀ y ∈ ys, y.hi ≤ N) {v : WWord d} (hv : Item.wd v ∈ ys) :
    g < pivot v ∧ pivot v + g < N := by
  have hse : v.s ≤ v.e := ha.lohi _ hv
  have hp : v.s ≤ pivot v ∧ pivot v ≤ v.e := by
    have h := (ha.pos v (mem_words hv)).2
    unfold WWord.StPos at h
    unfold pivot
    cases eq : v.st <;> simp_all [WSt.cdPiv]
  have hh := P3.separated ha.gap ha.lohi
  constructor
  · obtain ⟨a,b,c,he⟩ := ha.head
    obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp he
    rw [hr] at hh hv
    have hs : b + g < v.s :=
      (List.pairwise_cons.mp hh).1 (.wd v) (by simpa using hv)
    omega
  · obtain ⟨a,b,c,he⟩ := ha.last
    obtain ⟨r,hr⟩ := List.getLast?_eq_some_iff.mp he
    have hb : b ≤ N := ht (.ob a b c) (by rw [hr]; simp)
    have hab : a ≤ b := ha.lohi (.ob a b c) (by rw [hr]; simp)
    rw [hr] at hh hv
    have hs : v.e + g < a := (List.pairwise_append.mp hh).2.2
      (.wd v) (by simpa using hv) (.ob a b c) List.mem_cons_self
    omega

/-- Both sentinels must lie strictly outside the enlarged pivot span. -/
theorem fibre_window (hr : 1 ≤ p.R) {n : Name L₀ p x} {I : Part d x.t}
    (hi : I ∈ fiber L₀ p x n) {k l G : ℕ} (hs : shape L₀ p x n = (k,l,G)) :
    2 * (L₀).block.g + G + 2 ≤ x.t := by
  classical
  have hf : D9.fits L₀ p x n I := of_decide_eq_true (List.mem_filter.mp hi).2
  have hk := hf.1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨a,ha,hc⟩ := (D9.mem_singles L₀ p x I).mp (List.mem_filter.mp hi).1
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have ht := P23.time_bound L₀ p x (n:=rounds L₀ p x ∅) hr hg ha
  have hin := (P23.sentinel_valid L₀ p x (n:=rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨u,_,he,_,_,hpiv,hmark⟩ := split_marks hc List.mem_cons_self hk.1.1.1
  obtain ⟨_,l',r',hseg⟩ := P21.split_segment hc List.mem_cons_self hk.1.1.1
  have hw (v) (hv : v ∈ D4.stretch I.hist ++ [u]) : (L₀).block.g < pivot v ∧
      pivot v + (L₀).block.g < x.t := by
    refine pivot_window hin ht ?_
    rw [hseg,he]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hv,rfl⟩))
  have hu := hw u (by simp)
  have hG : I.recd.base.Gst = G := by
    unfold shape at hs
    rw [← hf.2.2.1] at hs
    exact congrArg (fun y : ℕ × ℕ × ℕ => y.2.2) hs
  rw [← hG,IRec.Gst,hmark]
  split
  · rename_i i is heq
    have hm : i ∈ (D4.stretch I.hist).map pivot := by rw [← hpiv,heq]; simp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have := hw v (List.mem_append_left _ hv)
    omega
  · omega

/-- Only the multiplicity and spin estimate for ONE fixed list of
normalized word descriptions and fixed positive links remains.
The sum includes repeated occurrences even when their entire Part
is equal. -/
def ProfileBound : Prop :=
  ∀ (w : Word d x.t) (η : Ω L₀ p x) (a : SchedInterval (x.t+1) (H p x))
    (k l G : ℕ) (kd : Option (Fin d)), 2 * (L₀).block.g + G + 2 ≤ x.t →
    ∀ z ∈ profiles hd ε h k l G,
    rawMass p x hd Q ε h w η z (batch p x hd Q ε h a k l G kd) ≤
      profilePrice hd ε a.len z

theorem replay_of_profiles (hr : 1 ≤ p.R) (hb : ProfileBound p x hd Q ε h) :
    ReplayPrice p x hd Q ε h := by
  classical
  intro w η a k l G kd _
  by_cases hwin : 2 * (L₀).block.g + G + 2 ≤ x.t
  case neg =>
    have hn (n) (hn : n ∈ batch p x hd Q ε h a k l G kd) : fiber L₀ p x n = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun I hi =>
        hwin (fibre_window p x hd Q ε h hr hi (mem_filter.mp hn).2.1)
    have hz (n) (hmem : n ∈ batch p x hd Q ε h a k l G kd) :
        fibreMass p x hd Q ε h w η n = 0 := by
      unfold fibreMass
      dsimp only
      have hlen : (fiber L₀ p x n).length = 0 := congrArg List.length (hn n hmem)
      exact sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (i.isLt.trans_le hlen.le)).elim
    rw [sum_eq_zero hz]
    rw [← profiles_sum]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hh : 0 ≤ (d:ℝ)-1 := by linarith
    refine sum_nonneg fun ⟨r,kk,ll,gg,z⟩ _ => ?_
    simp only [profilePrice,jumpPrice]
    positivity
  rw [← profiles_sum]
  refine le_trans ?_ (sum_le_sum (fun z hz =>
    (subMass_raw p x hd Q ε h hr w η z (batch p x hd Q ε h a k l G kd)).le.trans
      (hb w η a k l G kd hwin z hz)))
  rw [sum_comm (s := profiles hd ε h k l G)]
  refine sum_le_sum fun n hn => ?_
  have hs : shape L₀ p x n = (k,l,G) := (mem_filter.mp hn).2.1
  unfold fibreMass subMass
  dsimp only
  rw [sum_comm (s := profiles hd ε h k l G)]
  refine sum_le_sum fun i _ => ?_
  let I := (fiber L₀ p x n).get i
  have hi : I ∈ fiber L₀ p x n := List.get_mem _ _
  obtain ⟨z,hz,he⟩ := has_profile p x hd Q ε h hr hi hs
  have hi' : I.recd.base.implicitShape = true := (of_decide_eq_true (List.mem_filter.mp hi).2).1
  have h0 : 0 ≤ historyPrice p x hd Q ε h w η n I :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans (rows_norm p x hd Q ε h
      (D9.slots (iv L₀ p x n) w) η I.recd hi'))
  have hm := single_le_sum (f := fun y => if FitsProfile I y then
      historyPrice p x hd Q ε h w η n I else 0) (fun _ _ => ite_nonneg h0 le_rfl) hz
  rw [if_pos he] at hm
  exact hm

theorem r18_of_profiles (hr : 1 ≤ p.R) (hb : ProfileBound p x hd Q ε h) :
    RD12L.R18Shape (M₀).base (L₀).K.Cε ε :=
  r18_of_replay_price p x hd Q ε h hr (replay_of_profiles p x hd Q ε h hr hb)

theorem r18_short (hr : 1 ≤ p.R) (ht : x.t < 2 * (L₀).block.g + 2) :
    RD12L.R18Shape (M₀).base (L₀).K.Cε ε :=
  r18_of_profiles p x hd Q ε h hr (by
    intro w η a k l G kd hwin
    omega)

end CritFPTAS.CA1V2J.P12
end
