import CritFPTAS.CITNM_cx_engine
import CritFPTAS.CITNM_cx2_pool

/-! CN-M2. Value bounds for the two sample counts (CITNDefs.lean:362–411)
and the costs used by both Gram tables (CITNMDefs.lean:214–311).
The final theorem discharges H_cw with no additional hypotheses.
The exponent is fixed before kc and the problem. At d = 0 no group can occur,
and positive cuts have no entries. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx2

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM.cx
open CriticalCounting.Walks.HardCore.Sample (groupK)

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}


/-- Reuse the ceiling in Mcen to pay for the reciprocal tolerance. -/
theorem samples_one (p : Prec) (X h : ℕ) :
    MA1 p X h ≤ ((h+1) * 48 * Mcen p X h)^2 + 1 := by
  let u := 8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4
  let v := dlt p X ^ 2
  have hM : (u / v) ^ 2 ≤ (Mcen p X h : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine Nat.add_le_add_right (Nat.ceil_le.2 ?_) _
  change (((h : ℚ) + 1) / ((v / u) ^ 2 / 48)) ^ 2 ≤ _
  rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_div]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity)) 2

theorem samples_two (p : Prec) (n h : ℕ) (η : ℚ) (m : ℕ) :
    let X := Xb n h η
    let q := mkPar p n h η
    q.MA2 m ≤ (⌈q.B⌉₊ ^ 2 * (h + 1) * m * (24 * X ^ (p.kθ+p.kp+2)) *
      (X ^ (2*p.kp+4)) ^ 2) ^ 2 + 1 := by
  intro X q
  refine Nat.add_le_add_right (Nat.ceil_le.2 ?_) _
  rw [show q.ζG = (1 / (X : ℚ) ^ (2*p.kp+4)) ^ 2 / (24 * (X : ℚ) ^ (p.kθ+p.kp+2)) from rfl,
    show q.hh = (h : ℚ) + 1 from rfl, div_div_eq_mul_div, one_div, inv_pow, div_inv_eq_mul]
  push_cast
  have hp : 0 ≤ q.B := by change 0 ≤ Bc p X; unfold Bc thQ; positivity
  gcongr
  exact Nat.le_ceil _

theorem final_prices (d a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : ℕ} {q : Par},
    Bd S (Fintype.card V) 1 → ParBd S q a →
    Bd S (CS.cgB V d q.θ q.B q.J + CS.ygB V d q.θ q.B q.J) e := by
  apply Exists.intro
  intro V _ _ S q hv hq
  have hw := ((graph_price d hv).times 2).plus 1
  have hj := hq.j.times 2
  have ht := (hq.th.times 2).plus 5
  have hb := hq.bs.times 2
  have h0 := (hw.times 2).add ((hj.plus 4).times 2)
  have h1 := (hq.th.plus 3).pow 2
  have h2 := (hj.plus 2).mul ((((hj.plus 3).mul ht).plus 3).pow 2)
  have h3 := ((hb.plus 1).pow 2).add ((((((hj.plus 2).mul ht).plus 2).add hb).plus 1).pow 2)
  exact (h0.add ((h1.add ((hj.plus 4).pow 2)).add (h2.add h3))).add
    (h0.add (h1.add ((hj.plus 4).add (h2.add h3))))

/-- The input scale in engCM_time_le, for either choice of final callback. -/
theorem engine_price (d kθ a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {S s M : ℕ} {q : Par} (c c' : HRec V d) (f : ℕ),
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S M b →
    c.D.length ≤ s → c'.D.length ≤ s →
    f ≤ CS.cgB V d q.θ q.B q.J + CS.ygB V d q.θ q.B q.J →
    Bd S (s + CITN.nL d + M + Fintype.card (CSt V q.J 0) + (d+1) + 1 +
      Nat.size ((kθ+2)^(2*q.J)) +
      (CITN.nL d + CS.cStepB V d ⟨q.J,c.D,c'.D,[],none⟩ 0 + f) +
      ceS V d q.J 0 + gT V d + 2) e := by
  obtain ⟨u, hu⟩ := step_bound d a 1
  obtain ⟨v, hf⟩ := final_prices d a
  apply Exists.intro
  intro V _ _ S s M q c c' f hv hq hs hm hc hc' hfin
  have hZ := hs.sub (Nat.zero_le _)
  have hstep := hu (cs := ⟨q.J,c.D,c'.D,[],none⟩) hv hq.j hZ (hs.sub hc) (hs.sub hc')
  have hg := graph_price d hv
  have hj := hq.j.plus 2
  have hcard := (card_bound hv).mul (hj.mul (hj.mul (hZ.plus 2)))
  have hL := num hv.two (CITN.nL d)
  have hd := (num hv.two (kθ+2)).bits.bpow (hq.j.times 2)
  have h0 := (((((hs.add hL).add hm).add hcard).add (num hv.two (d+1))).plus 1).add hd
  have he := ((hg.times 2).add (((hq.j.add hZ).plus 4).times 3)).plus 1
  simp only [CSt, Fintype.card_prod, Fintype.card_fin]
  exact (((h0.add ((hL.add hstep).add ((hf hv hq).sub hfin))).add he).add hg).plus 2

theorem walk_price (d : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : ℕ},
    Bd S (Fintype.card V) 1 → Bd S (CS.cStepB V d wSpec 0) e := by
  obtain ⟨u, hu⟩ := step_bound d 1 1
  refine ⟨u, ?_⟩
  intro V _ _ S hv
  have hz := hv.sub (Nat.zero_le _)
  exact hu (cs := wSpec) hv hz hz hz hz

theorem avoid_price (d : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {S s r : ℕ}
    (c c' : HRec V d), Bd S (Fintype.card V) 1 → Bd S s 1 → r ≤ s →
    c.E.length ≤ s * (d+1) → c'.E.length ≤ s * (d+1) →
    Bd S (r + CITN.nL d + Fintype.card (CSt V 0 0) + (c.E.length + c'.E.length) +
      (CITN.nL d + CS.cStepB V d wSpec 0 + 1) + ceS V d 0 0 + gT V d + 2) e := by
  obtain ⟨u, hu⟩ := walk_price d
  apply Exists.intro
  intro V _ _ S s r c c' hv hs hr hc hc'
  have hg := graph_price d hv
  have hL := num hv.two (CITN.nL d)
  have h2 := num hv.two 2
  have hcard := (card_bound hv).mul (h2.mul (h2.mul h2))
  have he := hs.mul (num hv.two (d+1))
  have h0 := (((hs.sub hr).add hL).add hcard).add ((he.sub hc).add (he.sub hc'))
  have hw := ((hg.times 2).add (num hv.two 12)).plus 1
  simp only [CSt, Fintype.card_prod, Fintype.card_fin]
  exact (((h0.add ((hL.add (hu hv)).plus 1)).add hw).add hg).plus 2

/-! CN-M2. A step at level j (CITNMDefs.lean:272–280) charges only candidates
actually reached by the extension map. -/

theorem letters_pos (hd : 1 ≤ d) : 0 < CITN.nL d := by
  rw [CITN.nL, length_lettersQ]
  exact Nat.mul_pos (Nat.factorial_pos d) hd

theorem gram_grid (hd : 1 ≤ d) (P : DirectedProblem V d) (q : Par) (s r D : ℕ)
    (hD : 0 < D) (hfin : ∀ z : CSt V q.J 0, OnGrid D 1 (cgFin q.θ q.B q.J z))
    (u : WSt V) (c c' : HRec V d) :
    let W := D * (CITN.nL d * q.MA1) ^ s * (D * D ^ s) * D
    OnGrid (W * W * CITN.nL d ^ r) 1 (hGram P q.θ q.B q.J s q.MA1 r u c c') := by
  intro W
  have hg : OnGrid W 1 (ghat P q.θ q.B q.J s q.MA1 c.D c'.D) :=
    CG.engA_grid _ _ D q.MA1 (CS.cInst_valid hd P ⟨q.J,c.D,c'.D,[],none⟩ 0 s
      (cgFin q.θ q.B q.J) D hD hfin)
  have ha : OnGrid (CITN.nL d ^ r) 1 (avoid (wInst P) (c.E ++ c'.E) (u,0,0,0) r) :=
    CG.avoid_grid _ _ _ _
  rw [hGram, pow_two, mul_comm (avoid _ _ _ _)]
  simpa only [one_mul] using (hg.mul hg).mul ha

private theorem envelope {S x e : ℕ} (h : Bd S x e) : Bd S (S^e) e :=
  pwr h.two e

/-- A common price for every pool reached at level j, including both Gram axes. -/
theorem pool_price (d kθ a b l : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {S s r j : ℕ} {q : Par} (u : WSt V) (cs : List (HRec V d)),
    1 ≤ d → Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S q.MA1 b →
    1 ≤ q.MA1 → 1 ≤ q.Mc → j ≤ s → r ≤ s → Bd S cs.length l →
    (∀ z : CSt V q.J 0, OnGrid ((kθ+2)^(2*q.J)) 1 (cgFin q.θ q.B q.J z)) →
    (∀ c ∈ cs, OnGrid ((CITN.nL d * q.Mc)^j * CITN.nL d) 1 c.m ∧ 0 ≤ c.m ∧
      c.E.length ≤ s*(d+1) ∧ c.D.length ≤ s) → (cs.map HRec.m).sum ≤ 1 →
    Bd S (hPoolM (hGramM P q.θ q.B q.J s q.MA1 r u) q.Mc cs).time e := by
  obtain ⟨C, hgram⟩ := gram_uniform
  obtain ⟨x, hx⟩ := engine_price d kθ a b
  obtain ⟨y, hy⟩ := avoid_price d
  apply Exists.intro
  intro V _ _ P S s r j q u cs hd hv hq hs hm hM hMc hj hr hl hfin hcs hsum
  let D := (kθ+2)^(2*q.J)
  let W := D * (CITN.nL d * q.MA1) ^ s * (D * D ^ s) * D
  let A := (CITN.nL d * q.Mc)^j * CITN.nL d
  have hL := letters_pos hd
  have hD : 0 < D := by unfold D; positivity
  have hW : 0 < W := by unfold W; positivity
  have hA : 0 < A := by unfold A; positivity
  have nl := (num hv.two (CITN.nL d)).bits
  have db := (num hv.two (kθ+2)).bits.bpow (hq.j.times 2)
  have wb := ((db.bmul ((nl.bmul hm.bits).bpow hs)).bmul (db.bmul (db.bpow hs))).bmul db
  have ab := (((nl.bmul hq.mc.bits).bpow (hs.sub hj)).bmul nl)
  have gb := ((hl.mul (num hv.two 1)).bits.bmul ab).add ab
  have hbase := (((hl.add hq.mc).add ab).add wb).plus 2
  have hb := ((hbase.add gb).add ((hs.sub hr).mul nl)).add
    (((pwr hv.two x).add (pwr hv.two y)).add (num hv.two 10))
  have h10 := hb.right.right.le
  have h2 := le_trans (by decide : 2 ≤ 10) h10
  have hcap := hb.left.left.left
  refine ((envelope hb).pow (C + 63)).sub (pool_uniform (Cg := C) _ _
    (NV.hGramM_val P q.θ q.B q.J s q.MA1 r u)
    hA (Nat.mul_pos (Nat.mul_pos hW hW) (pow_pos hL r)) h10 cs q.Mc
    (fun c hc => ⟨(hcs c hc).1, (hcs c hc).2.1⟩) hsum
    hcap.left.left.left.left.le hcap.left.left.left.right.le
    (hb.left.left.right.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) ?_ ?_ ?_)
  · intro c hc c' hc'
    have hc1 := (hcs c hc).2.2
    have hc2 := (hcs c' hc').2.2
    exact hgram P _ _ _ _ _ _ _ c c' hd h10 hD hM hfin
      ((hx c c' _ hv hq hs hm hc1.2 hc2.2 (Nat.le_add_right _ _)).le.trans hb.right.left.left.le)
      ((hy c c' hv hs hr hc1.1 hc2.1).le.trans hb.right.left.right.le)
      hcap.left.right.le hb.left.right.le
  · exact fun c _ c' _ => gram_grid hd P q s r D hD hfin u c c'
  · exact fun _ hw => EngA.N.herdPoolM_time_le_cap h2 hw hcap.le
      (hb.left.right.le.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) h2)))

theorem extension_price (d a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {S j Mc : ℕ} (c : HRec V d),
    Bd S (Fintype.card V) 1 → Bd S j 1 → Bd S Mc a →
    0 < (CITN.nL d * Mc)^j → OnGrid ((CITN.nL d * Mc)^j) 1 c.m →
    c.E.length ≤ j*(d+1) → c.D.length ≤ j → Bd S (hExtendM P c).time e := by
  obtain ⟨u, hu⟩ := walk_price d
  apply Exists.intro
  intro V _ _ P S j Mc c hv hj hm hp hgrid hE hD
  have hbits := ((num hv.two (CITN.nL d)).mul hm).bits.bpow hj
  have h0 := ((hbits.grid hp hgrid).add ((hj.mul (num hv.two (d+1))).sub hE)).add (hj.sub hD)
  have h1 := ((num hv.two (d.factorial*d)).add (num hv.two (d.factorial*(d+2)))).add (num hv.two (d+1))
  have h2 := ((hu hv).add (graph_price d hv)).add (num hv.two 10)
  have hb := (h0.add h1).add h2
  exact ((envelope hb).pow 6).sub (hExtendM_time_le P c hb.right.right.le hb.left.left.left.left.le
    hb.left.left.left.right.le hb.left.left.right.le hb.left.right.left.left.le
    hb.left.right.left.right.le hb.left.right.right.le hb.right.left.left.le hb.right.left.right.le)


/-- Expose the pool invariant inside CITNM_centre_grid.lean:99–154. -/
theorem candidates {A e f : ℕ} (P : DirectedProblem V d) (recs : List (HRec V d))
    (hrec : ∀ c ∈ recs, OnGrid A 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e ∧ c.D.length ≤ f)
    (hmass : (recs.map HRec.m).sum ≤ 1) (g : WSt V × List (HRec V d))
    (hg : g ∈ groupK (recs.flatMap (hExtend P))) :
    (∀ c ∈ g.2, OnGrid (A * CITN.nL d) 1 c.m ∧ 0 ≤ c.m ∧
      c.E.length ≤ e + (d+1) ∧ c.D.length ≤ f+1) ∧ (g.2.map HRec.m).sum ≤ 1 := by
  have hgc : ∀ y ∈ g.2, OnGrid (A * CITN.nL d) 1 y.m ∧ 0 ≤ y.m ∧
      y.E.length ≤ e + (d + 1) ∧ y.D.length ≤ f + 1 := by
    intro y hy
    have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg y hy
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
    obtain ⟨hm, hL, hE, hD⟩ := CG.hExtend_mem_shape P r _ hx
    change y.m = r.m / CITN.nL d at hm
    change y.E.length ≤ r.E.length + (d + 1) at hE
    change y.D.length ≤ r.D.length + 1 at hD
    have hr' := hrec r hr
    refine ⟨?_, ?_, hE.trans (Nat.add_le_add_right hr'.2.2.1 _),
      hD.trans (Nat.add_le_add_right hr'.2.2.2 _)⟩
    · rw [hm]
      exact hr'.1.div_nat hL
    · rw [hm]
      exact div_nonneg hr'.2.1 (Nat.cast_nonneg _)
  have hsum : (g.2.map HRec.m).sum ≤ 1 := by
    have hnonneg : ∀ x ∈ (groupK (recs.flatMap (hExtend P))),
        0 ≤ (x.2.map HRec.m).sum := by
      intro g' hg'
      exact List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg' y hy
        obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
        obtain ⟨hm, -⟩ := CG.hExtend_mem_shape P r _ hx
        rw [hm]
        exact div_nonneg (hrec r hr).2.1 (Nat.cast_nonneg _)
    have hle : (g.2.map HRec.m).sum ≤
        ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        exact hnonneg g' hg') (g.2.map HRec.m).sum (List.mem_map_of_mem hg)
    have hgs : ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum =
        ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum :=
      CriticalCounting.Walks.HardCore.Sample.sum_groupK _
        (fun (_ : WSt V) (c : HRec V d) => c.m)
    rw [hgs] at hle
    refine hle.trans ?_
    have hcm : ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum ≤
        (recs.map HRec.m).sum := by
      rw [CITN.N.centres_mass_sum_flatMap]
      exact List.sum_le_sum fun r hr => CITN.N.centres_mass_ext_sum_le P r (hrec r hr).2.1
    exact hcm.trans hmass
  exact ⟨hgc, hsum⟩

/-- The reachable centre lists at level j (CITNM_centre_grid.lean:213). -/
structure Level (Mc j : ℕ) (cs : List (HRec V d)) : Prop where
  len : cs.length ≤ Fintype.card (WSt V) * Mc
  mass : (cs.map HRec.m).sum ≤ 1
  pos : ∀ c ∈ cs, 0 < c.m
  den : ∀ c ∈ cs, 0 < (CITN.nL d * Mc)^j
  grid : ∀ c ∈ cs, OnGrid ((CITN.nL d * Mc)^j) 1 c.m ∧ 0 ≤ c.m ∧
    c.E.length ≤ j*(d+1) ∧ c.D.length ≤ j

theorem level_step (P : DirectedProblem V d) (q : Par) (s j : ℕ) (cs : List (HRec V d))
    (hMc : 1 ≤ q.Mc) (hf : Level q.Mc j cs) :
    Level q.Mc (j+1) (hStepM P q.θ q.B q.J s q.MA1 q.Mc j cs).val := by
  rw [NV.hStepM_val]
  obtain ⟨hp, hm⟩ := CITN.N.centres_mass_step P q.θ q.B q.J s q.MA1 q.Mc j hMc cs hf.pos
  refine ⟨CITN.N.citN_size_hStep_le _ _ _ _ _ _ _ _ _, hm.trans hf.mass, hp, ?_, ?_⟩
  · intro c hc
    rcases Nat.eq_zero_or_pos d with he | hd
    · subst d
      rw [WB.hStep_d0] at hc
      contradiction
    exact pow_pos (Nat.mul_pos (letters_pos hd) hMc) _
  · intro c hc
    have hx := CG.hStep_grid P q.θ q.B q.J s q.MA1 q.Mc j cs hf.grid hf.mass c hc
    simpa only [pow_succ, Nat.add_mul, one_mul, mul_assoc] using hx

/-- Membership form of flatMapL_time, as in MSATabN_tabRowM_time.lean:19. -/
private theorem flat_price {α β : Type} {S a b : ℕ} (f : α → TimeM (List β)) (l : List α)
    (hl : Bd S l.length a) (hf : ∀ i ∈ l, Bd S (f i).time b) :
    Bd S (flatMapL f l).time (a + (b+1+1) + 1+1) := by
  refine ((hl.mul ((pwr hl.two b).plus 1)).plus 1).sub ?_
  rw [flatMapL_time]
  have ht := hc_sum_map_le_mul l (fun i => (f i).time) fun i hi => (hf i hi).le
  rw [Nat.mul_succ]
  omega

theorem step_price (d kθ a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {S s j : ℕ} {q : Par} (cs : List (HRec V d)),
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S q.MA1 b →
    1 ≤ q.MA1 → 1 ≤ q.Mc → j < s →
    (∀ z : CSt V q.J 0, OnGrid ((kθ+2)^(2*q.J)) 1 (cgFin q.θ q.B q.J z)) →
    Level q.Mc j cs → Bd S (hStepM P q.θ q.B q.J s q.MA1 q.Mc j cs).time e := by
  obtain ⟨u, hu⟩ := extension_price d a
  obtain ⟨v, hvp⟩ := pool_price d kθ a b (6 + a + CITN.nL d)
  apply Exists.intro
  intro V _ _ P S s j q cs hv hq hs hm hM hMc hj hfin hf
  have hl := ((card_bound hv).mul hq.mc).sub hf.len
  have h1 := flat_price (hExtendM P) cs hl (fun c hc =>
    hu P c hv (hs.sub hj.le) hq.mc (hf.den c hc) (hf.grid c hc).1
      (hf.grid c hc).2.2.1 (hf.grid c hc).2.2.2)
  have hcand : (cs.flatMap (hExtend P)).length ≤ cs.length * CITN.nL d := by
    rw [List.length_flatMap]
    exact hc_sum_map_le_mul _ _ (fun c _ => hExtend_length_le P c)
  have hlen := (hl.mul (num hv.two (CITN.nL d))).sub hcand
  have hce := ((graph_price d hv).times 2).plus 1
  have h2 := ((((hlen.plus 1).pow 2).times 3).mul (hce.plus 2)).sub
    (groupKL_time_le (ceW V d) (cs.flatMap (hExtend P)))
  have h3 := (hs.sub hj.le).ncmp (num hv.two 1)
  have h4 := hs.ncmp (hs.sub (show j+1 ≤ s from hj))
  have hgroups := (card_bound hv).sub (CriticalCounting.Walks.HardCore.Sample.length_groupK_le_of_keys
    (l := cs.flatMap (hExtend P)) (Finset.univ : Finset (WSt V)) (fun _ _ => Finset.mem_univ _))
  let pool := fun g : WSt V × List (HRec V d) =>
    hPoolM (hGramM P q.θ q.B q.J s q.MA1 (s-(j+1)) g.1) q.Mc g.2
  have hp : ∀ g ∈ groupK (cs.flatMap (hExtend P)), Bd S (pool g).time v := by
    intro g hg
    have hd : 1 ≤ d := by
      by_contra! he
      have hd0 : d = 0 := by omega
      subst d
      have hL : lettersQ 0 = [] := List.eq_nil_of_length_eq_zero (by simp [length_lettersQ])
      have hext : ∀ c : HRec V 0, hExtend P c = [] := fun c => by simp [hExtend, hL]
      simp [hext, groupK] at hg
    obtain ⟨hgc, hsum⟩ := candidates P cs hf.grid hf.mass g hg
    refine hvp P g.1 g.2 hd hv hq hs hm hM hMc hj.le (Nat.sub_le _ _)
      (hlen.sub (CriticalCounting.Walks.HardCore.Sample.length_mem_groupK_le hg)) hfin ?_ hsum
    intro c hc
    obtain ⟨hg1, hg2, he, hd'⟩ := hgc c hc
    refine ⟨hg1, hg2, he.trans ?_, hd'.trans hj⟩
    simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right (d+1) (show j+1 ≤ s from hj)
  have h5 := flat_price pool _ hgroups hp
  simp only [hStepM, time_bind, flatMapL_val, NV.hExtendM_val, groupKL_val, NV.addN_v, NV.subN_v]
  exact h1.add (h2.add (h3.add (h4.add h5)))

/-- Accumulate the uniform step charge by induction on the number of steps remaining. -/
theorem run_time (P : DirectedProblem V d) (q : Par) (s T : ℕ) (hMc : 1 ≤ q.Mc)
    (cost : ∀ j cs, j < s → Level q.Mc j cs →
      (hStepM P q.θ q.B q.J s q.MA1 q.Mc j cs).time ≤ T) :
    ∀ r j cs, j+r ≤ s → Level q.Mc j cs →
      (hRunM P q.θ q.B q.J s q.MA1 q.Mc j r cs).time ≤ r * (T + (s+2)) := by
  intro r
  induction r with
  | zero => intro j cs _ _; simp [hRunM]
  | succ r ih =>
    intro j cs hj hcs
    have ht := cost j cs (by omega) hcs
    have hr := ih (j+1) _ (by omega) (level_step P q s j cs hMc hcs)
    have ha : (addN j 1).time ≤ s+2 := by
      change j.size + Nat.size 1 + 1 ≤ _
      have := size_le_self j
      have := size_le_self 1
      omega
    rw [hRunM, time_bind, time_bind, NV.addN_v, Nat.succ_mul]
    omega

theorem centres_price (d kθ a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc n h : ℕ) (η : ℚ) {S s : ℕ},
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S h 1 →
    Bd S (centresM P q.θ q.B q.J q.MA1 q.Mc s).time e := by
  obtain ⟨u, hu⟩ := step_price d kθ a (((1+1+1+48+a)*2)+1+1)
  apply Exists.intro
  intro V _ _ P kp kc n h η S s q hv hq hs hh
  have hM : 1 ≤ q.MA1 := Nat.le_add_left _ _
  have hMc : 1 ≤ q.Mc := Nat.le_add_left _ _
  have hm := (((((hh.plus 1).mul (num hv.two 48)).mul hq.mc).pow 2).plus 1).sub
    (samples_one ⟨kθ,kp,kc⟩ (Xb n h η) h)
  have h0 : Level q.Mc 0 [rootRec P] := by
    refine ⟨?_, by simp [rootRec], by simp [rootRec], by simp, ?_⟩
    · simpa using Nat.mul_le_mul (CITN.N.citN_size_card_WSt_pos (V := V)) hMc
    · intro c hc
      rw [List.mem_singleton] at hc
      subst c
      exact ⟨OnGrid.natCast (n := 1) le_rfl, zero_le_one, by simp [rootRec], le_rfl⟩
  have ht := run_time P q s (S^u) hMc (fun j cs hj hf =>
    (hu P cs hv hq hs hm hM hMc hj (CITN.N.cuts_sub_cgFin_grid kθ q.J) hf).le)
    s 0 _ (by omega) h0
  exact (hs.mul ((pwr hv.two u).add (hs.plus 2))).sub ht

/-! CN-M2. Time and entry sizes for both tables, then whitening (CITNMDefs.lean:298–369).
Each table is charged against a continuation using its entry sizes. -/

/-- Bound an entire table before passing its entries to the next computation. -/
theorem table_bind {S m a b c : ℕ} {α : Type}
    {f : Fin m → Fin m → TimeM ℚ} {k : (Fin m → Fin m → ℚ) → TimeM α}
    (hm : Bd S m a) (hf : ∀ i j, QB S (f i j) b)
    (hk : ∀ G, (∀ i j, Bd S (sizeQ (G i j)) b) → Bd S (k G).time c) :
    Bd S (tabF (fun i => tabF (f i)) >>= k).time
      (a + (a + (b+1+1) + 1+1 + 1+1) + 1+1 + c+1) := by
  apply Bd.bind
  · exact hm.tab (fun i => hm.tab fun j => (hf i j).tm)
  apply hk
  intro i j
  simp only [tabF_val]
  exact (hf i j).sz

theorem entry_price (d kθ a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc n h : ℕ) (η : ℚ) {S s M : ℕ} (c c' : HRec V d),
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    1 ≤ d → Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S M b →
    1 ≤ M → c.D.length ≤ s → c'.D.length ≤ s →
    QB S (gEntM P q.θ q.B q.J s M c c') e := by
  obtain ⟨u, hu⟩ := engine_price d kθ a b
  obtain ⟨C, hc⟩ := CS.gEntM_le
  apply Exists.intro
  intro V _ _ P kp kc n h η S s M c c' q hd hv hq hs hm hM h1 h2
  have he := hu c c' _ hv hq hs hm h1 h2 (Nat.le_add_left _ _)
  have hD := (num hv.two (kθ+2)).bits.bpow (hq.j.times 2)
  have hB := hq.bs.times 2
  have hres := hB.add (((((hs.add (num hv.two (CITN.nL d))).add hm).add hD).plus 2).pow C)
  have ht := (he.pow C).add (((hB.plus 1).pow 2).add ((hres.plus 1).pow 2))
  obtain ⟨t, v⟩ := hc hd P q.θ q.B q.J s M ((kθ+2)^(2*q.J)) c c' (by positivity)
    (CITN.N.cuts_nc_ygFin_grid ⟨kθ,kp,kc⟩ (Xb n h η) _ _) hM
  exact (ht.sub t).add (hres.sub v)

/-- A row-column lookup with the ordering test in gArrM. -/
theorem gram_entry_price (a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ}
    (cs : List (HRec V d)) (f : HRec V d → HRec V d → TimeM ℚ),
    Bd S cs.length a → (∀ i j, QB S (f (cs.get i) (cs.get j)) b) →
    ∀ i k : Fin cs.length, QB S (do
      let le ← leN i.val k.val
      let ci ← readF cs.get i
      let ck ← readF cs.get k
      if le then f ci ck else f ck ci) e := by
  apply Exists.intro
  intro V d S cs f hl hf i k
  apply Bd.qbind
  · exact (hl.sub i.isLt.le).ncmp (hl.sub k.isLt.le)
  apply Bd.qbind
  · exact hl.read _ _
  apply Bd.qbind
  · exact hl.read _ _
  exact qif (hf i k) (hf k i)

/-- The two branches of the diagonal correction in cutSM, including output size. -/
theorem sa_price (a b c t : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ}
    (cs : List (HRec V d)) (G : Matrix (Fin cs.length) (Fin cs.length) ℚ) (δ2 : ℚ),
    Bd S cs.length a → (∀ i, Bd S (sizeQ (cs.get i).m) b) →
    (∀ i k, Bd S (sizeQ (G i k)) c) → Bd S (sizeQ δ2) t →
    ∀ i k : Fin cs.length, QB S (do
      let x ← readM G i k
      let e ← eqN i.val k.val
      if e then do
        let ci ← readF cs.get i
        let y ← divQ δ2 ci.m
        addQ x y
      else pure x) e := by
  apply Exists.intro
  intro V d S cs G δ2 hl hm hg hd i k
  have hx := hg i k
  have hy := hd.qdiv (hm i)
  apply Bd.qbind
  · exact hl.mat hl _ _ _
  apply Bd.qbind
  · exact (hl.sub i.isLt.le).ncmp (hl.sub k.isLt.le)
  apply qif
  · apply Bd.qbind
    · exact hl.read _ _
    apply Bd.qbind
    · exact hd.arith (hm i)
    exact (hx.arith hy).add (hx.qadd hy)
  exact (num hl.two 0).add hx

theorem after_gram (a b c t : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ}
    (cs : List (HRec V d)) (G : Matrix (Fin cs.length) (Fin cs.length) ℚ) (q : Par),
    Bd S cs.length a → (∀ i, Bd S (sizeQ (cs.get i).m) b) →
    (∀ i k, Bd S (sizeQ (G i k)) c) → ParBd S q t →
    Bd S (do
      let δ2 ← mulQ q.δ q.δ
      let Sa ← tabF (s := cs.length) fun i => tabF fun k => do
        let x ← readM G i k
        let e ← eqN i.val k.val
        if e then do
          let ci ← readF cs.get i
          let y ← divQ δ2 ci.m
          addQ x y
        else pure x
      let W ← whitenM cs.length Sa q.ρ
      pure (⟨cs, W⟩ : CutDM V d)).time e := by
  obtain ⟨u, hu⟩ := sa_price a b c (t+t+1)
  obtain ⟨w, hw⟩ := WT.whitenM_time_le
  apply Exists.intro
  intro V d S cs G q hl hm hg hq
  apply Bd.bind
  · exact hq.dl.arith hq.dl
  apply table_bind hl (hu cs G _ hl hm hg (hq.dl.qmul hq.dl))
  intro A hA
  have cap := (pwr hl.two u).add hq.rh
  have ht := (hw cs.length _ A q.ρ (fun i j => (hA i j).le.trans cap.left.le) cap.right.le).1
  apply Bd.bind
  · exact (((hl.add (pwr hl.two (u+t+1))).plus 2).pow w).sub ht
  exact num hl.two 0


theorem ma2_price (kθ kp a l : ℕ) : ∃ e : ℕ, ∀ (kc n h : ℕ) (η : ℚ) {S m : ℕ},
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    ParBd S q a → Bd S (Xb n h η) 10 → Bd S h 1 → Bd S m l →
    Bd S (MA2M q m).time e ∧ Bd S (q.MA2 m) e := by
  apply Exists.intro
  intro kc n h η S m q hq hx hh hm
  have h1 := (hq.bv.pow 2).mul (hh.plus 1)
  have h2 := ((h1.mul hm).mul ((hx.pow (kθ+kp+2)).times 24)).mul ((hx.pow (2*kp+4)).pow 2)
  have hval := ((h2.pow 2).plus 1).sub (samples_two ⟨kθ,kp,kc⟩ n h η m)
  have hb := hq.bs.qmul hq.bs
  have hu := hb.qmul hq.hh
  have hy := hu.qmul hm.cast
  have hz := hy.qdiv hq.zg
  have hz2 := hz.qmul hz
  have hc := (hz2.plus 1).sub (size_ceil_le _)
  have hlast := ((hz2.plus 1).pow 2).add ((hc.add (num hx.two 1).bits).plus 1)
  have htail := (hy.arith hq.zg).add ((hz.arith hz).add hlast)
  have htime := (hq.bs.arith hq.bs).add ((hb.arith hq.hh).add
    ((hm.bits.plus 1).add ((hu.arith hm.cast).add htail)))
  have all := htime.add hval
  exact ⟨all.left, all.right⟩

/-- Convert the centre grid into the bit lengths charged in the diagonal step.
A record at a positive level forces a nonempty alphabet. -/
theorem centre_data (d a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {S s : ℕ} {q : Par}, ParBd S q a → Bd S s 1 → 1 ≤ s →
    1 ≤ q.Mc → ∀ c ∈ (centresM P q.θ q.B q.J q.MA1 q.Mc s).val,
      1 ≤ d ∧ c.D.length ≤ s ∧ Bd S (sizeQ c.m) e := by
  apply Exists.intro
  intro V _ _ P S s q hq hs hs1 hMc c hc
  have hd : 1 ≤ d := by
    by_contra! he
    have he' : d = 0 := by omega
    subst d
    rw [NV.centresM_val, WB.centres_d0 _ _ _ _ _ _ _ hs1] at hc
    contradiction
  have hg := CG.centresM_grid P q.θ q.B q.J q.MA1 q.Mc s hMc c hc
  have hbits := ((num hs.two (CITN.nL d)).mul hq.mc).bits.bpow hs
  exact ⟨hd, hg.2.2.2, hbits.grid (pow_pos (Nat.mul_pos (letters_pos hd) hMc) _) hg.1⟩

/-- The actual positive cut, with the bit lengths of the Gram matrix obtained
from the very same calls whose costs enter the table. -/
theorem cut_price (d kθ kp a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kc h : ℕ) (η : ℚ) {S s : ℕ},
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S s 1 → Bd S h 1 →
    Bd S (Xb (Fintype.card V) h η) 10 → 1 ≤ s → Bd S (cutSM P q s).time e := by
  obtain ⟨u, hu⟩ := centres_price d kθ a
  obtain ⟨b, hb⟩ := ma2_price kθ kp a (6+a)
  obtain ⟨t, ht⟩ := centre_data d a
  obtain ⟨g, hg⟩ := entry_price d kθ a b
  obtain ⟨w, hw⟩ := gram_entry_price (6+a) g
  obtain ⟨z, hz⟩ := after_gram (6+a) t w a
  apply Exists.intro
  intro V _ _ P kc h η S s q hv hq hs hh hx hs1
  let cs := (centresM P q.θ q.B q.J q.MA1 q.Mc s).val
  have hMc : 1 ≤ q.Mc := Nat.le_add_left _ _
  have hl := ((card_bound hv).mul hq.mc).sub
    (CG.centresM_length_le P q.θ q.B q.J q.MA1 q.Mc s hMc)
  have hc (i : Fin cs.length) := ht P hq hs hs1 hMc _ (cs.get_mem i)
  obtain ⟨hm, hval⟩ := hb kc _ h η hq hx hh hl
  have hM : 1 ≤ q.MA2 cs.length := Nat.le_add_left _ _
  have hge := hw cs (gEntM P q.θ q.B q.J s (q.MA2 cs.length)) hl
    (fun i k => hg P kp kc _ h η _ _ (hc i).1 hv hq hs hval hM (hc i).2.1 (hc k).2.1)
  unfold cutSM
  apply Bd.bind (hu P kp kc _ h η hv hq hs hh)
  apply Bd.bind
  · exact hl.plus 1
  rw [NV.lengthL_v]
  apply Bd.bind hm
  rw [NV.MA2M_val]
  unfold gArrM
  apply table_bind hl hge
  intro G hG
  exact hz cs G q hl (fun i => (hc i).2.2) hG hq


theorem cutAtM_time_le (P : DirectedProblem V d) (cu : List (CutDM V d)) (j : ℕ) :
    (cutAtM P cu j).time ≤ j + 1 := by
  simp [cutAtM, getL]

/-- Reachable maxima, adapted from CITNM_centresM_time_le.lean:197. -/
theorem widthOfM_time_le :
    ∀ (P : DirectedProblem V d) (cu : List (CutDM V d)) (h m : ℕ),
      (∀ j : Fin h, ((cutAtM P cu j.val).val).cs.length ≤ m) →
      (widthOfM P cu h).time ≤ (h + m + 2) ^ 6 := by
  intro P cu h m hm
  have hstep : ∀ j : Fin h, (do
      let c ← cutAtM P cu j.val
      lengthL c.cs : TimeM ℕ).time ≤ h + m + 2 := by
    intro j
    simp only [time_bind, lengthL, time_charge]
    have h1 := cutAtM_time_le P cu j.val
    have h2 := hm j
    have h3 := j.isLt
    omega
  have hmap := hc_mapL_time_le (fun j : Fin h => do
    let c ← cutAtM P cu j.val
    lengthL c.cs) (c := h + m + 2) (fun j => hstep j) (List.finRange h)
  rw [List.length_finRange] at hmap
  have hmem : ∀ x ∈ (mapL (fun j : Fin h => do
      let c ← cutAtM P cu j.val
      lengthL c.cs) (List.finRange h)).val, x ≤ m := by
    intro x hx
    rw [mapL_val] at hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simpa only [val_bind, lengthL, val_charge] using hm j
  have hfold : ∀ (l : List ℕ) (a : ℕ), a ≤ m + 1 → (∀ x ∈ l, x ≤ m) →
      (foldlL (fun acc x => do
        let l ← leN x acc
        pure (if l then acc else x)) a l).time ≤ l.length * (2 * m + 4) + 1 := by
    intro l
    induction l with
    | nil => intro a ha hl; simp [foldlL]
    | cons x l ih =>
      intro a ha hl
      have hx : x ≤ m := hl x List.mem_cons_self
      have hrest : ∀ y ∈ l, y ≤ m := fun y hy => hl y (List.mem_cons_of_mem x hy)
      have hnext : (if decide (x ≤ a) = true then a else x) ≤ m + 1 := by
        by_cases hxa : x ≤ a <;> simp [hxa] <;> omega
      have hrec := ih (if decide (x ≤ a) = true then a else x) hnext hrest
      simp only [foldlL, time_bind, leN_time, val_bind, leN_val, val_pure, time_charge, time_pure,
        List.length_cons]
      have hsx : sizeN x ≤ x := size_le_self x
      have hsa : sizeN a ≤ a := size_le_self a
      rw [Nat.succ_mul]
      nlinarith [hrec]
  have hf := hfold _ 1 (by omega) hmem
  simp only [widthOfM, time_bind]
  have hlen : (mapL (fun j : Fin h => do
      let c ← cutAtM P cu j.val
      lengthL c.cs) (List.finRange h)).val.length = h := by
    simp only [mapL_val, List.length_map, List.length_finRange]
  rw [hlen] at hf
  set T := h + m + 2 with hT
  have hT2 : 2 ≤ T := by omega
  have hhT : h ≤ T := by omega
  have hmT : m ≤ T := by omega
  have hTle2 : T ≤ T ^ 2 := Nat.le_self_pow (by omega) T
  have h2le6 : T ^ 2 ≤ T ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hTle6 : T ≤ T ^ 6 := hTle2.trans h2le6
  have hmap' : (mapL (fun j : Fin h => do
      let c ← cutAtM P cu j.val
      lengthL c.cs) (List.finRange h)).time ≤ T * (T + 1) + 1 :=
    hmap.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hhT) 1)
  have hf' : (foldlL (fun acc x => do
      let l ← leN x acc
      pure (if l then acc else x)) 1 (mapL (fun j : Fin h => do
        let c ← cutAtM P cu j.val
        lengthL c.cs) (List.finRange h)).val).time ≤ T * (2 * T + 4) + 1 := by
    exact hf.trans (Nat.add_le_add_right (Nat.mul_le_mul hhT
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmT) 4)) 1)
  have hsum : (mapL (fun j : Fin h => do
      let c ← cutAtM P cu j.val
      lengthL c.cs) (List.finRange h)).time + (foldlL (fun acc x => do
        let l ← leN x acc
        pure (if l then acc else x)) 1 (mapL (fun j : Fin h => do
          let c ← cutAtM P cu j.val
          lengthL c.cs) (List.finRange h)).val).time ≤ 8 * T ^ 2 := by
    nlinarith [hmap', hf']
  have h8T : 8 * T ^ 2 ≤ T ^ 6 := by
    calc 8 * T ^ 2 ≤ T ^ 4 * T ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = T ^ 6 := by ring
  omega


theorem all_cuts (d kθ kp a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kc h : ℕ) (η : ℚ) {S : ℕ},
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    Bd S (Fintype.card V) 1 → ParBd S q a → Bd S h 1 →
    Bd S (Xb (Fintype.card V) h η) 10 → Bd S (citCutsM P q h).time e := by
  obtain ⟨u, hu⟩ := cut_price d kθ kp a
  apply Exists.intro
  intro V _ _ P kc h η S q hv hq hh hx
  have hb := (hh.ncmp (num hv.two 0)).add (pwr hv.two u)
  have hstep : ∀ j : Fin h, (cutDM P q j.val).time ≤ S ^ (1+0+1+1+1+u+1) := by
    intro j
    rw [cutDM, time_bind, eqN_val, eqN_time]
    refine le_trans (b := (sizeN h + sizeN 0 + 1) + S^u) (Nat.add_le_add ?_ ?_) hb.le
    · exact Nat.add_le_add_right (Nat.add_le_add_right (size_mono j.isLt.le) _) _
    · split
      · exact Nat.zero_le _
      · rename_i he
        have hj : j.val ≠ 0 := by simpa using he
        exact (hu P kc h η hv hq (hh.sub j.isLt.le) hh hx (Nat.pos_of_ne_zero hj)).le
  have ht := hc_mapL_time_le (fun j : Fin h => cutDM P q j.val) hstep (List.finRange h)
  rw [List.length_finRange] at ht
  exact ((hh.mul ((pwr hv.two (1+0+1+1+1+u+1)).plus 1)).plus 1).sub ht


/-- The first hypothesis of CITNMN_citNM_time_le.lean:209. -/
theorem H_cw_proof : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (h : ℕ) (η : ℚ), 0 < η →
        (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C := by
  intro kθ kp
  obtain ⟨a, ha⟩ := par_bound kθ kp
  obtain ⟨e, he⟩ := all_cuts d kθ kp a
  apply Exists.intro
  intro kc V _ _ P h η _hη
  let S := Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2
  let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
  have hS : 2 ≤ S := by unfold S; omega
  have hv := base hS (show Fintype.card V ≤ S by unfold S; omega)
  have hh := base hS (show h ≤ S by unfold S; omega)
  have hq := ha kc _ h η hS le_rfl
  have hx : Bd S (Xb (Fintype.card V) h η) 10 := ⟨hS, Xb_cap10 _ _ _⟩
  have hc := he P kc h η hv hq hh hx
  have hMc : 1 ≤ q.Mc := Nat.le_add_left _ _
  have hm := (card_bound hv).mul hq.mc
  have ht := widthOfM_time_le P (citCutsM P q h).val h (Fintype.card (WSt V) * q.Mc) (fun j => by
    rw [NV.cutAtM_val]
    exact CITN.N.citN_size_cutAt_le P q hMc h j.val)
  have hw := (((hh.add hm).plus 2).pow 6).sub ht
  have hvw := hm.sub (CITN.N.citN_size_width_le P q hMc h)
  have result := hc.add (hw.add hvw)
  refine ⟨result.left.le, result.right.left.le, ?_⟩
  rw [NV.widthOfM_val]
  exact result.right.right.le

end CritFPTAS.CITNM.cx2
