import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_P7_Integral
import CritFPTAS.SCProbTele
import CritFPTAS.SCCutsPreFinal

/-!
# CA-1 v2, P7. Recombination of the signed row menus

Use the original depth for the list of alternatives, the physical depth
for the actual probes, and the clipped depth for the telescope endpoint.
References are levels.md §4, stops.md §1, and ConcreteDN_n16_rows.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SCLevels
open SC.KID (RowSplitKind)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

section Forecast

/-- N16 with the extra direct and short channels from D6. The sum can
run to the unmarked depth even when N2 has reduced the physical depth. -/
theorem forecast_sum (η : D6.Draw x) (i : D6.Index d x.t) {R : ℕ}
    (hR : (D6.actual x w L η.status).F.R i ≤ R) :
    D6.baseline x w L η i + D6.shortJ x w L η i +
      ∑ j ∈ range R, (D6.incrementA x w L η i j + D6.incrementE x w L η i j) =
      D6.forecast x w L η i := by
  simp only [D6.baseline,D6.shortJ,D6.incrementA,D6.incrementE,D6.forecast,D6.atDepth]
  set rp := D6.actual x w L η.status
  cases hf : rp.flat i
  · have hs : rp.stat i = false := by
      have ha : rp.stat i = false ∧ rp.short i = false := by simpa [RowRep.flat] using hf
      exact ha.1
    have hj : D6.explicitJ x rp i = false := by
      cases i <;> simp [D6.explicitJ,hf]
    have hphys : ∃ a, D6.physical x w i = some a := by
      cases h : D6.physical x w i with
      | some a => exact ⟨a,rfl⟩
      | none =>
        change decide (D6.weight x w i (D6.physical x w i) = 1) = false at hs
        simp [h,D6.weight] at hs
    obtain ⟨a,ha⟩ := hphys
    simp only [hs, hj, ha, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hD (j : ℕ) :
        Probe3LEVELS.Dlev (rowS x.P.GS (D6.vertex x w) rp.F j) i (bv η.redraw) =
          rowT x.P.GS (D6.vertex x w) rp.F i j (bv η.redraw) -
          rowT x.P.GS (D6.vertex x w) rp.F i (j+1) (bv η.redraw) := by
      simpa [Probe3LEVELS.Dlev,rowS,rowT] using
        chg3_sum x.P.GS d (rp.F.apre (D6.vertex x w) i) (rp.F.T i)
          (rp.F.y i) (rp.F.pm i) j (bv η.redraw)
    have ht := Probe3LEVELS.n16_telescope
      (fun r => rowT x.P.GS (D6.vertex x w) rp.F i r (bv η.redraw)) (SCStops.pD d)
      (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm (rp.F.pos i))
      (Geo3.capFi x.P.GS (D6.vertex x w) L.Cp x.t (rp.F.pos i))
      (show ellC rp i (bv η.redraw) ≤ rp.F.R i from min_le_right _ _)
    refine Eq.trans ?_ ht.symm
    congr 1
    rw [← sum_range_add_sum_Ico _ hR, sum_eq_zero (s := Ico (rp.F.R i) R) ?_,add_zero]
    · refine sum_congr rfl fun j hj => ?_
      rw [rowA,rowE,Probe3LEVELS.Aval,Probe3LEVELS.Eval,
        Probe3LEVELS.ind_true (mem_range.mp hj),hD j]
      ring
    · intro j hj
      simp only [rowA,rowE,Probe3LEVELS.Aval,Probe3LEVELS.Eval,
        Probe3LEVELS.ind_false (not_lt.mpr (mem_Ico.mp hj).1),zero_mul,neg_zero,add_zero]
  · simp only [↓reduceIte,add_zero,sum_const_zero]
    cases he : D6.explicitJ x rp i
    · have hs : rp.stat i = true := by
        cases i with
        | inl i => simp [D6.explicitJ,hf] at he
        | inr i =>
          have hj : rp.short (.inr i) = false := rfl
          simpa [RowRep.flat,hj] using hf
      cases D6.physical x w i <;> simp [hs]
    · simp

end Forecast

section Telescopes

private theorem range_sum (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

private theorem interval_sum (n m : ℕ) (f : ℕ → ℂ) :
    ((List.range' n (m-n)).map f).sum = ∑ j ∈ Ico n m, f j := by
  have he : (List.range' n (m-n)).toFinset = Ico n m := by
    ext; simp only [List.mem_toFinset,List.mem_range'_1,mem_Ico]; omega
  rw [← List.sum_toFinset _ List.nodup_range',he]

private theorem u4_sum (A : ℕ → ℂ) {ρ ℓ R M : ℕ} (hρ : ρ ≤ R)
    (hℓ : ℓ ≤ R) (hm : R ≤ M) :
    let k := RowSplitKind.u4 A ρ ℓ R
    k.termVal 0 .static +
      ((List.range M).map fun j => if j < R then k.termVal 0 (.u4E 0 j) else 0).sum =
    A ρ := by
  dsimp only
  rw [range_sum, ← sum_range_add_sum_Ico _ hm,
    sum_eq_zero (s := Ico R M) (fun _ hj => if_neg (not_lt.mpr (mem_Ico.mp hj).1)),add_zero]
  refine Eq.trans ?_ (SCProb.telescope A hρ hℓ).symm
  exact congrArg (_ + ·) (sum_congr rfl fun _ hj => if_pos (mem_range.mp hj))

private theorem u2_sum (A : ℕ → ℂ) {ρ S ℓ N R M : ℕ} (hρS : ρ ≤ S) (hρ : ρ ≤ R)
    (hN : min N R ≤ ℓ) (hℓ : ℓ ≤ R) (hm : R ≤ M) :
    let k := RowSplitKind.u2 A ρ S ℓ N R
    k.termVal 0 .static + k.termVal 0 .u2lo +
      ((List.range' N (M-N)).map fun j =>
        if N ≤ j ∧ j < R then k.termVal 0 (.u2hi j) else 0).sum = A ρ := by
  dsimp only
  rw [interval_sum, ← sum_filter]
  have he : (Ico N M).filter (fun j => N ≤ j ∧ j < R) = Ico N R := by
    ext j; simp only [mem_filter,mem_Ico]; omega
  rw [he]
  exact (SCProb.telescope_split A hρS hρ hN hℓ).symm

theorem first_bounds (η : Ω L p x) (i : D6.Index d x.t) (g R reach : ℕ) :
    min (SCStops.Ng L.M (D4.firstLevel L) g) R ≤ D8.first L p x w η i g R reach ∧
      D8.first L p x w η i g R reach ≤ R := by
  classical
  unfold D8.first
  split
  · unfold D6.firstIn
    refine ⟨le_min' _ _ _ ?_,min'_le _ _ (mem_insert_self ..)⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (mem_Ico.mp (mem_filter.mp hj).1).1
  · exact ⟨min_le_right _ _,le_rfl⟩

private theorem cap_hi (R : ℕ) (H F : ℕ∞) :
    Probe3LEVELS.rhoCap R H F ≤ (min (R : ℕ∞) H).toNat := by
  have h : min (R : ℕ∞) H ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _)
  exact ENat.toNat_le_toNat (min_le_min le_rfl (min_le_left _ _)) h

end Telescopes

section Depth

theorem physical_depth (hd : 2 ≤ d) (st : D6.Status x) (i : D6.Index d x.t)
    {k : ℕ} {s : Fin d} (hi : D6.physical x w i = some (k,s)) :
    (D6.actual x w L st).F.pos i = k ∧
    (D6.actual x w L st).F.R i ≤ D4.depth x w k s ∧
    (i.isRight = true → (D6.actual x w L st).F.R i = D4.depth x w k s) := by
  constructor
  · change ((D6.physical x w i).map Prod.fst).getD i.st = k
    rw [hi]; rfl
  change SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)) ≤ _ ∧
    (_ → SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)) = _)
  rw [hi]
  cases hu : D4.slotRoot x w k s with
  | none => simp [D6.weight,D4.depth,hu,SCTransport.rIdx]
  | some u =>
    simp only [D4.depth,hu]
    have hw : SCCutsPre.V0c x.P.GS d u ≤ D6.weight x w i (some (k,s)) := by
      cases i <;> simp only [D6.weight,hu]
      · exact le_min (min_le_left _ _) (le_add_of_nonneg_right (D6.markSum_nonneg ..))
      · exact le_rfl
    have hpos := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u
    constructor
    · exact Nat.ceil_mono (Real.logb_le_logb_of_le (by exact_mod_cast (show 1 < d by omega) :
        (1:ℝ) < d) (one_div_pos.mpr (hpos.trans_le hw)) (one_div_le_one_div_of_le hpos hw))
    · cases i <;> simp [D6.weight,hu,D6.originalWeight]

private theorem cap_mono {R M : ℕ} (H F : ℕ∞) (h : R ≤ M) :
    Probe3LEVELS.rhoCap R H F ≤ Probe3LEVELS.rhoCap M H F :=
  ENat.toNat_le_toNat (min_le_min (Nat.cast_le.mpr h) le_rfl)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _))

end Depth

section Evaluation

variable (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t)

local notation "draw" => (D6.observed x L p (Prod.fst η))
local notation "rp" => (D6.actual x w L (D6.Draw.status draw))
local notation "ρ₀" => (D6.cap x w L rp i)

def probe (r : RowD) (n : ℕ) : ℂ := D8.atDepth L p x w η I r i n none

def channel (r : RowD) (c : CTerm) : ℂ :=
  let A := probe L p x w η I i r
  let R := (rp).F.R i
  match r.ch with
  | .fore =>
    let f : ℝ := match c with
      | .static => D6.baseline x w L draw i
      | .shortJ => D6.shortJ x w L draw i
      | .n16A j => D6.incrementA x w L draw i j
      | .n16E j => D6.incrementE x w L draw i j
      | _ => 0
    D8.vacancy L p x w η r.pos * (f : ℂ)
  | .stop =>
    let g := D5.stopGap I.base r.pos
    let k := RowSplitKind.u4 A ρ₀ (D8.first L p x w η i g R g) R
    match c with
    | .u4E h j => if h = g ∧ j < R then k.termVal 0 (.u4E 0 j) else 0
    | .static => k.termVal 0 .static
    | _ => 0
  | _ =>
    if (rp).short i then
      if c = .static then A ρ₀ else 0
    else
      let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos)).toNat
      let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
      let N := D4.lowRange L r
      let ℓ := D8.first L p x w η i g R (g + L.block.Dc)
      let k := RowSplitKind.u2 A ρ₀ S ℓ N R
      match c with
      | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 c else 0
      | _ => k.termVal 0 c

private theorem channel_z4 (r : RowD) : channel L p x w η I i r .z4 = 0 := by
  cases h : r.ch <;> simp [channel,h,RowSplitKind.termVal]

theorem probe_eq (r : RowD) (c : CTerm) (n j k : ℕ) (e : D8.Deform d) :
    D8.atDepth L p x w η I {r with term := c, rho := n, qry := j} i k e =
      D8.atDepth L p x w η I r i k e := by
  cases r with | mk a ch => cases ch <;> rfl

private theorem before_eq (r : RowD) (c : CTerm) (n j : ℕ) :
    D8.before L p x w η I {r with term := c, rho := n, qry := j} i =
      channel L p x w η I i r c := by
  cases r with | mk a ch => cases ch <;> cases c <;> rfl

private theorem plain_sum (r : RowD) (M : ℕ)
    (hM : (rp).F.R i ≤ M) (hp : (rp).F.pos i = r.pos)
    (h1 : r.ch ≠ .stop) (h2 : r.ch ≠ .fore) :
    let f := channel L p x w η I i r
    let n := D4.lowRange L r
    f .static + (f .u2lo +
      ((List.range' n (M-n)).map fun j => f (.u2hi j)).sum) =
    probe L p x w η I i r ρ₀ := by
  have hρ : ρ₀ ≤ (rp).F.R i := Probe3LEVELS.rhoCap_le _ _ _
  have hS : ρ₀ ≤ (min ((rp).F.R i : ℕ∞)
      (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos)).toNat := by
    rw [← hp]
    exact cap_hi _ _ _
  let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
  have ht := first_bounds L p x w η i g ((rp).F.R i) (g+L.block.Dc)
  have hu := u2_sum (probe L p x w η I i r) hS hρ ht.1 ht.2 hM
  cases hs : (rp).short i
  · cases hc : r.ch <;> try contradiction
    all_goals simp only [channel,hc,hs,Bool.false_eq_true,↓reduceIte,← add_assoc]
    all_goals exact hu
  · cases hc : r.ch <;> first | contradiction | simp [channel,hc,hs]

private theorem stop_sum (r : RowD) (M : ℕ)
    (hM : (rp).F.R i ≤ M) (hc : r.ch = .stop) :
    let f := channel L p x w η I i r
    let g := D5.stopGap I.base r.pos
    f .static + ((List.range M).map fun j => f (.u4E g j)).sum =
    probe L p x w η I i r ρ₀ := by
  have hρ : ρ₀ ≤ (rp).F.R i := Probe3LEVELS.rhoCap_le _ _ _
  let g := D5.stopGap I.base r.pos
  simp only [channel,hc,true_and]
  exact u4_sum _ hρ (first_bounds L p x w η i g _ g).2 hM

private theorem fore_sum (r : RowD) (M : ℕ) (dir : Bool)
    (hM : (rp).F.R i ≤ M) (hc : r.ch = .fore)
    (hj : dir = true → i.isRight = true) :
    let f := channel L p x w η I i r
    f .static + ((if dir then 0 else f .shortJ) +
      ((List.range M).map fun j => f (.n16A j) + f (.n16E j)).sum) =
    probe L p x w η I i r ρ₀ := by
  have eq : probe L p x w η I i r ρ₀ =
      D8.vacancy L p x w η r.pos * (D6.forecast x w L draw i : ℂ) := by
    simp only [probe,D8.atDepth,hc]
    rfl
  have j0 : dir = true → D6.shortJ x w L draw i = 0 := by
    intro h
    specialize hj h
    cases i <;> simp [D6.shortJ,D6.explicitJ] at hj ⊢
  rw [eq, ← forecast_sum L x w draw i hM]
  dsimp only
  rw [range_sum]
  have jeq : (if dir then 0 else channel L p x w η I i r .shortJ) =
      channel L p x w η I i r .shortJ := by
    split
    · rename_i h
      simp [channel,hc,j0 h]
    · rfl
  rw [jeq]
  simp only [channel,hc,Complex.ofReal_add,Complex.ofReal_sum,mul_add,mul_sum,add_assoc]

private theorem pair_sum {α : Type} (l : List ℕ) (f g : ℕ → α) (u : α → ℂ) :
    ((l.flatMap fun j => [f j,g j]).map u).sum =
      (l.map fun j => u (f j) + u (g j)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,add_assoc]

/-- Evaluate the complete D4 list. A single change survives at the
physical cap. The formula for the change may depend on the full row. -/
theorem terms_sum (hd : 2 ≤ d) (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD)
    (ht : raw.term = .static) (hi : D6.physical x w i = some (raw.pos,s))
    (hj : dir = true → i.isRight = true)
    (hg : raw.ch = .stop → gap = D5.stopGap I.base raw.pos)
    (F Z : RowD → ℂ)
    (hF : ∀ r, F r = if r.term = .z4 then (if r.rho = ρ₀ then Z r else 0)
      else D8.before L p x w η I r i) :
    ((D4.terms L x w s dir gap raw).map F).sum =
      probe L p x w η I i {raw with traj := legsEdgeCount raw} ρ₀ +
        Z {raw with traj := legsEdgeCount raw, term := .z4, rho := ρ₀} := by
  let r := {raw with traj := legsEdgeCount raw}
  let M := D4.depth x w r.pos s
  let t := Geo3.rhoN4 x.P.GS (SCB25.bareVtx x.P w) M L.Cm L.Cp x.t r.pos
  let f := channel L p x w η I i r
  obtain ⟨hp,hm,he⟩ := physical_depth L x w hd (D6.Draw.status draw) i hi
  have hcap : ρ₀ ≤ t := by
    unfold D6.cap
    rw [hp]
    exact cap_mono _ _ hm
  have z (n : ℕ) : F {r with term := .z4, rho := n} =
      if n = ρ₀ then Z {r with term := .z4, rho := n} else 0 := by rw [hF,if_pos rfl]
  have hc :
      (((if dir then [t] else List.range (t+1)).map fun k =>
        {r with term := .z4,rho := k}).map F).sum =
          Z {r with term := .z4,rho := ρ₀} := by
    rw [List.map_map]
    simp only [Function.comp_def,z]
    split
    · rename_i h
      have heq : ρ₀ = t := by unfold D6.cap; rw [hp,he (hj h)]
      simp [heq]
    · rw [range_sum,sum_ite_eq',if_pos (mem_range.mpr (Nat.lt_succ_of_le hcap))]
  have base : F r = f .static := by
    have ht' : r.term = .static := ht
    rw [hF,if_neg (by simp [ht'])]
    exact (before_eq L p x w η I i r r.term r.rho r.qry).trans (congrArg f ht')
  have b (c : CTerm) (j : ℕ) (hn : c ≠ .z4) :
      F {r with term := c, qry := j} = f c := by
    rw [hF,if_neg hn]
    exact before_eq L p x w η I i r c r.rho j
  have b' (c : CTerm) (hn : c ≠ .z4) : F {r with term := c} = f c := b c r.qry hn
  unfold D4.terms
  dsimp only
  rw [List.map_cons,List.map_append,List.sum_cons,List.sum_append,hc,← add_assoc,base]
  apply congrArg (· + _)
  cases hch : raw.ch <;> dsimp only <;> rw [← hch]
  · rw [List.map_append,List.sum_append,pair_sum]
    have he' : ((if dir then [] else [{r with term := .shortJ}]).map F).sum =
        if dir then 0 else f .shortJ := by
      split <;> simp [b' .shortJ (by decide)]
    rw [he']
    refine Eq.trans ?_ (fore_sum L p x w η I i r M dir hm hch hj)
    exact congrArg (_ + ·) (congrArg (_ + ·) (congrArg List.sum
      (List.map_congr_left fun j _ => congrArg₂ (· + ·)
        (b' (.n16A j) (by simp)) (b' (.n16E j) (by simp)))))
  · rw [List.map_map,hg hch]
    refine Eq.trans ?_ (stop_sum L p x w η I i r M hm hch)
    exact congrArg (_ + ·) (congrArg List.sum
      (List.map_congr_left fun j _ => b' (.u4E _ j) (by simp)))
  all_goals
    simp only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
    refine Eq.trans ?_ (plain_sum L p x w η I i r M hm hp
      (by change raw.ch ≠ _; simp [hch]) (by change raw.ch ≠ _; simp [hch]))
    exact congrArg (_ + ·) (congrArg₂ (· + ·) (b .u2lo _ (by decide))
      (congrArg List.sum (List.map_congr_left fun j _ => b' (.u2hi j) (by simp))))

/-- The undeformed D8 sum is exactly its value at the effective cap. -/
theorem before_terms (hd : 2 ≤ d) (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD)
    (ht : raw.term = .static) (hi : D6.physical x w i = some (raw.pos,s))
    (hj : dir = true → i.isRight = true)
    (hg : raw.ch = .stop → gap = D5.stopGap I.base raw.pos) :
    ((D4.terms L x w s dir gap raw).map fun r => D8.before L p x w η I r i).sum =
      D8.atDepth L p x w η I {raw with traj := legsEdgeCount raw} i ρ₀ none := by
  refine (terms_sum L p x w η I i hd s dir gap raw ht hi hj hg _ (fun _ => 0) ?_).trans
    (add_zero _)
  intro r
  split
  · rename_i h
    simp only [ite_self]
    exact (before_eq L p x w η I i r r.term r.rho r.qry).trans
      (by rw [h,channel_z4])
  · rfl

open D8
open private atom atom_moment from CritFPTAS.CA1V2_P7_Integral

theorem stopped_mass (a : Request x) (D : Labels x) :
    (∑ B ∈ (roots L x a).powerset, (stoppedProb L x a D B : ℂ)) = 1 := by
  have h := atom_moment (stopMean L x a D) (roots L x a) ∅ (empty_subset _)
  simp only [empty_subset,↓reduceIte,prod_empty] at h
  refine Eq.trans (sum_congr rfl fun B _ => ?_) h
  unfold stoppedProb atom
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [hi,stopMean,SCShort.thTail]

open Classical in
def meanChange (a : Request x) (D : Labels x) (v : ℂ) : ℂ :=
  if possible L x a then
    ∑ B ∈ (roots L x a).powerset, (stoppedProb L x a D B : ℂ) * D8.change L p x η a B v
  else 0

open Classical in
def lawProbe (a : Request x) (D : Labels x) (v : ℂ) : ℂ :=
  let f := D8.atDepth L p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho
  ∑ B ∈ (roots L x a).powerset,
    (stoppedProb L x a D B : ℂ) *
      f (if possible L x a then some (stopped L x a B, v) else none)

/-- Put back the reference probe after a joint inversion of the read
and Fourier variables. Even the Taylor remainder is included. -/
theorem lawProbe_eq (a : Request x) (D : Labels x) (v : ℂ) :
    lawProbe L p x η a D v =
      D8.atDepth L p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none +
        meanChange L p x η a D v := by
  classical
  by_cases h : possible L x a
  · simp only [lawProbe,meanChange,if_pos h,D8.change,mul_sub,sum_sub_distrib,
      ← sum_mul,stopped_mass,one_mul,add_sub_cancel]
  · simp only [lawProbe,meanChange,if_neg h,← sum_mul,stopped_mass,one_mul,add_zero]

/-- Trial-averaged summand of the row without the slot multiplier.
The lifted record is allowed to retain all incidence metadata. -/
def lawRow (q : D4.Inc d) (D : Labels x) (v : ℂ) : ℂ :=
  if q.1.term = .z4 then
    if q.1.rho = ρ₀ then meanChange L p x η ⟨w,I,q,i⟩ D v else 0
  else D8.before L p x w η I q.1 i

/-- Exact signed recombination at fixed layout, role, cap and endpoint.
The change law can use the actual emission set of its own read. -/
theorem recombine_terms (hd : 2 ≤ d) (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD)
    (ht : raw.term = .static) (hi : D6.physical x w i = some (raw.pos,s))
    (hj : dir = true → i.isRight = true)
    (hg : raw.ch = .stop → gap = D5.stopGap I.base raw.pos)
    (q : RowD → D4.Inc d) (hq : ∀ r, (q r).1 = r) (D : RowD → Labels x) (v : ℂ) :
    let z := {raw with traj := legsEdgeCount raw, term := .z4, rho := ρ₀}
    ((D4.terms L x w s dir gap raw).map fun r =>
      lawRow L p x w η I i (q r) (D r) v).sum =
        lawProbe L p x η ⟨w,I,q z,i⟩ (D z) v := by
  let r := {raw with traj := legsEdgeCount raw}
  dsimp only
  rw [lawProbe_eq]
  refine (terms_sum L p x w η I i hd s dir gap raw ht hi hj hg _
    (fun r => meanChange L p x η ⟨w,I,q r,i⟩ (D r) v) ?_).trans ?_
  · intro t
    simp only [lawRow,hq]
  · apply congrArg (· + _)
    dsimp only
    rw [hq]
    exact (probe_eq L p x w η I i r .z4 ρ₀ r.qry ρ₀ none).symm

end Evaluation

section SignedEndpoint
open D8 SC.KID

variable (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t)
local notation "ρ₀" => (D6.cap x w L (D6.actual x w L
    (D6.Draw.status (D6.observed x L p (Prod.fst η)))) i)

private theorem endpoint_sum {α : Type} (r : RowD) (S : Finset α) (W : α → ℂ)
    (f : α → Option ℕ → ℂ) :
    ∑ j ∈ S, W j * endpoint x w r (f j) =
      endpoint x w r (fun g => ∑ j ∈ S, W j * f j g) := by
  cases h : r.alt with
  | none => simp [endpoint,h]
  | some z =>
    obtain ⟨n,b⟩ := z
    cases b <;> cases hs : successor x w r <;>
      simp [endpoint,h,hs,mul_sub,sum_sub_distrib]

private theorem endpoint_filter (r : RowD) (b : Prop) [Decidable b] (f : Option ℕ → ℂ) :
    (if b then endpoint x w r f else 0) =
      endpoint x w r (fun g => if b then f g else 0) := by
  by_cases hb : b
  · simp [hb]
  cases ha : r.alt <;> simp [hb,endpoint,ha]

/-- One output with its actual successor gap fixed. -/
def atGap (r : RowD) (e : Deform d) (g : Option ℕ) : ℂ :=
  let K := D6.Grid L p x
  let T := slot x w i ρ₀
  let pins := terminals x K T e
  let pm := status L p x w η i
  ∑ z ∈ SC.Proj.nodes (layout x K T e),
    if arm x T z = some (D4.mainLeg r) then
      output L p x η r T pins z pm
        (heat x K T e pins (D6.observed x L p η.1).spin g z)
    else 0

private theorem atDepth_endpoint (r : RowD) (e : Deform d) (hs : D4.short r = true) :
    atDepth L p x w η I r i ρ₀ e =
      endpoint x w r (atGap L p x w η i r e) := by
  let K := D6.Grid L p x
  let T := slot x w i ρ₀
  let pins := terminals x K T e
  let pm := status L p x w η i
  let F := fun z g => output L p x η r T pins z pm
        (heat x K T e pins (D6.observed x L p η.1).spin g z)
  have h := endpoint_sum x w r (SC.Proj.nodes (layout x K T e)) (fun _ => 1)
    (fun z g => if arm x T z = some (D4.mainLeg r) then F z g else 0)
  simp only [one_mul,← endpoint_filter] at h
  refine Eq.trans ?_ h
  cases hc : r.ch <;> simp only [D4.short,hc] at hs
  all_goals first | contradiction | (simp only [atDepth,hc]; rfl)

def activeRow (r : RowD) : RowD :=
  {r with term := .z4, traj := legsEdgeCount r, rho := ρ₀}

def dirReq (wd : ℕ) (r : RowD) : Request x :=
  ⟨w,I,D4.annotate wd none (activeRow L p x w η i r),i⟩

open Classical in
def gapProbe (wd : ℕ) (r : RowD) (D : Labels x) (v : ℂ) (g : Option ℕ) : ℂ :=
  let a := dirReq L p x w η I i wd r
  ∑ B ∈ (roots L x a).powerset, (stoppedProb L x a D B : ℂ) *
    atGap L p x w η i r (if possible L x a then some (stopped L x a B, v) else none) g

private theorem law_endpoint (wd : ℕ) (r : RowD) (hs : D4.short r = true)
    (D : Labels x) (v : ℂ) :
    lawProbe L p x η (dirReq L p x w η I i wd r) D v =
      endpoint x w r (gapProbe L p x w η I i wd r D v) := by
  classical
  let a := dirReq L p x w η I i wd r
  let W := fun B => (stoppedProb L x a D B : ℂ)
  let e := fun B => if possible L x a then some (stopped L x a B, v) else none
  refine Eq.trans ?_ (endpoint_sum x w r (roots L x a).powerset W
    (fun B => atGap L p x w η i r (e B)))
  refine sum_congr rfl fun B _ => congrArg (_ * ·) ?_
  refine Eq.trans ?_ (atDepth_endpoint L p x w η I i r (e B) hs)
  cases r with | mk a ch => cases ch <;> rfl

private theorem alternative_form (r q : RowD)
    (hq : q ∈ D4.alternatives x.t true r) : ∃ a, q = {r with alt := a} := by
  rcases List.mem_cons.mp hq with hq|hq
  · exact ⟨r.alt,hq⟩
  split at hq
  · obtain ⟨h,_,hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp hq with hq|hq
    · exact ⟨some (h,true),hq⟩
    · exact ⟨some (h,false),List.mem_singleton.mp hq⟩
  · contradiction

private theorem gap_alt (wd : ℕ) (r : RowD) (a : Option (ℕ × Bool)) (D : Labels x) (v : ℂ) :
    gapProbe L p x w η I i wd {r with alt := a} D v =
      gapProbe L p x w η I i wd r D v := by
  cases r with | mk a ch => cases ch <;> rfl

/-- B22 after summing the actual correction menus. The two alternative
signs share one threshold law. Both forbidden windows test the same
mark set, which may include permanent sites without a paid wall. -/
theorem recombine_alternatives (hd : 2 ≤ d) (s : Fin d) (wd : ℕ) (r : RowD)
    (ht : r.term = .static) (hr : r.alt = none) (hs : D4.short r = true)
    (hi : D6.physical x w i = some (r.pos,s)) (hj : i.isRight = true)
    (M : Finset ℕ) (D : Labels x) (v : ℂ) :
    let K := gapProbe L p x w η I i wd r D v
    (((D4.alternatives x.t true r).flatMap (D4.terms L x w s true 0)).map
      fun t => if Disjoint M t.forbWin then
        lawRow L p x w η I i (D4.annotate wd none t) D v else 0).sum =
      if successor x w r then
        kAtFirstMark r.pos (x.t-r.pos) M (fun h => K (some h)) (K none)
      else K none := by
  dsimp only
  rw [SCGen.sum_map_flatMap,← endpoints x w r hr hs M]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  obtain ⟨a,rfl⟩ := alternative_form x r q hq
  let t := {r with alt := a}
  have hst : D4.short t = true := hs
  have hn : t.ch ≠ .stop := by
    intro he
    simp [D4.short,he] at hst
  let f (u : RowD) := lawRow L p x w η I i (D4.annotate wd none u) D v
  have hw : ∀ u ∈ D4.terms L x w s true 0 t, u.forbWin = t.forbWin := by
    intro u hu
    unfold D4.terms at hu
    cases hc : t.ch <;> simp only [hc,List.mem_cons,List.mem_append,List.mem_map,
        List.mem_flatMap,List.not_mem_nil,or_false,false_or,↓reduceIte] at hu
    · rcases hu with rfl | ⟨j,_,rfl|rfl⟩ | ⟨j,_,rfl⟩ <;> rfl
    · rcases hu with rfl | ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ <;> rfl
    all_goals rcases hu with rfl | (rfl|⟨j,_,rfl⟩) | ⟨j,_,rfl⟩ <;> rfl
  have hm : ((D4.terms L x w s true 0 t).map fun u =>
        if Disjoint M u.forbWin then f u else 0).sum =
      if Disjoint M t.forbWin then ((D4.terms L x w s true 0 t).map f).sum else 0 := by
    by_cases hh : Disjoint M t.forbWin
    · rw [if_pos hh]
      refine congrArg List.sum (List.map_congr_left fun u hu => if_pos ?_)
      rwa [hw u hu]
    · rw [if_neg hh]
      exact List.sum_eq_zero fun y hy => by
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
        simp only [hw u hu,if_neg hh]
  refine hm.trans ?_
  have he : ((D4.terms L x w s true 0 t).map f).sum =
      lawProbe L p x η (dirReq L p x w η I i wd t) D v :=
    recombine_terms L p x w η I i hd s true 0 t ht hi (fun _ => hj)
      (fun hc => False.elim (hn hc)) (D4.annotate wd none) (fun _ => rfl) (fun _ => D) v
  rw [he,law_endpoint L p x w η I i wd t hst,gap_alt]

end SignedEndpoint

end CritFPTAS.CA1V2J.P7
