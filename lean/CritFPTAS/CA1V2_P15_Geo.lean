import CritFPTAS.CA1V2_P15_Cuts
import CritFPTAS.CA1V2_P15_Window
import CritFPTAS.SCArmsN_geo_cnt

/-!
# CA-1 v2, P15. Slab radii and counts at the D0 parameters

Adapt the active-label counts of ConcreteCA1S2RowsGeom and Count to
D0's particular comparison and radius. Regular labels include the
additional nearby centers, including those off the path.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15.Geo
open Finset ConcreteD ConcreteD4 SCLevels SCLevelsN1518 CA2 AH ReadoutAsm SC.Phi
open SCCutsPre (V0c dyScale)
open SCCutsPre.N.p15_large_aux
open scoped Classical
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}

def radius (D : DirectedProblem V d) (x : V) := SCTransport.rIdx d (V0c D.GS d x)

/-- Uniform local bounds for the dyadic scales, levels.md:201. -/
structure RadOK (D : DirectedProblem V d) (C : ℝ) (L N : ℕ) : Prop where
  nbr : ∀ x y, D.GS.Adj x y → V0c D.GS d x ≤ C * V0c D.GS d y
  step : ∀ x y, D.GS.Adj x y → radius D x ≤ radius D y + L
  tree : ∀ x R, N ≤ R → R ≤ radius D x →
    (D.GS.induce (SC.Phi.Geo3.ballLv D.GS x ⌊(1 / 20 : ℝ) * R⌋₊)).IsAcyclic


theorem radii (hd : 2 ≤ d) (D : DirectedProblem V d) :
    RadOK D (D0.comparison hd).choose (D0.neighbourGap hd) (D0.firstTest hd) := by
  let C := (D0.comparison hd).choose
  have hc : 1 ≤ C := (D0.comparison hd).choose_spec.1
  have hb := (D0.comparison hd).choose_spec.2
  have hch := (SCCutsPre.p4_charge hd).choose_spec.2
  have h4 := (SCCutsPre.p4 hd).choose_spec.choose_spec.2
  have hn : (SCCutsPre.p4 hd).choose_spec.choose + 20 ≤ D0.firstTest hd :=
    le_max_of_le_right (le_max_left _ _)
  obtain ⟨hh, hg, _⟩ := hch V D.GS D.GS_degree_le
  obtain ⟨hb0, _, _, _, hadj⟩ := hb V D.GS D.GS_degree_le _ hh hg
  have hv := SCCutsPre.V0c_pos hd V D.GS D.GS_degree_le
  refine ⟨hadj, ?_, ?_⟩
  · intro x y hxy
    have h := rIdx_le_of_mul_le hd hc (hv y) (hv x) (hb0 x).2 (k := 1)
      (by rw [pow_one]; exact hadj y x hxy.symm)
    change SCTransport.rIdx d (V0c D.GS d x) ≤ SCTransport.rIdx d (V0c D.GS d y) + (⌈Real.logb (d : ℝ) C⌉₊ + 1)
    exact_mod_cast (show (SCTransport.rIdx d (V0c D.GS d x) : ℝ) ≤
      SCTransport.rIdx d (V0c D.GS d y) + ((⌈Real.logb d C⌉₊ : ℝ) + 1) by
        push_cast at h; linarith [Nat.le_ceil (Real.logb d C)])
  · intro x R hR hr
    have hpow : V0c D.GS d x ≤ ((d : ℝ)⁻¹) ^ (R - 1) := by
      have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have hs := SCCutsPre.N.rIdx_upper hd (hv x) (hb0 x).2
      change R ≤ SCTransport.rIdx d (V0c D.GS d x) at hr
      refine hs.trans ?_
      calc
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ R := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1.le) hr) (by positivity)
        _ = _ := by
          conv_lhs => rhs; rw [show R = R - 1 + 1 by omega, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    have hfull := (h4 V D.GS D.GS_degree_le).2.2 x (R - 1) (by omega) hpow
    apply SCLevels.N.fullBall_acyclic x _ hfull.2
    have hf := Nat.floor_le (show 0 ≤ (1 / 20 : ℝ) * R by positivity)
    have : 20 * ⌊(1 / 20 : ℝ) * R⌋₊ ≤ R := by
      exact_mod_cast (show (20 : ℝ) * ⌊(1 / 20 : ℝ) * R⌋₊ ≤ R by linarith)
    omega

variable (D : DirectedProblem V d) {C : ℝ} {L N : ℕ}

private theorem change_along (hr : RadOK D C L N) (x y : V) (p : D.GS.Walk x y) :
    radius D x ≤ radius D y + L * p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one]
    have := hr.step a b hab
    omega

private theorem close_radii (hr : RadOK D C L N) (x y : V) (n : ℕ)
    (hxy : D.GS.edist x y ≤ (n : ℕ∞)) :
    radius D x ≤ radius D y + L * n ∧ radius D y ≤ radius D x + L * n := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hxy)
  have hlen : p.length ≤ n := by
    exact_mod_cast (show (p.length : ℕ∞) ≤ (n : ℕ∞) by rw [hp]; exact hxy)
  exact ⟨(change_along D hr x y p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _),
    (change_along D hr y x p.reverse).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by simpa using hlen)) _)⟩

/-- At an enlarged-ball intersection the dyadic slab is comparable to the local radius, levels.md:201. -/
theorem overlap (hr : RadOK D C L N) (l k B : ℕ) (hl : 1 ≤ l)
    (hb : 2 * (L * k) + 2 ≤ B) (z : V) (T : Finset ℕ)
    (h : ∀ R ∈ T, ∃ x : V, R = dyScale (radius D x) ∧ B * l ≤ R ∧
      D.GS.edist x z ≤ ((k * l : ℕ) : ℕ∞)) : T.card ≤ 7 := by
  let S := T.image (Nat.log 2)
  have hpow : ∀ R ∈ T, 2 ^ Nat.log 2 R = R := by
    intro R hR
    obtain ⟨x, rfl, _⟩ := h R hR
    simp [dyScale, Nat.log_pow]
  have he : S.card = T.card := card_image_of_injOn (by
    intro x hx y hy hxy
    change Nat.log 2 x = Nat.log 2 y at hxy
    exact (hpow x hx).symm.trans ((congrArg (fun n : ℕ => (2 : ℕ) ^ n) hxy).trans (hpow y hy)))
  rw [← he]
  have h7 : (7 : ℕ) = ⌈(3 : ℝ) / (1 / 2)⌉₊ + 1 := by norm_num
  rw [h7]
  apply scale_overlap_card (rbar := (radius D z : ℝ)) (by norm_num)
  intro j hj
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hj
  obtain ⟨x, heq, hlarge, hdist⟩ := h R hR
  have hcap : 2 * (L * (k * l)) + 2 ≤ R := by
    have hle := (Nat.mul_le_mul_right l hb).trans hlarge
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc L] at hle
    omega
  have hu := lt_two_mul_dyScale (radius D x)
  rw [← heq] at hu
  have hx : 1 ≤ radius D x := by
    by_contra! hno
    have : R = 1 := by rw [heq, show radius D x = 0 by omega]; rfl
    omega
  have hlo : R ≤ radius D x := heq.le.trans (dyScale_le_self hx)
  obtain ⟨h₁, h₂⟩ := close_radii D hr x z _ hdist
  have ha : R ≤ 2 * radius D z := by omega
  have hc : radius D z ≤ 3 * R := by omega
  have hp : (2 : ℝ) ^ Nat.log 2 R = R := by exact_mod_cast hpow R hR
  rw [hp]
  constructor
  · have : (R : ℝ) ≤ 2 * radius D z := by exact_mod_cast ha
    linarith
  · exact_mod_cast hc


section
abbrev Active {co nR : ℕ} (rp : RowRep V d t co nR) (m o l : ℕ) :=
  {x : {i // i ∈ winLongRows rp m o} × Fin 3 // l < rp.F.R x.1.1}

def slabAt (D : DirectedProblem V d) (P : LabGeom) (l : ℕ) (x : V) : ℕ :=
  if dyScale (radius D x) < P.Cstar * l then l else dyScale (radius D x)

variable (D : DirectedProblem V d) (w : Word d t) (rc : RowCst)
    (rp : RowRep V d t rc.co rc.nR) {m o l : ℕ}

/-- Pivot of a candidate change, levels.md:195. -/
def pivot (α : Active rp m o l) := bbOf D w (rp.F.pos α.1.1.1)

omit [Fintype V] [DecidableEq V] in
theorem active_mem (α : Active rp m o l) : α.1.1.1 ∈ rowsL rp :=
  (mem_filter.mp α.1.1.2).1

/-- A simple backbone has at most three times the row multiplicity at each pivot. -/
theorem pivot_card (hw : (D.bareRun w).isSome) (h : RepOK (P := D) rc w rp)
    (T : Finset (Active rp m o l)) (x : V) :
    (T.filter (fun α => pivot D w rc rp α = x)).card ≤ ⌈3 * rc.mult⌉₊ := by
  let U := T.filter (fun α => pivot D w rc rp α = x)
  by_cases he : U.Nonempty
  case neg => change U.card ≤ _; simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨a, ha⟩ := he
  let p := rp.F.pos a.1.1.1
  let I := (rowsL rp).filter (fun i => i.len = m ∧ i.off = o)
  let J := I.filter (fun i => rp.F.pos i = p)
  have hj : (J.card : ℝ) ≤ rc.mult := by
    calc
      _ = ∑ i ∈ I, Probe3LEVELS.ind (rp.F.pos i = p) := by
        unfold J Probe3LEVELS.ind
        rw [natCast_card_filter]
        exact sum_congr rfl fun i _ => by by_cases hi : rp.F.pos i = p <;> simp [hi]
      _ ≤ _ := h.2.2.1 m o p
  have hu : U.card ≤ (J ×ˢ (univ : Finset (Fin 3))).card := by
    refine card_le_card_of_injOn (fun α => (α.1.1.1, α.1.2)) ?_ ?_
    · intro b hb
      have hpos : rp.F.pos b.1.1.1 = p :=
        (bbOf_isBackbone D w hw).2 _ _ (h.1 _ (active_mem rc rp b)).pos_le
          (h.1 _ (active_mem rc rp a)).pos_le ((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm)
      obtain ⟨hi, hlen, hoff, _⟩ := mem_filter.mp b.1.1.2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hlen, hoff⟩, hpos⟩, mem_univ _⟩
    · intro b _ c _ hbc
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hbc
      exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
  have hu' : U.card ≤ J.card * 3 := by simpa using hu
  exact hu'.trans (by
    exact_mod_cast (show (J.card : ℝ) * 3 ≤ ⌈3 * rc.mult⌉₊ by
      linarith [Nat.le_ceil (3 * rc.mult)]))

/-- A center can be reached only via an adjacent pivot, levels.md:195–196. -/
theorem center_card (hw : (D.bareRun w).isSome) (h : RepOK (P := D) rc w rp)
    (T : Finset (Active rp m o l)) (x : V)
    (hx : ∀ α ∈ T, rp.F.x α.1.1.1 = x) :
    T.card ≤ (d + 1) * ⌈3 * rc.mult⌉₊ := by
  have hmaps : ∀ α ∈ T, pivot D w rc rp α ∈ D.GS.neighborFinset x := by
    intro α hα
    rw [← hx α hα, SimpleGraph.mem_neighborFinset]
    exact (h.1 _ (active_mem rc rp α)).adj.symm
  calc
    _ = ∑ _a ∈ T, (1 : ℕ) := by simp
    _ ≤ ∑ _y ∈ D.GS.neighborFinset x, ⌈3 * rc.mult⌉₊ := by
      rw [← sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))]
      exact sum_le_sum fun y _ => by simpa using pivot_card D w rc rp hw h T y
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (D.GS_degree_le x)

/-- Charge once per pivot vertex, cf. SCLevelsN_n3_sum.lean:83–138. -/
theorem pivot_sum (hd : 2 ≤ d) (hw : (D.bareRun w).isSome) (h : RepOK (P := D) rc w rp)
    (T : Finset (Active rp m o l)) :
    ∑ α ∈ T, V0c D.GS d (pivot D w rc rp α) ≤
      (⌈3 * rc.mult⌉₊ : ℝ) * zN5 D.GS d (bbList (bbOf D w) t) := by
  let s := bbList (bbOf D w) t
  have hmaps : ∀ α ∈ T, pivot D w rc rp α ∈ s.toFinset := by
    intro α _
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le
      (h.1 _ (active_mem rc rp α)).pos_le), rfl⟩
  calc
    _ ≤ (⌈3 * rc.mult⌉₊ : ℝ) * ∑ x ∈ s.toFinset, V0c D.GS d x := by
      rw [← sum_fiberwise_of_maps_to hmaps (fun α => V0c D.GS d (pivot D w rc rp α)), mul_sum]
      refine sum_le_sum fun x _ => ?_
      calc
        _ = ∑ _a ∈ T.filter (fun α => pivot D w rc rp α = x), V0c D.GS d x := by
          exact sum_congr rfl fun α hα => congrArg _ (mem_filter.mp hα).2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast pivot_card D w rc rp hw h T x)
            (SCCutsPre.V0c_pos hd V D.GS D.GS_degree_le x).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (zero_le_one.trans (SCCutsPre.N.p5_aux.pcN1a_ge_one D.GS d s))) (by positivity)

/-- A single label costs at least the inverse exponential of its slab, levels.md:198–199. -/
theorem slab_charge (hd : 2 ≤ d) (P : LabGeom) (hP : 1 ≤ P.Cstar) (x : V) {R : ℕ}
    (hs : slabAt D P l x = R) :
    1 ≤ Real.exp ((2 * P.Cstar * Real.log d) * R) * V0c D.GS d x := by
  have hr : radius D x ≤ 2 * P.Cstar * R := by
    have he := SCCutsPre.N.p15_large_aux.lt_two_mul_dyScale (radius D x)
    unfold slabAt at hs
    split at hs
    · subst R; rw [Nat.mul_assoc]; omega
    · subst R; rw [Nat.mul_assoc]
      exact he.le.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hP))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have ha : ((d : ℝ)⁻¹) ^ radius D x ≤ V0c D.GS d x :=
    SCCutsPre.inv_pow_rIdx_le hd (SCCutsPre.V0c_pos hd V D.GS D.GS_degree_le x)
  rw [inv_pow] at ha
  have hb : (d : ℝ) ^ radius D x ≤ Real.exp ((2 * P.Cstar * Real.log d) * R) := by
    apply (pow_le_pow_right₀ hd1 hr).trans
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd0]
    push_cast
    exact le_of_eq (congrArg Real.exp (by ring))
  rw [mul_comm, ← inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact (inv_anti₀ (by positivity) hb).trans ha


/-- Candidate count for any subset of the slab, levels.md:153, 198. -/
theorem slab_count (hd : 2 ≤ d) (hw : (D.bareRun w).isSome) (h : RepOK (P := D) rc w rp)
    (P : LabGeom) (hP : 1 ≤ P.Cstar) {C : ℝ} {L N : ℕ} (hc : 1 ≤ C)
    (hr : RadOK D C L N) (T : Finset (Active rp m o l)) (R : ℕ)
    (hs : ∀ α ∈ T, slabAt D P l (rp.F.x α.1.1.1) = R) :
    (T.card : ℝ) ≤ C * (⌈3 * rc.mult⌉₊ : ℝ) * Real.exp ((2 * P.Cstar * Real.log d) * R) *
      zN5 D.GS d (bbList (bbOf D w) t) := by
  let E := Real.exp ((2 * P.Cstar * Real.log d) * R)
  have he : 0 ≤ E := (Real.exp_pos _).le
  calc
    _ = ∑ _a ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ T, E * C * V0c D.GS d (pivot D w rc rp a) := by
      refine sum_le_sum fun a ha => ?_
      rw [mul_assoc]
      exact (slab_charge D hd P hP _ (hs a ha)).trans
        (mul_le_mul_of_nonneg_left (hr.nbr _ _ (h.1 _ (active_mem rc rp a)).adj.symm) he)
    _ = E * C * ∑ a ∈ T, V0c D.GS d (pivot D w rc rp a) := by rw [mul_sum]
    _ ≤ E * C * ((⌈3 * rc.mult⌉₊ : ℝ) * zN5 D.GS d (bbList (bbOf D w) t)) :=
      mul_le_mul_of_nonneg_left (pivot_sum D w rc rp hd hw h T)
        (mul_nonneg he (zero_le_one.trans hc))
    _ = _ := by unfold E; ring

end


/-- An upper bound using the fibers of an address map. -/
theorem by_fibers {A B : Type} [DecidableEq B] (s : Finset A) (t : Finset B) (f : A → B)
    (hf : ∀ a ∈ s, f a ∈ t) {k : ℕ} (hk : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ k) :
    s.card ≤ t.card * k := by
  calc
    _ = ∑ _a ∈ s, (1:ℕ) := by simp
    _ ≤ ∑ _b ∈ t, k := by
      rw [← sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))]
      exact sum_le_sum fun b hb => by simpa using hk b hb
    _ = _ := by simp

section Regular
open SCArms.N
variable (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)

def origin (R : ℕ) : Finset x.V :=
  (bbList (bbOf x.P w) x.t).toFinset.filter fun v =>
    ∃ u, x.P.GS.Adj v u ∧ dyScale (D6.originalDepth x u) = R

def reach (R : ℕ) : Finset x.V :=
  (origin x w R).biUnion fun v => (x.P.GS.neighborFinset v).biUnion fun u => geo_cnt_ball x.P.GS u R

include hd in
theorem reach_card (R : ℕ) :
    (reach x w R).card ≤ (origin x w R).card * ((d+1) * (3 * d^R)) := by
  unfold reach
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (x.P.GS_degree_le v))
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun u _ => geo_cnt_ball_card hd x.P.GS_degree_le u R

include hd in
theorem origin_card (R : ℕ) :
    ((origin x w R).card : ℝ) ≤ ((d : ℝ) ^ (2*R)) * (D0.comparison hd).choose *
      zN5 x.P.GS d (bbList (bbOf x.P w) x.t) := by
  let C := (D0.comparison hd).choose
  have hc : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  let path := bbList (bbOf x.P w) x.t
  have hz : ∑ v ∈ origin x w R, V0c x.P.GS d v ≤ zN5 x.P.GS d path := by
    apply le_add_of_nonneg_of_le
      (zero_le_one.trans (SCCutsPre.N.p5_aux.pcN1a_ge_one x.P.GS d path))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => V0c_nonneg x.P.GS hd x.P.GS_degree_le _)
  change _ ≤ (d : ℝ) ^ (2*R) * C * _
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_sum]
  conv_lhs => rw [← mul_one ((origin x w R).card : ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hv
  obtain ⟨u,hadj,hR⟩ := (mem_filter.mp hv).2
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((radii hd x.P).nbr u v hadj.symm) (by positivity))
  have hlow := SCCutsPre.N.cut_ext_aux.inv_pow_rIdx_le hd
    (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u)
  have hr := lt_two_mul_dyScale (D6.originalDepth x u)
  rw [hR] at hr
  rw [inv_pow] at hlow
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  rw [mul_comm,← inv_le_iff_one_le_mul₀ (by positivity : 0 < (d : ℝ) ^ (2*R))]
  exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hd' hr.le)).trans hlow

theorem cost (R : ℕ) (hR : 20 ≤ R) :
    ((d : ℝ) ^ (2*R)) * (((d+1)*(3*d^R) * ((d+1) * D0.labMult d) : ℕ) : ℝ) ≤
      Real.exp ((D0.geometry hd).bcnt * R) * (D0.labMult d : ℝ) := by
  have hb : 2 ≤ D0.slabBound hd := by unfold D0.slabBound; omega
  have hd0 : (0:ℝ) < d := by positivity
  have hpow : Real.exp ((D0.geometry hd).bcnt * R) = (d : ℝ) ^ (2 * D0.slabBound hd * R) := by
    change Real.exp (2 * (D0.slabBound hd : ℝ) * Real.log d * R) = _
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hd0]
    push_cast
    congr 1
    ring
  have ha : d+1 ≤ d^2 := by nlinarith
  have hc : 3 ≤ d^2 := by nlinarith
  have hh : d^(2*R) * ((d+1)*(3*d^R) * ((d+1) * D0.labMult d)) ≤
      d^(2 * D0.slabBound hd * R) * D0.labMult d := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hc)) (Nat.mul_le_mul_right _ ha)))
    rw [← Nat.mul_assoc _ (d^2),← Nat.mul_assoc _ _ (D0.labMult d)]
    apply Nat.mul_le_mul_right
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    have := Nat.mul_le_mul_right R hb
    rw [Nat.mul_assoc 2]
    omega
  rw [hpow]
  exact_mod_cast hh

end Regular
end CritFPTAS.CA1V2J.P15.Geo
end
