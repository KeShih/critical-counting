import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows
import CritFPTAS.CA1V2_P22K_A2_1_cx_Signs

/-!
# P22K B1. Attaching windows and positive witnesses to a connected set

A cap can have radius much larger than the extent of its issuing part.
Only one path to a positive witness must be traversed for each first-hit
test. At a star the whole ball is small. The two estimates allow a
separate cover of the support and the declaration vertices.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open ConcreteC (vEnc)
open scoped Classical
open private SCLevelsN1518.N.isConn_toFinset_of_isChain
  SCLevelsN1518.N.reachable_induce_mono from CritFPTAS.SCLevelsN1518N_n11_piece_tour
open private B1.CX.boundary_le from CritFPTAS.CA1V2_P22K_B1_cx_Levels
open private B1.CX.row_size from CritFPTAS.CA1V2_P22K_B1_cx
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B U U' : Finset V}
  {z : V} {P Q : V → Prop} {k n : ℕ}

def Attached (G : SimpleGraph V) (B U : Finset V) (z : V) : Prop :=
  ∃ S ⊆ U, isConn G S ∧ z ∈ S ∧ ∃ v ∈ B, v ∈ S

omit [DecidableEq V] in
theorem Attached.mono (h : Attached G B U z) (hs : U ⊆ U') : Attached G B U' z := by
  obtain ⟨S,hS,ha⟩ := h
  exact ⟨S,hS.trans hs,ha⟩

theorem enlarge [Fintype V] (h : isConn G B) (hp : ∀ z, P z → Attached G B U z) :
    ∃ S ⊆ B ∪ U, isConn G S ∧ B ⊆ S ∧ ∀ z, P z → z ∈ S := by
  obtain ⟨v,hv⟩ := h.1
  have hv' : v ∈ B ∪ U := mem_union_left _ hv
  have hb : B ⊆ compOf G (B ∪ U) v := by
    intro u hu
    exact (mem_compOf_iff hv').mpr ⟨mem_union_left _ hu,
      SCLevelsN1518.N.reachable_induce_mono subset_union_left hv hu (h.2 v hv u hu)⟩
  refine ⟨_,compOf_subset _ _ _,isConn_compOf hv',hb,?_⟩
  intro z hz
  obtain ⟨S,hs,hc,hzS,u,hu,huS⟩ := hp z hz
  have hsu : S ⊆ B ∪ U := hs.trans subset_union_right
  have hu' := ((mem_compOf_iff hv').mp (hb hu)).2
  exact (mem_compOf_iff hv').mpr ⟨hsu hzS,hu'.trans
    (SCLevelsN1518.N.reachable_induce_mono hsu huS hzS (hc.2 u huS z hzS))⟩

def Grow (G : SimpleGraph V) (B : Finset V) (P : V → Prop) (n : ℕ) :=
  ∃ U : Finset V, U.card ≤ n ∧ ∀ z, P z → Attached G B U z

omit [DecidableEq V] in
theorem Grow.mono (h : Grow G B P k) (hp : ∀ z, Q z → P z) (hk : k ≤ n) : Grow G B Q n := by
  obtain ⟨U,hu,hp'⟩ := h
  exact ⟨U,hu.trans hk,fun z hz => hp' z (hp z hz)⟩

theorem Grow.union (h : Grow G B P k) (h' : Grow G B Q n) :
    Grow G B (fun z => P z ∨ Q z) (k+n) := by
  obtain ⟨U,hu,hp⟩ := h
  obtain ⟨U',hu',hq⟩ := h'
  exact ⟨_,(card_union_le U U').trans (Nat.add_le_add hu hu'),fun z hz =>
    hz.elim (fun hh => (hp z hh).mono subset_union_left)
      (fun hh => (hq z hh).mono subset_union_right)⟩

theorem grow_list {α : Type} (l : List α) (P : α → V → Prop) (f : α → ℕ)
    (h : ∀ a ∈ l, Grow G B (P a) (f a)) :
    Grow G B (fun z => ∃ a ∈ l, P a z) (l.map f).sum := by
  induction l with
  | nil => exact ⟨∅,le_rfl,by simp⟩
  | cons a l ih =>
    refine ((h a List.mem_cons_self).union
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))).mono ?_ le_rfl
    rintro z ⟨b,hb,hz⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Or.inl hz
    · exact Or.inr ⟨_,hb,hz⟩

theorem grow_set (l : Finset ℕ) (P : ℕ → V → Prop) (n : ℕ)
    (h : ∀ a ∈ l, Grow G B (P a) n) :
    Grow G B (fun z => ∃ a ∈ l, P a z) (l.card * n) := by
  have hh := grow_list l.toList P (fun _ => n) fun a ha => h a (mem_toList.mp ha)
  simpa using hh

end

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t} {q : D4.Inc d} {B : Finset x.V} {i : ℕ}

private theorem grow_tube (hw : x.P.live w) (hi : i ≤ x.t) (hb : D6.vertex x w i ∈ B)
    (n k : ℕ) :
    Grow x.P.GS B (fun z => ∃ j ∈ D11.band x.t i n, z ∈ x.P.gsBall k (D6.vertex x w j))
      ((2*n+1)*(d+2)^k) := by
  have hm : i ∈ D11.band x.t i n := mem_Icc.mpr ⟨Nat.sub_le _ _,le_min hi (Nat.le_add_right _ _)⟩
  have hc := A2.CX.tube_conn hw k ((mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2) (min_le_left _ _)
  refine ⟨_,(A2.CX.tube_card x w (i-n) (min x.t (i+n)) k).trans
    (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro z hz
  exact ⟨_,Finset.Subset.refl _,hc,mem_biUnion.mpr hz,_,hb,mem_biUnion.mpr ⟨i,hm,x.P.mem_gsBall_self _ _⟩⟩

private theorem grow_hit {k : ℕ} {U : Finset x.V} (hb : D6.vertex x w i ∈ B)
    (hu : U ⊆ x.P.gsBall k (D6.vertex x w i)) :
    Grow x.P.GS B (fun z => z ∈ D11.firstPresent x w U) (k+1) := by
  let l := (U ∩ D11.path x w).toList.mergeSort (fun u v => decide (vEnc u ≤ vEnc v))
  cases he : l.head? with
  | none =>
    refine ⟨∅,Nat.zero_le _,fun z hz => ?_⟩
    change z ∈ l.head?.toFinset at hz
    simp [he] at hz
  | some z =>
    have hm := List.mem_of_mem_head? he
    unfold l at hm
    rw [List.mem_mergeSort,mem_toList] at hm
    obtain ⟨a,ha⟩ := (x.P.mem_gsBall_iff _ _ _).mp (hu (mem_inter.mp hm).1)
    refine ⟨a.support.toFinset,(List.toFinset_card_le _).trans (by rw [a.length_support]; omega),?_⟩
    intro v hv
    change v ∈ l.head?.toFinset at hv
    have heq : v = z := by simpa [he] using hv
    subst v
    exact ⟨_,Finset.Subset.refl _,SCLevelsN1518.N.isConn_toFinset_of_isChain _ _
      a.support_ne_nil a.isChain_adj_support,List.mem_toFinset.mpr a.end_mem_support,
      _,hb,List.mem_toFinset.mpr a.start_mem_support⟩

private theorem row_hit (hb : D6.vertex x w q.1.pos ∈ B)
    {a : D11.Claim x.V} (ha : a ∈ D11.rowClaims L x w I.recd q) :
    a.anchor = q.1.pos ∧
      Grow x.P.GS B (fun z => z ∈ a.positive) (D11.reach L I.recd q.1+1) := by
  rcases List.mem_append.mp ha with h|h
  · split at h
    · contradiction
    rw [Dictionary.capClaims_eq] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,grow_hit hb (sdiff_subset.trans (x.P.gsBall_mono (B1.CX.boundary_le (x := x) _ _ hk) _))⟩
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,∅,Nat.zero_le _,by simp⟩
  · unfold D11.changeClaims at h
    split at h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,grow_hit hb (filter_subset _ _)⟩
    · contradiction

def rawNeed (L : Plan d) (x : Instc d) (w : Word d x.t) (i : ℕ) (z : x.V) : Prop :=
  ∃ j ∈ D11.band x.t i (L.block.g + 9), z ∈ x.P.gsBall 2 (D6.vertex x w j)

def rowNeed (L : Plan d) (x : Instc d) (w : Word d x.t) (J : IRec2 d) (q : D4.Inc d)
    (z : x.V) : Prop :=
  z ∈ D11.sites x w (D11.rowBand L x J q.1) ∨
    ∃ a ∈ D11.rowClaims L x w J q, z ∈ a.positive

def rowFee (L : Plan d) (J : IRec2 d) (q : D4.Inc d) :=
  2 * max (2*D11.reach L J q.1 + 3) (q.1.traj + L.block.Dc + 2) + 1 +
    5 * (D11.reach L J q.1 + 1)

theorem grow_row (hw : x.P.live w) (ht : q.1.pos ≤ x.t) (hb : D6.vertex x w q.1.pos ∈ B) :
    Grow x.P.GS B (rowNeed L x w I.recd q) (rowFee L I.recd q) := by
  let k := D11.reach L I.recd q.1
  let n := max (2*k + 3) (q.1.traj + L.block.Dc + 2)
  let cs := D11.rowClaims L x w I.recd q
  have hwit := grow_list cs (fun a z => z ∈ a.positive) (fun _ => k+1)
    fun a ha => (row_hit (L := L) (I := I) (q := q) hb ha).2
  have hsize : (cs.map fun _ => k+1).sum ≤ 5 * (k+1) := by
    simpa [cs] using Nat.mul_le_mul_right (k+1) (B1.CX.row_size L w I.recd q (x := x)).1
  refine ((grow_tube hw ht hb n 0).union hwit).mono ?_ ?_
  · intro z hz
    rcases hz with hz|hz
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact Or.inl ⟨_,hj,x.P.mem_gsBall_self _ _⟩
    · exact Or.inr hz
  · rw [pow_zero,Nat.mul_one]
    exact Nat.add_le_add_left hsize _

open private P5.in_product from CritFPTAS.CA1V2_P5

private theorem part_shape (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts) :
    (D4.rows I.recd).map Prod.fst = I.recd.base.rows ∧ ∀ i ∈ D11.raw L x I, i ≤ x.t := by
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
    obtain ⟨qs,hqs,rfl⟩ := P7K.S3w.wire_rows hG
    constructor
    · change (D4.rows (D4.project F.recd.base qs)).map Prod.fst = _
      rw [P7K.S3w.rows_project] <;> rfl
    · intro j hj
      rcases mem_union.mp hj with hj|hj <;> exact Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp hj).2)
  · contradiction

def Supports (L : Plan d) (x : Instc d) (w : Word d x.t) (I : Part d x.t) (B : Finset x.V) :=
  D11.support L x w I ⊆ B ∧
  (∀ q ∈ D4.rows I.recd, D6.vertex x w q.1.pos ∈ B) ∧
  (∀ a ∈ D4.declarations L x w I.hist I.recd, ∀ u ∈ a.whole, u.1 ∈ B)

private theorem required (hb : Supports L x w I B) (hr : r ∈ D11.records L p x w)
    (hi : I ∈ r.parts) (z : x.V) (hz : z ∈ D11.required L p x w [I] ∅) :
    (∃ j ∈ D11.raw L x I, rawNeed L x w j z) ∨
    ∃ q ∈ D4.rows I.recd, rowNeed L x w I.recd q z := by
  have hraw (i) (hm : i ∈ D11.margin L p x w [I] ∅) :
      ∃ j ∈ D11.raw L x I, i ∈ D11.band x.t j (L.block.g + 2) := by
    obtain ⟨j,hj,ht⟩ := mem_biUnion.mp hm
    exact ⟨j,by simpa [D11.core] using hj,ht⟩
  have hcs (c) (hc : c ∈ D11.claims L p x w [I] ∅) :
      (∃ i ∈ D11.margin L p x w [I] ∅, D11.starClaim x w i = c) ∨
      ∃ q ∈ D4.rows I.recd, c ∈ D11.rowClaims L x w I.recd q := by
    simpa [D11.claims] using hc
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hi' with hm|he
    · rcases mem_union.mp hm with hm|hm
      · obtain ⟨j,hj,ht⟩ := hraw i hm
        exact Or.inl ⟨j,hj,i,mem_Icc.mpr (by have := mem_Icc.mp ht; omega),x.P.mem_gsBall_self _ _⟩
      obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
      have hti := mem_Icc.mp (mem_toList.mp ht)
      rcases hcs _ hc with ⟨u,hu,rfl⟩|⟨q,hq,h⟩
      · obtain ⟨j,hj,ht⟩ := hraw u hu
        change u - 7 ≤ i ∧ i ≤ min x.t (u+7) at hti
        exact Or.inl ⟨j,hj,i,mem_Icc.mpr (by have := mem_Icc.mp ht; omega),x.P.mem_gsBall_self _ _⟩
      have ha := (row_hit (L := L) (I := I) (q := q) (hb.2.1 q hq) h).1
      have he := (B1.CX.row_size L w I.recd q (x := x)).2.2 c h
      rw [ha,D11.Probe.width,he] at hti
      refine Or.inr ⟨q,hq,Or.inl (mem_image_of_mem _ (mem_Icc.mpr ?_))⟩
      change q.1.pos - max (2 * D11.reach L I.recd q.1 + 3) (q.1.traj + L.block.Dc + 2) ≤ i ∧
        i ≤ min x.t (q.1.pos + max (2 * D11.reach L I.recd q.1 + 3) (q.1.traj + L.block.Dc + 2))
      omega
    obtain ⟨J,hJ,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
    obtain rfl := List.mem_singleton.mp hJ
    obtain ⟨y,hy,ht⟩ := List.mem_flatMap.mp ht
    rw [← (part_shape hr hi).1] at hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact Or.inr ⟨q,hq,Or.inl (mem_image_of_mem _ (mem_toList.mp ht))⟩
  obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  rcases hcs _ hc with ⟨u,hu,rfl⟩|⟨q,hq,h⟩
  · obtain ⟨j,hj,ht⟩ := hraw u hu
    exact Or.inl ⟨j,hj,u,mem_Icc.mpr (by have := mem_Icc.mp ht; omega),
      (mem_inter.mp (mem_toList.mp hz)).1⟩
  exact Or.inr ⟨q,hq,Or.inr ⟨_,h,mem_toList.mp hz⟩⟩

def fee (L : Plan d) (x : Instc d) (I : Part d x.t) :=
  (D11.raw L x I).card * ((2*(L.block.g+9)+1)*(d+2)^2) +
    ((D4.rows I.recd).map (rowFee L I.recd)).sum

theorem grow_required (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hi : I ∈ r.parts) (hb : Supports L x w I B) :
    Grow x.P.GS B (fun z => z ∈ D11.required L p x w [I] ∅) (fee L x I) := by
  have ht := (part_shape hr hi).2
  have hm := grow_set (D11.raw L x I) (rawNeed L x w) ((2*(L.block.g+9)+1)*(d+2)^2)
    (G := x.P.GS) (B := B) (fun j hj => grow_tube hw (ht _ hj)
      (hb.1 (mem_union_left _ (mem_image_of_mem _ hj))) _ _)
  have ha := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r hr).1 I hi
  have hh := grow_list (D4.rows I.recd) (rowNeed L x w I.recd) (rowFee L I.recd)
    fun q hq => grow_row (L := L) (I := I) hw (ha _ hq) (hb.2.1 q hq)
  exact (hm.union hh).mono (required hb hr hi) le_rfl

section Prices
open B2.RowsCX
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

private theorem dc_le : (L₀).block.Dc ≤ A := by
  let K := D0.layout hd ε
  have he : (L₀).block.Dc = K.Blast+1 := rfl
  have hK : K.Blast+1 ≤ K.Dstar d := by
    change K.Blast+1 ≤ d ^ (3*K.Blast+3)
    exact le_trans (Nat.lt_two_pow_self (n := K.Blast)) ((Nat.pow_le_pow_left hd _).trans
      (Nat.pow_le_pow_right (by omega) (show K.Blast ≤ 3 * K.Blast + 3 by omega)))
  rw [he]
  refine hK.trans ?_
  unfold D0.margin
  dsimp only [K]
  omega

private theorem row_bound {J : IRec2 d}
    (hs : q.1.ch = .stop → q.2.nm = none ∧ q.1.term ≠ .shortJ) :
    rowFee L₀ J q ≤ 256 * A * units J q := by
  have hq := reach_le (J := J) hd Q ε h hs
  have hu : 1 + q.1.kappa ≤ units J q := Nat.le_add_right _ _
  have hw : units J q ≤ A * units J q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hp : A ≤ A * units J q := Nat.le_mul_of_pos_right _ (by omega)
  have hc := dc_le hd Q ε h
  have ht : q.1.traj ≤ q.1.kappa := by unfold RowD.kappa; omega
  rw [Nat.mul_assoc 18] at hq
  rw [rowFee,Nat.mul_assoc 256]
  omega

theorem fee_paid (hR : 1 ≤ p.R) {r : D11.Record L₀ p x} (hr : r ∈ D11.records L₀ p x w)
    (hi : I ∈ r.parts) :
    512 * fee L₀ x I ≤ (L₀).charge * I.cost := by
  obtain ⟨_,_,_,_,hs,hg,hu⟩ := small_parameters hd Q ε h
  obtain ⟨he,hc,hspan⟩ := part_bounds hd Q ε h hR hr hi
  have hb : (D11.raw L₀ x I).card * ((2*((L₀).block.g+9)+1)*D) ≤ 15 * D * A * P * I.cost := by
    calc
      _ ≤ A * I.cost * ((15*P)*D) := Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_right _ hs))
        (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hrw : ((D4.rows I.recd).map (rowFee L₀ I.recd)).sum ≤ 256 * D * A * P * I.cost := by
    calc
      _ ≤ 256 * A * ((D4.rows I.recd).map (units I.recd)).sum := by
        rw [← List.sum_map_mul_left]
        apply List.sum_le_sum
        intro q hq
        exact row_bound hd Q ε h ((fee_part hr hi).2 q hq)
      _ ≤ 256 * A * (P * I.cost) :=
        Nat.mul_le_mul_left _ ((units_le hr hi he hspan).trans (Nat.mul_le_mul_right _ hu))
      _ = 256 * 1 * A * P * I.cost := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity)))))
  refine le_trans ?_ (Nat.mul_le_mul_right I.cost (contour_price hd Q ε h))
  unfold fee
  simp only [Nat.mul_assoc] at hb hrw ⊢
  omega

end Prices
end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end
