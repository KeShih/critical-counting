import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cover
import CritFPTAS.CA1V2_P22K_A2_1_cx_Signs
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows

/-!
# Adding positive witnesses to a connecting set

The potentially distant positive witnesses need no further assumption on
the backbone. Each non-star claim attaches a path to at most one vertex.
For a star we attach the whole radius-two ball. These additions fit in
the window allowance for the participating parts alone.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.Witness
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open B1.CX (baseBits)
open D11 (Claim)
open private SCLevelsN1518.N.reachable_induce_mono from CritFPTAS.SCLevelsN1518N_n11_piece_tour
open private B1.CX.Changes.positive B1.CX.Changes.positive_mem
  from CritFPTAS.CA1V2_P22K_B1_cx_Changes
open private B1.CX.boundary_le from CritFPTAS.CA1V2_P22K_B1_cx_Levels
open private B1.CX.row_size B1.CX.flat_bound B1.CX.sum_bound from CritFPTAS.CA1V2_P22K_B1_cx
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

section Sets
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {S T : Finset V} {z : V}

private theorem inside (hs : isConn G S) (h : S ⊆ T) (hz : z ∈ S) :
    S ⊆ compOf G T z := by
  intro a ha
  exact (mem_compOf_iff (h hz)).mpr
    ⟨h ha,SCLevelsN1518.N.reachable_induce_mono h hz ha (hs.2 z hz a ha)⟩

private theorem join (hs : isConn G S) (hz : z ∈ S) {u : V} (hu : G.Adj u z) :
    isConn G (insert u S) := by
  have h : S ⊆ insert u S := subset_insert _ _
  have e : insert u S = compOf G (insert u S) z := by
    apply Subset.antisymm _ (compOf_subset _ _ _)
    apply insert_subset
    · exact (mem_compOf_iff (h hz)).mpr ⟨mem_insert_self _ _,SimpleGraph.Adj.reachable hu.symm⟩
    · exact inside hs h hz
  rw [e]
  exact isConn_compOf (h hz)

end Sets

theorem spoke {u v : x.V} {n : ℕ} (hv : v ∈ x.P.gsBall n u) :
    ∃ S : Finset x.V, isConn x.P.GS S ∧ u ∈ S ∧ v ∈ S ∧ S.card ≤ n+1 := by
  have sing (a : x.V) (k : ℕ) : ∃ S : Finset x.V, isConn x.P.GS S ∧ a ∈ S ∧
      a ∈ S ∧ S.card ≤ k+1 := by
    refine ⟨{a},⟨singleton_nonempty _,?_⟩,mem_singleton_self _,mem_singleton_self _,by simp⟩
    intro b hb c hc
    simp only [mem_singleton] at hb hc
    subst b c
    exact SimpleGraph.Reachable.refl _
  induction n generalizing u with
  | zero =>
    have he : v = u := by simpa [DirectedProblem.gsBall] using hv
    subst v
    exact sing _ _
  | succ k ih =>
    have he : v = u ∨ ∃ z, x.P.GS.Adj u z ∧ v ∈ x.P.gsBall k z := by
      simpa only [DirectedProblem.gsBall,mem_insert,mem_biUnion,SimpleGraph.mem_neighborFinset] using hv
    rcases he with rfl | ⟨z,e,hz⟩
    · exact sing _ _
    obtain ⟨S,hs,hz,hv,hc⟩ := ih hz
    exact ⟨insert u S,join hs hz e,mem_insert_self _ _,mem_insert_of_mem hv,
      (card_insert_le _ _).trans (Nat.succ_le_succ hc)⟩

def sites (a : Claim x.V) := insert a.test.center a.positive

def Small (x : Instc d) (c : Claim x.V) :=
  ∃ S : Finset x.V, isConn x.P.GS S ∧ sites (x := x) c ⊆ S ∧ S.card ≤ baseBits d c.test.radius

theorem single {a : Claim x.V}
    (ha : a.positive ∈ B1.CX.Changes.positive x a.test.center a.test.radius) :
    Small x a := by
  have hb : a.test.radius + 1 ≤ baseBits d a.test.radius := by
    unfold baseBits; split <;> omega
  rcases mem_insert.mp ha with he | h
  · obtain ⟨S,hs,hu,_,hc⟩ := spoke (x := x) (x.P.mem_gsBall_self a.test.radius a.test.center)
    exact ⟨S,hs,by simpa [sites,he] using hu,hc.trans hb⟩
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  obtain ⟨S,hs,hu,hv,hc⟩ := spoke (x := x) hv
  refine ⟨S,hs,insert_subset hu ?_,hc.trans hb⟩
  rw [← he]
  exact singleton_subset_iff.mpr hv

theorem star (w : Word d x.t) (i : ℕ) : Small x (D11.starClaim x w i) := by
  let u := D6.vertex x w i
  let U := x.P.gsBall 2 u
  have hu : u ∈ U := x.P.mem_gsBall_self _ _
  have hs (v : x.V) (h : v ∈ U) :=
    ball_reach (x := x) (show x.P.gsBall 2 u ⊆ U from Subset.rfl) h
  refine ⟨U,⟨⟨u,hu⟩,fun a ha b hb => (hs a ha).symm.trans (hs b hb)⟩,
    insert_subset hu inter_subset_left, (x.P.gsBall_card_le _ _).trans ?_⟩
  change (d+2)^2 ≤ baseBits d 2
  simp only [baseBits,if_true]
  omega

theorem row {J : IRec2 d} {q : D4.Inc d} {a : Claim x.V}
    (ha : a ∈ D11.rowClaims L x w J q) : Small x a := by
  apply single
  unfold D11.rowClaims at ha
  dsimp only at ha
  rcases List.mem_append.mp ha with ha|ha
  · split at ha
    · contradiction
    rw [Dictionary.capClaims_eq] at ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      have hl := B1.CX.boundary_le _ _ hk
      exact B1.CX.Changes.positive_mem (x := x) (w := w) (S := Dictionary.far x w q.1.pos
        (D11.reach L J q.1) k) (sdiff_subset.trans (x.P.gsBall_mono hl _))
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact mem_insert_self _ _
  · unfold D11.changeClaims at ha
    split at ha
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact B1.CX.Changes.positive_mem (x := x) (w := w) (filter_subset _ _)
    contradiction

def fee (d : ℕ) {V : Type} (a : Claim V) := baseBits d a.test.radius

theorem bundle (cs : List (Claim x.V)) (h : ∀ c ∈ cs, Small x c) :
    ∃ K : Finset x.V, K.card ≤ (cs.map (fee d)).sum ∧
      LocalCovers x.P.GS (cs.map (sites (x := x))) K := by
  induction cs with
  | nil => exact ⟨∅,le_rfl,by simp [LocalCovers]⟩
  | cons c cs ih =>
    obtain ⟨K,hk,hcov⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨S,hs,hm,hc⟩ := h c List.mem_cons_self
    refine ⟨S ∪ K,(card_union_le _ _).trans (Nat.add_le_add hc hk),?_⟩
    intro F hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨S,subset_union_left,hs,hm⟩
    obtain ⟨T,ht,hconn,hsub⟩ := hcov F hf
    exact ⟨T,ht.trans subset_union_right,hconn,hsub⟩

/-- Delete the positive vertices only, remembering their centers.
Each field and its anchor still have the same issuing part. -/
def base (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (I : Part d x.t) :=
  let cs := D11.claims L p x w [I] ∅
  let pos := (cs.flatMap fun a => a.positive.toList).toFinset
  let tags := (D4.declarations L x w I.hist I.recd).flatMap fun z => z.whole.toList
  ((D11.required L p x w [I] ∅ \ pos) ∪ D11.support L x w I ∪
    (tags.map Prod.fst).toFinset) ∪ (cs.map fun c => c.test.center).toFinset

def Reduced (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ C : Finset x.V, LocalCovers x.P.GS (r.parts.map (base L p x w)) C ∧
    4096 * C.card ≤ L.charge * D8.zGrade r.parts

def tests (w : Word d x.t) (r : D11.Record L p x) :=
  r.parts.flatMap fun I => D11.claims L p x w [I] ∅

theorem all_small (w : Word d x.t) (r : D11.Record L p x) :
    ∀ c ∈ tests w r, Small x c := by
  intro c hc
  obtain ⟨I,_,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact star _ _
  obtain ⟨J,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q,_,hc⟩ := List.mem_flatMap.mp hc
  exact row hc

theorem extend {C K : Finset x.V}
    (hC : LocalCovers x.P.GS (r.parts.map (base L p x w)) C)
    (hK : LocalCovers x.P.GS ((tests w r).map (sites (x := x))) K) :
    LocalCovers x.P.GS (D11.footprints L p x w r.parts ∅) (C ∪ K) := by
  intro F hF
  rcases List.mem_append.mp hF with hF|hF
  · obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hF
    obtain ⟨S,hS,hsc,hbase⟩ := hC (base L p x w I) (List.mem_map_of_mem hI)
    obtain ⟨z,hz⟩ := hsc.1
    have hz' : z ∈ C ∪ K := mem_union_left _ (hS hz)
    have hb : base L p x w I ⊆ compOf x.P.GS (C ∪ K) z :=
      hbase.trans (inside hsc (hS.trans subset_union_left) hz)
    refine ⟨_,compOf_subset _ _ _,isConn_compOf hz',?_⟩
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · let cs := D11.claims L p x w [I] ∅
        by_cases hm : v ∈ (cs.flatMap fun a => a.positive.toList).toFinset
        · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
          have he : a.test.center ∈ compOf x.P.GS (C ∪ K) z :=
            hb (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha)))
          have ht : a ∈ tests w r := List.mem_flatMap.mpr ⟨I,hI,ha⟩
          obtain ⟨T,hT,htc,hh⟩ := hK (sites (x := x) a) (List.mem_map_of_mem ht)
          have ha' : a.test.center ∈ T := hh (mem_insert_self _ _)
          have hv' : v ∈ T := hh (mem_insert_of_mem (mem_toList.mp hm))
          obtain ⟨_,hr⟩ := (mem_compOf_iff hz').mp he
          have hu : T ⊆ C ∪ K := hT.trans subset_union_right
          exact (mem_compOf_iff hz').mpr ⟨hu hv',hr.trans
            (SCLevelsN1518.N.reachable_induce_mono hu ha' hv' (htc.2 _ ha' _ hv'))⟩
        · exact hb (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv,hm⟩))))
      · exact hb (mem_union_left _ (mem_union_left _ (mem_union_right _ hv)))
    · exact hb (mem_union_left _ (mem_union_right _ hv))
  · simp at hF

section Cost
open B2.RowsCX
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

theorem paid {r : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hr : r ∈ D11.records L₀ p x w) :
    4096 * ((tests w r).map (fee d)).sum ≤ (L₀).charge * D8.zGrade r.parts := by
  refine le_trans ?_ (Nat.mul_le_mul_right (D8.zGrade r.parts) (B2.RowsCX.contour_price hd Q ε h))
  rw [Nat.mul_assoc 4096]
  apply Nat.mul_le_mul_left
  unfold tests D8.zGrade
  rw [← List.sum_map_mul_left]
  apply B1.CX.flat_bound
  intro I hI
  obtain ⟨he,hu,hs⟩ := part_bounds hd Q ε h hR hr hI
  obtain ⟨_,_,_,_,hsite,hg,hsite'⟩ := small_parameters hd Q ε h
  have hm : (D11.margin L₀ p x w [I] ∅).card ≤ A * I.cost * P := by
    have eq : D11.core L₀ p x w [I] ∅ = D11.raw L₀ x I := by simp [D11.core]
    unfold D11.margin
    rw [eq]
    refine (card_biUnion_le_card_mul _ _ (2*(L₀).block.g+5) ?_).trans
      (Nat.mul_le_mul (hu.trans (Nat.mul_le_mul_right _ hsite)) hg)
    intro i _
    rw [D11.band,Nat.card_Icc]
    omega
  have h2 : baseBits d 2 ≤ 3 * D := by
    simp only [baseBits,if_true]
    have : 4 ≤ D := by nlinarith
    omega
  have hstar : (((D11.margin L₀ p x w [I] ∅).toList.map (D11.starClaim x w)).map (fee d)).sum ≤
      3 * D * A * P * I.cost := by
    rw [List.map_map]
    apply (B1.CX.sum_bound _ _ (baseBits d 2) (fun _ _ => le_rfl)).trans
    rw [length_toList]
    exact (Nat.mul_le_mul hm h2).trans_eq (by ring)
  have hrows : (((D4.rows I.recd).flatMap (D11.rowClaims L₀ x w I.recd)).map (fee d)).sum ≤
      7362 * D * A * P * I.cost := by
    rw [Nat.mul_assoc _ P I.cost]
    apply le_trans _ (Nat.mul_le_mul_left _
      ((units_le hr hI he hs).trans (Nat.mul_le_mul_right _ hsite')))
    rw [← List.sum_map_mul_left]
    apply B1.CX.flat_bound
    intro q hq
    apply le_trans _ ((Nat.le_add_right _ _).trans
      (row_bound (J := I.recd) (q := q) hd Q ε h ((fee_part hr hI).2 q hq)))
    have hl := B1.CX.row_size (x := x) L₀ w I.recd q
    apply le_trans _ (Nat.mul_le_mul_right _ hl.1)
    apply B1.CX.sum_bound
    intro a ha
    rw [fee,hl.2.2 a ha]
  simp only [D11.claims,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.sum_append]
  apply (Nat.add_le_add hstar hrows).trans
  simp only [Nat.mul_assoc]
  omega

theorem cover {r : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hr : r ∈ D11.records L₀ p x w) (hc : Reduced w r) :
    ∃ C : Finset x.V, LocalCovers x.P.GS (D11.footprints L₀ p x w r.parts ∅) C ∧
      2048 * C.card ≤ (L₀).charge * D8.zGrade r.parts := by
  obtain ⟨C,hcov,hc⟩ := hc
  obtain ⟨K,hk,hk'⟩ := bundle _ (all_small w r)
  have ht := paid hd Q ε h hR hr
  refine ⟨C ∪ K,extend hcov hk',?_⟩
  have := card_union_le C K
  omega

end Cost
end CritFPTAS.CA1V2J.P22.K.A2.CX.Witness
end
