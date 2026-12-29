import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_I
import CritFPTAS.CA1V2_P19
import CritFPTAS.CA1V2_P22K_B1
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22_alt_kimi_B1
import CritFPTAS.SCLevelsN1518N_n11_piece_tour

/-!
# P22K, issuance on the actual word

The physical test of packets.md:44,94–102 reads the predecessor and the selected
slot at each required vertex. Its stamp ignores numerical event serials and clocks.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX

open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Code Trial Ticket Reason)
open private Reports.proj_seen Reports.asks_subset from CritFPTAS.CA1V2_P22_Reports
open private Contour.bounce_len from CritFPTAS.CA1V2_P22_Contour
open private Trace.record_bound from CritFPTAS.CA1V2_P22_Count
open private P19.cap from CritFPTAS.CA1V2_P19
open private Dictionary.ball_iff from CritFPTAS.CA1V2_P22_Caps

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w v : Word d x.t}
  {r : D11.Record L p x} {s : Code d} {U : Finset x.V}

abbrev need (w : Word d x.t) (r : D11.Record L p x) :=
  D11.required L p x w r.parts r.neg

/-- Numerical times may change between different segments (packets.md:44). -/
def Agrees (x : Instc d) (w v : Word d x.t) (U : Finset x.V) : Prop :=
  ∀ i ≤ x.t, D6.vertex x w i ∈ U → ∃ j ≤ x.t, D10.fact x w i = D10.fact x v j

/-- A fixed physical ticket, allowing the paying event to vary with the path. -/
def Certificate (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (a : D6.Draw x) (U : Finset x.V) (B : ℕ) : Prop :=
  ∃ z ∈ U, ∃ partner : Option x.V, (∀ y ∈ partner, y ∈ U) ∧
    ∃ (why : Reason) (k l : ℕ), k + l ≤ B ∧
      ∀ v : Word d x.t, (x.P.bareRun v).isSome → Agrees x w v U →
        ∃ e : Event, e.level = k ∧ e.window = l ∧
          (⟨e,z,partner,why⟩ : Ticket x.V) ∈ D10.tickets L p x v a

/-- Every framed record is nonempty and separator-free (packets.md:37). -/
theorem frame_syntax (hd : 2 ≤ d) (hc : D11.recordCode L p x w r = some s) :
    s ≠ [] ∧ Fin.last (d+1) ∉ s := by
  unfold D11.recordCode at hc
  obtain ⟨walk,hw,_,rfl⟩ := Contour.frame_header p x _ hc
  unfold D11.planWalk at hw
  have hn := (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hw)).2).1
  suffices ∀ u : x.V, ∀ bs : D5.Bits,
      D10.contour x u bs walk ≠ [] ∧ Fin.last (d+1) ∉ D10.contour x u bs walk by
    apply this
  intro u bs
  unfold D10.contour
  constructor
  · apply List.ne_nil_of_length_pos
    rw [List.length_append]
    apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
    apply lt_of_lt_of_le _ (Contour.bounce_len x u _)
    simp
  · intro h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ((List.mem_append.mp h).resolve_right hn)
    have he : Fin.last (d+1) ≠ D10.bitPort b := by
      intro e
      have : d+1 = b.toNat := congrArg Fin.val e
      cases b <;> simp at this
      omega
    simp only [D10.bounce] at hb
    split at hb
    · exact he (List.mem_singleton.mp hb)
    · have hm := congrArg Fin.val (List.mem_singleton.mp ((List.mem_cons.mp hb).resolve_left he))
      simp only [Fin.val_last] at hm
      exact (Nat.mod_lt _ (Nat.succ_pos d)).ne hm.symm

theorem canonical (hn : s ≠ []) (hs : Fin.last (d+1) ∉ s) :
    D11.canonical s ∧ D11.pieces s = [s] := by
  have h : D11.pieces s = [s] := List.splitOn_eq_singleton hs
  refine ⟨?_,h⟩
  simp [D11.canonical,h,Ne.symm hn]

/-- Projection of the actual snapshot onto precisely the facts used by D10. -/
theorem snapshot (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t)
    (b : Trial) (hs : D11.pieces s = [s]) (ha : D10.asks x (D6.vertex x w n) s = U) :
    D11.view x (Reports.snap x w n hn s) b s =
      ⟨n,D6.vertex x w n,b,s,(D10.facts x w n).filter fun a => a.1 ∈ U⟩ := by
  have h := Reports.proj_seen x w (fun ℓ => ℓ.1 ℓ.2) hw n hn s s (by rw [hs]; simp)
  have eq (i : ℕ) : (Reports.raw x w i).2.2.map (fun ℓ => ℓ.1 ℓ.2) = slotChron w i := by
    unfold Reports.raw slotChron
    dsimp only
    split <;> rfl
  dsimp only at h
  simp only [eq] at h
  rw [← ha]
  exact congrArg (D10.View.mk n (D6.vertex x w n) b s) h

theorem common_test {g : D10.View x.V d} {a : D6.Draw x} {B : ℕ}
    (hw : D10.extendsView x g w) (hb : trialKind g.trial = .rcd)
    (hu : D10.required x g = U) (hB : B ≤ L.stepRadius * g.code.length)
    (hag : ∀ v, D10.extendsView x g v → Agrees x w v U)
    (ht : Certificate L p x w a U B) : (D10.tests L p x g a).Nonempty := by
  classical
  obtain ⟨z,hz,y,hy,why,k,l,hkl,hv⟩ := ht
  let stamp := D10.stamp x g.site g.code ⟨⟨0,0,k,l,0⟩,z,y,why⟩
  have hall (v) (he : D10.extendsView x g v) : stamp ∈ D10.reports L p x g a v := by
    obtain ⟨e,hk,hl,hm⟩ := hv v he.1 (hag v he)
    let c : Ticket x.V := ⟨e,z,y,why⟩
    have hp : D10.payable L x g.site g.trial g.code (D10.required x g) c := by
      rw [hu]
      refine ⟨by simp [D10.serves,hb],hz,hy,?_⟩
      change e.level + e.window ≤ _
      rw [hk,hl]
      exact hkl.trans hB
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(D10.stamp x g.site g.code c,e),
      List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hm,decide_eq_true hp⟩,rfl⟩,
      by simp only [stamp,c,D10.stamp,hk,hl]⟩)
  exact ⟨stamp,mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hall w hw⟩,
    fun v hv => hall v (mem_filter.mp hv).2⟩⟩

def budget (r : D11.Record L p x) := L.stepRadius * max 1 (D8.zGrade r.parts)

theorem budget_le (hn : s ≠ []) (hc : D11.recordCode L p x w r = some s) :
    budget r ≤ L.stepRadius * s.length := by
  apply Nat.mul_le_mul_left
  exact max_le (List.length_pos_of_ne_nil hn)
    ((Nat.le_add_left _ _).trans (Trace.record_bound L p x w r s hc))

theorem issued {u : Trace.Base L p x} (hd : 2 ≤ d) (hg : 1 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hc : D11.recordCode L p x w r = some s) (hlen : s.length ≤ cutL p.CQ x.n x.s)
    (ht : Certificate L p x w (D10.observe L p x u.fixed) (need w r) (budget r)) :
    Issued L p x w u r := by
  classical
  obtain ⟨hne,hsep⟩ := frame_syntax hd hc
  obtain ⟨hcan,hs⟩ := canonical hne hsep
  refine ⟨s,hc,hlen,hcan,hs,?_⟩
  intro hn b hb
  let n := clock L p x w r
  let g : D10.View x.V d :=
    ⟨n,D6.vertex x w n,b,s,(D10.facts x w n).filter fun f => f.1 ∈ need w r⟩
  have hp := Contour.required_sub p x L w r.parts r.neg
  have hu := (Contour.issuer_mem x w hw _ hp (Contour.record_nonempty p x L w hg hw r hr)).2
  have ha : D10.asks x (D6.vertex x w n) s = need w r := by
    unfold D11.recordCode at hc
    exact (Contour.frame_asks p x _ hd hc).trans (insert_eq_of_mem hu)
  have hf (i : ℕ) (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ need w r) :
      D10.fact x w i ∈ g.seen := by
    have hi' : i ≤ n := by
      have h := le_sup (f := D11.atSite x w) hz
      rwa [show D11.atSite x w (D6.vertex x w i) = i from
        atSite_vertex x w hw ⟨i,Nat.lt_succ_of_le hi⟩] at h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi')),hz⟩
  have he : D10.required x g = need w r := by
    ext z
    constructor
    · intro hz
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hf).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hp hz)
      exact mem_image.mpr ⟨_,hf i (Nat.le_of_lt_succ (mem_range.mp hi)) hz,rfl⟩
  have hwg : D10.extendsView x g w :=
    ⟨x.P.sdl_bareLive_of_live w hw,rfl,filter_subset _ _⟩
  have htest := common_test hwg hb he (budget_le hne hc) (by
    intro v hv i hi hz
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (hv.2.2 (hf i hi hz))
    exact ⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans hn,hj'.symm⟩) ht
  have hsub : D10.required x g ⊆ D10.supports x g := by
    rw [he,← ha]
    exact fun z hz => List.mem_toFinset.mpr (Reports.asks_subset x _ _ z hz)
  have hsuccess : D11.success L p x u.fixed (Reports.snap x w n hn s) b s = true := by
    unfold D11.success
    rw [snapshot hw n hn b hs ha]
    change (D10.attempt L p x g _).isSome = true
    unfold D10.attempt
    rw [if_pos ⟨hne,hsep,he.symm ▸ hu,hsub⟩]
    obtain ⟨z,hz⟩ := htest
    have hnn := List.ne_nil_of_mem (mem_toList.mpr hz)
    rw [List.head?_eq_some_head hnn]
    rfl
  have hfirst : firstPiece s = s := by
    have ht' : firstPiece s ∈ D11.pieces s := SC.Words.Succ.firstPiece_mem_splitOn s
    rw [hs] at ht'
    exact List.mem_singleton.mp ht'
  change D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true
  simp [D11.hit,hfirst,hs,hne,hsuccess]


section Segments
variable {i j k l R : ℕ}

theorem left_end (h : D10.fact x w i = D10.fact x v j) : i = 0 ↔ j = 0 := by
  have e : D6.previous x w i = D6.previous x v j := congrArg (fun z => z.2.1) h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [D6.previous,hi,hj] at *

theorem right_end (h : D10.fact x w i = D10.fact x v j) : i < x.t ↔ j < x.t := by
  have e : slotChron w i = slotChron v j := congrArg (fun z => z.2.2) h
  by_cases hi : i < x.t <;> by_cases hj : j < x.t <;> simp [slotChron,hi,hj] at *

theorem adjacent (hv : (x.P.bareRun v).isSome) (hj : j ≤ x.t) (hl : l ≤ x.t)
    (he : D10.fact x w i = D10.fact x v j) (hf : D10.fact x w (i+1) = D10.fact x v l) :
    l = j+1 := by
  have hn : l ≠ 0 := mt (left_end hf).mpr (Nat.succ_ne_zero _)
  have hp : D6.previous x w (i+1) = D6.previous x v l := congrArg (fun z => z.2.1) hf
  simp only [D6.previous,if_neg hn,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
    Option.some.injEq] at hp
  have eq := (SCB25.bare_path_props x.P v hv).2.2.1 j (l-1) hj (by omega)
    ((congrArg Prod.fst he.symm).trans hp)
  omega

def Window (x : Instc d) (w : Word d x.t) (U : Finset x.V) (i R : ℕ) :=
  D11.sites x w (D11.band x.t i R) ⊆ U

theorem Window.mem (h : Window x w U i R) (hk : k ≤ x.t) (h₁ : i ≤ k + R) (h₂ : k ≤ i + R) :
    D6.vertex x w k ∈ U :=
  h (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,le_min hk h₂⟩))

/-- The reported predecessor fields fix the translation along the whole band. -/
theorem shift (hv : (x.P.bareRun v).isSome) (ha : Agrees x w v U)
    (hi : i ≤ x.t) (hj : j ≤ x.t) (he : D10.fact x w i = D10.fact x v j)
    (hu : Window x w U i R) (n : ℕ) (hn : n ≤ R) :
    (i+n ≤ x.t ↔ j+n ≤ x.t) ∧ (n ≤ i ↔ n ≤ j) ∧
    (i+n ≤ x.t → D10.fact x w (i+n) = D10.fact x v (j+n)) ∧
    (n ≤ i → D10.fact x w (i-n) = D10.fact x v (j-n)) := by
  induction n with
  | zero => simp [hi,hj,he]
  | succ n ih =>
    obtain ⟨hr,hl,hf,hb⟩ := ih (by omega)
    have hr' : i+(n+1) ≤ x.t ↔ j+(n+1) ≤ x.t := by
      by_cases h : i+n ≤ x.t
      · have := right_end (hf h)
        omega
      · omega
    have hl' : n+1 ≤ i ↔ n+1 ≤ j := by
      by_cases h : n ≤ i
      · have := left_end (hb h)
        omega
      · omega
    refine ⟨hr',hl',?_,?_⟩
    · intro h
      obtain ⟨k,hk,he'⟩ := ha _ h (hu.mem h (by omega) (by omega))
      have := adjacent hv (hr.mp (by omega)) hk (hf (by omega)) he'
      rwa [show j+(n+1) = k by omega]
    · intro h
      have ht : i-(n+1) ≤ x.t := by omega
      obtain ⟨k,hk,he'⟩ := ha _ ht (hu.mem ht (by omega) (by omega))
      have hprev := hb (by omega)
      rw [show i-n = i-(n+1)+1 by omega] at hprev
      have := adjacent hv hk (by omega) he' hprev
      rwa [show j-(n+1) = k by omega]

theorem not_near (hw : x.P.live w) (hv : (x.P.bareRun v).isSome) (ha : Agrees x w v U)
    (hi : i ≤ x.t) (hj : j ≤ x.t) (hk : k ≤ x.t) (hl : l ≤ x.t)
    (he : D10.fact x w i = D10.fact x v j) (hf : D10.fact x w k = D10.fact x v l)
    (hu : Window x w U i R) {q : ℕ} (hq : q ≤ R) (h : ¬ D10.near i k q) : ¬ D10.near j l q := by
  rintro ⟨h₁,h₂⟩
  unfold D10.near at h
  by_cases hjl : j ≤ l
  · obtain ⟨hr,_,hf',_⟩ := shift hv ha hi hj he hu (l-j) (by omega)
    have ht := hr.mpr (by omega)
    have eq := hf' ht
    rw [Nat.add_sub_of_le hjl] at eq
    have := Reports.simple x w hw _ _ ht hk (congrArg Prod.fst (eq.trans hf.symm))
    omega
  · have hshift := shift hv ha hi hj he hu (j-l) (by omega)
    have he' := hshift.2.2.2 (hshift.2.1.mpr (by omega))
    rw [Nat.sub_sub_self (by omega : l ≤ j)] at he'
    have := Reports.simple x w hw _ _ (by omega : i-(j-l) ≤ x.t) hk
      (congrArg Prod.fst (he'.trans hf.symm))
    omega

end Segments


section Geo
variable {a : D6.Draw x} {i k R B : ℕ}

theorem geo_mem (hv : (x.P.bareRun v).isSome) (hi : i ≤ x.t)
    (hk : 1 ≤ k) (hl : k ≤ D10.limit L p x)
    (ht : Geo3.capTestP x.P.GS (D6.vertex x v) x.t i k) :
    (i,k) ∈ D10.geo L p x v := by
  classical
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
    mem_range.mpr (Nat.lt_succ_of_le hl)⟩, Or.inr ?_⟩
  rw [← D6.vertex_eq x v hv]
  have h : ∃ t, 1 ≤ t ∧ Geo3.capTestP x.P.GS (D6.vertex x v) x.t i t := ⟨k,hk,ht⟩
  simp only [Geo3.aPlus,Geo3.aOf,dif_pos h,ENat.natCast_le_natCast]
  exact Nat.find_min' h ⟨hk,ht⟩

theorem geo_ticket {c : Ticket x.V} (hz : (i,k) ∈ D10.geo L p x v)
    (hc : c ∈ D10.geoTickets x v (i,k)) : c ∈ D10.tickets L p x v a :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,mem_toList.mpr hz,hc⟩)))

theorem cycle (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ U)
    (hk : 1 ≤ k) (hl : k ≤ D10.limit L p x) (hb : k ≤ B)
    (hc : ¬ (x.P.GS.induce (Geo3.ballLv x.P.GS (D6.vertex x w i) k)).IsAcyclic) :
    Certificate L p x w a U B := by
  classical
  refine ⟨_,hz,none,by simp,.cycle,k,0,hb,?_⟩
  intro v hv ha
  obtain ⟨j,hj,he⟩ := ha i hi hz
  have e : D6.vertex x w i = D6.vertex x v j := congrArg Prod.fst he
  rw [e] at hc ⊢
  refine ⟨D10.geometric (j,k),rfl,rfl,geo_ticket (geo_mem hv hj hk hl (.inl hc)) ?_⟩
  unfold D10.geoTickets D10.attach
  exact List.mem_map.mpr ⟨(none,Reason.cycle),by simp [hk,hc],rfl⟩

theorem excess (hw : x.P.live w) (hi : i ≤ x.t) (hu : Window x w U i R)
    (hk : 1 ≤ k) (hkR : k ≤ R) (hl : k ≤ D10.limit L p x) (hb : k ≤ B)
    {j : ℕ} (hj : j ≤ x.t) (hz : D6.vertex x w j ∈ U) (hfar : ¬ D10.near i j k)
    (hball : D6.vertex x w j ∈ x.P.gsBall k (D6.vertex x w i)) :
    Certificate L p x w a U B := by
  classical
  have hp := hu.mem hi (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨_,hp,some (D6.vertex x w j),by simpa using hz,.excess,k,0,hb,?_⟩
  intro v hv ha
  obtain ⟨l,hl',he⟩ := ha i hi hp
  obtain ⟨t,ht,hf⟩ := ha j hj hz
  have hen := not_near hw hv ha hi hl' hj ht he hf hu hkR hfar
  have e : D6.vertex x w i = D6.vertex x v l := congrArg Prod.fst he
  have f : D6.vertex x w j = D6.vertex x v t := congrArg Prod.fst hf
  rw [e,f] at hball ⊢
  have hm := (Dictionary.ball_iff x _ _ _).mp hball
  have htest : Geo3.capTestP x.P.GS (D6.vertex x v) x.t l k :=
    .inr ⟨t,ht,by unfold D10.near at hen; omega,hm⟩
  refine ⟨D10.geometric (l,k),rfl,rfl,geo_ticket (geo_mem hv hl' hk hl htest) ?_⟩
  unfold D10.geoTickets D10.attach
  refine List.mem_map.mpr ⟨(some (D6.vertex x v t),Reason.excess),?_,rfl⟩
  dsimp only
  rw [if_pos hk]
  exact List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le ht),by rw [if_pos ⟨hm,hen⟩]⟩)

theorem cap_witness (h : Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞)) :
    ∃ k, 1 ≤ k ∧ k ≤ R ∧ Geo3.capTestP x.P.GS (D6.vertex x w) x.t i k := by
  classical
  unfold Geo3.aPlus Geo3.aOf at h
  split at h
  · rename_i hex
    exact ⟨_,(Nat.find_spec hex).1,ENat.natCast_le_natCast.mp h,(Nat.find_spec hex).2⟩
  · simp at h

theorem first_positive {F : Finset x.V} (h : ¬ Disjoint F (D11.path x w)) :
    ∃ z ∈ D11.firstPresent x w F, z ∈ F ∧ z ∈ D11.path x w := by
  let l := (F ∩ D11.path x w).toList.mergeSort
    (fun u v => decide (ConcreteC.vEnc u ≤ ConcreteC.vEnc v))
  have hm (z : x.V) : z ∈ l ↔ z ∈ F ∩ D11.path x w := by simp [l]
  cases he : l.head? with
  | none =>
    have he' : l = [] := by simpa using he
    obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp h
    have := (hm z).mpr (mem_inter.mpr ⟨hz,hw⟩)
    simp [he'] at this
  | some z =>
    exact ⟨z,show z ∈ l.head?.toFinset by simp [he],
      mem_inter.mp ((hm z).mp (List.mem_of_mem_head? he))⟩

theorem in_need {c : D11.Claim x.V} (hc : c ∈ D11.claims L p x w r.parts r.neg) :
    c.positive ⊆ need w r := fun _ hz =>
  mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hc,mem_toList.mpr hz⟩))


def RemotePositive (x : Instc d) (w : Word d x.t) (U : Finset x.V) (i R : ℕ) :=
  ¬ Disjoint (Dictionary.far x w i R R) (D11.path x w) →
    ∃ z ∈ Dictionary.far x w i R R, z ∈ D11.path x w ∧ z ∈ U

/-- The first nonempty far ball suffices. In particular the reported vertex need
not be the one supplied by the initial witness to the geometric cap. -/
theorem threshold_positive (hr : 1 ≤ R)
    (hc : ∀ c ∈ D11.capClaims x w i R, c ∈ D11.claims L p x w r.parts r.neg) :
    RemotePositive x w (need w r) i R := by
  classical
  intro hn
  let F := Dictionary.far x w i R
  let test := fun t => !decide (Disjoint (F t) (D11.path x w))
  cases he : (List.range' 1 R).find? test with
  | none =>
    have hm : R ∈ List.range' 1 R := List.mem_range'.mpr ⟨R-1,by omega,by simp; omega⟩
    exact (hn (by simpa [test,F] using List.find?_eq_none.mp he R hm)).elim
  | some k =>
    obtain ⟨hk,j,hj,hk',_⟩ := List.find?_eq_some_iff_getElem.mp he
    simp only [List.getElem_range',Nat.one_mul,List.length_range'] at hj hk'
    have hd : ¬Disjoint (F k) (D11.path x w) := by simpa [test] using hk
    obtain ⟨z,hz,hz',hw⟩ := first_positive hd
    have hc' : D11.firstClaim x w i R (F k) ∈ D11.capClaims x w i R := by
      rw [Dictionary.capClaims_eq]
      refine List.mem_append_left _ (List.mem_map.mpr ⟨k,?_,rfl⟩)
      unfold Dictionary.boundary
      rw [he]
      simp
    exact ⟨z,Dictionary.far_mono x w i R (show k ≤ R by omega) hz',hw,
      in_need (hc _ hc') hz⟩

theorem geometric (hw : x.P.live w) (hi : i ≤ x.t) (hu : Window x w U i R)
    (hl : R ≤ D10.limit L p x) (hb : R ≤ B) (hp : RemotePositive x w U i R)
    (ht : Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞)) :
    Certificate L p x w a U B := by
  obtain ⟨k,hk,hk',hc|⟨j,hj,hf,hz⟩⟩ := cap_witness ht
  · exact cycle hi (hu.mem hi (by omega) (by omega)) hk (hk'.trans hl) (hk'.trans hb) hc
  have hm := (Dictionary.ball_iff x _ _ _).mpr hz
  by_cases hnear : j ∈ D11.band x.t i R
  · exact excess hw hi hu hk hk' (hk'.trans hl) (hk'.trans hb) hj (hu (mem_image_of_mem _ hnear))
      (by unfold D10.near; omega) hm
  have hremote : ¬ Disjoint (Dictionary.far x w i R R) (D11.path x w) := by
    refine not_disjoint_iff.mpr ⟨_,mem_sdiff.mpr ⟨x.P.gsBall_mono hk' _ hm,?_⟩,
      mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
    intro h
    obtain ⟨n,hn,he⟩ := mem_image.mp h
    exact hnear (Reports.simple x w hw n j ((mem_Icc.mp hn).2.trans (min_le_left _ _))
      hj he ▸ hn)
  obtain ⟨z,hz,hp',hz'⟩ := hp hremote
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hp'
  have hlt := Nat.le_of_lt_succ (mem_range.mp hl')
  obtain ⟨hball,hno⟩ := mem_sdiff.mp hz
  refine excess hw hi hu (hk.trans hk') le_rfl hl hb hlt hz' ?_ hball
  rintro ⟨h₁,h₂⟩
  exact hno (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,le_min hlt h₂⟩))

theorem claim_window {c : D11.Claim x.V} (hc : c ∈ D11.claims L p x w r.parts r.neg)
    (h : R ≤ c.test.width) : Window x w (need w r) c.anchor R := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have := mem_Icc.mp hj
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_right _
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,mem_toList.mpr
      (mem_Icc.mpr ⟨by omega,by omega⟩)⟩)))))

theorem star_mem (h : i ∈ D11.margin L p x w r.parts r.neg) :
    D11.starClaim x w i ∈ D11.claims L p x w r.parts r.neg :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr h,rfl⟩)

theorem star_positive (h : i ∈ D11.margin L p x w r.parts r.neg) :
    RemotePositive x w (need w r) i 2 := by
  intro hn
  obtain ⟨z,hz,hp⟩ := not_disjoint_iff.mp hn
  exact ⟨z,hz,hp,in_need (star_mem h) (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hp⟩)⟩

theorem row_geometric {I : Part d x.t} {q : D4.Inc d}
    (hw : x.P.live w) (hI : I ∈ r.parts) (hq : q ∈ D4.rows I.recd)
    (hi : q.1.pos ≤ x.t) (hr : R = D11.reach L I.recd q.1)
    (hl : R ≤ D10.limit L p x) (hb : R ≤ B)
    (ht : Geo3.aPlus x.P.GS (D6.vertex x w) x.t q.1.pos ≤ (R : ℕ∞)) :
    Certificate L p x w a (need w r) B := by
  obtain ⟨k,hk,hk',_⟩ := cap_witness ht
  have hc (c) (h : c ∈ D11.capClaims x w q.1.pos R) :
      c ∈ D11.claims L p x w r.parts r.neg := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨I,hI,
      List.mem_flatMap.mpr ⟨q,hq,List.mem_append_left _ ?_⟩⟩)
    simpa only [← hr,if_neg (show R ≠ 0 by omega)] using h
  have hu : Window x w (need w r) q.1.pos R := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp hj
    have hrow := List.of_mem_zip hq
    refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨I,hI,List.mem_flatMap.mpr ⟨_,hrow.1,mem_toList.mpr ?_⟩⟩))))
    unfold D11.rowBand D11.band
    rw [← hr]
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact geometric hw hi hu hl hb (threshold_positive (hk.trans hk') hc) ht

end Geo


section Fixed
variable {a : D6.Draw x} {i j k B : ℕ}

theorem fixed_ticket {c : Ticket x.V} (hi : i ≤ x.t) (hk : 1 ≤ k)
    (hl : k ≤ D10.limit L p x)
    (hs : i ∈ permanents x.P v ∨ ∃ t, D10.shortAt L x v i k t)
    (hc : c ∈ D10.fixedTickets L x v (i,k)) : c ∈ D10.tickets L p x v a := by
  classical
  have hm : (i,k) ∈ D10.supplement L p x v :=
    mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_Icc.mpr ⟨hk,hl⟩⟩,
      hs.imp_left fun hp => ⟨i,hp,Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩)
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_,mem_toList.mpr hm,hc⟩)))

theorem miss_transfer (he : D10.fact x w i = D10.fact x v j)
    (hm : i ∈ SCB25.missBare x.P w) : j ∈ SCB25.missBare x.P v := by
  have h₁ := left_end he
  have h₂ := right_end he
  have e : SCB25.bareVtx x.P w i = SCB25.bareVtx x.P v j := congrArg Prod.fst he
  have hp : D6.previous x w i = D6.previous x v j := congrArg (fun z => z.2.1) he
  simp only [SCB25.missBare,mem_filter,mem_Icc] at hm ⊢
  simp only [D6.previous,if_neg (by omega : i ≠ 0),if_neg (by omega : j ≠ 0),
    Option.some.injEq] at hp
  change SCB25.bareVtx x.P w (i-1) = SCB25.bareVtx x.P v (j-1) at hp
  rw [← hp,← e]
  exact ⟨by omega,hm.2⟩

theorem short_transfer {t : Fin d} (he : D10.fact x w i = D10.fact x v j)
    (hm : D10.shortAt L x w i k t) : D10.shortAt L x v j k t := by
  have e : D6.vertex x w i = D6.vertex x v j := congrArg Prod.fst he
  have hp : D6.previous x w i = D6.previous x v j := congrArg (fun z => z.2.1) he
  have eq : D4.slotRoot x w i t = D4.slotRoot x v j t := by
    unfold D4.slotRoot
    change (x.P.slots (D6.vertex x w i) (D6.previous x w i) t).bind _ =
      (x.P.slots (D6.vertex x v j) (D6.previous x v j) t).bind _
    rw [e,hp]
  simpa only [D10.shortAt,D4.depth,eq] using hm

theorem short {t : Fin d} (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ U)
    (hk : 1 ≤ k) (hl : k ≤ D10.limit L p x) (hb : k ≤ B) (hs : D10.shortAt L x w i k t) :
    Certificate L p x w a U B := by
  classical
  refine ⟨_,hz,none,by simp,.short t.val,k,0,hb,?_⟩
  intro v _ ha
  obtain ⟨j,hj,he⟩ := ha i hi hz
  have eq : D6.vertex x w i = D6.vertex x v j := congrArg Prod.fst he
  have ht := short_transfer he hs
  rw [eq]
  refine ⟨D10.deterministic (j,k),rfl,rfl,fixed_ticket hj hk hl (.inr ⟨t,ht⟩) ?_⟩
  unfold D10.fixedTickets D10.attach
  refine List.mem_map.mpr ⟨(none,Reason.short t.val),List.mem_append_right _
    (List.mem_filterMap.mpr ⟨t,List.mem_finRange _,?_⟩),rfl⟩
  exact if_pos ht

theorem endpoint (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ U)
    (hl : 1 ≤ D10.limit L p x) (hb : 1 ≤ B) (hs : i = 0 ∨ i = x.t) :
    Certificate L p x w a U B := by
  classical
  refine ⟨_,hz,none,by simp,.endpoint,1,0,hb,?_⟩
  intro v _ ha
  obtain ⟨j,hj,he⟩ := ha i hi hz
  have eq : D6.vertex x w i = D6.vertex x v j := congrArg Prod.fst he
  have ht : j = 0 ∨ j = x.t := by
    have := left_end he
    have := right_end he
    omega
  have hm : j ∈ permanents x.P v := by
    rcases ht with rfl|rfl
    · exact (SCB25.mem_permBare_ends x.P v).1
    · exact (SCB25.mem_permBare_ends x.P v).2
  rw [eq]
  refine ⟨D10.deterministic (j,1),rfl,rfl,fixed_ticket hj le_rfl hl (.inl hm) ?_⟩
  unfold D10.fixedTickets D10.attach
  exact List.mem_map.mpr ⟨(none,Reason.endpoint),by simp [ht],rfl⟩

theorem missing (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ U)
    (hl : 1 ≤ D10.limit L p x) (hb : 1 ≤ B) (hs : i ∈ SCB25.missBare x.P w) :
    Certificate L p x w a U B := by
  classical
  refine ⟨_,hz,none,by simp,.missing,1,0,hb,?_⟩
  intro v _ ha
  obtain ⟨j,hj,he⟩ := ha i hi hz
  have eq : D6.vertex x w i = D6.vertex x v j := congrArg Prod.fst he
  have ht := miss_transfer he hs
  rw [eq]
  refine ⟨D10.deterministic (j,1),rfl,rfl,fixed_ticket hj le_rfl hl
    (.inl (SCB25.mem_permBare_of_miss x.P v ht)) ?_⟩
  unfold D10.fixedTickets D10.attach
  exact List.mem_map.mpr ⟨(none,Reason.missing),by simp [ht],rfl⟩

def Obstacle (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ i ∈ permanents x.P w, i ∈ D11.margin L p x w r.parts r.neg

theorem permanent (hw : x.P.live w) (hl : 2 ≤ D10.limit L p x) (hb : 2 ≤ B)
    (h : Obstacle w r) : Certificate L p x w a (need w r) B := by
  obtain ⟨i,hp,hm⟩ := h
  have hi := Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P w hp))
  have hu : Window x w (need w r) i 2 := claim_window (star_mem hm) (by change 2 ≤ 7; decide)
  have hz : D6.vertex x w i ∈ need w r := hu.mem hi (by omega) (by omega)
  change i ∈ PermOf x.P.GS (D6.vertex x w) (SCB25.missBare x.P w) x.t at hp
  rcases mem_union.mp hp with hp|hp
  · rcases mem_union.mp hp with he|he
    · exact endpoint hi hz (by omega) (by omega) (by simpa using he)
    · exact missing hi hz (by omega) (by omega) he
  · obtain ⟨_,j,hj⟩ := mem_filter.mp hp
    obtain ⟨hj,hid⟩ := mem_filter.mp hj
    refine geometric hw hi hu hl hb (star_positive hm) ?_
    have hv := x.P.sdl_bareLive_of_live w hw
    rw [D6.vertex_eq x w hv] at hid ⊢
    exact P19.cap (ConcreteD.N.bb_backbone_proof x.P w hv).1 hi
      (Nat.le_of_lt_succ (mem_range.mp hj)) hid

/-- A singleton correction component must come from an obstacle, because
there are no recorded parts that could forbid its numerical name. -/
theorem correction (hw : x.P.live w) (hr : r ∈ D11.records L p x w) (h : r.parts = []) :
    Obstacle w r := by
  classical
  obtain ⟨_,hs,hconn⟩ := Contour.record_data p x L w r hr
  have hn : r.neg.Nonempty := by
    by_contra he
    have ht := hconn.1
    simp [D11.footprints,h,not_nonempty_iff_eq_empty.mp he] at ht
  obtain ⟨a,ha⟩ := hn
  have hmem := mem_powerset.mp (mem_filter.mp hs).1 ha
  obtain ⟨n,hn,he⟩ := mem_image.mp (mem_filter.mp hmem).2
  have hb : D9.forbidden L p x w r.parts n := (mem_filter.mp hn).2
  simp only [D9.forbidden,h,List.not_mem_nil,false_and,exists_false,or_false] at hb
  obtain ⟨j,hj,hobs⟩ := not_disjoint_iff.mp hb
  have hcore : j ∈ D11.core L p x w r.parts r.neg := by
    refine mem_union_right _ (mem_biUnion.mpr ⟨a,ha,?_⟩)
    rw [← he]
    change j ∈ D11.pad x w (D9.address L p x w n).val
    rwa [address_pad L p x w hw,← Dictionary.key_pad]
  obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hobs
  have ht := Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P w hi))
  simp only [padIv,ell0,mem_Icc] at hij
  exact ⟨i,hi,mem_biUnion.mpr ⟨j,hcore,mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩

end Fixed


section Active

open private P5.in_product from CritFPTAS.CA1V2_P5

theorem wall {I : Part d x.t} (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hr : r ∈ D11.records L p x w) (hI : I ∈ r.parts)
    (h : I.recd.base.tkind = .wall) : Obstacle w r := by
  classical
  have hc := (Contour.record_data p x L w r hr).1
  have hp := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have hs := ((hp.resolve_left (List.ne_nil_of_mem hI)).2.1 I hI).2.2
  rw [if_pos h] at hs
  obtain ⟨i,hi,hl,hu⟩ := hs.2.1
  have hfirst := (A1.P2.coverLocalAll L p x w r hR hg hr I hI).term
  have ht := Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P w hi))
  have hm : i ∈ D11.raw L x I := by
    refine mem_union_right _ (mem_inter.mpr
      ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
        mem_range.mpr (Nat.lt_succ_of_le ht)⟩)
    simp only [IRec.pad,padIv,mem_Icc,ell0]
    change _ ∧ i ≤ I.recd.base.last + L.block.g - 1
    change i ≤ I.recd.base.last at hu
    omega
  refine ⟨i,hi,mem_biUnion.mpr ⟨i,mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨I,hI,mem_toList.mpr hm⟩)),?_⟩⟩
  exact mem_Icc.mpr ⟨Nat.sub_le _ _,le_min ht (Nat.le_add_right _ _)⟩

/-- In an actual non-wall frame both possible decoration costs vanish
when all its rows are static. -/
theorem plain {I : Part d x.t} (hr : r ∈ D11.records L p x w) (hI : I ∈ r.parts)
    (hn : I.recd.base.tkind ≠ .wall)
    (ha : ∀ q ∈ D4.rows I.recd, q.1.isStatic = true) :
    I.recd.base.implicitShape = true := by
  classical
  have hc := (Contour.record_data p x L w r hr).1
  have hp := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have hd := (hp.resolve_left (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hfs,hf⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,hw,he⟩ := List.mem_filterMap.mp hf
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hI
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
    obtain ⟨F,hF,hG⟩ := P5.in_product hw hG
    obtain ⟨a,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    change D4.kind (D4.terminal a) ≠ .wall at hn
    change ∀ q ∈ (qs.map Prod.fst).zip (qs.map Prod.snd), q.1.isStatic = true at ha
    have eq : (qs.map Prod.fst).zip (qs.map Prod.snd) = qs := by
      clear * - qs
      induction qs with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [eq] at ha
    have hz : D4.added a = 0 := by
      unfold D4.added
      split
      · rfl
      · rename_i _ _ _ he
        rw [he] at hn
        exact (hn rfl).elim
    have hall (row) (h : row ∈ qs.map Prod.fst) : row.isStatic = true := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact ha q hq
    have haux : ((qs.map Prod.fst).map D4.auxGrade).sum = 0 := by
      apply List.sum_eq_zero
      intro n hm
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hm
      have he := hall row hr
      simp only [RowD.isStatic,Bool.and_eq_true,decide_eq_true_eq] at he
      simp [D4.auxGrade,he.1.1.1]
    simp only [IRec.implicitShape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨hn,hall⟩,hz⟩,haux⟩
  · contradiction

theorem active (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w) (ho : ¬ Obstacle w r) :
    ∃ I ∈ r.parts, ∃ q ∈ D4.rows I.recd, q.1.isStatic ≠ true := by
  classical
  have hc := (Contour.record_data p x L w r hr).1
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil _ (mt (correction hw hr) ho)
  by_contra! ha
  have him (J) (hj : J ∈ r.parts) :=
    plain hr hj (mt (wall hR hg hr hj) ho) (ha J hj)
  obtain ⟨J,hj,hjt⟩ := (of_decide_eq_true (List.mem_filter.mp hc).2).2 I hi (him I hi)
  obtain ⟨q,hq,ht⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hjt)
  have h := him J hj
  simp only [IRec.implicitShape,Bool.and_eq_true,List.all_eq_true] at h
  have he := h.1.1.2 q hq
  simp only [RowD.isStatic,Bool.and_eq_true] at he
  rw [Option.isNone_iff_eq_none.mp he.1.2] at ht
  cases ht

theorem row_value {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {η : Ω L p x}
    {I : Part d x.t} {q : D4.Inc d} (hI : I ∈ r.parts) (hq : q ∈ D4.rows I.recd)
    (h : AH.setE1 (piece Q L p x w ρ r.parts η) ≠ 0) :
    ∃ v, D8.row L p x w η I.recd q v ≠ 0 := by
  by_contra! hz
  have he : D8.scalar L p x w η Q ρ I = fun _ => 0 := by
    funext v
    unfold D8.scalar
    exact mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨q,hq,hz v⟩))
  have hjet : jet Q L p x w ρ η I = 0 := by
    simp [jet,he,taylorCoef]
  exact h ((congrArg AH.setE1 (show piece Q L p x w ρ r.parts η = 0 from
    List.prod_eq_zero (List.mem_map.mpr ⟨I,hI,hjet⟩))).trans (map_zero _))

end Active


section Routing
open private P17.port from CritFPTAS.CA1V2_P17
open private SCLevelsN1518.N.exists_euler_tour from CritFPTAS.SCLevelsN1518N_n11_piece_tour

/-- The separator-free encoding of a chain followed by its reverse.
The extra tail makes the induction independent of the issuer. -/
theorem out_back (u : x.V) (vs : List x.V) (hc : (u :: vs).IsChain x.P.GS.Adj) :
    ∃ (s : Code d) (ys : List x.V), s.length = 2 * vs.length ∧
      Fin.last (d+1) ∉ s ∧ vs ⊆ ys ∧ (u :: ys).getLast? = some u ∧
      ∀ (root : x.V) (t : Code d),
        AH.decodeFrom x.P root u (s ++ t) = ys ++ AH.decodeFrom x.P root u t := by
  induction vs generalizing u with
  | nil => exact ⟨[],[],by simp⟩
  | cons v vs ih =>
    obtain ⟨huv,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨s,ys,hlen,hn,hsub,_,hdec⟩ := ih v hc
    obtain ⟨a,ha,ea⟩ := P17.port x huv
    obtain ⟨b,hb,eb⟩ := P17.port x huv.symm
    have ha' : Fin.last (d+1) ≠ a := fun h => ha (congrArg Fin.val h.symm)
    have hb' : Fin.last (d+1) ≠ b := fun h => hb (congrArg Fin.val h.symm)
    refine ⟨a :: (s ++ [b]), v :: (ys ++ [u]), by simp [hlen]; omega,
      by simp [ha',hb',hn], ?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (hsub hz))
    · change ((u :: v :: ys) ++ [u]).getLast? = some u
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    · intro root t
      simp only [List.cons_append,List.append_assoc,AH.decodeFrom,if_neg ha,ea]
      rw [hdec]
      simp [AH.decodeFrom,hb,eb]

theorem tour (u : x.V) (S C : Finset x.V) (hc : SCLevelsN1518.isConn x.P.GS C)
    (hu : u ∈ C) (hs : S ⊆ C) (hl : 4*(C.card-1) ≤ cutL p.CQ x.n x.s) :
    ∃ s, D11.planWalk p x u S = some s ∧ s.length ≤ 4*(C.card-1) := by
  obtain ⟨l,hlen,hhead,hc',_,hcov⟩ :=
    SCLevelsN1518.N.exists_euler_tour x.P.GS C.card rfl hc hu
  obtain ⟨vs,rfl⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨s,ys,hslen,hn,hsub,hend,hdec⟩ := out_back (x := x) u vs hc'
  simp only [List.length_cons] at hlen
  have he : s.length = 4 * (C.card - 1) := by omega
  have hdecode : AH.decode x.P u s = u :: ys := by
    unfold AH.decode
    congr 1
    simpa [AH.decodeFrom] using hdec u []
  rw [← he]
  refine altKimi.planWalk_le (p := p) (x := x) u S s (he.le.trans hl) hn ?_ (by rwa [hdecode])
  intro z hz
  rw [hdecode,List.mem_toFinset]
  exact List.cons_subset_cons _ hsub (hcov z (hs hz))

end Routing


section Length

def route (w : Word d x.t) (r : D11.Record L p x) :=
  need w r ∪ D11.marks L p x w r ∪ ((Dictionary.namesOf L p x w r).map Prod.fst).toFinset

def price (r : D11.Record L p x) :=
  L.charge * (D8.zGrade r.parts + D11.signCost L p x r.neg)

/-- A sufficient volume estimate in terms of distinct sites and descriptor
lengths. No reference to the existence of a walk, code or report. -/
def Volume (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ (C : Finset x.V) (K : ℕ), SCLevelsN1518.isConn x.P.GS C ∧ route w r ⊆ C ∧
    let n := 4 * (C.card - 1)
    (∀ vs : List x.V, vs.Nodup → vs.length ≤ n+1 →
      (vs.map fun v => (D11.details x w r.parts v).length).sum ≤ K) ∧
    n + 4 * (3 * (n + 1) +
      ((Dictionary.namesOf L p x w r).map fun a => 2 * a.2.2.length + 4).sum +
        (Dictionary.tailOf L p x w r).length + K) + 8 ≤ price r

theorem code (hg : 1 ≤ L.block.g) (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hvol : Volume w r) (hb : price r ≤ cutL p.CQ x.n x.s) :
    ∃ s, D11.recordCode L p x w r = some s ∧ s.length ≤ cutL p.CQ x.n x.s := by
  classical
  obtain ⟨C,K,hc,hsub,hK,h⟩ := hvol
  let z := D6.vertex x w (D11.issuer x w (need w r))
  have hu : z ∈ need w r :=
    (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w _ _)
      (Contour.record_nonempty p x L w hg hw r hr)).2
  have hz : z ∈ C := hsub (mem_union_left _ (mem_union_left _ hu))
  have hle : 4 * (C.card - 1) ≤ cutL p.CQ x.n x.s := by omega
  obtain ⟨b,hwalk,hl⟩ := tour z _ _ hc hz hsub hle
  have he : ∃ s, D11.recordCode L p x w r = some s := by
    change ∃ s, D11.frame p x z (need w r) (D11.marks L p x w r)
      (Dictionary.namesOf L p x w r) (Dictionary.tailOf L p x w r)
      (D11.details x w r.parts) = some s
    unfold D11.frame
    unfold route at hwalk
    simp only [hwalk]
    exact ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := he
  obtain ⟨b',hw',hlen⟩ := B1.recordCode_length_le_linear w r hs
  have eq : b = b' := Option.some.inj (hwalk.symm.trans hw')
  subst b'
  refine ⟨s,hs,hlen.trans ?_⟩
  have hsum := hK (AH.decode x.P z b).dedup (List.nodup_dedup _) <|
    (List.dedup_sublist _).length_le.trans ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hl))
  apply le_trans _ (h.trans hb)
  exact Nat.add_le_add_right (Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl))
      _) _) hsum))) _

end Length


end CritFPTAS.CA1V2J.P22.K.A2.CX
end
