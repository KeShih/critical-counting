import CritFPTAS.CA1V2_P22K_B2_Final
/-! Replace the demand branches of a record without shortening it. The new
branch consumes exactly the prescribed flags. The old polynomial is a
multiple of the new polynomial, so retention is preserved. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe atSite)
open D10 (Trial Code)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}
  {n : ℕ} {b : Trial}

open ConcreteC (vEnc)

private theorem first_clear (w : Word d x.t) (i r : ℕ) (U : Finset x.V) :
    Disjoint (D11.firstClaim x w i r U).test.bad (D11.path x w) := by
  let l := (U ∩ D11.path x w).toList.mergeSort (fun u v => decide (vEnc u ≤ vEnc v))
  have hp : l.Pairwise (fun a b => vEnc a ≤ vEnc b) :=
    (List.pairwise_mergeSort (le := fun a b : x.V => decide (vEnc a ≤ vEnc b))
      (fun _ _ _ h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
      (fun a b => by simp [le_total]) _).imp (fun h => of_decide_eq_true h)
  apply disjoint_left.mpr
  intro a ha ht
  obtain ⟨hu,hv⟩ := mem_filter.mp ha
  have hm : a ∈ l := by simp [l,hu,ht]
  change ∀ b ∈ l.head?.toFinset, vEnc a < vEnc b at hv
  generalize l = ys at hp hm hv
  cases ys with
  | nil => contradiction
  | cons b l =>
    have h := hv b (by simp)
    rcases List.mem_cons.mp hm with rfl|hm
    · exact lt_irrefl _ h
    · exact h.not_ge ((List.pairwise_cons.mp hp).1 _ hm)

theorem full_clear {r : D11.Record L p x} {a : Probe x.V} {c : Bool}
    (ha : (a,c) ∈ D11.demands L p x w r) (hf : a.full = true) :
    Disjoint a.bad (D11.path x w) := by
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ha
  cases he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp hu)).1)
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact sdiff_disjoint
  obtain ⟨I,_,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨q,_,hb⟩ := List.mem_flatMap.mp hb
  rcases List.mem_append.mp hb with hb|hb
  · split at hb
    · contradiction
    rw [Dictionary.capClaims_eq] at hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact first_clear _ _ _ _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      contradiction
  · unfold D11.changeClaims at hb
    split at hb
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact first_clear _ _ _ _
    · contradiction

theorem clear_near {r : D11.Record L p x} {a : Probe x.V} {c : Bool}
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (ha : (a,c) ∈ D11.demands L p x w r) :
    (c = true → D11.near13 x w a = 1) ∧
    (a.full = true → c = true ∧ D11.near14 x w a = 1) := by
  have hc := (demand_probe L p x w hw r hr ha).2
  have hh (hf : a.full = true) : c = true := by
    simpa [D11.absent,hf,full_clear ha hf] using hc
  have hi : atSite x w a.center ≤ x.t+1 := by
    unfold atSite
    cases he : (List.range (x.t+1)).find? (fun i => D6.vertex x w i == a.center) with
    | none => exact le_rfl
    | some i => exact (List.mem_range.mp (List.mem_of_find?_eq_some he)).le
  constructor
  · intro h
    rw [D11.near13_eq]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hy
    have hj : i < atSite x w a.center := by
      simp only [List.mem_range'_1] at hi'
      omega
    apply if_neg
    intro hz
    cases hf : a.full with
    | true => exact disjoint_left.mp (full_clear ha hf) hz (mem_image_of_mem _ (mem_range.mpr (hj.trans_le hi)))
    | false =>
      have hd : Disjoint a.bad (D11.sites x w (range (atSite x w a.center))) := by
        simpa [D11.absent,hf] using hc.symm.trans h
      exact disjoint_left.mp hd hz (mem_image_of_mem _ (mem_range.mpr hj))
  · intro hf
    refine ⟨hh hf,?_⟩
    rw [D11.near14_eq]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_range'_1] at hi'
    exact if_neg fun hz => disjoint_left.mp (full_clear ha hf) hz
      (mem_image_of_mem _ (mem_range.mpr (by omega)))

theorem clear_actual (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    {v : Word d x.t} (hv : x.P.live v) (hn : n ≤ x.t) {s : Code d} (hs : D11.pieces s = [s])
    {r : D11.Record L p x} (hm : r ∈ D11.matching L p x v (Reports.snap x w n hn s) s)
    {a : Probe x.V} {c : Bool} (ha : (a,c) ∈ D11.demands L p x v r) (hf : a.full = true) :
    D11.near13 x w a = 1 ∧ D11.near14 x w a = 1 := by
  have hrec := (List.mem_filter.mp hm).1
  have h := Dictionary.agrees_of_match L p x w v hw hv n hn s s (by simp [hs]) r hm
  obtain ⟨i,hi,he,hu⟩ := Dictionary.demand_band L p x v hr hg r hrec a c ha
  obtain ⟨j,hj,hraw⟩ := h i hi (hu (mem_image.mpr ⟨i,mem_Icc.mpr (by omega),rfl⟩))
  have hvw : D6.vertex x v i = D6.vertex x w j := congrArg Prod.fst hraw
  have ei : atSite x v a.center = i := he.symm ▸ atSite_vertex x v hv ⟨i,by omega⟩
  have ej : atSite x w a.center = j := (he.trans hvw).symm ▸ atSite_vertex x w hw ⟨j,by omega⟩
  obtain ⟨h13,h14⟩ := clear_near hv hrec ha
  constructor
  · rw [← h13 (h14 hf).1]
    simp only [D11.near13,D11.preceding,ei,ej,Dictionary.before x w v hw h hi hj hu hvw a]
  · rw [← (h14 hf).2]
    simp only [D11.near14,D11.following,ei,ej,Dictionary.after x w v hw hv h hi hj hu hvw a]


/-- An address carried by this record can consume a chosen flag. Full
tests carry a late marker, and their entire following window is clear. -/
def Ready (w : Word d x.t) (F : Des L p x → Bool) (ws : List (Write (Des L p x)))
    (t : Trace.Term L p x) : Prop :=
  ∀ q ∈ ws, q = .early q.addr (if F q.addr then .flag else .empty) .empty ∧
    ∀ a ∈ D11.probes L p x, D11.desc L p x a = some q.addr → a.full = true →
      q.addr ∈ t.full ∧ D11.near13 x w a = 1 ∧ D11.near14 x w a = 1

private theorem ready_step (F : Des L p x → Bool) {v : Word d x.t}
    {r : D11.Record L p x} (hv : x.P.live v) (hr : r ∈ D11.records L p x v)
    {a : Probe x.V} {c : Bool} (ha : (a,c) ∈ D11.demands L p x v r)
    (hc : a.full = true → D11.near13 x w a = 1 ∧ D11.near14 x w a = 1)
    (hj : D11.desc L p x a = some j) :
    ∃ s ∈ Trace.demand L p x v a c, ∃ t ∈ s.e,
      t.pol ∣ 1 ∧ Ready w F s.writes t := by
  have hp := (demand_probe L p x v hv r hr ha).1
  have ready (t : Trace.Term L p x) (ht : a.full = true → j ∈ t.full) :
      Ready w F [.early j (if F j then .flag else .empty) .empty] t := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    refine ⟨rfl,?_⟩
    intro a' ha' he hf
    have := desc_injective L p x ha' hp he hj
    subst a'
    exact ⟨ht hf,hc hf⟩
  obtain ⟨h13,h14⟩ := clear_near hv hr ha
  unfold Trace.demand
  rw [hj]
  cases hf : a.full with
  | true =>
    obtain ⟨rfl,hn⟩ := h14 hf
    have hh := h13 rfl
    cases e : F j <;>
      simp [Trace.pureTerm,Trace.Term.join,Trace.times,hn,hh] <;>
      first | exact Or.inl (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],full := [j],pol := 1} (by simp))
            | exact Or.inr (Or.inr (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],full := [j],pol := 1} (by simp)))
  | false =>
    cases c with
    | true =>
      have hh := h13 rfl
      cases e : F j <;> simp [Trace.pureTerm,Trace.Term.join,Trace.times,hh]
      · exact Or.inl (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],pol := 1} (by simp [hf]))
      · exact Or.inr (Or.inr (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],pol := 1} (by simp [hf])))
    | false =>
      cases e : F j <;> simp [Trace.pureTerm,Trace.Term.join,Trace.times]
      · exact Or.inl (Or.inl (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],pol := 1} (by simp [hf])))
      · exact Or.inr (Or.inr (by simpa [e,Trace.fullId] using ready {ids := [Trace.fullId j],pol := -1} (by simp [hf])))

private theorem ready_combine (F : Des L p x → Bool) {v : Word d x.t}
    {r : D11.Record L p x} (hv : x.P.live v) (hr : r ∈ D11.records L p x v)
    {ls : List (Probe x.V × Bool)} (hl : ls ⊆ D11.demands L p x v r)
    (hc : ∀ a c, (a,c) ∈ D11.demands L p x v r → a.full = true → D11.near13 x w a = 1 ∧ D11.near14 x w a = 1)
    {ss} (hs : ss ∈ D4.product (ls.map fun q => Trace.demand L p x v q.1 q.2)) :
    ∃ ys ∈ D4.product (ls.map fun q => Trace.demand L p x v q.1 q.2),
      ∃ t ∈ (Trace.combine ys).e, t.pol ∣ 1 ∧ Ready w F (Trace.combine ys).writes t := by
  induction ls generalizing ss with
  | nil => exact ⟨[],List.mem_singleton_self _,{pol := 1},List.mem_singleton_self _,dvd_refl _,by simp [Ready,Trace.combine]⟩
  | cons q ls ih =>
    obtain ⟨s,h₁,h₂⟩ := List.mem_flatMap.mp hs
    obtain ⟨l,h₃,rfl⟩ := List.mem_map.mp h₂
    obtain ⟨ys,hy,t,ht,hd,hw⟩ := ih (fun _ hm => hl (List.mem_cons_of_mem _ hm)) h₃
    obtain ⟨j,hj,_⟩ := List.mem_flatMap.mp h₁
    have hm := hl List.mem_cons_self
    obtain ⟨s',hs',t',ht',hd',hw'⟩ := ready_step F hv hr (a := q.1) (c := q.2) hm
      (hc _ _ hm) (j := j) (by simpa using hj)
    refine ⟨s'::ys,List.mem_flatMap.mpr ⟨_,hs',List.mem_map.mpr ⟨_,hy,rfl⟩⟩,
      t'.join t,List.mem_flatMap.mpr ⟨_,ht',List.mem_map.mpr ⟨_,ht,rfl⟩⟩,
      by simpa only [Trace.Term.join,mul_one] using mul_dvd_mul hd' hd,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with h|h
    · refine ⟨(hw' _ h).1,fun a ha he hf => ?_⟩
      obtain ⟨h₄,h₅⟩ := (hw' _ h).2 a ha he hf
      exact ⟨List.mem_append_left _ h₄,h₅⟩
    · refine ⟨(hw _ h).1,fun a ha he hf => ?_⟩
      obtain ⟨h₄,h₅⟩ := (hw _ h).2 a ha he hf
      exact ⟨List.mem_append_right _ h₄,h₅⟩


def Rebranch (w : Word d x.t) (F : Des L p x → Bool)
    (a a' : Run.Event L p x) : Prop :=
  a'.length = a.length ∧ a'.term.ids = a.term.ids ∧ a'.term.neg = a.term.neg ∧
  a'.term.pol ∣ a.term.pol ∧ a'.writes.map Write.addr = a.writes.map Write.addr ∧
  Ready w F a'.writes a'.term

theorem reset_record (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (F : Des L p x → Bool) {row : List (Run.Event L p x)}
    (hrw : row ∈ (rows Q L p x w ρ u).filter isRcd)
    {a} (ha : a ∈ row) : ∃ a' ∈ row, Rebranch w F a a' := by
  obtain ⟨hrs,hk⟩ := List.mem_filter.mp hrw
  obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u hrs
  have hb : trialKind b = .rcd := by rw [isRcd_offers] at hk; simpa using hk
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,dvd_refl _,rfl,by simp [Ready]⟩
  obtain ⟨l,hl,hl'⟩ := List.mem_flatMap.mp ha
  obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp hl'
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  suffices h : ∃ s' ∈ Trace.select Q L p x u (D11.byKey x w ρ k) (G l) b (List.ofFn l.2),
      ∃ t' ∈ s'.e, t'.ids = t.ids ∧ t'.neg = t.neg ∧ t'.pol ∣ t.pol ∧
        s'.writes.map Write.addr = s.writes.map Write.addr ∧ Ready w F s'.writes t' by
    obtain ⟨s',hs',t',ht',h'⟩ := h
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hl,List.mem_flatMap.mpr
      ⟨_,hs',List.mem_map.mpr ⟨_,ht',rfl⟩⟩⟩),rfl,h'⟩
  rw [Dictionary.select_record_eq L p x Q (by omega) _ u _ b hb,
    (Reports.frame_report p x w hw k b hf l).2] at hs ⊢
  split at hs
  · rename_i hsel
    rw [if_pos hsel]
    simp only [Trace.lookup] at hs ⊢
    split at hs
    · contradiction
    · rename_i v' rs he
      obtain ⟨v'',hv'',heq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      obtain ⟨hv₁,hv₂⟩ := Prod.mk.inj heq
      subst v' rs
      have hv : x.P.live v'' := (mem_filter.mp (mem_toList.mp hv'')).2
      obtain ⟨r,hm,hr'⟩ := List.mem_flatMap.mp hs
      obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp hr'
      obtain ⟨es,hes,rfl⟩ := List.mem_map.mp he₀
      obtain ⟨y,hy₀,hz⟩ := List.mem_flatMap.mp ht
      obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hz
      obtain ⟨ys,hys,t',ht',hd,hw'⟩ := ready_combine F hv (List.mem_filter.mp hm).1
        (List.Subset.refl _) (w := w) (fun _ _ h => clear_actual hr hg hw hv _ hsel.2.2 hm h) hes
      have h₁ := Dictionary.combine_layout L p x v'' es _ hes
      have h₂ := Dictionary.combine_layout L p x v'' ys _ hys
      refine ⟨_,List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hys,rfl⟩,rfl⟩⟩,
        y.join t',List.mem_flatMap.mpr ⟨_,hy₀,List.mem_map.mpr ⟨_,ht',rfl⟩⟩,?_,?_,
        mul_dvd_mul (dvd_refl _) (hd.trans (one_dvd _)),h₂.1.trans h₁.1.symm,?_⟩
      · simp only [Trace.Term.join,(h₁.2 _ hz').1,(h₂.2 _ ht').1]
      · simp only [Trace.Term.join,(h₁.2 _ hz').2.2,(h₂.2 _ ht').2.2]
      · intro q hq
        refine ⟨(hw' _ hq).1,fun a ha he hf => ?_⟩
        obtain ⟨hu,hv⟩ := (hw' _ hq).2 a ha he hf
        exact ⟨List.mem_append_right _ hu,hv⟩
  · contradiction

def prepared (w : Word d x.t) (F : Des L p x → Bool) (R : List (Run.Event L p x)) :=
  ∀ a ∈ R, Ready w F a.writes a.term

theorem reset_rows (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (F : Des L p x → Bool) {rs : List (List (Run.Event L p x))}
    (hrs : rs ⊆ (rows Q L p x w ρ u).filter isRcd) (hR : R ∈ D4.product rs) :
    ∃ S ∈ D4.product rs, prepared w F S ∧
      (S.map Run.Event.length).sum = (R.map Run.Event.length).sum ∧
      (S.flatMap fun a => a.term.ids) = (R.flatMap fun a => a.term.ids) ∧
      (S.flatMap fun a => a.term.neg) = (R.flatMap fun a => a.term.neg) ∧
      (S.map fun a => a.term.pol).prod ∣ (R.map fun a => a.term.pol).prod ∧
      ((S.flatMap Run.Event.writes).map Write.addr) = ((R.flatMap Run.Event.writes).map Write.addr) := by
  induction rs generalizing R with
  | nil =>
    rw [List.mem_singleton.mp hR]
    exact ⟨[],List.mem_singleton_self _,by simp [prepared],rfl,rfl,rfl,dvd_refl _,rfl⟩
  | cons r rs ih =>
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hR
    obtain ⟨R,hR2,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a',ha',he,hi,hn,hp,hw',hr'⟩ := reset_record hr hg hw F (hrs List.mem_cons_self) ha
    obtain ⟨S,hS,hr'',he',hi',hn',hp',hw''⟩ := ih (fun _ h => hrs (List.mem_cons_of_mem _ h)) hR2
    refine ⟨a'::S,List.mem_flatMap.mpr ⟨_,ha',List.mem_map.mpr ⟨_,hS,rfl⟩⟩,
      List.forall_mem_cons.mpr ⟨hr',hr''⟩,?_,?_,?_,mul_dvd_mul hp hp',?_⟩ <;>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        he,hi,hn,hw',he',hi',hn',hw'']

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
