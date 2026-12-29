import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry
import CritFPTAS.CA1V2_P16K3_MatEnergy
import CritFPTAS.CA1V2_P7K_S1_1dG9_Land

/-!
# Counting continuations of the two arms of a matrix row

An input arm may end at an earlier vertex. Removing only its last
vertex leaves a simple path. That last vertex costs at most d+1 choices
and does not consume another route exponent.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteC SC.Words P16
open private SCB25.bareVtx_mem_S from CritFPTAS.SCB25N_pi_count_robs
open private altAgy.card_simple_ext_ge_two from CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1400

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d)

theorem by_fiber {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (k : ℕ)
    (hk : ∀ b ∈ S.image f, (S.filter fun a => f a = b).card ≤ k) :
    S.card ≤ (S.image f).card * k := by
  have hm : ∀ a ∈ S, f a ∈ S.image f := fun a ha => mem_image_of_mem f ha
  have he := sum_card_fiberwise_eq_card_filter (s := S) (t := S.image f) (g := f)
  rw [filter_eq_self.mpr hm] at he
  exact he.symm.le.trans ((sum_le_sum hk).trans (by rw [sum_const, smul_eq_mul]))

private lemma route_drop (pin : Bool) : ∀ (n : ℕ) (P : List x.V) (z : x.V),
    (P ++ [z]).Nodup → ∀ A ∈ D4.routes x pin n P z, A.dropLast.Nodup
  | 0,P,z,h,_,ha => by
    rw [List.mem_singleton.mp ha]
    simpa using (List.nodup_append.mp h).1
  | n+1,P,z,h,A,ha => by
    rcases List.mem_cons.mp ha with rfl|ha
    · simpa using (List.nodup_append.mp h).1
    obtain ⟨y,_,ha⟩ := List.mem_flatMap.mp ha
    split at ha
    · split at ha
      · rw [List.mem_singleton.mp ha]
        simpa using h
      · cases ha
    · rename_i hnew
      exact route_drop pin n (P ++ [z]) y (List.nodup_append.mpr
        ⟨h,by simp,fun a ha b hb he => hnew (by rwa [← List.mem_singleton.mp hb,← he])⟩) A ha

private lemma last_bound (P : List x.V) (hp : P ≠ []) (S : Finset (List x.V))
    (hs : ∀ A ∈ S, A.dropLast = P ∧ A.IsChain x.P.GS.Adj) : S.card ≤ d + 1 := by
  let u := P.getLast hp
  let f := fun A : List x.V => A.getLast?.getD u
  have he (A) (ha : A ∈ S) : A = P ++ [f A] := by
    have h := (hs A ha).1
    have hn : A ≠ [] := fun hh => hp (h.symm.trans (by rw [hh]; rfl))
    unfold f
    rw [List.getLast?_eq_some_getLast hn, Option.getD_some, ← h, List.dropLast_append_getLast hn]
  refine le_trans (card_le_card_of_injOn f (t := x.P.GS.neighborFinset u) ?_ ?_) ?_
  · intro A ha
    have hc := (hs A ha).2
    rw [he A ha] at hc
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((List.isChain_append.mp hc).2.2 u (List.getLast?_eq_some_getLast hp) (f A) rfl)
  · intro A ha B hb hab
    exact (he A ha).trans ((congrArg (fun v => P ++ [v]) hab).trans (he B hb).symm)
  · rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact x.P.GS_degree_le u

include hd in
private lemma pin_ext (k : ℕ) (P : List x.V) (hp : 2 ≤ P.length) (S : Finset (List x.V))
    (hs : ∀ A ∈ S, A.length = P.length + k ∧ P <+: A ∧ A.dropLast.Nodup ∧ A.IsChain x.P.GS.Adj) :
    S.card ≤ 2 * d ^ k := by
  cases k with
  | zero =>
    have hsub : S ⊆ {P} := by
      intro A ha
      obtain ⟨hl,⟨l,he⟩,_⟩ := hs A ha
      have ht := congrArg List.length he
      rw [List.length_append] at ht
      have hn : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simpa [hn] using he.symm
    exact (card_le_card hsub).trans (by simp)
  | succ k =>
    let T := S.image List.dropLast
    have hT (Q) (hq : Q ∈ T) :
        Q.length = P.length + k ∧ P <+: Q ∧ Q.Nodup ∧ Q.IsChain x.P.GS.Adj := by
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hq
      obtain ⟨hl,⟨l,he⟩,hnd,hch⟩ := hs A ha
      have hn : A ≠ [] := by intro h; simp [h] at hl
      have ht : l ≠ [] := by
        intro h
        rw [h,List.append_nil] at he
        rw [←he] at hl
        omega
      refine ⟨by rw [List.length_dropLast]; omega,?_,hnd,?_⟩
      · rw [← he,List.dropLast_append_of_ne_nil ht]
        exact ⟨_,rfl⟩
      · rw [← List.dropLast_append_getLast hn] at hch
        exact (List.isChain_append.mp hch).1
    have hcard : T.card ≤ d ^ k := by
      by_cases hne : T.Nonempty
      · obtain ⟨Q,hq⟩ := hne
        obtain ⟨_,ht,hn,hc⟩ := hT Q hq
        have hpnd := hn.sublist ht.sublist
        obtain ⟨tail,he⟩ := ht
        rw [← he] at hc
        exact altAgy.card_simple_ext_ge_two x x.P.GS x.P.GS_degree_le k P hp hpnd
          (List.isChain_append.mp hc).1 T hT
      · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
        exact Nat.zero_le _
    calc
      S.card ≤ T.card * (d+1) := by
        refine by_fiber S List.dropLast _ (fun Q hq => last_bound x Q ?_ _ ?_)
        · intro h
          have := (hT Q hq).1
          rw [h,List.length_nil] at this
          omega
        · intro A ha
          exact ⟨(mem_filter.mp ha).2,(hs A (mem_filter.mp ha).1).2.2.2⟩
      _ ≤ d ^ k * (2*d) := Nat.mul_le_mul hcard (by omega)
      _ = 2 * d ^ (k+1) := by rw [pow_succ]; ring

def IsLeg (w : Word d x.t) (j : ℕ) (s : Fin d) (L : List ℕ) : Prop :=
  ∃ pin, ∃ A ∈ D4.arms x w j s pin, L = A.map vEnc

def decode (L : List ℕ) := L.map (vDec x.P)

theorem leg_props (w : Word d x.t) (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j ≤ x.t) {s : Fin d}
    {L : List ℕ} (hl : IsLeg x w j s L) :
    (decode x L).dropLast.Nodup ∧ (decode x L).IsChain x.P.GS.Adj ∧ (decode x L).map vEnc = L := by
  obtain ⟨pin,A,ha,rfl⟩ := hl
  have hA : decode x (A.map vEnc) = A := by
    unfold decode
    rw [List.map_map]
    simp [Function.comp_def,vDec_vEnc]
  rw [hA]
  unfold D4.arms at ha
  cases hr : D4.slotRoot x w j s with
  | none => rw [hr] at ha; cases ha
  | some y =>
    rw [hr] at ha
    have hadj : x.P.GS.Adj (D6.vertex x w j) y := by
      unfold D4.slotRoot at hr
      obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hr
      split at he
      · rename_i hmem
        cases he
        exact ⟨(x.P.slot_adj _ _ _ _ hv).1, SCB25.bareVtx_mem_S x.P w hw hj, hmem⟩
      · cases he
    have hch : ([SCB25.bareVtx x.P w j] ++ [y]).IsChain x.P.GS.Adj := List.isChain_pair.mpr hadj
    have hnd : ([SCB25.bareVtx x.P w j] ++ [y]).Nodup := by
      have hne : SCB25.bareVtx x.P w j ≠ y := hadj.ne
      simp [hne]
    exact ⟨route_drop x pin _ _ y hnd A ha, P7K.S1.G9.routes_chain x pin _ _ y hch A ha, rfl⟩

include hd in
theorem leg_ext (w : Word d x.t) (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j ≤ x.t) (s : Fin d)
    (P : List ℕ) (hp : 2 ≤ P.length) (k : ℕ) (S : Finset (List ℕ))
    (hs : ∀ L ∈ S, IsLeg x w j s L ∧ L.length = P.length + k ∧ P <+: L) :
    S.card ≤ 2 * d ^ k := by
  have hi : Set.InjOn (decode x) (S : Set (List ℕ)) := by
    intro A ha B hb he
    have hA := (leg_props x w hw hj (hs A ha).1).2.2
    have hB := (leg_props x w hw hj (hs B hb).1).2.2
    exact hA.symm.trans ((congrArg (List.map vEnc) he).trans hB)
  rw [← card_image_of_injOn hi]
  refine pin_ext hd x k (decode x P) (by simpa [decode] using hp) _ ?_
  intro A ha
  obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
  obtain ⟨hl,hlen,hpfx⟩ := hs L hL
  obtain ⟨hnd,hc,_⟩ := leg_props x w hw hj hl
  exact ⟨by simpa [decode] using hlen,hpfx.map _,hnd,hc⟩


open P7K.S1

variable {w : Word d x.t} {j wd : ℕ} {s : Fin d} {L : Plan d} {name : Option (TieName d)}
  {q : D4.Inc d}

/-- End of the encoded heat-bath path, in the real graph. -/
def lastV (A : List ℕ) := (decode x A).getLast?.getD x.P.root

def near (A : List ℕ) := SC.Cover.incTags x.P.GS (lastV x A)

def endE (B : List ℕ) : D4.Dart x.V :=
  match (decode x B).reverse with
  | v :: a :: _ => (v,a)
  | _ => (x.P.root,x.P.root)

/-- Every actual input is either incident at the main endpoint, or forced
by the final edge of the test arm. The two cases are disjoint. -/
def prototypes (j : ℕ) (s : Fin d) (A B : List ℕ) (io : ℕ × ℕ) : RowD :=
  { D4.vacant j s .mat with
    site := some (vEnc (lastV x A))
    phase := some io.1
    matIO := some io
    legs := if D4.undart x io.2 ∈ near x A then [A] else [A,B] }

def pairings (A B : List ℕ) : Finset (ℕ × ℕ) :=
  ((near x A) ×ˢ (insert (endE x B) (near x A))).image
    (fun p => (D4.dart p.1, D4.dart p.2))

theorem pairings_card (A B : List ℕ) :
    (pairings x A B).card ≤ (2*(d+1)) * (2*(d+1)+1) := by
  have ha : (near x A).card ≤ 2*(d+1) := altAgy.incTags_card_le x _
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul ha ((card_insert_le _ _).trans (Nat.add_le_add_right ha _))

private lemma decode_map (A : List x.V) : decode x (A.map vEnc) = A := by
  simp [decode, List.map_map, Function.comp_def,vDec_vEnc]

private lemma prototype_ok {r : RowD} (h : r ∈ D4.vacant j s .fore :: D4.outputs x w j s)
    (hm : r.ch = .mat) :
    ∃ io ∈ pairings x (D4.mainLeg r) (D4.testLeg r),
      r.matIO = some io ∧ r = prototypes x j s (D4.mainLeg r) (D4.testLeg r) io := by
  rcases List.mem_cons.mp h with rfl|h
  · cases hm
  unfold D4.outputs at h
  obtain ⟨A,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl|h
  · cases hm
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl|h
  · cases hm
  obtain ⟨⟨e,leg⟩,he,h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · cases h
  cases h
  have ha : lastV x (A.map vEnc) = A.getLast?.getD x.P.root := by
    rw [lastV,decode_map]
  have ht : near x (A.map vEnc) = SC.Cover.incTags x.P.GS (A.getLast?.getD x.P.root) := by
    rw [near,ha]
  have hout : o ∈ near x (A.map vEnc) := ht.symm ▸ (mem_toList.mp ho)
  unfold D4.inputs at he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨e',he',heq⟩ := List.mem_map.mp he
    obtain ⟨he1,he2⟩ := Prod.mk.inj heq
    subst e
    subst leg
    have he₀ : e' ∈ near x (A.map vEnc) := ht.symm ▸ (mem_toList.mp he')
    refine ⟨(D4.dart o,D4.dart e'),mem_image.mpr ⟨(o,e'),mem_product.mpr
      ⟨hout,mem_insert_of_mem he₀⟩,rfl⟩,rfl,?_⟩
    simp only [prototypes,D4.mainLeg,List.head?_cons,Option.getD_some,Geo.undart_dart,
      if_pos he₀,ha]
    rfl
  · obtain ⟨B,_,he⟩ := List.mem_filterMap.mp he
    split at he
    · rename_i v a _ hrev
      split at he
      · cases he
      rename_i hfar
      cases he
      have he₀ : (v,a) ∉ near x (A.map vEnc) := by rw [ht]; exact hfar
      have hend : endE x (B.map vEnc) = (v,a) := by simp [endE,decode_map,hrev]
      refine ⟨(D4.dart o,D4.dart (v,a)),mem_image.mpr ⟨(o,(v,a)),mem_product.mpr
        ⟨hout,mem_insert.mpr (Or.inl hend.symm)⟩,rfl⟩,rfl,?_⟩
      simp only [prototypes,D4.mainLeg,List.head?_cons,Option.getD_some,Geo.undart_dart,
        if_neg he₀,ha]
      rfl
    · cases he

def specify (L : Plan d) (r : RowD) (alt : Option (ℕ × Bool)) (term : CTerm) (rho : ℕ) : RowD :=
  let v := {r with alt, traj := legsEdgeCount r}
  {v with term, rho, qry := if term = .u2lo then D4.lowRange L v else 0}

private lemma term_spec {v t : RowD} (hv : v.ch = .mat)
    (hs : v.term = .static) (h0 : v.qry = 0)
    (ht : t ∈ D4.terms L x w s name.isNone 0 v) :
    t = specify L v t.alt t.term t.rho := by
  rcases List.mem_cons.mp ht with rfl|hc
  · simp only [specify,hs,show CTerm.static ≠ .u2lo by decide,if_false,h0]
  rcases List.mem_append.mp hc with hc|hc
  · simp only [hv] at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · simp only [specify,hv,if_true]
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      simp only [specify,hv,h0,reduceCtorEq,if_false]
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    simp only [specify,h0,reduceCtorEq,if_false]

theorem slot_code (hq : q ∈ D4.atSlot L x w wd j name s) (hm : q.1.ch = .mat) :
    ∃ io ∈ pairings x (D4.mainLeg q.1) (D4.testLeg q.1),
      q.1.matIO = some io ∧
      q = D4.annotate wd name (specify L
        (prototypes x j s (D4.mainLeg q.1) (D4.testLeg q.1) io) q.1.alt q.1.term q.1.rho) := by
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_atSlot hq
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,_⟩ := mem_alternatives hv
  have hvmat : r.ch = .mat := (ch_of_mem_terms htv).symm.trans hm
  obtain ⟨io,hio,hmio,hrep⟩ := prototype_ok x hr hvmat
  have hl := label_props hr
  have hterm : t = specify L r t.alt t.term t.rho :=
    term_spec x (v := {r with alt := a}) hvmat hl.1 hl.2.2.2.1 htv
  have he : er t = er r := (er_of_mem_terms htv).trans rfl
  obtain ⟨_,_,_,_,_,hio',hlegs,_⟩ := er_fields he
  have hmain : D4.mainLeg t = D4.mainLeg r := by simp only [D4.mainLeg,hlegs]
  have htest : D4.testLeg t = D4.testLeg r := by simp only [D4.testLeg,hlegs,hmain]
  refine ⟨io,?_,hio'.trans hmio,?_⟩
  · change io ∈ pairings x (D4.mainLeg t) (D4.testLeg t)
    rwa [hmain,htest]
  · apply congrArg (D4.annotate wd name)
    change t = specify L (prototypes x j s (D4.mainLeg t) (D4.testLeg t) io) t.alt t.term t.rho
    rwa [hmain,htest,← hrep]


/-- A layer fixes the unbounded row labels and the route lengths.
The overlap may be the maximum common prefix, or any positive lower bound. -/
structure Layer (w : Word d x.t) (L : Plan d) (wd j : ℕ) (name : Option (TieName d)) (s : Fin d)
    (alt : Option (ℕ × Bool)) (term : CTerm) (rho R T a : ℕ) (q : D4.Inc d) : Prop where
  slot : q ∈ D4.atSlot L x w wd j name s
  mat : q.1.ch = .mat
  valt : q.1.alt = alt
  vterm : q.1.term = term
  vrho : q.1.rho = rho
  main : (D4.mainLeg q.1).length = R+1
  test : (D4.testLeg q.1).length = T+1
  pos : 1 ≤ a
  left : a ≤ R
  right : a ≤ T
  share : (D4.mainLeg q.1).take (a+1) = (D4.testLeg q.1).take (a+1)

def routePair (q : D4.Inc d) := (D4.mainLeg q.1,D4.testLeg q.1)

variable {x} {alt : Option (ℕ × Bool)} {term : CTerm} {rho R T a : ℕ} {io : ℕ × ℕ}
  {S : Finset (D4.Inc d)}

theorem layer_legs (hq : Layer x w L wd j name s alt term rho R T a q) :
    IsLeg x w j s (D4.mainLeg q.1) ∧ IsLeg x w j s (D4.testLeg q.1) := by
  have h := (Geo.atSlot_shape x w hq.slot).1.legs
  have ha := hq.main
  unfold D4.mainLeg at ha
  unfold D4.testLeg D4.mainLeg
  cases hlegs : q.1.legs with
  | nil => simp [hlegs] at ha
  | cons A l =>
    rw [hlegs] at h
    cases l with
    | nil => exact ⟨h A List.mem_cons_self,h A List.mem_cons_self⟩
    | cons B l => exact ⟨h A List.mem_cons_self,h B (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem layer_code (hq : Layer x w L wd j name s alt term rho R T a q)
    (hio : q.1.matIO = some io) :
    q = D4.annotate wd name (specify L
      (prototypes x j s (routePair q).1 (routePair q).2 io) alt term rho) := by
  obtain ⟨u,_,hu,he⟩ := slot_code x hq.slot hq.mat
  cases Option.some.inj (hu.symm.trans hio)
  rwa [hq.valt,hq.vterm,hq.vrho] at he

theorem layer_inj (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io) : Set.InjOn routePair (S : Set (D4.Inc d)) := by
  intro q hq u hu heq
  have h := layer_code (hs q hq) (hio q hq)
  rw [heq] at h
  exact h.trans (layer_code (hs u hu) (hio u hu)).symm

include hd in
private lemma leg_card (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t) (s : Fin d) (R : ℕ)
    (Z : Finset (List ℕ)) (hz : ∀ A ∈ Z, IsLeg x w j s A ∧ A.length = R+1) :
    Z.card ≤ 2*d^(R-1) := by
  cases hh : D4.slotRoot x w j s with
  | none =>
    have h0 : Z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A hA
      obtain ⟨pin,A',hA',_⟩ := (hz A hA).1
      simp [D4.arms,hh] at hA'
    rw [h0,card_empty]
    exact Nat.zero_le _
  | some y =>
    refine leg_ext hd x w hw hj s [vEnc (SCB25.bareVtx x.P w j),vEnc y] (by simp) _ Z ?_
    intro A hA
    obtain ⟨hl,hlen⟩ := hz A hA
    refine ⟨hl,?_⟩
    obtain ⟨pin,A',hA',rfl⟩ := hl
    obtain ⟨z,hz,rest,rfl⟩ := Geo.arms_shape x w hA'
    cases Option.some.inj (hz.symm.trans hh)
    refine ⟨?_,⟨rest.map vEnc,rfl⟩⟩
    simp only [List.length_map,List.length_cons,List.length_nil] at hlen ⊢
    omega

include hd in
theorem fixed_main_image (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (A : List ℕ) (hfix : ∀ q ∈ S, D4.mainLeg q.1 = A) :
    (S.image routePair).card ≤ 2 * d^(T-a) := by
  by_cases hz : S.Nonempty
  · obtain ⟨q,hq⟩ := hz
    have h0 := hs q hq
    have hl : (A.take (a+1)).length = a+1 := by
      rw [List.length_take,← hfix q hq,h0.main,min_eq_left (Nat.add_le_add_right h0.left 1)]
    have hinj : Set.InjOn Prod.snd ((S.image routePair) : Set (List ℕ × List ℕ)) := by
      intro p hp t ht he
      obtain ⟨q',hq',rfl⟩ := mem_image.mp hp
      obtain ⟨t',ht',rfl⟩ := mem_image.mp ht
      exact Prod.ext ((hfix q' hq').trans (hfix t' ht').symm) he
    rw [← card_image_of_injOn hinj,image_image]
    refine leg_ext hd x w hw hj s (A.take (a+1)) (by rw [hl]; exact Nat.succ_le_succ h0.pos) _ _ ?_
    intro B hB
    obtain ⟨q',hq',rfl⟩ := mem_image.mp hB
    have h := hs q' hq'
    change _ ∧ (D4.testLeg q'.1).length = _ ∧ _ <+: D4.testLeg q'.1
    refine ⟨(layer_legs h).2,?_,?_⟩
    · rw [h.test,hl]
      have := h.right
      omega
    · rw [← hfix q' hq',h.share]
      exact List.take_prefix _ _
  · rw [not_nonempty_iff_eq_empty.mp hz,image_empty,card_empty]
    exact Nat.zero_le _

include hd in
theorem fixed_test_image (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (B : List ℕ) (hfix : ∀ q ∈ S, D4.testLeg q.1 = B) :
    (S.image routePair).card ≤ 2 * d^(R-a) := by
  by_cases hz : S.Nonempty
  · obtain ⟨q,hq⟩ := hz
    have h0 := hs q hq
    have hl : (B.take (a+1)).length = a+1 := by
      rw [List.length_take,← hfix q hq,h0.test,min_eq_left (Nat.add_le_add_right h0.right 1)]
    have hinj : Set.InjOn Prod.fst ((S.image routePair) : Set (List ℕ × List ℕ)) := by
      intro p hp t ht he
      obtain ⟨q',hq',rfl⟩ := mem_image.mp hp
      obtain ⟨t',ht',rfl⟩ := mem_image.mp ht
      exact Prod.ext he ((hfix q' hq').trans (hfix t' ht').symm)
    rw [← card_image_of_injOn hinj,image_image]
    refine leg_ext hd x w hw hj s (B.take (a+1)) (by rw [hl]; exact Nat.succ_le_succ h0.pos) _ _ ?_
    intro A hA
    obtain ⟨q',hq',rfl⟩ := mem_image.mp hA
    have h := hs q' hq'
    change _ ∧ (D4.mainLeg q'.1).length = _ ∧ _ <+: D4.mainLeg q'.1
    refine ⟨(layer_legs h).1,?_,?_⟩
    · rw [h.main,hl]
      have := h.left
      omega
    · rw [← hfix q' hq',← h.share]
      exact List.take_prefix _ _
  · rw [not_nonempty_iff_eq_empty.mp hz,image_empty,card_empty]
    exact Nat.zero_le _

include hd in
theorem layer_image (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q) :
    (S.image routePair).card ≤ 4 * d^(R+T-a-1) := by
  have hleft : ((S.image routePair).image Prod.fst).card ≤ 2*d^(R-1) := by
    rw [image_image]
    refine leg_card hd hw hj s R _ ?_
    intro A hA
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hA
    exact ⟨(layer_legs (hs q hq)).1,(hs q hq).main⟩
  have hright : ∀ A ∈ (S.image routePair).image Prod.fst,
      ((S.image routePair).filter fun p => p.1 = A).card ≤ 2*d^(T-a) := by
    intro A _
    rw [filter_image]
    exact fixed_main_image hd hw hj (fun q hq => hs q (mem_filter.mp hq).1) A
      (fun _ hq => (mem_filter.mp hq).2)
  by_cases hz : S.Nonempty
  · obtain ⟨q,hq⟩ := hz
    have ha := (hs q hq).pos
    have hR := (hs q hq).left
    have hT := (hs q hq).right
    refine (by_fiber _ _ _ hright).trans ((Nat.mul_le_mul_right _ hleft).trans ?_)
    rw [show R+T-a-1 = R-1+(T-a) by omega,pow_add]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hz,image_empty,card_empty]
    exact Nat.zero_le _

include hd in
theorem fixed_main (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io)
    (A : List ℕ) (hfix : ∀ q ∈ S, D4.mainLeg q.1 = A) :
    S.card ≤ 2 * d^(T-a) := by
  rw [← card_image_of_injOn (layer_inj hs hio)]
  exact fixed_main_image hd hw hj hs A hfix

include hd in
theorem fixed_test (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io)
    (B : List ℕ) (hfix : ∀ q ∈ S, D4.testLeg q.1 = B) :
    S.card ≤ 2 * d^(R-a) := by
  rw [← card_image_of_injOn (layer_inj hs hio)]
  exact fixed_test_image hd hw hj hs B hfix

include hd in
theorem fixed_io (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io) :
    S.card ≤ 4 * d^(R+T-a-1) := by
  rw [← card_image_of_injOn (layer_inj hs hio)]
  exact layer_image hd hw hj hs

theorem release_io (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    {k : ℕ} (hk : (S.image routePair).card ≤ k) :
    S.card ≤ k * ((2*(d+1)) * (2*(d+1)+1)) := by
  refine le_trans (by_fiber S routePair ((2*(d+1)) * (2*(d+1)+1)) ?_) (Nat.mul_le_mul_right _ hk)
  intro p _
  let f := fun q : D4.Inc d => q.1.matIO.getD (0,0)
  have hio : ∀ q ∈ S, q.1.matIO = some (f q) ∧ f q ∈ pairings x (routePair q).1 (routePair q).2 := by
    intro q hq
    obtain ⟨io,hio,he,_⟩ := slot_code x (hs q hq).slot (hs q hq).mat
    simp only [f,he,Option.getD_some]
    exact ⟨True.intro,hio⟩
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (pairings_card x p.1 p.2)
  · intro q hq
    obtain ⟨h,he⟩ := mem_filter.mp hq
    rw [← he]
    exact (hio q h).2
  · intro q hq u hu he
    obtain ⟨hq',hqp⟩ := mem_filter.mp hq
    obtain ⟨hu',hup⟩ := mem_filter.mp hu
    have h := layer_code (hs q hq') (hio q hq').1
    rw [hqp,← hup,he] at h
    exact h.trans (layer_code (hs u hu') (hio u hu').1).symm


/-- Sum over just the free arm. The retained arm may still carry all
weights needed in a later sum over matched darts. -/
theorem sum_per_arm (f : D4.Inc d → List ℕ) (F : D4.Inc d → ℝ) (W : List ℕ → ℝ)
    (h0 : ∀ A ∈ S.image f, 0 ≤ W A) (hF : ∀ q ∈ S, F q ≤ W (f q))
    {k : ℕ} (hk : ∀ A ∈ S.image f, (S.filter fun q => f q = A).card ≤ k) :
    ∑ q ∈ S, F q ≤ (k : ℝ) * ∑ A ∈ S.image f, W A := by
  have hmap : ∀ q ∈ S, f q ∈ S.image f := fun q hq => mem_image_of_mem f hq
  rw [← sum_fiberwise_of_maps_to (g := f) hmap, mul_sum]
  refine sum_le_sum fun A hA => ?_
  calc
    _ ≤ ∑ _q ∈ S.filter (fun q => f q = A), W A := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h,he⟩ := mem_filter.mp hq
      rw [← he]
      exact hF q h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk A hA)) (h0 A hA)

include hd in
theorem sum_keep_main (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io)
    (F : D4.Inc d → ℝ) (W : List ℕ → ℝ)
    (h0 : ∀ A ∈ S.image (fun q => D4.mainLeg q.1), 0 ≤ W A)
    (hF : ∀ q ∈ S, F q ≤ W (D4.mainLeg q.1)) :
    ∑ q ∈ S, F q ≤ 2 * (d : ℝ)^(T-a) * ∑ A ∈ S.image (fun q => D4.mainLeg q.1), W A := by
  have he : 2 * (d : ℝ)^(T-a) = ((2 * d^(T-a) : ℕ) : ℝ) := by norm_cast
  rw [he]
  exact sum_per_arm _ F W h0 hF (fun A _ => fixed_main hd hw hj
    (fun q hq => hs q (mem_filter.mp hq).1) (fun q hq => hio q (mem_filter.mp hq).1) A
    (fun _ hq => (mem_filter.mp hq).2))

include hd in
theorem sum_keep_test (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (hio : ∀ q ∈ S, q.1.matIO = some io)
    (F : D4.Inc d → ℝ) (W : List ℕ → ℝ)
    (h0 : ∀ B ∈ S.image (fun q => D4.testLeg q.1), 0 ≤ W B)
    (hF : ∀ q ∈ S, F q ≤ W (D4.testLeg q.1)) :
    ∑ q ∈ S, F q ≤ 2 * (d : ℝ)^(R-a) * ∑ B ∈ S.image (fun q => D4.testLeg q.1), W B := by
  have he : 2 * (d : ℝ)^(R-a) = ((2 * d^(R-a) : ℕ) : ℝ) := by norm_cast
  rw [he]
  exact sum_per_arm _ F W h0 hF (fun B _ => fixed_test hd hw hj
    (fun q hq => hs q (mem_filter.mp hq).1) (fun q hq => hio q (mem_filter.mp hq).1) B
    (fun _ hq => (mem_filter.mp hq).2))


/-- Select the main arm for true and the test arm for false. -/
def side (b : Bool) (p : List ℕ × List ℕ) := if b then p.1 else p.2

def arm (x : Instc d) (b : Bool) (q : D4.Inc d) := decode x (side b (routePair q))

theorem selected (b : Bool) (hq : Layer x w L wd j name s alt term rho R T a q) :
    IsLeg x w j s (side b (routePair q)) ∧
      (side b (routePair q)).length = (if b then R else T) + 1 := by
  cases b
  · exact ⟨(layer_legs hq).2,hq.test⟩
  · exact ⟨(layer_legs hq).1,hq.main⟩

theorem arm_start (b : Bool) (hq : Layer x w L wd j name s alt term rho R T a q) :
    (arm x b q).head? = some (SCB25.bareVtx x.P w j) := by
  obtain ⟨pin,A,hA,he⟩ := (selected b hq).1
  obtain ⟨y,_,rest,hr⟩ := Geo.arms_shape x w hA
  rw [arm,he,decode_map,hr]
  rfl

include hd in
theorem prefix_image (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (b : Bool) (Q : List x.V) {p : ℕ} (hQ : Q.length = p+1)
    (hpre : ∀ q ∈ S, Q <+: arm x b q) :
    (S.image routePair).card ≤ 4*d^(R+T-a-p) := by
  by_cases hp : p = 0
  · subst p
    exact (layer_image hd hw hj hs).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  by_cases hz : S.Nonempty
  · obtain ⟨q,hq⟩ := hz
    let U := if b then R else T
    let V := if b then T else R
    have hlen := (hpre q hq).length_le
    rw [hQ,arm,decode,List.length_map,(selected b (hs q hq)).2] at hlen
    have hpU : p ≤ U := Nat.le_of_succ_le_succ hlen
    have hVa : a ≤ V := by
      cases b
      · exact (hs q hq).left
      · exact (hs q hq).right
    have hbase : ((S.image routePair).image (side b)).card ≤ 2*d^(U-p) := by
      rw [image_image]
      refine leg_ext hd x w hw hj s (Q.map vEnc) (by rw [List.length_map,hQ]; omega) _ _ ?_
      intro A hA
      obtain ⟨q',hq',rfl⟩ := mem_image.mp hA
      obtain ⟨hl,he⟩ := selected b (hs q' hq')
      refine ⟨hl,?_,?_⟩
      · change (side b (routePair q')).length = _ + _
        rw [List.length_map,hQ,he]
        change U+1 = p+1+(U-p)
        omega
      · have h := (hpre q' hq').map vEnc
        rw [arm,(leg_props x w hw hj hl).2.2] at h
        exact h
    have hother : ∀ A ∈ (S.image routePair).image (side b),
        ((S.image routePair).filter fun u => side b u = A).card ≤ 2*d^(V-a) := by
      intro A _
      rw [filter_image]
      cases b
      · exact fixed_test_image hd hw hj (fun u hu => hs u (mem_filter.mp hu).1) A
          (fun _ hu => (mem_filter.mp hu).2)
      · exact fixed_main_image hd hw hj (fun u hu => hs u (mem_filter.mp hu).1) A
          (fun _ hu => (mem_filter.mp hu).2)
    have hsum : U+V = R+T := by
      unfold U V
      split
      · rfl
      · exact Nat.add_comm _ _
    refine (by_fiber _ _ _ hother).trans ((Nat.mul_le_mul_right _ hbase).trans ?_)
    rw [show R+T-a-p = U-p+(V-a) by omega,pow_add]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hz,image_empty,card_empty]
    exact Nat.zero_le _


section Columns

open P16K2Skeptic.DartCX
open ConcreteCA1.L (CmT gammaT)
open P16K

/-- Forget the term, level and derived query length, retaining the actual
legs, alternative and both matched dart labels. -/
def representative (q : D4.Inc d) : D4.Inc d :=
  D4.annotate q.2.wd q.2.nm {q.1 with term := .static, rho := 0, qry := 0}

theorem representative_slot (h : q ∈ D4.atSlot L x w wd j name s) :
    representative q ∈ D4.atSlot L x w wd j name s := by
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_atSlot h
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp ht
  have hh : v.term = .static ∧ v.rho = 0 ∧ v.qry = 0 := by
    obtain ⟨_,rfl,_⟩ := mem_alternatives hv
    have hp := label_props hr
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.1⟩
  obtain ⟨_,_,_,rfl⟩ := mem_terms htv
  refine List.mem_map.mpr ⟨{v with traj := legsEdgeCount v},List.mem_flatMap.mpr
    ⟨v,List.mem_flatMap.mpr ⟨r,hr,hv⟩,List.mem_cons_self⟩,?_⟩
  apply congrArg (D4.annotate wd name)
  change {v with traj := legsEdgeCount v} = {v with traj := legsEdgeCount v,term := .static,rho := 0,qry := 0}
  simp only [hh.1,hh.2.1,hh.2.2]

def armPrice (d : ℕ) : ℝ := 4 * ((2*((d:ℝ)+1)) * (2*((d:ℝ)+1)+1))

theorem armPrice_nonneg (d : ℕ) : 0 ≤ armPrice d := by unfold armPrice; positivity

include hd in
theorem slot_prefix (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (hs : ∀ q ∈ S, Layer x w L wd j name s alt term rho R T a q)
    (b : Bool) (Q : List x.V) {p : ℕ} (hQ : Q.length = p+1)
    (hpre : ∀ q ∈ S, Q <+: arm x b q) :
    ∑ _q ∈ S, nominal d (R+T-a) ≤ armPrice d * nominal d p := by
  by_cases hz : S.Nonempty
  · obtain ⟨k,hk⟩ := hz
    have hlen := (hpre k hk).length_le
    rw [hQ,arm,decode,List.length_map,(selected b (hs k hk)).2] at hlen
    have hp : p ≤ R+T-a := by
      have ha := (hs k hk).left
      have hb := (hs k hk).right
      split at hlen <;> omega
    have hc := release_io hs (prefix_image hd hw hj hs b Q hQ hpre)
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (nominal_nn d _)).trans ?_
    push_cast
    unfold armPrice nominal
    rw [show ((d : ℝ)⁻¹) ^ (R+T-a) =
      ((d : ℝ)⁻¹) ^ (R+T-a-p) * ((d : ℝ)⁻¹) ^ p by rw [← pow_add,Nat.sub_add_cancel hp]]
    apply le_of_eq
    calc
      _ = (4 * (2*((d:ℝ)+1) * (2*((d:ℝ)+1)+1))) *
          (((d:ℝ) * (d:ℝ)⁻¹) ^ (R+T-a-p)) * ((d:ℝ)⁻¹) ^ p := by rw [mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hd0,one_pow,mul_one]
  · rw [not_nonempty_iff_eq_empty.mp hz,sum_empty]
    exact mul_nonneg (armPrice_nonneg _) (nominal_nn ..)

variable {ι : Type} {Y : Finset (ι × D4.Inc d)} {J W : ι → ℕ}
    {N : ι → Option (TieName d)}

/-- Indices of a matrix template. Each occurrence is assigned its actual
word, time and possible tie name before summing the slot menus. -/
def Issued (x : Instc d) (w : Word d x.t) (L : Plan d)
    (W J : ι → ℕ) (N : ι → Option (TieName d)) (alt : Option (ℕ × Bool)) (R T a : ℕ)
    (Y : Finset (ι × D4.Inc d)) : Prop :=
  ∀ z ∈ Y, ∃ s, Layer x w L (W z.1) (J z.1) (N z.1) s alt .static 0 R T a z.2

def sheetPrice (d : ℕ) := (d:ℝ) * armPrice d

theorem sheetPrice_nonneg (d : ℕ) : 0 ≤ sheetPrice d :=
  mul_nonneg (Nat.cast_nonneg _) (armPrice_nonneg _)

include hd in
theorem sheet_prefix (hw : (x.P.bareRun w).isSome) (hj : ∀ i, J i ≤ x.t)
    (hs : Issued x w L W J N alt R T a Y)
    (i : ι) (hi : ∀ z ∈ Y, z.1 = i) (b : Bool) (Q : List x.V)
    {p : ℕ} (hQ : Q.length = p+1) (hpre : ∀ z ∈ Y, Q <+: arm x b z.2) :
    ∑ _z ∈ Y, nominal d (R+T-a) ≤ sheetPrice d * nominal d p := by
  let M := Y.image Prod.snd
  let F (s : Fin d) := M.filter fun q => Layer x w L (W i) (J i) (N i) s alt .static 0 R T a q
  have hsub : M ⊆ univ.biUnion F := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    obtain ⟨s,ht⟩ := hs z hz
    rw [hi z hz] at ht
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨mem_image_of_mem _ hz,ht⟩⟩
  have hf (s : Fin d) : ∑ _q ∈ F s, nominal d (R+T-a) ≤ armPrice d * nominal d p := by
    refine slot_prefix hd hw (hj i) (fun q hq => (mem_filter.mp hq).2) b Q hQ ?_
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact hpre z hz
  have hinj : Set.InjOn Prod.snd (Y : Set (ι × D4.Inc d)) := by
    intro z hz u hu he
    exact Prod.ext ((hi z hz).trans (hi u hu).symm) he
  calc
    _ = ∑ _q ∈ M, nominal d (R+T-a) := by rw [show M = Y.image Prod.snd from rfl,sum_image hinj]
    _ ≤ ∑ _q ∈ univ.biUnion F, nominal d (R+T-a) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => nominal_nn ..
    _ ≤ ∑ s, ∑ _q ∈ F s, nominal d (R+T-a) :=
      SCArms.N.geo_cnt_sum_biUnion_le univ F _ (fun _ => nominal_nn ..)
    _ ≤ ∑ _s : Fin d, armPrice d * nominal d p := sum_le_sum fun s _ => hf s
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sheetPrice,mul_assoc]

include hd in
theorem sheet_mass (hw : (x.P.bareRun w).isSome) (hj : ∀ i, J i ≤ x.t)
    (hs : Issued x w L W J N alt R T a Y)
    (i : ι) (hi : ∀ z ∈ Y, z.1 = i) :
    ∑ _z ∈ Y, nominal d (R+T-a) ≤ sheetPrice d := by
  have hp (z) (hz : z ∈ Y) :
      [SCB25.bareVtx x.P w (J i)] <+: arm x true z.2 := by
    obtain ⟨s,ht⟩ := hs z hz
    have hh := arm_start true ht
    rw [hi z hz] at hh
    cases he : arm x true z.2 with
    | nil => rw [he] at hh; contradiction
    | cons v l =>
      rw [he,List.head?_cons] at hh
      rw [Option.some.inj hh]
      exact ⟨l,rfl⟩
  simpa only [nominal,pow_zero,mul_one] using
    (sheet_prefix hd hw hj hs i hi true _ (p := 0) rfl hp)

variable [Fintype ι]

include hd in
theorem named_mass (hw : (x.P.bareRun w).isSome) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Issued x w L W J N alt R T a Y)
    (j : ℕ) (hi : ∀ z ∈ Y, J z.1 = j) (b : Bool) (Q : List x.V)
    {p : ℕ} (hQ : Q.length = p+1) (hpre : ∀ z ∈ Y, Q <+: arm x b z.2) :
    ∑ _z ∈ Y, nominal d (R+T-a) ≤ 4 * sheetPrice d * nominal d p := by
  let U := univ.filter fun i => J i = j
  have hmap : ∀ z ∈ Y, z.1 ∈ U := fun z hz => mem_filter.mpr ⟨mem_univ _,hi z hz⟩
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hmap]
  refine (sum_le_sum (s := U) (g := fun _ => sheetPrice d * nominal d p) ?_).trans ?_
  · intro i _
    have hi : Issued x w L W J N alt R T a (Y.filter fun z => z.1 = i) :=
      fun z hz => hs z (mem_filter.mp hz).1
    exact sheet_prefix hd hw hj hi
      i (fun _ hz => (mem_filter.mp hz).2) b Q hQ (fun z hz => hpre z (mem_filter.mp hz).1)
  · rw [sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ j)
      (mul_nonneg (sheetPrice_nonneg _) (nominal_nn ..))

include hd in
theorem keyed_mass (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Issued x w L W J N alt R T a Y)
    (b : Bool) (e : D8.Dart x) (m : ℕ)
    (hg : ∀ z ∈ Y, ∃ k ∈ inKeys x w m e, J z.1 = k.1 ∧ k.2 <+: arm x b z.2) :
    ∑ _z ∈ Y, nominal d (R+T-a) ≤ 4 * sheetPrice d * inPrice d m := by
  let F (k : Key x) := Y.filter fun z => J z.1 = k.1 ∧ k.2 <+: arm x b z.2
  have hsub : Y ⊆ (inKeys x w m e).biUnion F := by
    intro z hz
    obtain ⟨k,hk,ht⟩ := hg z hz
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hz,ht⟩⟩
  calc
    _ ≤ ∑ _z ∈ (inKeys x w m e).biUnion F, nominal d (R+T-a) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => nominal_nn ..
    _ ≤ ∑ k ∈ inKeys x w m e, ∑ _z ∈ F k, nominal d (R+T-a) :=
      SCArms.N.geo_cnt_sum_biUnion_le _ F _ (fun _ => nominal_nn ..)
    _ ≤ ∑ _k ∈ inKeys x w m e, 4 * sheetPrice d * nominal d m := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨_,_,hk'⟩ := mem_biUnion.mp hk
      have hl := ((SCGeom.mem_armsTo _).mp (mem_sigma.mp hk').2).2.1
      have hs' : Issued x w L W J N alt R T a (F k) := fun z hz => hs z (mem_filter.mp hz).1
      exact named_mass hd (x.P.sdl_bareLive_of_live w hw) hj hJ hs' k.1
        (fun _ hz => (mem_filter.mp hz).2.1) b k.2 hl (fun _ hz => (mem_filter.mp hz).2.2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (in_column hd x w hw m e)
        (mul_nonneg (by norm_num) (sheetPrice_nonneg _))

end Columns

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
