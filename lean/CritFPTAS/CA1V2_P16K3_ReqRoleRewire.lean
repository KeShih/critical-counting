import CritFPTAS.CA1V2_P16K3_ReqRoleShape

/-! Each source stores one declaration bit at its receiving socket.
Rewiring a clipped row then uses only its own bare incidence and the
bare incidence at the next index. This applies also at a self-edge. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ArrowForest P7K.S2w
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d t m k : ℕ}

def declBit (q : D4.Inc d) : Bool :=
  match q.2.out with
  | .dstr _ => true
  | _ => false

def wiredRow (q : D4.Inc d) (tgt id : Option ℕ) (out : OutK) (rcv : Option ℕ) : D4.Inc d :=
  ({q.1 with tgt := tgt, decl := id, wit := none}, {q.2 with out := out, rcv := rcv})

def rewire (q y : D4.Inc d) (b : Bool) : D4.Inc d :=
  if q.1.ch = .fore then q
  else if q.1.ch = .mat then
    wiredRow q (some y.2.wd) none .mat (some y.2.rid)
  else
    wiredRow q (some y.2.wd) (some (Nat.pair y.2.wd (if b then 0 else 1)))
      (if b then .dstr y.2.wd else .dset y.2.wd) (some y.2.rid)

theorem wiredRow_eq {q : D4.Inc d} (hw : q.1.wit = none) :
    q = wiredRow (core q) q.1.tgt q.1.decl q.2.out q.2.rcv := by
  refine Classical.byContradiction fun hn => hn ?_
  unfold wiredRow
  rw [← hw]
  rfl

section Declaration
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}

theorem nonwall_decl (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {J : Part d x.t} (hj : J ∈ c) (hn : J.recd.base.tkind ≠ .wall)
    {D : D4.Declaration x.V} (hd : D ∈ ReqScalar.ds L x w c)
    (ho : D.owner = J.recd.base.tmark) :
    D.wall = false ∧ D.id = Nat.pair D.owner (if D.str then 0 else 1) := by
  obtain ⟨I,hi,hd⟩ := List.mem_flatMap.mp hd
  have he := (decls_ids L x w I.hist I.recd).1 D hd
  have hij := ReqLand.owner_unique hv hi hj (he.1.symm.trans ho)
  subst I
  refine ⟨by simp [he.2.2,hn],?_⟩
  rw [decls_eq] at hd
  rcases List.mem_append.mp hd with hd | hd
  · have hf := front_facts L x w hd
    rw [hf.id,hf.owner,hf.str,if_pos rfl]
  · cases ht : D4.terminal J.hist with
    | ob =>
      have hk := (ReqScalar.row_parts hc hj).2.1
      rw [ht] at hk
      exact (hn hk).elim
    | wd u =>
      rw [backD_wd L x w ht] at hd
      obtain rfl := List.mem_singleton.mp hd
      rfl

theorem rewire_placed (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {J : Part d x.t} (hj : J ∈ c) (hn : J.recd.base.tkind ≠ .wall)
    {q y : D4.Inc d} (hres : ReqScalar.Resolved x w (ReqScalar.ds L x w c) q)
    (hy : y.2.wd = J.recd.base.tmark)
    (hact : q.1.ch ≠ .fore → q.1.tgt = some J.recd.base.tmark ∧ q.2.rcv = some y.2.rid) :
    clip q = rewire (core (clip q)) (core y) (declBit (clip q)) := by
  obtain ⟨rs,r,hu,ha⟩ := hres
  have hch := (P7K.S3w.arrows_same ha).ch
  have hw : r.1.wit = none := congrArg (fun u : D4.Inc d => u.1.wit) hu.symm
  by_cases hf : q.1.ch = .fore
  · have hr := hch.symm.trans hf
    simp [D4.arrows,D4.demand,hr] at ha
    subst q
    rw [rewire,if_pos (show (core (clip r)).1.ch = .fore from hr)]
    calc
      clip r = clip (unw r) := congrArg clip hu.symm
      _ = core (clip r) := by
        unfold clip unw core P7K.S3w.coreRow P7K.S3w.coreX
        dsimp only
        split <;> rfl
  obtain ⟨ht,hrc⟩ := hact hf
  have ht' : (clip q).1.tgt = some (core y).2.wd := ht.trans (congrArg some hy.symm)
  have hr' : (clip q).2.rcv = some (core y).2.rid := hrc
  rw [rewire,if_neg (show (core (clip q)).1.ch ≠ .fore from hf)]
  rcases P7K.S3w.arrows_cases ha with ⟨hm,y₀,_,_,_,_,_,_,_,he⟩ |
    ⟨hd,a,D,f,n,_,hD,_,_,he⟩ | ⟨_,_,he⟩
  · have hwq : (clip q).1.wit = none := by rw [he]; simp [clip,hw]
    have hdq : (clip q).1.decl = none := by
      rw [he]
      exact congrArg (fun u : D4.Inc d => u.1.decl) hu.symm
    have hout : (clip q).2.out = .mat := by rw [he]; rfl
    rw [if_pos (show (core (clip q)).1.ch = .mat from hch.trans hm)]
    refine (wiredRow_eq hwq).trans ?_
    rw [ht',hr',hdq,hout]
  · have hnm : (core (clip q)).1.ch ≠ .mat := by
      change q.1.ch ≠ .mat
      rw [hch]
      intro hm
      simp [D4.demand,hm] at hd
    rw [if_neg hnm]
    have ho : D.owner = J.recd.base.tmark := by rw [he] at ht; exact Option.some.inj ht
    obtain ⟨hwD,hid⟩ := nonwall_decl hc hv hj hn hD ho
    have hdq : D4.demand q.1 = true := by
      unfold D4.demand at hd ⊢
      rwa [hch]
    have hwq : (clip q).1.wit = none := by simp [clip,hdq]
    have hdecl : (clip q).1.decl = some D.id := by rw [he]; rfl
    have hout : (clip q).2.out = (if D.str then .dstr D.owner else .dset D.owner) := by
      rw [he]
      change (if D.wall then OutK.wall else _) = _
      rw [if_neg (by simp [hwD])]
    have hb : declBit (clip q) = D.str := by
      unfold declBit
      rw [hout]
      cases D.str <;> rfl
    have hown : D.owner = (core y).2.wd := ho.trans hy.symm
    refine (wiredRow_eq hwq).trans ?_
    rw [ht',hr',hdecl,hout,hb,hid,hown]
  · have ht₀ : r.1.tgt = none := congrArg (fun u : D4.Inc d => u.1.tgt) hu.symm
    rw [he,ht₀] at ht
    contradiction

end Declaration

section Actual
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
include hx hw hγ

theorem wd_eq {a : Atom d x.t} (ha : a ∈ encode γ)
    {q : D4.Inc d} (hq : a.row = some q) : q.2.wd = a.mark := by
  obtain ⟨j,idx,_,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha
  rw [← hj] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨r,hr,rfl⟩ := row_of_atom hai hq
  exact (back_fields (ReqLayout.decorated hd Q ε h p x w hx j) hi hr).2.trans (mark_eq hai).symm

theorem wired_eq {a b : Atom d x.t} (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    {q y : D4.Inc d} (hq : a.row = some q) (hy : b.row = some y)
    (hs : q.1.ch ≠ .fore → sends a b) :
    q = rewire (core q) (core y) (declBit q) := by
  have hwd := wd_eq hd Q ε h p x w η hx hw hγ hb hy
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  have hc := ReqLayout.decorated hd Q ε h p x w hx j
  have hv := Arrow.valid_of_records hpl j.2.1
  unfold encode at ha hb
  rw [← hj] at ha hb
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hJ,hbj⟩ := ungroup hb
  obtain ⟨z,hz,rfl⟩ := row_of_atom hai hq
  have hn : J.recd.base.tkind ≠ .wall := by
    intro hJw
    cases hy.symm.trans ((row_empty hc hJ hbj).mpr hJw)
  have hres := (ReqScalar.resolved_rows hc I hi z (List.mem_of_mem_drop hz)).1
  refine rewire_placed hc hv hJ hn hres (hwd.trans (mark_eq hbj)) ?_
  intro hne
  obtain ⟨v,hv,ht,hr⟩ := hs hne
  obtain rfl := Option.some.inj (hv.symm.trans hq)
  exact ⟨ht.trans (congrArg some (mark_eq hbj)),hr y hy⟩

/-- With fixed non-wall receiver, a scalar source keeps no unpriced wiring. -/
theorem source_eq {a b : Atom d x.t} (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    {q y : D4.Inc d} (hq : a.row = some q) (hy : b.row = some y) (hs : sends a b)
    {ℓ : D4.Inc d} {bit : Bool} (hl : core q = ℓ) (hbit : declBit q = bit) :
    a.mark = ℓ.2.wd ∧ a.row = some (rewire ℓ (core y) bit) := by
  subst ℓ bit
  exact ⟨(wd_eq hd Q ε h p x w η hx hw hγ ha hq).symm,
    hq.trans (congrArg some (wired_eq hd Q ε h p x w η hx hw hγ ha hb hq hy fun _ => hs))⟩

end Actual

section Menu
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {A : Finset (CanonComp d x.t)} (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
  {D : Finset (Atom d x.t)} {mark : Atom d x.t → Prop} {needPair : Prop} {r : Fin (k+1)}
  {ℓ : Fin (k+1) → D4.Inc d} {bit : Fin (k+1) → Bool} {H : Fin (k+1) → ℕ}
include hx hw hA

theorem rewired {u : Fin (k+1) → Atom d x.t}
    (hu : u ∈ ArrowForest.menu D mark (spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) needPair) k r)
    (hcode : ∀ i, ∃ q, (u i).row = some q ∧ core q = ℓ i ∧ declBit q = bit i)
    (i : Fin (k+1)) :
    (u i).mark = (ℓ i).2.wd ∧
    (u i).row = some (rewire (ℓ i) (ℓ (ArrowForest.step r i)) (bit i)) := by
  obtain ⟨B,hB,π,hp,v,ho,rfl,_⟩ := (mem_filter.mp hu).2.2.2
  obtain ⟨T,hT,hB⟩ := mem_biUnion.mp (mem_filter.mp hB).1
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hT
  have hb : Cluster.Closed adj (encode γ) B := (mem_filter.mp hB).2.1
  have hg := hA γ hγ
  obtain ⟨q,hq,hℓ,hbit⟩ := hcode i
  obtain ⟨y,hy,hyℓ,_⟩ := hcode (ArrowForest.step r i)
  have hs (hne : q.1.ch ≠ .fore) : sends (v i).val (v (ArrowForest.step r i)).val := by
    rw [← ho.next]
    exact real_next hd Q ε h p x w η hx hw hg hb hp (v i) hq hne
  have he := wired_eq hd Q ε h p x w η hx hw hg (hb.1 (v i).property)
    (hb.1 (v (ArrowForest.step r i)).property) hq hy hs
  rw [hℓ,hyℓ,hbit] at he
  refine ⟨?_,hq.trans (congrArg some he)⟩
  rw [← hℓ]
  exact (wd_eq hd Q ε h p x w η hx hw hg (hb.1 (v i).property) hq).symm

theorem slot_rewired {N : Finset (Fin (k+1) → Atom d x.t)}
    (hN : N ⊆ ArrowForest.menu D mark (spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) needPair) k r)
    (hcode : ∀ u ∈ N, ∀ i, (u i).span = H i ∧
      ∃ q, (u i).row = some q ∧ core q = ℓ i ∧ declBit q = bit i)
    (i : Fin (k+1)) {a : Atom d x.t} (ha : a ∈ N.image fun u => u i) :
    a.mark = (ℓ i).2.wd ∧ a.span = H i ∧
    a.row = some (rewire (ℓ i) (ℓ (ArrowForest.step r i)) (bit i)) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  have he := rewired hd Q ε h p x w η hx hw hA (hN hu) (fun j => (hcode u hu j).2) i
  exact ⟨he.1,(hcode u hu i).1,he.2⟩

end Menu

theorem headers_inj {S : Finset (Atom d t)} {m H : ℕ} {q : D4.Inc d}
    (hS : ∀ a ∈ S, a.mark = m ∧ a.span = H ∧ a.row = some q) :
    Set.InjOn Atom.hdr (↑S : Set (Atom d t)) := by
  refine Classical.byContradiction fun hn => hn ?_
  intro a ha b hb hab
  obtain ⟨hma,hsa,hra⟩ := hS a ha
  obtain ⟨hmb,hsb,hrb⟩ := hS b hb
  have hm := hma.trans hmb.symm
  have hs := hsa.trans hsb.symm
  have hr := hra.trans hrb.symm
  cases a
  cases b
  dsimp only at hm hs hr hab
  rw [hm,hs,hr,hab]

section Price
variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- Each coordinate ranges only over labels occurring in the fibre. -/
theorem independent_sum (N : Finset (ι → α)) (W : ι → α → ℝ)
    (hW : ∀ i, ∀ a ∈ N.image (fun u => u i), 0 ≤ W i a) :
    ∑ u ∈ N, ∏ i, W i (u i) ≤ ∏ i, ∑ a ∈ N.image (fun u => u i), W i a := by
  let S (i : ι) := N.image fun u => u i
  have ht : N ⊆ Fintype.piFinset S := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun z => z i) hu
  rw [prod_univ_sum S W]
  exact sum_le_sum_of_subset_of_nonneg ht fun u hu _ =>
    prod_nonneg fun i _ => hW i _ (Fintype.mem_piFinset.mp hu i)

/-- Use the complete bare-row vector as label. Only after fixing it is
the product of the separate header sums taken. -/
theorem bare_sum (S : Finset (ι → α)) (label : (ι → α) → β)
    (w : α → ℝ) (hw : ∀ u ∈ S, ∀ i, 0 ≤ w (u i)) :
    ∑ u ∈ S, ∏ i, w (u i) ≤ ∑ ℓ ∈ S.image label,
      ∏ i, ∑ a ∈ (S.filter (fun u => label u = ℓ)).image (fun u => u i), w a := by
  have hmap : ∀ u ∈ S, label u ∈ S.image label := fun _ hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to (g := label) hmap]
  refine sum_le_sum fun ℓ _ => independent_sum _ (fun _ => w) ?_
  intro i a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact hw u (mem_filter.mp hu).1 i

end Price

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
