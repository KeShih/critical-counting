import CritFPTAS.CA1V2_P16K3_ReqRoleMatrix
import CritFPTAS.CA1V2_P16K3_ReqRolePair
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! The orbit of a matrix role closes inside its arrow component. Two
distinct roles with the same word mark carry the two actual O names. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m t : ℕ}

theorem periodic_preimage {α : Type*} [Finite α] {π : α → α} (P : α → Prop)
    (h : ∀ z, P z → ∃ y, P y ∧ π y = z) (z : α) (hz : P z) : z ∈ periodicPts π := by
  have he (v : Subtype P) : ∃ u : Subtype P, π u.val = v.val := by
    obtain ⟨u,hu,e⟩ := h v.val v.property
    exact ⟨⟨u,hu⟩,e⟩
  choose ρ hρ using he
  have hi : Injective ρ := fun x y hxy => Subtype.ext
    ((hρ x).symm.trans ((congrArg (fun v : Subtype P => π v.val) hxy).trans (hρ y)))
  have hg (v : Subtype P) (n : ℕ) : π^[n] (ρ^[n] v).val = v.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply,iterate_succ_apply' ρ,hρ,ih]
  let v : Subtype P := ⟨z,hz⟩
  obtain ⟨n,hn,hp⟩ := mem_periodicPts.mp (hi.mem_periodicPts v)
  change ρ^[n] v = v at hp
  have h' := hg v n
  rw [hp] at h'
  exact mk_mem_periodicPts hn h'

def named (r : Role) (a : Atom d t) : Prop :=
  ∃ q, a.row = some q ∧ q.2.nm = some ⟨[],a.mark,r,false⟩

theorem ordered_atoms {u : CanonPart d t} {a b : Atom d t}
    (ha : a ∈ atoms u) (hb : b ∈ atoms u) (hne : a ≠ b) :
    ∃ q, (back u)[1]? = some q ∧
      ((a = primary u ∧ b = secondary u q) ∨ (b = primary u ∧ a = secondary u q)) := by
  rcases mem_atoms.mp ha with rfl | ⟨q,hq,rfl⟩
  · rcases mem_atoms.mp hb with rfl | ⟨r,hr,rfl⟩
    · exact (hne rfl).elim
    · exact ⟨r,hr,.inl ⟨rfl,rfl⟩⟩
  · rcases mem_atoms.mp hb with rfl | ⟨r,hr,rfl⟩
    · exact ⟨q,hq,.inr ⟨rfl,rfl⟩⟩
    · exact (hne (congrArg (secondary u) (Option.some.inj (hq.symm.trans hr)))).elim

theorem ordered_names {u : CanonPart d t} {q : D4.Inc d} (hq : (back u)[1]? = some q)
    (hn : (back u).map (fun r => (clip r).2.nm) =
      [some ⟨[],u.core.recd.base.tmark,.oA,false⟩,some ⟨[],u.core.recd.base.tmark,.oB,false⟩]) :
    named .oA (primary u) ∧ named .oB (secondary u q) := by
  refine Classical.byContradiction fun hbad => hbad ?_
  clear hbad
  have ha := congrArg List.head? hn
  rw [List.head?_map] at ha
  obtain ⟨r,hr,hrn⟩ := Option.map_eq_some_iff.mp
    (show (back u).head?.map (fun r => (clip r).2.nm) =
      some (some ⟨[],u.core.recd.base.tmark,.oA,false⟩) from ha)
  have hb := congrArg (fun l => l[1]?) hn
  simp only [List.getElem?_map,hq] at hb
  refine ⟨⟨clip r,?_,hrn⟩,⟨clip q,rfl,Option.some.inj hb⟩⟩
  change (back u).head?.map clip = some (clip r)
  simp only [hr,Option.map_some]

section Placed
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}

theorem o_names {I : Part d x.t} (hc : c ∈ D4.decorate L p x w hs) (hi : I ∈ c)
    (hO : I.recd.base.tkind = .O) :
    (ReqLayout.back I).map (fun r => (clip r).2.nm) =
      [some ⟨[],I.recd.base.tmark,.oA,false⟩,some ⟨[],I.recd.base.tmark,.oB,false⟩] := by
  let clearName (n : Option (TieName d)) : Option (TieName d) := n.map fun y => {y with desc := []}
  have hh := congrArg (List.map clearName) (back_names hc hi)
  rw [List.map_map] at hh
  refine hh.trans ?_
  rw [(ReqLayout.front_spec hc hi).2.2.1]
  rw [(ReqScalar.row_parts hc hi).2.1] at hO
  cases ht : D4.terminal I.hist with
  | ob => simp [ht,D4.kind] at hO
  | wd u =>
    rw [ht] at hO
    cases he : u.st <;> simp [D4.kind,kindOf,he] at hO
    simp [names,D4.mark,he,WSt.cdPiv,clearName]

theorem mark_pair (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {a b : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    (hb : b ∈ (Arrow.records L p c).biUnion atoms)
    (hm : a.mark = b.mark) (hne : a ≠ b) :
    ∃ u ∈ Arrow.records L p c, u.core.recd.base.tkind = .O ∧ a ∈ atoms u ∧ b ∈ atoms u ∧
      ((named .oA a ∧ named .oB b) ∨ (named .oB a ∧ named .oA b)) := by
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hj,hbj⟩ := ungroup hb
  have hI := ReqLand.owner_unique hv hi hj ((mark_eq hai).symm.trans (hm.trans (mark_eq hbj)))
  subst J
  obtain ⟨q,hq,hs⟩ := ordered_atoms hai hbj hne
  have hO : I.recd.base.tkind = .O := by
    apply (len_two hc hi).mp
    have hl := back_len hc hi
    have hlt : 1 < (ReqLayout.back I).length := by
      change (ReqLayout.back I)[1]? = some q at hq
      exact (List.getElem?_eq_some_iff.mp hq).1
    omega
  have hn := ordered_names (u := canonPart L p I) hq (o_names hc hi hO)
  refine ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hi),hO,hai,hbj,?_⟩
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl hn
  · exact Or.inr hn.symm

end Placed

section Actual
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
include hx hw hγ

theorem same_mark_O {a b : Atom d x.t} (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    (hm : a.mark = b.mark) (hne : a ≠ b) :
    ∃ nd ∈ γ, nd.1.core.recd.base.tkind = .O ∧ a ∈ atoms nd.1 ∧ b ∈ atoms nd.1 ∧
      ((named .oA a ∧ named .oB b) ∨ (named .oB a ∧ named .oA b)) := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha hb
  rw [← hj] at ha hb
  obtain ⟨u,hu,he⟩ := mark_pair (ReqLayout.decorated hd Q ε h p x w hx j)
    (Arrow.valid_of_records hpl j.2.1) ha hb hm hne
  rw [hj] at hu
  obtain ⟨nd,hn,rfl⟩ := mem_image.mp hu
  exact ⟨nd,hn,he⟩

theorem same_mark_named {a b : Atom d x.t} (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    (hm : a.mark = b.mark) (hne : a ≠ b) :
    ∃ q, a.row = some q ∧ q.2.nm ≠ none := by
  obtain ⟨_,_,_,_,_,⟨⟨q,hq,he⟩,_⟩ | ⟨⟨q,hq,he⟩,_⟩⟩ :=
    same_mark_O hd Q ε h p x w η hx hw hγ ha hb hm hne
  all_goals exact ⟨q,hq,by simp [he]⟩

theorem send_short {a b : Atom d x.t} (ha : a ∈ encode γ) (he : sends a b)
    {q : D4.Inc d} (hq : a.row = some q) : D4.short q.1 = true := by
  obtain ⟨r,hr,ht,_⟩ := he
  obtain rfl := Option.some.inj (hr.symm.trans hq)
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha
  rw [← hj] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨z,hz,rfl⟩ := row_of_atom hai hq
  have ht' : z.1.tgt = some b.mark := ht
  exact ReqLand.short_of_target (Arrow.valid_of_records hpl j.2.1) hi
    (q := z) (List.mem_of_mem_drop hz) ht'

variable {B : Finset (Atom d x.t)} (hb : Cluster.Closed adj (encode γ) B)
    {π : B → B} (hnext : ∀ z y : B, sends z.val y.val → π z = y)
include hb hnext

theorem matrix_periodic (z : B) {q : D4.Inc d} (hq : z.val.row = some q)
    (hm : q.1.ch = .mat) : z ∈ periodicPts π := by
  refine periodic_preimage (fun u : B => ∃ y, u.val.row = some y ∧ y.1.ch = .mat)
    ?_ z ⟨q,hq,hm⟩
  rintro u ⟨y,hy,hmy⟩
  obtain ⟨v,⟨hv,hs,hmv⟩,_⟩ := matrix_recv_block hd Q ε h p x w η hx hw hγ hb u.property hy hmy
  exact ⟨⟨v,hv⟩,hmv,hnext _ _ hs⟩

theorem nonperiodic_scalar (hedge : ∀ z : B, π z ≠ z → sends z.val (π z).val)
    (z : B) (hz : z ∉ periodicPts π) :
    ∃ q, z.val.row = some q ∧ D4.demand q.1 = true := by
  have hne : π z ≠ z := fun he => hz (mk_mem_periodicPts (show 0 < 1 by decide) he)
  have hs := hedge z hne
  obtain ⟨q,hq,_⟩ := hs
  have hsh := send_short hd Q ε h p x w η hx hw hγ (hb.1 z.property) (hedge z hne) hq
  have hm : q.1.ch ≠ .mat := fun hmat =>
    hz (matrix_periodic hd Q ε h p x w η hx hw hγ hb hnext z hq hmat)
  refine ⟨q,hq,?_⟩
  cases he : q.1.ch <;> simp [D4.short,D4.demand,he] at hsh hm ⊢

end Actual
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
