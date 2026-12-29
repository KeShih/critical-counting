import CritFPTAS.CA1V2_P16K3_ReqRoleOrbit
import CritFPTAS.CA1V2_P16K3_ReqRolePath
import CritFPTAS.CA1V2_P16K3_ReqLandG9

/-! Classify the actual directed path in a wall-free block. A one-point
cycle may represent a forecast sink or a genuine scalar self-edge. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {d m t k : ℕ}

section Actual
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
include hx hw hγ

theorem target_of_ne_fore {a : Atom d x.t} (ha : a ∈ encode γ)
    {q : D4.Inc d} (hq : a.row = some q) (hf : q.1.ch ≠ .fore) :
    ∃ k, q.1.tgt = some k := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  have hc := ReqLayout.decorated hd Q ε h p x w hx j
  have hv := Arrow.valid_of_records hpl j.2.1
  unfold encode at ha
  rw [← hj] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨z,hz,rfl⟩ := row_of_atom hai hq
  have hstop := (back_fields hc hi hz).1
  change z.1.ch ≠ .fore at hf
  have hc' : z.1.ch = .phys ∨ z.1.ch = .aux ∨ z.1.ch = .mat := by
    cases he : z.1.ch <;> simp [he] at hstop hf ⊢
  have hr : z ∈ D4.rows I.recd := List.mem_of_mem_drop hz
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨_,_,ht,_⟩ := hv.2.2
  change ∃ k, z.1.tgt = some k
  exact Option.isSome_iff_exists.mp (ht i (mem_univ _) z.1 (List.of_mem_zip hr).1 hc')

theorem mat_next {a b : Atom d x.t} (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    {q y : D4.Inc d} (hq : a.row = some q) (hy : b.row = some y)
    (he : sends a b) (hm : q.1.ch = .mat) :
    a ≠ b ∧ y.1.ch = .mat := by
  obtain ⟨j,idx,_,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha hb
  rw [← hj] at ha hb
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hj,hbj⟩ := ungroup hb
  obtain ⟨z,hz,rfl⟩ := row_of_atom hai hq
  obtain ⟨s,hs,rfl⟩ := row_of_atom hbj hy
  obtain ⟨v,hv,_,hr⟩ := he
  obtain rfl := Option.some.inj (hv.symm.trans hq)
  obtain ⟨hwd,hm',_⟩ := ReqLand.matrix_pair
    (L := plan hd Q ε h) (p := p) (x := x) (w := w) (List.get_mem _ j.1)
    hi (q := z) (List.mem_of_mem_drop hz) hm hj (y := s) (List.mem_of_mem_drop hs)
    (hr (clip s) hy)
  refine ⟨?_,hm'⟩
  intro hab
  subst b
  have hwd' : (clip z).2.wd = (clip s).2.wd :=
    congrArg (fun v : D4.Inc d => v.2.wd) (Option.some.inj (hq.symm.trans hy))
  exact hwd hwd'

variable {B : Finset (Atom d x.t)} (hb : Cluster.Closed adj (encode γ) B)
    {π : B → B} (hp : Follows π)
include hb hp

theorem real_next (z : B) {q : D4.Inc d} (hq : z.val.row = some q) (hf : q.1.ch ≠ .fore) :
    sends z.val (π z).val := by
  have ha := hb.1 z.property
  obtain ⟨k,ht⟩ := target_of_ne_fore hd Q ε h p x w η hx hw hγ ha hq hf
  obtain ⟨y,⟨hy,hs⟩,_⟩ := has_receiver hd Q ε h x w η hx hw hγ ha hq ht
  have he := hp.next z ⟨y,hb.2 z.val z.property y hy (.inl hs)⟩ hs
  rw [he]
  exact hs

theorem fore_fixed (z : B) {q : D4.Inc d} (hq : z.val.row = some q)
    (hf : q.1.ch = .fore) : π z = z := by
  by_contra hne
  have hs := send_short hd Q ε h p x w η hx hw hγ (hb.1 z.property) (hp.edge z hne) hq
  simp [D4.short,hf] at hs

variable (Qrow : B → D4.Inc d) (hrow : ∀ z : B, z.val.row = some (Qrow z))
include hrow

theorem mat_forward (z : B) (hm : (Qrow z).1.ch = .mat) :
    π z ≠ z ∧ (Qrow (π z)).1.ch = .mat := by
  have hs := real_next hd Q ε h p x w η hx hw hγ hb hp z (hrow z) (by rw [hm]; decide)
  obtain ⟨hne,hm'⟩ := mat_next hd Q ε h p x w η hx hw hγ (hb.1 z.property)
    (hb.1 (π z).property) (hrow z) (hrow (π z)) hs hm
  exact ⟨fun he => hne (congrArg Subtype.val he.symm),hm'⟩

theorem mat_on_cycle {y : B} (hy : (Qrow y).1.ch = .mat) (z : B) (hz : z ∈ periodicPts π) :
    (Qrow z).1.ch = .mat := by
  obtain ⟨n,hn⟩ := hp.reaches z hz y
  rw [← hn]
  clear hn
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (mat_forward hd Q ε h p x w η hx hw hγ hb hp Qrow hrow _ ih).2

theorem classify {r : Fin (k+1)} {v : Fin (k+1) → B} (ho : Orbit π r v) :
    (∀ i < r, D4.demand (Qrow (v i)).1 = true ∧ sends (v i).val (v (ArrowForest.step r i)).val) ∧
    ((r.val = k ∧ (Qrow (v r)).1.ch = .fore) ∨
      (∀ i ≥ r, D4.demand (Qrow (v i)).1 = true ∧ sends (v i).val (v (ArrowForest.step r i)).val) ∨
      (r.val < k ∧ ∀ i ≥ r, (Qrow (v i)).1.ch = .mat ∧ sends (v i).val (v (ArrowForest.step r i)).val)) := by
  have hs (i) (hf : (Qrow (v i)).1.ch ≠ .fore) : sends (v i).val (v (ArrowForest.step r i)).val := by
    rw [← ho.next]
    exact real_next hd Q ε h p x w η hx hw hγ hb hp (v i) (hrow _) hf
  constructor
  · intro i hi
    obtain ⟨q,hq,hdm⟩ := nonperiodic_scalar hd Q ε h p x w η hx hw hγ hb hp.next hp.edge (v i)
      (fun hz => (not_le_of_gt hi) ((ho.per i).mp hz))
    rw [Option.some.inj (hq.symm.trans (hrow (v i)))] at hdm
    exact ⟨hdm,hs i (fun hf => by simp [D4.demand,hf] at hdm)⟩
  by_cases hf : ∃ i, (Qrow (v i)).1.ch = .fore
  · obtain ⟨i,hi⟩ := hf
    have he := fore_fixed hd Q ε h p x w η hx hw hγ hb hp (v i) (hrow _) hi
    have hi' : ArrowForest.step r i = i := ho.inj ((ho.next i).symm.trans he)
    unfold ArrowForest.step at hi'
    split at hi'
    · have hv := congrArg Fin.val hi'
      change i.val + 1 = i.val at hv
      exact (Nat.succ_ne_self i.val hv).elim
    · exact Or.inl ⟨by omega,by rwa [hi']⟩
  have hnf (i) : (Qrow (v i)).1.ch ≠ .fore := fun he => hf ⟨i,he⟩
  by_cases hm : ∃ i, (Qrow (v i)).1.ch = .mat
  · obtain ⟨i,hi⟩ := hm
    have hmat (j) (hj : r ≤ j) :=
      mat_on_cycle hd Q ε h p x w η hx hw hγ hb hp Qrow hrow hi _ ((ho.per j).mpr hj)
    refine Or.inr (.inr ⟨?_,fun j hj => ⟨hmat j hj,hs j (hnf j)⟩⟩)
    have hne := (mat_forward hd Q ε h p x w η hx hw hγ hb hp Qrow hrow (v r)
      (hmat r le_rfl)).1
    by_contra hn
    apply hne
    rw [ho.next,ArrowForest.step,dif_neg hn]
  · refine Or.inr (.inl ?_)
    intro i _
    have hm' : (Qrow (v i)).1.ch ≠ .mat := fun he => hm ⟨i,he⟩
    have he := hs i (hnf i)
    have hsh := send_short hd Q ε h p x w η hx hw hγ (hb.1 (v i).property) he (hrow _)
    refine ⟨?_,he⟩
    cases hch : (Qrow (v i)).1.ch <;> simp [D4.short,D4.demand,hch] at hsh hm' ⊢

end Actual

theorem spine_shape (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (A : Finset (CanonComp d x.t))
    (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
    {needPair : Prop} {r : Fin (k+1)} {u : Fin (k+1) → Atom d x.t}
    (hs : spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) needPair k r u) :
    ∃ γ ∈ A, ∃ q : Fin (k+1) → D4.Inc d,
      (∀ i, u i ∈ encode γ ∧ (u i).row = some (q i)) ∧
      (needPair → (q 0).2.nm ≠ none ∧ (r = 0 → 2 ≤ k)) ∧
      (∀ i < r, D4.demand (q i).1 = true ∧ sends (u i) (u (ArrowForest.step r i))) ∧
      ((r.val = k ∧ (q r).1.ch = .fore) ∨
        (∀ i ≥ r, D4.demand (q i).1 = true ∧ sends (u i) (u (ArrowForest.step r i))) ∨
        (r.val < k ∧ ∀ i ≥ r, (q i).1.ch = .mat ∧ sends (u i) (u (ArrowForest.step r i)))) := by
  obtain ⟨B,hB,π,hp,v,ho,rfl,hn⟩ := hs
  obtain ⟨hB,hW⟩ := mem_filter.mp hB
  obtain ⟨T,hT,hB⟩ := mem_biUnion.mp hB
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hT
  have hb : Cluster.Closed adj (encode γ) B := (mem_filter.mp hB).2.1
  have hg := hA γ hγ
  have hrows (z : B) : ∃ q, z.val.row = some q := by
    cases he : z.val.row with
    | some y => exact ⟨y,rfl⟩
    | none =>
      exact (hW ((wall_block hd Q ε h p x w η hx hw hg hb.1).mpr ⟨z.val,z.property,he⟩)).elim
  choose q hq using hrows
  refine ⟨γ,hγ,fun i => q (v i),fun i => ⟨hb.1 (v i).property,hq (v i)⟩,?_,
    classify hd Q ε h p x w η hx hw hg hb hp q hq ho⟩
  intro hneed
  obtain ⟨⟨z,hne,hm⟩,hr⟩ := hn hneed
  obtain ⟨y,hy,hy'⟩ := same_mark_named hd Q ε h p x w η hx hw hg
    (hb.1 (v 0).property) (hb.1 z.property) hm (fun he => hne (Subtype.ext he))
  obtain rfl := Option.some.inj (hy.symm.trans (hq (v 0)))
  exact ⟨hy',hr⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
