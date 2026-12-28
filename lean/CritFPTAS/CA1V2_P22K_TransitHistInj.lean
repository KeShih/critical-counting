import CritFPTAS.CA1V2_P22K_TransitMerge

/-! # Recovering the placed path and its ordered restricted histories

A shared target history identifies the image of the first endpoint by the
first work item. The clock identifies its preimage. The identified shift
can then be cancelled on all local source coordinates, on work and on
event keys. For the source, the strict right bound ensures that the shift
does not discard a coordinate. The remaining recovery uses the grouped
path uniqueness theorem (as in W2.placed_canon_injective).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t k : ℕ}

namespace Recovery

private theorem code_injective (k : ℕ) : Function.Injective (codeShift k) := by
  rintro (_|_|n) (_|_|m) <;> simp [codeShift]

private theorem item_injective (k : ℕ) : Function.Injective (shI (d := d) k) := by
  have hspan : Function.Injective (spanShift k) := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [spanShift]
  have hmap : Function.Injective (List.map (fun u : D2.Span => (u.1+k,u.2+k))) :=
    List.map_injective_iff.mpr hspan
  have hr : Function.Injective (shR (d := d) k) := by
    intro a b
    cases a; cases b
    simp only [shR,SC.Phi.Rec.mk.injEq,Nat.add_right_cancel_iff,hmap.eq_iff]
    exact id
  have hw := ReplayCx.shW_injective (d := d) k
  have ht := List.map_injective_iff.mpr hr
  intro a b
  cases a <;> cases b <;> simp [shI,hw.eq_iff,ht.eq_iff]

private theorem read_flags (r : Recipe d t) (i : Fin t) :
    ends r.src i = r.ends i := P7.Shuffle.read_ends _ (r.side i)

private theorem shift_zero (r : Recipe d t) : srcShift 0 r.src = r.src := by
  have hr {α : Type} (a : α) (f : Fin t → α) : reindex 0 a f = f :=
    funext fun i => ReplayCx.reindex_eq a f i i rfl
  have hcod : codeShift 0 = id := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  unfold srcShift
  rw [hr,hr,hr,show ends r.src = r.ends from funext (read_flags r),
    show D2.row r.src = r.side from funext (Recipe.row_src r),hcod]
  simp only [Option.map_id,hr,decide_eq_true_eq,Finset.filter_mem_eq_inter,univ_inter]
  rfl

private def Fits (k : ℕ) (r : Recipe d t) : Prop :=
  ∀ i : Fin t, t ≤ i.val+k → r.arm i = none ∧ r.ends i = (false,false) ∧
    r.side i = (fun _ => (false,none)) ∧ i ∉ r.cen

private theorem fits_mask (r : Recipe d t) (z : D2.Span)
    (hf : ∀ i : Fin t, z.1 ≤ i.val → i.val ≤ z.2 → i.val+k < t) :
    Fits k (SourceCut.mask (D4.inside z) r) := by
  intro i hi
  have hn : D4.inside z i.val ≠ true := fun h => by
    obtain ⟨hl,hr⟩ := of_decide_eq_true h
    exact Nat.not_lt.mpr hi (hf i hl hr)
  simp [SourceCut.mask,hn]

private theorem recipe_eq {r s : Recipe d t} (h₀ : r.pin = s.pin)
    (h₁ : ∀ i, r.arm i = s.arm i ∧ r.ends i = s.ends i ∧
      r.side i = s.side i ∧ (i ∈ r.cen ↔ i ∈ s.cen)) : r = s := by
  cases r; cases s
  simp only [Recipe.mk.injEq]
  exact ⟨h₀,funext fun i => (h₁ i).1,funext fun i => (h₁ i).2.1,
    funext fun i => (h₁ i).2.2.1,Finset.ext fun i => (h₁ i).2.2.2⟩

private theorem source_inj {r s : Recipe d t} (hr : Fits k r) (hs : Fits k s)
    (he : srcShift k r.src = srcShift k s.src) : r.src = s.src := by
  apply congrArg Recipe.src
  refine recipe_eq (congrArg Source.initial he) ?_
  intro i
  by_cases hi : i.val + k < t
  · let j : Fin t := ⟨i.val+k,hi⟩
    have hj : j.val = i.val+k := rfl
    refine ⟨?_,?_,?_,?_⟩
    · have ha := ReplayCx.arm_eq r.src hj
      rw [he,ReplayCx.arm_eq s.src hj] at ha
      have hinj : Function.Injective (Option.map (codeShift k)) := by
        intro x y
        cases x <;> cases y <;> simp [(code_injective k).eq_iff]
      exact hinj ha.symm
    · rw [← read_flags r,← read_flags s,← ReplayCx.ends_eq r.src hj,he,ReplayCx.ends_eq s.src hj]
    · rw [← Recipe.row_src r,← Recipe.row_src s,← ReplayCx.row_eq r.src hj,he,ReplayCx.row_eq s.src hj]
    · change i ∈ r.src.centered ↔ i ∈ s.src.centered
      rw [← ReplayCx.centered_eq r.src hj,he,ReplayCx.centered_eq s.src hj]
  · obtain ⟨ha,hb,hc,hd⟩ := hr i (by omega)
    obtain ⟨hu,hv,hw,hx⟩ := hs i (by omega)
    simp [ha,hb,hc,hd,hu,hv,hw,hx]


private def stepKey (s : CA2.Step) := (s.origin,D4.events s)
private def bump (k : ℕ) (e : ℕ × Tape) := (e.1+k,e.2)

private theorem mapped_steps {ss ts : List CA2.Step} (hs : List.Forall₂ (StepShift k) ss ts) :
    ts.map stepKey = (ss.map stepKey).map (bump k) := by
  induction hs with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons,ih,stepKey,bump,h.origin,h.events]

private theorem bump_zero (e : ℕ × Tape) : bump 0 e = e := rfl

private theorem bump_injective (k : ℕ) : Function.Injective (bump k) := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp [bump]

private structure Local (I : Part d t) : Prop where
  work : I.hist.work ≠ []
  first : (Transport.span I.hist).1 = I.recd.base.first
  src : ∃ r : Recipe d t,
    I.hist.src = (SourceCut.mask (D4.inside (I.recd.base.first,I.recd.base.last)) r).src

private theorem local_placed {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {i : Path.Index d x.t} {c : List (Part d x.t)} (hz : (i,c) ∈ Occurrence.placed L p x w)
    {I : Part d x.t} (hI : I ∈ c) : Local I := by
  obtain ⟨⟨hi,hsp⟩,hc⟩ := (Occurrence.placed_mem L p x w).mp hz
  obtain ⟨bs,_,hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hi hsp
  obtain ⟨B,_,hf,hl,_,hh⟩ := forall2_mem_left (forall2_shape_of_layout hlay hc) hI
  constructor
  · rw [hh]
    simp [D4.restrictTo,D4.Block.work]
  · rw [hh,Transport.span_restrict,hf]
  · refine ⟨i.1,?_⟩
    rw [hh,hf,hl,SourceCut.mask_src]
    simp only [D4.restrictTo,Slice.source_eq]

private def Safe (σ : Equiv.Perm ℕ) (I : Part d t) : Prop :=
  ∀ i : Fin t, I.recd.base.first ≤ i.val → i.val ≤ I.recd.base.last →
    σ I.recd.base.first + i.val < t + I.recd.base.first

private theorem has_fits {σ : Equiv.Perm ℕ} {I : Part d t} (hI : Local I)
    (hi : Safe σ I) (he : σ I.recd.base.first = I.recd.base.first+k) :
    ∃ r : Recipe d t, I.hist.src = r.src ∧ Fits k r := by
  obtain ⟨r,hr⟩ := hI.src
  refine ⟨_,hr,fits_mask _ _ ?_⟩
  intro i h₁ h₂
  have h := hi i h₁ h₂
  omega

private theorem head_move {a b : CA2.Replay d t} (ha : a.work ≠ [])
    (h : HistShift k a b) : (Transport.span b).1 = (Transport.span a).1 + k := by
  unfold Transport.span
  rw [h.work]
  cases hw : a.work with
  | nil => exact (ha hw).elim
  | cons z zs => simp [shI_lo]

private theorem image_first {σ : Equiv.Perm ℕ} {I : Part d t} {b : CA2.Replay d t}
    (hI : Local I) (h : Hist σ I b) : (Transport.span b).1 = σ I.recd.base.first := by
  rcases h with ⟨k,he,hk⟩|⟨k,he,hk⟩
  · rw [head_move hI.work hk,hI.first,he]
  · have hb : b.work ≠ [] := by
      intro hu
      exact hI.work (by rw [hk.work,hu,List.map_nil])
    have ht := head_move hb hk
    rw [hI.first,he] at ht
    exact (Nat.add_right_cancel ht).symm

private structure Snapshot (d t : ℕ) where
  first : ℕ
  src : Source d t
  work : List (Item d)
  steps : List (ℕ × Tape)

private def snap (I : Part d t) : Snapshot d t :=
  ⟨I.recd.base.first,I.hist.src,I.hist.work,I.hist.steps.map stepKey⟩

private theorem mixed {I J : Part d t} {b : CA2.Replay d t}
    (hI : Local I) (hf : I.recd.base.first = J.recd.base.first)
    (h₁ : HistShift 0 I.hist b) (h₂ : HistShift 0 b J.hist) : snap I = snap J := by
  obtain ⟨r,hr⟩ := hI.src
  simp only [snap,Snapshot.mk.injEq,hf,h₂.src,h₁.src,hr,shift_zero,h₂.work,h₁.work,
    mapped_steps h₂.steps,mapped_steps h₁.steps]
  simp [show shI (d := d) 0 = id from funext shI_zero,
    show bump 0 = id from funext bump_zero]

private theorem snap_eq {σ : Equiv.Perm ℕ} {I J : Part d t} {b : CA2.Replay d t}
    (hI : Local I) (hJ : Local J) (hi : Safe σ I) (hj : Safe σ J)
    (h₁ : Hist σ I b) (h₂ : Hist σ J b) : snap I = snap J := by
  have hf := σ.injective ((image_first hI h₁).symm.trans (image_first hJ h₂))
  have hσ := congrArg σ hf
  rcases h₁ with ⟨k,hek,hk⟩|⟨k,hek,hk⟩ <;> rcases h₂ with ⟨n,hen,hn⟩|⟨n,hen,hn⟩
  · have he : n = k := by omega
    subst n
    obtain ⟨r,hr,hrf⟩ := has_fits hI hi hek
    obtain ⟨s,hs,hsf⟩ := has_fits hJ hj hen
    simp only [snap,Snapshot.mk.injEq]
    refine ⟨hf,?_,?_,?_⟩
    · rw [hr,hs]
      exact source_inj hrf hsf (by rw [← hr,← hs,← hk.src,← hn.src])
    · exact List.map_injective_iff.mpr (item_injective k) (hk.work.symm.trans hn.work)
    · exact List.map_injective_iff.mpr (bump_injective k)
        ((mapped_steps hk.steps).symm.trans (mapped_steps hn.steps))
  · have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    subst k; subst n
    exact mixed hI hf hk hn
  · have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    subst k; subst n
    exact (mixed hJ hf.symm hn hk).symm
  · have he : n = k := by omega
    subst n
    simp only [snap,hf,hk.src,hn.src,hk.work,hn.work,mapped_steps hk.steps,mapped_steps hn.steps]

private theorem snap_subset {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {i j : Path.Index d x.t} {c c' : List (Part d x.t)} {σ : Equiv.Perm ℕ}
    {hs hs' : List (CA2.Replay d x.t)}
    (hz : (i,c) ∈ Occurrence.placed L p x w) (hz' : (j,c') ∈ Occurrence.placed L p x w)
    (hc : ∀ I ∈ c, Safe σ I) (hc' : ∀ I ∈ c', Safe σ I)
    (hp : hs.Perm hs') (h : List.Forall₂ (Hist σ) c hs) (h' : List.Forall₂ (Hist σ) c' hs') :
    c.map snap ⊆ c'.map snap := by
  intro s hmem
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hmem
  obtain ⟨b,hb,hi⟩ := forall2_mem_left h hI
  obtain ⟨J,hJ,hj⟩ := forall2_mem_right h' (hp.mem_iff.mp hb)
  exact List.mem_map.mpr ⟨J,hJ,snap_eq (local_placed hz' hJ) (local_placed hz hI)
    (hc' J hJ) (hc I hI) hj hi⟩

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
variable (v : Word d x.t) {i j : Path.Index d x.t} {c c' : List (Part d x.t)}

private theorem sorted (hx : OK (L₀).K ε p x) (hz : (i,c) ∈ Occurrence.placed L₀ p x v) :
    (c.map snap).Pairwise (fun a b => a.first < b.first) := by
  have hp := placed_canon_pairwise_lt hd Q ε h p x v hx ⟨(i,c),hz⟩
  rw [List.pairwise_map] at hp ⊢
  exact hp

private theorem deck_eq (hx : OK (L₀).K ε p x)
    (hz : (i,c) ∈ Occurrence.placed L₀ p x v) (hz' : (j,c') ∈ Occurrence.placed L₀ p x v)
    (he : c.map snap = c'.map snap) : (i,c.map Part.hist) = (j,c'.map Part.hist) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨⟨hi,hsp⟩,_⟩ := (Occurrence.placed_mem L₀ p x v).mp hz
  obtain ⟨⟨hj,hsp'⟩,_⟩ := (Occurrence.placed_mem L₀ p x v).mp hz'
  obtain ⟨bs,hbs,hl⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hi hsp
  obtain ⟨bs',hbs',hl'⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hj hsp'
  have hb : bs = bs' := by
    rw [← blocks_eq_of_layout hl,← blocks_eq_of_layout hl']
    simpa only [List.map_map,Function.comp_def,snap] using
      congrArg (List.map fun s => blockOfWork' s.work) he
  subst bs'
  change c.map Part.hist = bs.map (piece L₀ p x v i) at hl
  change c'.map Part.hist = bs.map (piece L₀ p x v j) at hl'
  let f := fun a : CA2.Replay d x.t => (a.src,a.steps.map stepKey)
  have hf : (bs.map (piece L₀ p x v i)).map f = (bs.map (piece L₀ p x v j)).map f := by
    rw [← hl,← hl']
    simpa only [List.map_map,Function.comp_def,snap,f] using
      congrArg (List.map fun s => (s.src,s.steps)) he
  rw [List.map_map,List.map_map] at hf
  have hB := List.map_inj_left.mp hf
  have hidx : i = j := by
    have ht : (⟨i,hi,hbs⟩ : Gp L₀ p x v bs) = ⟨j,hj,hbs'⟩ :=
      local_ext hd Q hx.1 hg _ _ (fun B h => congrArg Prod.fst (hB B h))
        (fun B h => congrArg Prod.snd (hB B h))
    exact congrArg Subtype.val ht
  rw [hl,hl',hidx]

end
end Recovery

open Recovery in
theorem recover_deck (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Recover hd Q ε h p x := by
  classical
  intro hx v _ σ i j c c' hz hz' hc hc' hs hs' hp h₁ h₂
  apply deck_eq hd Q ε h p x v hx hz hz'
  apply list_eq_of_pairwise_lt_toFinset_eq Snapshot.first
    (sorted hd Q ε h p x v hx hz) (sorted hd Q ε h p x v hx hz')
  ext u
  rw [List.mem_toFinset,List.mem_toFinset]
  exact ⟨fun hu => snap_subset hz hz' hc hc' hp h₁ h₂ hu,
    fun hu => snap_subset hz' hz hc' hc hp.symm h₂ h₁ hu⟩

#print axioms recover_deck
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
