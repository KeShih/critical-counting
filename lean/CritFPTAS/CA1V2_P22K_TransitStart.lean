import CritFPTAS.CA1V2_P22K_TransitHistI

/-! P22K. Move a whole initial recipe, including its centered variables. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3 P3.Cut D2
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d t g R a b k : ℕ} {r s u : Recipe d t} {z : D2.Span} {C : P3.Cut}

def Local (R : ℕ) (z : D2.Span) (r : Recipe d t) :=
  ∀ i ∈ support R r.src, i ∈ Icc z.1 z.2

private def slide (M : Motion C g t a b) (r : Recipe d t) : Recipe d t :=
  { M.change r with cen := r.cen.image M.owner }

private theorem undo (M : Motion C g t a b) (r : Recipe d t) :
    slide M.rev (slide M r) = r := by
  simp [slide,Motion.change,Function.comp_def,image_image]

private theorem slide_valid (M : Motion C g t a b) (hr : r.Valid) (hR : 1 ≤ R)
    (hl : Local R (C.i+a,C.j+a) r) :
    (slide M r).Valid ∧ Local R (C.i+b,C.j+b) (slide M r) := by
  -- P3's motion leaves the centers in place. Apply it first with no
  -- centers, and move the true center set with the owners afterwards.
  let r₀ := {r with cen := ∅}
  have h : Recipe.Ready C g R a r₀ := by
    refine ⟨⟨hr.allowed,hr.long,hr.flags,empty_subset _⟩,?_,?_⟩
    · exact fun i hi => .inr (.inr (mem_Icc.mp (hl i hi)))
    · simp [r₀]
  have hv := M.valid h
  refine ⟨⟨hv.allowed,hv.long,hv.flags,?_⟩,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ r.cen.image M.owner from hj)
    change _ ∈ priorityTimes (M.change r).side
    rw [priorityTimes,mem_filter,M.side]
    exact ⟨mem_univ _,(mem_filter.mp (hr.center hi)).2⟩
  · intro j hj
    change j ∈ support R (M.change r₀).src at hj
    rw [M.support_image h hR] at hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hl i hi)
    have := M.inside i h₁ h₂
    simp only [mem_Icc] at *
    omega

private structure Match (k : ℕ) (z : D2.Span) (r s : Recipe d t) : Prop where
  pin : s.pin = r.pin
  rows : ∀ i j : Fin t, i.val ∈ Icc z.1 z.2 → j.val = i.val+k →
    s.arm j = (r.arm i).map (codeShift k) ∧ s.ends j = r.ends i ∧
    s.side j = r.side i ∧ (j ∈ s.cen ↔ i ∈ r.cen)

private theorem match_zero (r : Recipe d t) (z : D2.Span) : Match 0 z r r := by
  refine ⟨rfl,fun i j _ he => ?_⟩
  have : j = i := Fin.ext he
  subst j
  have hc : codeShift 0 = id := by funext n; rcases n with _|_|n <;> rfl
  simp [hc]

private theorem step (M : Motion C g t 0 1) (hr : r.Valid) (hl : Local R (C.i,C.j) r) :
    Match 1 (C.i,C.j) r (slide M r) := by
  refine ⟨rfl, fun i j hi he => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hji : j = M.owner i := Fin.ext (he.trans (M.inside i.val h₁ h₂).symm)
  subst j
  simp only [slide,M.arm,M.ends,M.side,mem_image,M.owner.injective.eq_iff,exists_eq_right,
    and_self,iff_self,and_true]
  rcases ha : r.arm i with _|(_|_|n)
  · rfl
  · rfl
  · rfl
  · have hn := long_valid hr.mem i (r := n) ha
    have hs : n ∈ support R r.src := Recipe.arm_site (i := i)
      (by rw [ha,armSites]; exact mem_Icc.mpr ⟨le_rfl,hn.le⟩)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hl n hs)
    have hp : M.pos n = n+1 := M.inside n h₁ h₂
    simp [Motion.changeArm,codeShift,hp]

private theorem next (h : Match k z r s) (h' : Match 1 (spanShift k z) s u) :
    Match (k+1) z r u := by
  refine ⟨h'.pin.trans h.pin,fun i j hi he => ?_⟩
  let l : Fin t := ⟨i.val+k,by omega⟩
  have hli : l.val ∈ Icc (spanShift k z).1 (spanShift k z).2 := by
    simpa [l,spanShift] using hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.rows i l hi rfl
  obtain ⟨h₁',h₂',h₃',h₄'⟩ := h'.rows l j hli he
  refine ⟨?_,h₂'.trans h₂,h₃'.trans h₃,h₄'.trans h₄⟩
  rw [h₁',h₁,Option.map_map]
  have : codeShift 1 ∘ codeShift k = codeShift (k+1) := by
    funext n
    rcases n with _|_|n <;> rfl
  rw [this]

private theorem idle (hr : r.Valid) (hl : Local R z r) (i : Fin t)
    (hi : i.val ∉ Icc z.1 z.2) : r.arm i = none ∧ r.ends i = (false,false) ∧
      r.side i = (fun _ => (false,none)) ∧ i ∉ r.cen := by
  have h : ¬ Used r.src i := fun hu => hi (hl _ (used_mem hr.mem i hu))
  have ha : r.arm i = none := by by_contra hn; exact h (Or.inl hn)
  refine ⟨ha,by simpa [ha,endOpts] using hr.flags i,?_,
    fun hc => h (centered_used hr.mem i hc)⟩
  have hs : ¬(D2.labels (r.side i)).Nonempty :=
    fun he => h (Or.inr (by rw [Recipe.row_src]; exact he))
  funext j
  have hj : j ∉ D2.labels (r.side i) := fun hm => hs ⟨j,hm⟩
  simp only [D2.labels,selected] at hj
  rcases he : r.side i j with ⟨a,_ | b⟩ <;> cases a <;> simp [he] at hj ⊢

private theorem source_match (hr : r.Valid) (hs : s.Valid) (hl : Local R z r)
    (hl' : Local R (spanShift k z) s) (h : Match k z r s) :
    s.src = srcShift k r.src := by
  have he : ends r.src = r.ends := funext fun i => read_ends _ (r.side i)
  have hv : D2.row r.src = r.side := funext (Recipe.row_src r)
  have hh (j : Fin t) :
      s.arm j = reindex k none (fun i => (r.arm i).map (codeShift k)) j ∧
      s.ends j = reindex k (false,false) r.ends j ∧
      s.side j = reindex k (fun _ => (false,none)) r.side j ∧
      (j ∈ s.cen ↔ reindex k false (fun i => decide (i ∈ r.cen)) j = true) := by
    by_cases hj : k ≤ j.val
    · let i : Fin t := ⟨j.val-k,by omega⟩
      have heq : j.val = i.val+k := by dsimp [i]; omega
      simp only [ReplayCx.reindex_eq _ _ i j heq,decide_eq_true_eq]
      by_cases hi : i.val ∈ Icc z.1 z.2
      · exact h.rows i j hi heq
      · have hj' : j.val ∉ Icc (spanShift k z).1 (spanShift k z).2 := by
          simpa [heq,spanShift] using hi
        obtain ⟨h₁,h₂,h₃,h₄⟩ := idle hr hl i hi
        obtain ⟨h₁',h₂',h₃',h₄'⟩ := idle hs hl' j hj'
        simp [h₁,h₂,h₃,h₄,h₁',h₂',h₃',h₄']
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := idle hs hl' j (by simp only [spanShift,mem_Icc]; omega)
      simp [h₁,h₂,h₃,h₄,reindex,hj]
  rw [srcShift,he,hv]
  unfold Recipe.src
  rw [h.pin,funext fun j => (hh j).1,funext fun j => (hh j).2.1,funext fun j => (hh j).2.2.1]
  refine congrArg (D2.source _ _ _ _) ?_
  exact Finset.ext fun j => by simp only [mem_filter,mem_univ,true_and]; exact (hh j).2.2.2

private theorem shifts (h : ReplayCx.Room g t k z) (hR : 1 ≤ R) :
    (∀ r : Recipe d t, r.Valid → Local R z r →
      ∃ s, s.Valid ∧ Local R (spanShift k z) s ∧ Match k z r s) ∧
    (∀ s : Recipe d t, s.Valid → Local R (spanShift k z) s →
      ∃ r, r.Valid ∧ Local R z r ∧ Match k z r s) := by
  induction k with
  | zero =>
    exact ⟨fun r hr hl => ⟨r,hr,hl,match_zero r z⟩,fun s hs hl => ⟨s,hs,hl,match_zero s z⟩⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := h.interior.resolve_left (by omega)
    let C : P3.Cut := ⟨z.1+k,z.2+k⟩
    have hc : C.proper g t := by have := h.order; simp only [proper,C]; omega
    let M := Motion.up hc h.gap
    obtain ⟨f,b⟩ := ih ⟨h.order,h.bound,h.gap,.inr ⟨h₁,by omega⟩⟩
    constructor
    · intro r hr hl
      obtain ⟨s,hs,hl',hm⟩ := f r hr hl
      obtain ⟨hu,hl''⟩ := slide_valid M hs hR hl'
      exact ⟨_,hu,hl'',next hm (step M hs hl')⟩
    · intro u hu hl
      obtain ⟨hs,hl'⟩ := slide_valid M.rev hu hR hl
      obtain ⟨r,hr,hl'',hm⟩ := b _ hs hl'
      have hh := step M hs hl'
      rw [show slide M (slide M.rev u) = u from undo M.rev u] at hh
      exact ⟨r,hr,hl'',next hm hh⟩

theorem up (h : ReplayCx.Room g t k z) (hR : 1 ≤ R) (hr : r.Valid) (hl : Local R z r) :
    ∃ s : Recipe d t, s.Valid ∧ s.src = srcShift k r.src := by
  obtain ⟨s,hs,hl',hm⟩ := (shifts h hR).1 r hr hl
  exact ⟨s,hs,source_match hr hs hl hl' hm⟩

theorem down (h : ReplayCx.Room g t k z) (hR : 1 ≤ R) (hs : s.Valid)
    (hl : Local R (spanShift k z) s) :
    ∃ r : Recipe d t, r.Valid ∧ Local R z r ∧ s.src = srcShift k r.src := by
  obtain ⟨r,hr,hl',hm⟩ := (shifts h hR).2 s hs hl
  exact ⟨r,hr,hl',source_match hr hs hl' hl hm⟩

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed
end

/-! P22K. The initial words, paid sites and fixed spans in a translated block. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3 P3.Cut D2
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
open private P4.Has from CritFPTAS.CA1V2_P4
open private A22.Back.active A22.Back.active_iff A22.Back.active_le A22.Back.free_iff
  A22.Back.no_att from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t g R k : ℕ} {z u : D2.Span} {U P Q : Finset ℕ}

namespace Seed

private theorem sentinels (h : Chart g t k z P Q) :
    Chart g t k z (insert 0 (insert t P)) (insert 0 (insert t Q)) := by
  refine ⟨h.room,fun i ha hb => ?_⟩
  have hh := h.pins i ha hb
  simp only [mem_insert]
  rw [hh]
  rcases h.room.interior with rfl|hi
  · simp
  · have h₁ : i ≠ 0 := by omega
    have h₂ : i ≠ t := by omega
    have h₃ : i+k ≠ 0 := by omega
    have h₄ : i+k ≠ t := by omega
    simp only [h₁,h₂,h₃,h₄,false_or]

private theorem least_add {A B : Finset ℕ} (he : B = A.image (· + k)) :
    (if h : B.Nonempty then some (B.min' h) else none) =
      (if h : A.Nonempty then some (A.min' h) else none).map (· + k) := by
  subst B
  by_cases ha : A.Nonempty
  · have hb := ha.image (fun i => i + k)
    rw [dif_pos ha,dif_pos hb,Option.map_some]
    apply congrArg some
    apply le_antisymm
    · exact min'_le _ _ (mem_image_of_mem _ (min'_mem _ ha))
    · obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ hb)
      have := min'_le _ _ hi
      omega
  · rw [not_nonempty_iff_eq_empty.mp ha]
    simp

private theorem witness (h : Chart g t k z P Q)
    (hp : ∀ i ∈ P, i ≤ t) (hq : ∀ i ∈ Q, i ≤ t)
    (ha : z.1 ≤ u.1 ∨ z.1 ≤ g) (hb : u.2 ≤ z.2 ∨ t ≤ z.2+g) :
    witOf g Q (spanShift k u) = (witOf g P u).map (· + k) := by
  apply least_add
  ext j
  rw [mem_image]
  have := h.room.interior
  constructor
  · intro hj
    obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
    simp only [spanShift] at h₁ h₂
    have hjt := hq j hj
    have he : j-k+k = j := by omega
    refine ⟨j-k,mem_filter.mpr ⟨?_,?_⟩,he⟩
    · exact (h.pins (j-k) (by omega) (by omega)).mpr (by rwa [he])
    · unfold InEnl; omega
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    have hit := hp i hi
    refine mem_filter.mpr ⟨(h.pins i (by omega) (by omega)).mp hi,?_⟩
    simp only [InEnl,spanShift]; omega

/-- Keep precisely spans touching the support, including any sentinel
joined to such a span. Isolated sentinels never contribute paid sites. -/
private def touched (g t : ℕ) (U : Finset ℕ) :=
  (spans g t (insert 0 (insert t U))).filter fun a =>
    !decide (Disjoint U (Icc a.1 a.2))

private theorem touched_mem :
    u ∈ touched g t U ↔ u ∈ spans g t ({0,t} ∪ U) ∧ ∃ n ∈ U, n ∈ Icc u.1 u.2 := by
  simp [touched,not_disjoint_iff]

private theorem touched_near (h : ReplayCx.Room g t k z)
    (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) (hu : u ∈ touched g t U) :
    (z.1 ≤ u.1 ∨ z.1 ≤ g) ∧ (u.2 ≤ z.2 ∨ t ≤ z.2+g) := by
  obtain ⟨hu,n,hn,hn'⟩ := touched_mem.mp hu
  have ht := h.bound
  have hgap := h.gap
  have hI := mem_spans.mp hu
  have wall (i) (hi : i ∈ ({0,t} : Finset ℕ) ∪ U) :
      i = 0 ∨ i = t ∨ (z.1 ≤ i ∧ i ≤ z.2) := by
    simp only [mem_union,mem_insert,mem_singleton] at hi
    exact hi.elim (fun e => e.imp_right Or.inl) (fun e => .inr (.inr (mem_Icc.mp (hl _ e))))
  have hm := hI.ends (fun i hi => by have := wall i hi; omega)
  have hnz := mem_Icc.mp (hl _ hn)
  rw [mem_Icc] at hn'
  constructor
  · by_contra! hh
    have := wall _ hm.1
    obtain ⟨_,i,hi,j,hj,hij⟩ := mem_filter.mp (hI.fill
      (mem_Icc.mpr (show u.1 ≤ 1 ∧ 1 ≤ u.2 by omega)))
    have := wall _ hi
    have := wall _ hj
    omega
  · by_contra! hh
    have := wall _ hm.2
    obtain ⟨_,i,hi,j,hj,hij⟩ := mem_filter.mp (hI.fill
      (mem_Icc.mpr (show u.1 ≤ t-1 ∧ t-1 ≤ u.2 by omega)))
    have := wall _ hi
    have := wall _ hj
    omega

private theorem touched_interior (hg : 1 ≤ g) (ha : g < z.1)
    (hb : z.2 + g < t) (ho : z.1 ≤ z.2) (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    touched g t U = spans g t U := by
  have he : insert 0 (insert t U) = ({0} : Finset ℕ) ∪ (U ∪ {t}) := by
    ext; simp; tauto
  have hspan := P21.SourceCut.spans_union (U := {0}) (V := U ∪ {t}) (t := t) hg
    (a := 0) (b := z.1) (by omega) (by simp) (by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · have := mem_Icc.mp (hl _ hi)
        omega
      · rw [mem_singleton.mp hi]
        omega)
  have h0 : 0 ∉ U := by intro h; have := mem_Icc.mp (hl _ h); omega
  have ht : t ∉ U := by intro h; have := mem_Icc.mp (hl _ h); omega
  have hf (u) (hu : u ∈ spans g t U) : ¬ Disjoint U (Icc u.1 u.2) := by
    have hm := mem_spans.mp hu
    have h₁ := (hm.ends (fun i hi => by have := mem_Icc.mp (hl _ hi); omega)).1
    exact not_disjoint_iff.mpr ⟨_,h₁,mem_Icc.mpr ⟨le_rfl,hm.ord⟩⟩
  rw [touched,he,hspan,P21.SourceCut.spans_union hg hb (by
      intro i hi
      have := mem_Icc.mp (hl _ hi)
      omega) (by simp),P21.SourceCut.spans_one _ (Nat.zero_le t),
      P21.SourceCut.spans_one _ (le_refl t)]
  simp [h0,ht,List.filter_eq_self]
  exact fun a b => hf (a,b)

private theorem touched_map (h : ReplayCx.Room g t k z)
    (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    touched g t (U.image (· + k)) = (touched g t U).map (spanShift k) := by
  rcases h.interior with rfl|⟨ha,hb⟩
  · simp [show spanShift 0 = id from rfl]
  have hg : 1 ≤ g := by have := h.gap; omega
  have ho := h.order
  have hv : ∀ i ∈ U.image (· + k), i ∈ Icc (z.1+k) (z.2+k) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using hl j hj
  rw [touched_interior hg ha (by omega) ho hl,
    touched_interior hg (z := (z.1+k,z.2+k)) (by dsimp; omega) hb (by dsimp; omega) hv,
    ReplayCx.spans_inside h hl]

private theorem tracked_wit (h : Chart g t k z P Q)
    (hp : ∀ i ∈ P, i ≤ t) (hq : ∀ i ∈ Q, i ≤ t)
    (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) (hu : u ∈ touched g t U) :
    witOf g Q (spanShift k u) = (witOf g P u).map (· + k) :=
  let hw := touched_near h.room hl hu
  witness h hp hq hw.1 hw.2

private theorem fixed_touched (g t : ℕ) (P U : Finset ℕ) (z : D2.Span) :
    ((fixedSpans g t P U).filter fun u => D4.enclosed z u &&
      !decide (Disjoint U (Icc u.1 u.2))) =
    (touched g t U).filter fun u => D4.enclosed z u && (witOf g P u).isSome := by
  rw [fixedSpans,touched,List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro u _
  simp [Bool.and_assoc,Bool.and_comm]

private theorem fixed_map (h : Chart g t k z P Q)
    (hp : ∀ i ∈ P, i ≤ t) (hq : ∀ i ∈ Q, i ≤ t) (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    ((fixedSpans g t Q (U.image (· + k))).filter fun u => D4.enclosed (spanShift k z) u &&
      !decide (Disjoint (U.image (· + k)) (Icc u.1 u.2))) =
    ((fixedSpans g t P U).filter fun u => D4.enclosed z u &&
      !decide (Disjoint U (Icc u.1 u.2))).map (spanShift k) := by
  rw [fixed_touched,fixed_touched,touched_map h.room hl,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro u hu
  have he : D4.enclosed (spanShift k z) (spanShift k u) = D4.enclosed z u := by
    simp [D4.enclosed,spanShift]
  simp [he,tracked_wit h hp hq hl hu]

private theorem active_touched {i : ℕ} :
    i ∈ A22.Back.active g t P U ↔ ∃ u ∈ touched g t U, ∃ o, witOf g P u = some o ∧
      i ∈ Icc (min u.1 o) (max u.2 o) := by
  rw [A22.Back.active_iff]
  constructor
  · rintro ⟨u,hu,n,hn,hn',h⟩
    exact ⟨u,touched_mem.mpr ⟨hu,n,hn,hn'⟩,h⟩
  · rintro ⟨u,hu,h⟩
    obtain ⟨hu,n,hn,hn'⟩ := touched_mem.mp hu
    exact ⟨u,hu,n,hn,hn',h⟩

private theorem active_map (h : Chart g t k z P Q)
    (hp : ∀ i ∈ P, i ≤ t) (hq : ∀ i ∈ Q, i ≤ t) (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) :
    A22.Back.active g t Q (U.image (· + k)) = (A22.Back.active g t P U).image (· + k) := by
  ext j
  rw [active_touched,touched_map h.room hl,mem_image]
  constructor
  · rintro ⟨v,hv,l,hw,hj⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [tracked_wit h hp hq hl hu] at hw
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hw
    simp only [mem_Icc,spanShift] at hj
    exact ⟨j-k,active_touched.mpr ⟨u,hu,o,ho,mem_Icc.mpr (by omega)⟩,by omega⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨u,hu,o,ho,hi⟩ := active_touched.mp hi
    refine ⟨spanShift k u,List.mem_map.mpr ⟨u,hu,rfl⟩,o+k,?_,?_⟩
    · simp [tracked_wit h hp hq hl hu,ho]
    · simp only [spanShift,mem_Icc] at hi ⊢; omega

private theorem shifted_close {j : ℕ} (hb : ∀ i ∈ U.image (· + k), i ≤ t) :
    j ∈ closeSet g t (U.image (· + k)) ↔ ∃ i ∈ closeSet g t U, i+k = j := by
  simp only [closeSet,mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨ht,_,⟨i,hi,rfl⟩,_,⟨l,hl,rfl⟩,h⟩
    exact ⟨j-k,⟨by omega,i,hi,l,hl,by omega⟩,by omega⟩
  · rintro ⟨a,⟨_,i,hi,l,hl,h⟩,rfl⟩
    have := hb (l+k) (mem_image_of_mem _ hl)
    exact ⟨by omega,_,⟨i,hi,rfl⟩,_,⟨l,hl,rfl⟩,by omega⟩

private theorem paid_map (h : Chart g t k z P Q)
    (hp : ∀ i ∈ P, i ≤ t) (hq : ∀ i ∈ Q, i ≤ t) (hl : ∀ i ∈ U, i ∈ Icc z.1 z.2) (j : ℕ) :
    P4.Has (spans g t (A22.Back.active g t Q (U.image (· + k)))) j ↔
      ∃ i, P4.Has (spans g t (A22.Back.active g t P U)) i ∧ i+k = j := by
  simp only [has_spans,active_map h hp hq hl]
  apply shifted_close
  rw [← active_map h hp hq hl]
  exact fun _ hi => A22.Back.active_le hq hi

private theorem free_map (h : Chart g t k z P Q)
    (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t) (hq : ∀ i ∈ insert 0 (insert t Q), i ≤ t)
    {r s : Recipe d t} (hr : r.Valid) (hs : s.Valid) (hl : Local R z r)
    (he : s.src = srcShift k r.src) (v : WWord d) :
    Item.wd v ∈ (beginReplay g R Q s.src).work ↔
      ∃ u, Item.wd u ∈ (beginReplay g R P r.src).work ∧ shW k u = v := by
  obtain ⟨e,he'⟩ := ReplayCx.rotation t k
  have hg : 1 ≤ g := by have := h.room.gap; omega
  have hu {u} (hu : u ∈ spans g t (support R r.src)) :
      (witOf g (insert 0 (insert t Q)) (spanShift k u)).isSome =
        (witOf g (insert 0 (insert t P)) u).isSome ∧
      freeWord R (srcShift k r.src) (spanShift k u) = shW k (freeWord R r.src u) := by
    obtain ⟨ha,hb⟩ := (mem_spans.mp hu).ends (support_bound hr.mem)
    have hlo := (mem_Icc.mp (hl _ ha)).1
    have hhi := (mem_Icc.mp (hl _ hb)).2
    refine ⟨?_,ReplayCx.free_eq h.room he' hr.mem hl hhi⟩
    rw [witness (sentinels h) hp hq (.inl hlo) (.inl hhi)]
    simp
  rw [A22.Back.free_iff hg hq hs.mem,he,ReplayCx.support_image h.room hr.mem hl,
    ReplayCx.spans_inside h.room hl]
  constructor
  · rintro ⟨a,ha,hf,heq⟩
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp ha
    rw [(hu hu').1] at hf
    exact ⟨_,(A22.Back.free_iff hg hp hr.mem).mpr ⟨u,hu',hf,rfl⟩,(hu hu').2.symm.trans heq⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨u,hu',hf,rfl⟩ := (A22.Back.free_iff hg hp hr.mem).mp ha
    exact ⟨_,List.mem_map.mpr ⟨u,hu',rfl⟩,by rwa [(hu hu').1],(hu hu').2⟩

theorem bench (h : Chart g t k z P Q)
    (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t) (hq : ∀ i ∈ insert 0 (insert t Q), i ≤ t)
    {r s : Recipe d t} (hr : r.Valid) (hs : s.Valid) (hl : Local R z r)
    (he : s.src = srcShift k r.src) :
    Bench g R k z (beginReplay g R P r.src) (beginReplay g R Q s.src) := by
  have hh : support R s.src = (support R r.src).image (· + k) := by
    rw [he,ReplayCx.support_image h.room hr.mem hl]
  refine ⟨he,⟨free_map h hp hq hr hs hl he,?_,?_⟩,?_⟩
  · intro j
    change P4.Has (spans g t (A22.Back.active g t (insert 0 (insert t Q)) (support R s.src))) j ↔ _
    rw [hh]
    exact paid_map (sentinels h) hp hq hl j
  · intro u
    simp only [A22.Back.no_att,false_and,exists_false]
  · simp only [beginReplay,hh]
    exact fixed_map (sentinels h) hp hq hl

theorem bounded (x : Instc d) (w : Word d x.t) :
    ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
  simp only [mem_insert]
  rintro n (rfl|rfl|ht)
  · exact Nat.zero_le _
  · exact le_rfl
  · exact P3.perm_bound x w n ht

end Seed

theorem setup (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) :
    Setup hd Q ε h p x := by
  intro hx v w _ _ B i rev k z hB hc
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hi := ((Path.mem_indices L p x (permanents x.P v)).mp i.property.1).1
  have hl : Seed.Local p.R B.span i.val.1 := by
    intro n hn
    simpa [owns,D4.inside] using grouped_confined hd Q hx.1 hg i n hn
  rw [hB] at hl
  cases rev
  · change Chart L.block.g x.t k z (permanents x.P v) (permanents x.P w) at hc
    obtain ⟨s,hs,he⟩ := Seed.up hc.room hx.1 hi hl
    exact ⟨s,hs,Seed.bench hc (Seed.bounded x v) (Seed.bounded x w) hi hs hl he⟩
  · change Chart L.block.g x.t k z (permanents x.P w) (permanents x.P v) at hc
    obtain ⟨r,hr,hl',he⟩ := Seed.down hc.room hx.1 hi hl
    exact ⟨r,hr,Seed.bench hc (Seed.bounded x w) (Seed.bounded x v) hr hi hl' he⟩

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
#print axioms CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed.up
#print axioms CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed.down
#print axioms CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed.bench
#print axioms CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.Seed.bounded
#print axioms CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run.setup
