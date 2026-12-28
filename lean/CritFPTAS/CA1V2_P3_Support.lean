import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Geometry

/-!
# CA-1 v2, P3. Spin arguments of a replay

The unexposed part of a factor omits its retained side. A forward
incidence also cuts off the remaining path spins and the last row of
sides. Frozen multipliers are supported at obstacles.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N D2 D3
variable {d m t g R : ℕ}

namespace Coordinates

def Uses (a b : ℕ) (xs : List (Side d)) (ys : List (ℕ × FM)) (F : Table d) : Prop :=
  ∀ σ τ, (∀ i, a ≤ i+1 → i ≤ b+1 → (∀ y ∈ ys, i ≤ y.1) → σ.a i = τ.a i) →
    (∀ i j, a ≤ i → i ≤ b → (∀ y ∈ ys, i < y.1) → ⟨i,j⟩ ∉ xs → σ.z i j = τ.z i j) →
    F σ = F τ

def OnWord (v : WWord d) (F : Table d) : Prop :=
  Uses v.s v.e (keptSides v.st) (keptForward v.st) F

def OnSpan (z : D2.Span) (F : Table d) : Prop := Uses z.1 z.2 [] [] F

structure Valid (s : Source d t) (l : Layer d) : Prop where
  mult : ∀ v, .wd v ∈ l.work → OnWord v (l.free v)
  mark : ∀ v, .wd v ∈ l.work → v.mrk = false → ∀ k ∈ s.centered, k.val ∉ Icc v.s v.e
  fixed : ∀ z ∈ l.frozen, OnSpan z.1 z.2 ∧ z.1.1 ≤ z.1.2 ∧
    ∀ i ∈ Icc z.1.1 z.1.2, ∃ y ∈ l.work, Barrier.Holds y i

variable {s : Source d t} {a : D2.Span} {U : Finset ℕ} {v : WWord d} {l : Layer d}

theorem long_inside (hs : s ∈ sources d t) (hu : support R s ⊆ U)
    (ha : Interval g t U a) (k : Fin t) (hk : k.val ∈ Icc a.1 a.2)
    {r : ℕ} (he : s.transition k = some (r+2)) : a.1 ≤ r := by
  have hr := long_valid hs k he
  refine (ha.contains hk (mem_Icc.mpr ⟨hr.le,le_rfl⟩) ?_).1
  intro i hi
  have hU : i ∈ U := by
    apply hu
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩))
    rw [he,armSites]
    exact hi
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_Icc.mp hi; omega),i,hU,i,hU,
    le_rfl,le_rfl,by omega⟩

theorem initial_uses (Q : Quadrature d m) (e : Draw d m t) (hs : s ∈ sources d t)
    (hu : support R s ⊆ U) (ha : Interval g t U a)
    (xs : List (Side d)) (ys : List (ℕ × FM))
    (hy : ∀ y ∈ ys, y = (a.2,FM.F))
    (hz : ∀ y ∈ ys, ∀ k : Fin t, y.1 = k.val → ¬ (D2.labels (row s k)).Nonempty) :
    Uses a.1 a.2 xs ys (initialTable Q s e a xs ys) := by
  intro σ τ hA hZ
  have val (i : ℕ) (hi : a.1 ≤ i) (hi' : i ≤ a.2) : σ.a i = τ.a i :=
    hA _ (by omega) (by omega) fun y h => by rw [hy y h]; exact hi'
  simp only [initialTable]
  congr 1
  · congr 1
    · split
      · rw [val 0 (by omega) (Nat.zero_le _)]
      · rfl
    · apply prod_congr rfl
      intro k hk
      have hk' := (mem_filter.mp hk).2
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk'
      have arm (j : ℕ) (hj : s.transition k = some j) :
          armVal d σ.a k.val j = armVal d τ.a k.val j := by
        rcases j with _ | _ | r
        · rfl
        · rfl
        · have h₁ := long_inside hs hu ha k hk' hj
          have h₂ := long_valid hs k hj
          simp only [armVal,val r h₁ (by omega)]
      unfold armWeight
      split
      · cases h : s.transition k with
        | none => rfl
        | some j => simp only [arm j h]
      · rename_i h
        have hn : σ.a (k.val+1) = τ.a (k.val+1) := by
          refine hA _ (by omega) (by omega) fun y hy' => ?_
          have he := hy y hy'
          subst y
          simp only
          by_contra hne
          exact h (by rw [show k.val = a.2 by omega]; exact hy')
        cases h : s.transition k with
        | none => rfl
        | some j => simp only [transitionVal,arm j h,val k.val hl hr,hn]
  · apply prod_congr rfl
    intro k hk
    obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hk).2
    simp only [rowWeight]
    congr 1
    apply prod_congr rfl
    intro j _
    split
    · rfl
    · rename_i hn
      by_cases he : selected (row s k j) = true
      · have hzero : σ.z k.val j = τ.z k.val j := by
          refine hZ _ _ hl hr (fun y h => ?_) hn
          have h' := hy y h
          apply lt_of_le_of_ne (by rw [h']; exact hr)
          intro hyk
          exact hz y h k hyk.symm ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
        rw [val _ hl hr,hzero]
      · simp [sideVal,he]

theorem free_uses (Q : Quadrature d m) (e : Draw d m t) (hs : s ∈ sources d t)
    (hu : support R s ⊆ U) (ha : Interval g t U a) :
    let v := freeWord R s a
    OnWord v (initialTable Q s e a (keptSides v.st) (keptForward v.st)) := by
  dsimp only [OnWord,freeWord]
  apply initial_uses Q e hs hu ha
  · unfold lastState
    split
    · dsimp only
      split <;> simp [keptForward]
    · simp [keptForward]
  · intro y hy k he
    unfold lastState at hy
    split at hy
    · dsimp only at hy
      split at hy <;> simp [keptForward] at hy
      subst y
      rename_i h hn
      have hk : k = ⟨a.2,h⟩ := Fin.ext he.symm
      rw [hk]
      exact hn
    · simp [keptForward] at hy
      subst y
      simp only at he
      omega

theorem fixed_covered (hg : 1 ≤ g) {P : Finset ℕ}
    (hp : ∀ i ∈ P, i ≤ t) (h₀ : 0 ∈ P) (ht : t ∈ P)
    (hs : s ∈ sources d t) (ha : a ∈ fixedSpans g t P (support R s)) :
    ∀ i ∈ Icc a.1 a.2, ∃ y ∈ (spans g t (support R s ∪ P)).map (item R s P), Barrier.Holds y i := by
  let B := insert 0 (insert t (support R s))
  have hb : ∀ i ∈ B, i ≤ t := by
    simp only [B,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le t
    · exact le_rfl
    · exact support_bound hs i h
  have he : support R s ∪ P = B ∪ P := by ext i; simp [B]; grind
  rw [he]
  obtain ⟨ha,hw⟩ := List.mem_filter.mp ha
  have hi : Interval g t B a := mem_spans.mp ha
  intro i hi'
  obtain ⟨ht',u,hu,v,hv,h⟩ := mem_filter.mp (hi.fill hi')
  have hm : i ∈ closeSet g t (B ∪ P) := mem_filter.mpr
    ⟨ht',u,mem_union_left _ hu,v,mem_union_left _ hv,h⟩
  obtain ⟨z,hz,hiz⟩ := exists_interval hm
  have hn : ¬ Disjoint P (Icc z.1 z.2) := by
    intro hd
    have hf := (free_iff hg hb hp).mp ⟨hz,hd⟩
    have heq := hi.unique (mem_spans.mp hf.1) hi' hiz
    subst z
    exact hf.2 hw
  exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,by rw [item,if_neg hn]; exact mem_Icc.mp hiz⟩

theorem initial_valid (Q : Quadrature d m) (e : Draw d m t) (hg : 1 ≤ g)
    {P : Finset ℕ} (hp : ∀ i ∈ P, i ≤ t) (hs : s ∈ sources d t) :
    Valid s (D3.initial Q e (beginReplay g R P s)) := by
  let B := insert 0 (insert t P)
  have hb : ∀ i ∈ B, i ≤ t := by
    simp only [B,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le t
    · exact le_rfl
    · exact hp i h
  have get (v : WWord d) (hv : .wd v ∈ (D3.initial Q e (beginReplay g R P s)).work) :
      ∃ z ∈ spans g t (support R s ∪ B), freeWord R s z = v := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
    refine ⟨z,hz,?_⟩
    unfold item at he
    split at he
    · exact Item.wd.inj he
    · contradiction
  constructor
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := get v hv
    exact free_uses Q e hs subset_union_left (mem_spans.mp hz)
  · intro v hv hm k hk hk'
    obtain ⟨z,hz,rfl⟩ := get v hv
    simp only [freeWord,decide_eq_false_iff_not] at hm
    exact hm ⟨k,hk,hk'⟩
  · intro p h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    refine ⟨initial_uses Q e hs (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))
      (mem_spans.mp (List.mem_filter.mp hz).1) [] [] (by simp) (by simp),(mem_spans.mp (List.mem_filter.mp hz).1).ord,?_⟩
    exact fixed_covered hg hb (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hs hz

theorem OnWord.exposed {F : Table d} (h : OnWord v F) (hp : v.StPos) :
    OnSpan (v.s,v.e) (expose v.st F).eval := by
  intro σ τ ha hz
  have hm : F σ = F τ := h σ τ (fun i h₁ h₂ _ => ha i h₁ h₂ (by simp))
    (fun i j h₁ h₂ _ _ => hz i j h₁ h₂ (by simp) (by simp))
  have side (i : ℕ) (j : Fin (d-1)) (hl : v.s ≤ i) (hr : i ≤ v.e) :
      σ.side ⟨i,j⟩ = τ.side ⟨i,j⟩ := by
    simp only [Spins.side,ha i (by simp; omega) (by simp; omega) (by simp),
      hz i j hl hr (by simp) (by simp)]
  simp only [expose,Factor.eval,hm]
  congr 1
  · congr 1
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    have hj' : v.s ≤ j.piv ∧ j.piv ≤ v.e := by
      cases he : v.st <;> simp [WWord.StPos,he,keptSides] at hp hj <;> grind
    exact side _ _ hj'.1 hj'.2
  · refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
    have hy' : v.s ≤ y.1 ∧ y.1 ≤ v.e := by
      cases he : v.st <;> simp [WWord.StPos,he,keptForward] at hp hy <;> grind
    have h₁ := ha y.1 (by simp; omega) (by simp; omega) (by simp)
    have h₂ := ha (y.1+1) (by simp; omega) (by simp; omega) (by simp)
    simp only [Spins.forward,h₁,h₂,fun j => side y.1 j hy'.1 hy'.2]

theorem OnSpan.exterior {F : Table d} {b c : Item d} (h : OnSpan a F) (ho : a.1 ≤ a.2)
    (hl : ∀ i ∈ Icc a.1 a.2, i ≤ b.hi ∨ c.lo ≤ i) : Exterior b c F := by
  intro σ τ ha hz
  apply h
  · intro i h₁ h₂ _
    have := hl (min a.2 (max i a.1)) (mem_Icc.mpr ⟨by omega,by omega⟩)
    exact ha i (by omega)
  · intro i j h₁ h₂ _ _
    exact congrFun (hz i (hl i (mem_Icc.mpr ⟨h₁,h₂⟩))) j

theorem Valid.exterior (h : Valid s l) (hi : SC.Phi.Inv g l.work)
    {pre post : List (Item d)} {b c : Item d} (he : l.work = pre ++ b :: .wd v :: c :: post) :
    Exterior b c (outside l (pre ++ [b]) (c :: post)) := by
  have hgaps := Barrier.all_gaps hi.gap hi.lohi
  rw [he] at hgaps
  have hb := hi.lohi b (by rw [he]; simp)
  have hc := hi.lohi c (by rw [he]; simp)
  have left : ∀ z ∈ pre, z.hi + g < b.lo :=
    fun z hz => (List.pairwise_append.mp hgaps).2.2 z hz b List.mem_cons_self
  have right : ∀ z ∈ post, c.hi + g < z.lo := by
    have ht := (List.pairwise_append.mp hgaps).2.1
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).2).1
  intro σ τ hA hZ
  unfold outside
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun u hu => ?_)
    have huu : .wd u ∈ (pre ++ [b]) ++ c :: post := by
      obtain ⟨y,hy,he'⟩ := List.mem_filterMap.mp hu
      cases y <;> simp at he'
      subst u
      exact hy
    have hmem : .wd u ∈ l.work := by
      rw [he]
      simp at huu ⊢
      tauto
    have hu' : u.s ≤ u.e := hi.lohi (.wd u) hmem
    refine ((h.mult u hmem).exposed (hi.pos u (mem_words hmem)).2).exterior hu' ?_ σ τ hA hZ
    intro i hi'
    change i ∈ Icc u.s u.e at hi'
    rw [mem_Icc] at hi'
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at huu
    rcases huu with (hy|rfl)|rfl|hy
    · have hu'' : u.e + g < b.lo := left _ hy
      omega
    · exact Or.inl hi'.2
    · exact Or.inr hi'.1
    · have hu'' : c.hi + g < u.s := right _ hy
      omega
  · refine congrArg List.prod (List.map_congr_left fun z hz => ?_)
    obtain ⟨hz₁,hz₂,hz₃⟩ := h.fixed _ hz
    refine hz₁.exterior hz₂ ?_ σ τ hA hZ
    intro i hi'
    obtain ⟨y,hy,hyi⟩ := hz₃ _ hi'
    have hy' : y.lo ≤ i ∧ i ≤ y.hi := by cases y <;> first | exact hyi | contradiction
    rw [he] at hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy|rfl|rfl|rfl|hy
    · have := left _ hy
      omega
    · exact Or.inl hy'.2
    · exact False.elim hyi
    · exact Or.inr hy'.1
    · have := right _ hy
      omega

end Coordinates
end CritFPTAS.CA1V2J.P3
end
