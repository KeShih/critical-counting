import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Cuts
import CritFPTAS.CA1V2_P3_Outputs

/-! # P3. Transport of a cut through a layer of rightmost reductions -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d m t g n k : ℕ} {C : Cut}

/-- A consumed item is contained in the new item, and obstacles stay
obstacles. In particular the cut can be pulled back through a join. -/
theorem contained {z y : Item d} (hy : C.fits g k y)
    (hl : y.lo ≤ z.lo) (hr : z.hi ≤ y.hi) (ho : isOb z = true → isOb y = true) :
    C.fits g k z := by
  rcases hy with h|⟨h₁,h₂,h₃⟩
  · left
    unfold away at *
    omega
  · exact Or.inr ⟨by omega,by omega,by cases h : isOb z <;> simp_all⟩

theorem ob_of_pres {b y : Item d} (hb : b.lo ≤ b.hi)
    (h : ∀ i, Barrier.Holds b i → Barrier.Holds y i) (ho : isOb b = true) :
    isOb y = true := by
  have := h b.hi (by revert ho hb; cases b <;> simp [isOb,Item.lo,Item.hi,Barrier.Holds])
  cases y <;> first | rfl | contradiction

theorem earlier {l : Layer d} {s : Source d t} (hd : 2 ≤ d) (hg : 2 ≤ g)
    (hi : SC.Phi.Inv g l.work) (hv : Valid s l) {r : Move d} (h : r ∈ moves g l.work)
    (hy : ∀ z ∈ r.work, C.fits g k z) : ∀ z ∈ l.work, C.fits g k z := by
  have hw := (focus_spec (move_focus h).1).1
  obtain ⟨h₁,h₂,hl,hr⟩ := (result_move hd hg hi hv h).1
  obtain ⟨hp,_,hb,hc⟩ := move_info hi h
  have hh := hi.gap
  rw [hw] at hh
  obtain ⟨hu,hw'⟩ := gap_win hh
  have hs : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp)
  have hy' := hy r.result (by simp [Move.work,wrap])
  rw [hw]
  intro z hz
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with hz|rfl|rfl|rfl|hz
  · exact hy _ (by simp [Move.work,hz])
  · cases hj : jLE r.events with
    | false => exact hy _ (by simp [Move.work,wrap,hj])
    | true => exact contained hy' (hl hj).le (by omega) (ob_of_pres hb (hp.1 hj))
  · exact contained hy' h₁ h₂ (by simp [isOb])
  · cases hj : jRE r.events with
    | false => exact hy _ (by simp [Move.work,wrap,hj])
    | true => exact contained hy' (by omega) (hr hj).ge (ob_of_pres hc (fun i h => (hp.2 hj i h).1))
  · exact hy _ (by simp [Move.work,hz])

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) {a b : Replay d x.t}

include Q ρ in
theorem before (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) (hb : b ∈ reduce L x (permanents x.P w) a)
    (h : C.accepts L.block.g k b) : C.accepts L.block.g k a := by
  unfold reduce at hb
  split at hb
  · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨l,hl,he⟩ := layer_replay Q L p x w ρ n ha
    have hv := layer_valid_of_outputs Q p x L w ρ hr hg ha hl (outputs hd Q p x L w ρ hr hg n)
    have hm : r ∈ moves L.block.g l.work := by
      rw [he]
      exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
    refine ⟨?_,h.2⟩
    rw [← he]
    exact earlier hd hg (by rw [he]; exact (layer_valid p x L w hr hg ha).1) hv hm h.1
  · obtain rfl := List.mem_singleton.mp hb
    exact h


abbrev Branch (d : ℕ) := Move d × ℕ

def key (z : Branch d) := z.1.events

def live (C : Cut) (g k : ℕ) (r : Move d) := ∀ z ∈ r.work, C.fits g k z

theorem branch_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) (hu : unfinishedAny a.work) :
    ((moves L.block.g a.work).zipIdx.map key).Nodup := by
  have he : ((moves L.block.g a.work).zipIdx.map key) =
      (moves L.block.g a.work).map Move.events := by
    exact (List.map_map (l := (moves L.block.g a.work).zipIdx)
      (f := Prod.fst) (g := Move.events)).symm.trans (by rw [List.zipIdx_map_fst])
  obtain ⟨pre,b,v,c,post,hf,_,_,_,_,ht⟩ := layer_focus p x L w hr hg ha hu
  rw [he,moves,hf]
  have hm (xs : List (List (Ev d)))
      (h : ∀ es ∈ xs, ∃ y, nw L.block.g b v c es = some y) :
      (xs.filterMap (fun es => (nw L.block.g b v c es).map
        (fun y => (⟨pre,b,v,c,post,es,y⟩ : Move d)))).map Move.events = xs := by
    induction xs with
    | nil => rfl
    | cons es xs ih =>
      obtain ⟨y,hy⟩ := h es List.mem_cons_self
      simp only [List.filterMap_cons,hy,Option.map_some,List.map_cons,
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
  rw [hm _ ht]
  exact coreEvs_nd _ _ _ _

private theorem reindex {X Y : List (Branch d)} (hx : (X.map key).Nodup) (hy : (Y.map key).Nodup)
    (A B : Branch d → Prop) (F G : Branch d → ℂ)
    (hf : ∀ i ∈ X, F i ≠ 0 → A i) (hg : ∀ j ∈ Y, G j ≠ 0 → B j)
    (h₁ : ∀ i ∈ X, A i → ∃ j ∈ Y, B j ∧ key i = key j)
    (h₂ : ∀ j ∈ Y, B j → ∃ i ∈ X, A i ∧ key i = key j)
    (he : ∀ i ∈ X, ∀ j ∈ Y, A i → B j → key i = key j → F i = G j) :
    (X.map F).sum = (Y.map G).sum := by
  classical
  have cut (l : List (Branch d)) (h : (l.map key).Nodup) (P : Branch d → Prop) (f : Branch d → ℂ)
      (hn : ∀ i ∈ l, f i ≠ 0 → P i) :
      (l.map f).sum = ∑ i ∈ l.toFinset with P i, f i := by
    rw [← List.sum_toFinset f (List.Nodup.of_map _ h)]
    exact (sum_subset (filter_subset _ _) (fun i hi hn' =>
      Classical.byContradiction fun hf' => hn' (mem_filter.mpr ⟨hi,hn _ (List.mem_toFinset.mp hi) hf'⟩))).symm
  rw [cut _ hx A _ hf,cut _ hy B _ hg]
  have f (i) (hi : i ∈ X.toFinset.filter A) :
      ∃ j ∈ Y.toFinset.filter B, key i = key j := by
    simp only [mem_filter,List.mem_toFinset] at hi ⊢
    obtain ⟨j,hj,hj',he⟩ := h₁ i hi.1 hi.2
    exact ⟨j,⟨hj,hj'⟩,he⟩
  choose f hf' hk using f
  refine sum_bij f hf' ?_ ?_ ?_
  · intro i hi j hj h
    exact List.inj_on_of_nodup_map hx (List.mem_toFinset.mp (mem_filter.mp hi).1)
      (List.mem_toFinset.mp (mem_filter.mp hj).1) (by rw [hk i hi,hk j hj,h])
  · intro j hj
    obtain ⟨i,hi,hi',h⟩ := h₂ j (List.mem_toFinset.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
    have hi'' := mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩
    exact ⟨i,hi'',List.inj_on_of_nodup_map hy (List.mem_toFinset.mp (mem_filter.mp (hf' i hi'')).1)
      (List.mem_toFinset.mp (mem_filter.mp hj).1) ((hk i hi'').symm.trans h)⟩
  · intro i hi
    have hj := hf' i hi
    exact he i (List.mem_toFinset.mp (mem_filter.mp hi).1) _ (List.mem_toFinset.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 (hk i hi)

def child (a : Replay d x.t) (z : Branch d) : Replay d x.t :=
  advance L.block.g (permanents x.P w) a z.1 z.2

def Pairs (C : Cut) (g : ℕ) (xs ys : List (Item d)) : Prop :=
  (∀ r ∈ moves g xs, C.live g 0 r → ∃ r' ∈ moves g ys, C.live g 1 r' ∧ r.events = r'.events) ∧
  (∀ r' ∈ moves g ys, C.live g 1 r' → ∃ r ∈ moves g xs, C.live g 0 r ∧ r.events = r'.events)

def Advances (C : Cut) (n : ℕ) : Prop :=
  ∀ a ∈ layer L p x w n, ∀ b ∈ layer L p x w n, C.accepts L.block.g 0 a →
    C.accepts L.block.g 1 b → C.Link Q L p x w ρ a b → unfinishedAny a.work →
    C.Pairs L.block.g a.work b.work ∧
    ∀ i ∈ (moves L.block.g a.work).zipIdx, ∀ j ∈ (moves L.block.g b.work).zipIdx,
      C.live L.block.g 0 i.1 → C.live L.block.g 1 j.1 → key i = key j →
      C.Link Q L p x w ρ (child L x w a i) (child L x w b j)


theorem branch_mem {i : Branch d} {xs : List (Move d)} (h : i ∈ xs.zipIdx) : i.1 ∈ xs :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

theorem branch_exists {r : Move d} {xs : List (Move d)} (h : r ∈ xs) :
    ∃ i ∈ xs.zipIdx, i.1 = r := by
  rw [← List.zipIdx_map_fst (l := xs) (i := 0)] at h
  exact List.mem_map.mp h

theorem step (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ih : C.Balanced Q L p x w ρ n) (hs : C.Advances Q L p x w ρ n) :
    C.Balanced Q L p x w ρ (n+1) := by
  intro F G hf hg' he
  rw [layer_succ,SCGen.sum_map_flatMap,SCGen.sum_map_flatMap]
  have mem {a y} (ha : a ∈ layer L p x w n) (hy : y ∈ reduce L x (permanents x.P w) a) :
      y ∈ layer L p x w (n+1) := by
    rw [layer_succ]
    exact List.mem_flatMap.mpr ⟨a,ha,hy⟩
  have pullback (f : Replay d x.t → ℂ) (k : ℕ)
      (h : ∀ a ∈ layer L p x w (n+1), f a ≠ 0 → C.accepts L.block.g k a)
      (a) (ha : a ∈ layer L p x w n)
      (hne : ((reduce L x (permanents x.P w) a).map f).sum ≠ 0) : C.accepts L.block.g k a := by
    by_contra hbad
    apply hne
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact Classical.byContradiction fun hn =>
      hbad (before Q L p x w ρ hd hr hg ha hb (h b (mem ha hb) hn))
  refine ih _ _ (pullback F 0 hf) (pullback G 1 hg') ?_
  intro a ha b hb h₁ h₂ hl
  have hw := Link.work Q L p x w ρ hl ha hb
  have hu : unfinishedAny b.work = unfinishedAny a.work := by rw [hw,unfinished_map]
  cases hun : unfinishedAny a.work with
  | false =>
    rw [hun] at hu
    have hA : a ∈ layer L p x w (n+1) := mem ha (by simp [reduce,hun])
    have hB : b ∈ layer L p x w (n+1) := mem hb (by simp [reduce,hu])
    simpa [reduce,hun,hu] using he _ hA _ hB h₁ h₂ hl
  | true =>
    rw [hun] at hu
    obtain ⟨⟨hr₁,hr₂⟩,hm⟩ := hs a ha b hb h₁ h₂ hl hun
    have child_mem {a} (ha : a ∈ layer L p x w n) (hu : unfinishedAny a.work)
        {i} (hi : i ∈ (moves L.block.g a.work).zipIdx) :
        child L x w a i ∈ layer L p x w (n+1) := by
      apply mem ha
      rw [reduce,if_pos hu]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    simp only [reduce,hun,hu,if_true,List.map_map]
    refine reindex (branch_nd L p x w hr hg ha hun) (branch_nd L p x w hr hg hb hu)
      (fun i => C.live L.block.g 0 i.1) (fun j => C.live L.block.g 1 j.1)
      (F ∘ child L x w a) (G ∘ child L x w b)
      (fun i hi hn => (hf _ (child_mem ha hun hi) hn).1)
      (fun j hj hn => (hg' _ (child_mem hb hu hj) hn).1) ?_ ?_ ?_
    · intro i hi h
      obtain ⟨r,hr,hl,hk⟩ := hr₁ i.1 (branch_mem hi) h
      obtain ⟨j,hj,rfl⟩ := branch_exists hr
      exact ⟨j,hj,hl,hk⟩
    · intro j hj h
      obtain ⟨r,hr,hl,hk⟩ := hr₂ j.1 (branch_mem hj) h
      obtain ⟨i,hi,rfl⟩ := branch_exists hr
      exact ⟨i,hi,hl,hk⟩
    · intro i hi j hj hA hB hk
      exact he _ (child_mem ha hun hi) _ (child_mem hb hu hj)
        ⟨hA,h₁.2⟩ ⟨hB,h₂.2⟩ (hm i hi j hj hA hB hk)

end CritFPTAS.CA1V2J.P3.Cut
end
