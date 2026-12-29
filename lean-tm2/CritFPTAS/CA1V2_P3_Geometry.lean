import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Replay

/-!
# CA-1 v2, P3. The permanent set through the replay

An attachment may replace or merge obstacles. The proof tracks every
permanent index, including the endpoint in the final obstacle.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d : ℕ}

namespace Barrier

def Holds : Item d → ℕ → Prop
  | .ob a b _, i => a ≤ i ∧ i ≤ b
  | .wd _, _ => False

def Pres (b c : Item d) (l r : Bool) (y : Item d) : Prop :=
  (l = true → ∀ i, Holds b i → Holds y i) ∧
  (r = true → ∀ i, Holds c i → Holds y i ∧ y.hi = c.hi)

variable {g : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool}

private theorem cl_pres {a : SC.Phi.Rec d} {mk : Bool} {xs : List (Side d)}
    (hL : b.hi ≤ a.e) (hR : a.s ≤ c.lo) (hbc : b.hi ≤ c.lo) (hlo : b.lo ≤ b.hi)
    (hhi : c.lo ≤ c.hi) (hy : clNew b a mk xs l r c = some y) : Pres b c l r y := by
  unfold clNew at hy
  split at hy
  · contradiction
  dsimp only at hy
  split at hy
  · rename_i hj
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jo,jw,attNew,SC.Phi.Rec.absorb,Item.lo,Item.hi] at hj hy hL hR hbc hlo hhi <;>
      subst y <;> simp [Pres,Holds,Item.hi] <;> try constructor
    all_goals intros; omega
  · rename_i hj
    cases b <;> cases c <;> cases l <;> cases r <;> simp [jo,Pres,Holds] at hj ⊢

private theorem run_wide (dir : Dir) (a : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir a xs o).1.s ≤ a.s ∧ a.e ≤ (applyRun dir a xs o).1.e := by
  cases dir <;> cases o <;> simp [applyRun,succRec]

private theorem pair_pres {a : SC.Phi.Rec d} {xs : List (Side d)}
    {ls rs : Option D3.Span} {es : List (Ev d)}
    (hL : b.hi ≤ a.e) (hR : a.s ≤ c.lo) (hbc : b.hi ≤ c.lo) (hlo : b.lo ≤ b.hi)
    (hhi : c.lo ≤ c.hi) (hy : nwPair g b v c a xs ls rs es = some y) :
    Pres b c (jLE es) (jRE es) y := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some y)
      (hl : jLE es = isExh o) (hr : jRE es = isExh o') : Pres b c (jLE es) (jRE es) y := by
    rw [hl,hr]
    have h₁ := run_wide .L a xs o
    have h₂ := run_wide .R (applyRun .L a xs o).1 (applyRun .L a xs o).2.1 o'
    simp only [pairNew,applyRun_j] at h
    exact cl_pres (hL.trans (h₁.2.trans h₂.2)) (h₂.1.trans (h₁.1.trans hR)) hbc hlo hhi h
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp .none o h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    exact hp o o' h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
  · contradiction


theorem nw_pres {es : List (Ev d)} (hL : b.hi < v.s) (hR : v.e < c.lo) (hse : v.s ≤ v.e)
    (hlo : b.lo ≤ b.hi) (hhi : c.lo ≤ c.hi) (hy : nw g b v c es = some y) :
    Pres b c (jLE es) (jRE es) y := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨he,hcl⟩ := brOf_spec hB
  rw [he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp [brEvs,jLE_of_clean hcl,jRE_of_clean hcl,Pres]
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    exact pair_pres (a := evR v ev wi) (by simp [evR]; omega) (by simp [evR]; omega)
      (by omega) hlo hhi ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases c with
      | wd => simp [Pres,Holds,jLE,isJL]
      | ob a z att =>
        simp only [tpNew,Option.some.injEq] at ho
        subst y
        simp only [Item.lo] at hR
        simp [Pres,Holds,jLE,jRE,isJL,isJR,evR,Item.hi]
        intros
        omega
    · contradiction
  | tm ev i =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases b with
      | wd => simp [Pres,Holds,jRE,isJR]
      | ob a z att =>
        simp only [tmNew,Option.some.injEq] at ho
        subst y
        simp only [Item.hi] at hL
        simp [Pres,Holds,jLE,jRE,isJL,isJR,evR]
        intros
        omega
    · contradiction


structure Protected (P : Finset ℕ) (t : ℕ) (xs : List (Item d)) : Prop where
  holds : ∀ i ∈ P, ∃ a ∈ xs, Holds a i
  last : ∃ a, xs.getLast? = some a ∧ Holds a t ∧ a.hi = t

variable {t : ℕ} {P : Finset ℕ}

theorem Protected.move {xs pre post : List (Item d)} (h : Protected P t xs)
    (he : xs = pre ++ b :: .wd v :: c :: post) (hp : Pres b c l r y) :
    Protected P t (pre ++ wrap b c l r y ++ post) := by
  subst xs
  constructor
  · intro i hi
    obtain ⟨z,hz,hz'⟩ := h.holds _ hi
    simp only [List.mem_append,List.mem_cons] at hz
    rcases hz with hpre|hz|hz|hz|hpost
    · exact ⟨z,by simp [hpre],hz'⟩
    · subst b
      cases hl : l with
      | false => exact ⟨z,by simp [wrap],hz'⟩
      | true => exact ⟨y,by simp [wrap],hp.1 hl _ hz'⟩
    · subst z; exact False.elim hz'
    · subst c
      cases hr : r with
      | false => exact ⟨z,by simp [wrap],hz'⟩
      | true => exact ⟨y,by simp [wrap],(hp.2 hr _ hz').1⟩
    · exact ⟨z,by simp [hpost],hz'⟩
  · obtain ⟨a,ha,hat,he⟩ := h.last
    cases post with
    | nil =>
      simp at ha
      subst a
      cases hr : r with
      | false => exact ⟨c,by simp [wrap],hat,he⟩
      | true =>
        obtain ⟨ht,hh⟩ := hp.2 hr t hat
        exact ⟨y,by simp [wrap],ht,hh.trans he⟩
    | cons z zs =>
      exact ⟨a,by simpa using ha,hat,he⟩

open D2

theorem start_protected (R g : ℕ) (s : Source d t) (ht : ∀ i ∈ P, i ≤ t) (he : t ∈ P)
    (hs : s ∈ sources d t) : Protected P t ((spans g t (support R s ∪ P)).map (item R s P)) := by
  let U := support R s ∪ P
  have cover (i : ℕ) (hi : i ∈ P) : ∃ z ∈ spans g t U, i ∈ Icc z.1 z.2 :=
    exists_interval (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (ht i hi)),
      i,mem_union_right _ hi,i,mem_union_right _ hi,le_rfl,le_rfl,by omega⟩)
  constructor
  · intro i hi
    obtain ⟨z,hz,h⟩ := cover i hi
    have hn : ¬ Disjoint P (Icc z.1 z.2) := fun e => disjoint_left.mp e hi h
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,by rw [item,if_neg hn]; exact mem_Icc.mp h⟩
  · obtain ⟨z,hz,h⟩ := cover t he
    have hu : ∀ i ∈ U, i ≤ t := fun i hi =>
      (mem_union.mp hi).elim (support_bound hs i) (ht i)
    have bound (a : D2.Span) (ha : a ∈ spans g t U) : a.2 ≤ t := by
      have h' := mem_spans.mp ha
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp
        (h'.fill (mem_Icc.mpr ⟨h'.ord,le_rfl⟩))).1)
    have hz' : z.2 = t := le_antisymm (bound _ hz) (mem_Icc.mp h).2
    have hn : ¬ Disjoint P (Icc z.1 z.2) := fun e => disjoint_left.mp e he h
    have hw := spans_separated hu g
    have last : (spans g t U).getLast? = some z := by
      obtain ⟨l,r,e⟩ := List.append_of_mem hz
      rw [e] at hw ⊢
      cases r with
      | nil => simp
      | cons a r =>
        have ha : a ∈ spans g t U := by simp [e]
        have := bound _ ha
        have := (mem_spans.mp ha).ord
        have := (List.pairwise_cons.mp (List.pairwise_append.mp hw).2.1).1 a List.mem_cons_self
        omega
    refine ⟨item R s P z,?_,?_⟩
    · rw [List.getLast?_map,last]; rfl
    · rw [item,if_neg hn]
      exact ⟨mem_Icc.mp h,hz'⟩


private theorem Holds.bounds {z : Item d} {i : ℕ} (h : Holds z i) :
    z.lo ≤ i ∧ i ≤ z.hi := by cases z <;> first | exact h | contradiction

theorem all_gaps {xs : List (Item d)} (hg : GapRule g xs) (ho : ∀ z ∈ xs, z.lo ≤ z.hi) :
    xs.Pairwise (fun a b => a.hi + g < b.lo) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht : ∀ z ∈ xs, z.lo ≤ z.hi := fun z hz => ho z (List.mem_cons_of_mem _ hz)
    exact List.pairwise_cons.mpr ⟨gapRule_tail hg ht,
      ih (gapRule_append (l₁ := [a]) hg) ht⟩

variable (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    {n : ℕ} {a : Replay d x.t}

theorem layer_protected (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n) :
    Protected (insert 0 (insert x.t (permanents x.P w))) x.t a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    apply start_protected p.R L.block.g s _ (mem_insert_of_mem (mem_insert_self ..)) hs
    simp only [mem_insert]
    rintro i (rfl | rfl | hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
      unfold moves at hm
      cases hf : focus a'.work with
      | none => simp [hf] at hm
      | some win =>
        obtain ⟨pre,b,v,c,post⟩ := win
        rw [hf] at hm
        obtain ⟨es,_,hy0⟩ := List.mem_filterMap.mp hm
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hy0
        have he := (focus_spec hf).1
        have hv := (layer_valid p x L w hr hg ha').1
        have hgap := hv.gap
        rw [he] at hgap
        have h := gap_win hgap
        exact (ih ha').move he (nw_pres (b := b) (c := c) (v := v) (by omega) (by omega)
          (hv.lohi (.wd v) (by rw [he]; simp)) (hv.lohi b (by rw [he]; simp))
          (hv.lohi c (by rw [he]; simp)) hy)
    · rw [List.mem_singleton] at h
      exact h ▸ ih ha'

theorem layer_clear (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    {pre post : List (Item d)} (hf : focus a.work = some (pre,b,v,c,post)) :
    Clear x w L.block.g b v c := by
  have h := layer_protected p x L w hr hg ha
  have hi := (layer_valid p x L w hr hg ha).1
  have he := (focus_spec hf).1
  have hgaps := all_gaps hi.gap hi.lohi
  have hgap := hi.gap
  rw [he] at h hgaps hgap
  obtain ⟨hl,hr⟩ := gap_win hgap
  have hb := hi.lohi b (by rw [he]; simp)
  have hc := hi.lohi c (by rw [he]; simp)
  have pre_lt : ∀ z ∈ pre, z.hi + L.block.g < b.lo :=
    fun z hz => (List.pairwise_append.mp hgaps).2.2 z hz b List.mem_cons_self
  have post_gt : ∀ z ∈ post, c.hi + L.block.g < z.lo := by
    have ht := (List.pairwise_append.mp hgaps).2.1
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).2).1
  refine ⟨hg,hl,hr,?_,?_⟩
  · obtain ⟨z,hz,_,he⟩ := h.last
    simp only [List.getLast?_append_cons] at hz
    have hmem : z ∈ c :: post := by
      apply List.mem_of_getLast?
      simpa using hz
    have ho := hi.lohi z (by
      rw [(focus_spec hf).1]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
    rcases List.mem_cons.mp hmem with rfl | hz
    · omega
    · have := post_gt _ hz
      omega
  · intro i h₁ h₂ hi
    obtain ⟨z,hz,hzi⟩ := h.holds i (mem_insert_of_mem (mem_insert_of_mem hi))
    have hh := hzi.bounds
    simp only [List.mem_append,List.mem_cons] at hz
    rcases hz with hz|rfl|rfl|rfl|hz
    · have := pre_lt _ hz
      omega
    · omega
    · exact hzi
    · omega
    · have := post_gt _ hz
      omega

end Barrier

section Exterior

variable {x : Instc d} {w : Word d x.t} {g : ℕ} {b c : Item d} {v : WWord d}
    {A : Table d}

/-- Exterior multipliers may read one path spin past either blocker. -/
def Exterior (b c : Item d) (A : Table d) : Prop :=
  ∀ σ τ, (∀ i, i ≤ b.hi+1 ∨ c.lo ≤ i+1 → σ.a i = τ.a i) →
    (∀ i, i ≤ b.hi ∨ c.lo ≤ i → σ.z i = τ.z i) → A σ = A τ

theorem Exterior.blind (ha : Exterior b c A) {i : ℕ} (hl : b.hi < i) (hr : i < c.lo) :
    Blind A i := by
  intro σ τ he hz
  exact ha σ τ (fun k _ => congrFun he _) (fun k hk => hz _ (by omega))

theorem Exterior.omitL (ha : Exterior b c A) (h : Clear x w g b v c)
    {i : ℕ} (h₁ : v.s ≤ i) (h₂ : i ≤ v.e) :
    Track.Omits .L i (i-v.s+gapB b (.wd v)-g) A := by
  intro σ τ hz he
  refine ha σ τ ?_ (fun _ _ => congrFun hz _)
  intro j hj
  apply he j
  intro k hk
  obtain ⟨hg,hl,hr,_⟩ := h
  simp only [along,gapB,Item.lo] at hk ⊢
  omega

theorem Exterior.omitR (ha : Exterior b c A) (h : Clear x w g b v c)
    {i : ℕ} (h₁ : v.s ≤ i) (h₂ : i ≤ v.e) :
    Track.Omits .R i (v.e-i+gapB (.wd v) c-g) A := by
  intro σ τ hz he
  refine ha σ τ ?_ (fun _ _ => congrFun hz _)
  intro j hj
  apply he j
  intro k hk
  obtain ⟨hg,hl,hr,_⟩ := h
  simp only [along,gapB,Item.hi] at hk ⊢
  omega

theorem Exterior.pivot_eq (ha : Exterior b c A) (h : Clear x w g b v c) (hw : x.P.live w)
    (s : Source d x.t) (β : Beta d x.t) (i : Fin x.t) (h₁ : v.s ≤ i.val)
    (h₂ : i.val ≤ v.e) (I : Finset x.V) :
    A (physical x w s β (insert (pivAt x.P w i) I)) =
      A (physical x w s β (I.erase (pivAt x.P w i))) := by
  obtain ⟨hg,hl,hr,_,hf⟩ := h
  apply ha
  · intro j hj
    by_cases ht : j < x.t
    · have hn : pivAt x.P w ⟨j,ht⟩ ≠ pivAt x.P w i :=
        fun e => (by have := congrArg Fin.val (SCStatic.Tr.pivAt_inj x.P w
          (SCStatic.Tr.live_to_bareLive x.P w hw) e); dsimp at this; omega)
      simp [physical,spinV,ht,hn]
    · simp [physical,ht]
  · intro j _
    apply physical_side_same hw
    intro a
    by_cases he : a = pivAt x.P w i
    · exact Or.inr ⟨i,hf _ (by omega) (by omega),he⟩
    · exact Or.inl (by simp [he])

theorem Exterior.chain (ha : Exterior b c A) (h : Clear x w g b v c) (hw : x.P.live w)
    (s : Source d x.t) (h₁ : v.s ≤ pivot v) (h₂ : pivot v ≤ v.e) (e f : ℝ) :
    ChainClean x w s g b c v A e f := by
  intro a _ hlen
  obtain ⟨l,bk,fw⟩ := a
  have hl := ha.omitL h h₁ h₂
  have hr := ha.omitR h h₁ h₂
  have hs := h.left
  dsimp only
  apply pairOK_of_omits hw h
  · intro i k hik
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hik)
      refine ⟨h₁,h₂,rfl,?_⟩
      intro σ τ hz he
      simp [D3.chain,singletonFactor,D3.Factor.eval,hl σ τ hz he]
    | cons j l =>
      cases l with
      | cons => simp at hlen
      | nil =>
        cases bk <;> simp [sdRuns] at hik
        obtain ⟨rfl,rfl⟩ := hik
        refine ⟨h₁,h₂,rfl,?_⟩
        intro σ τ hz he
        have hi := he (pivot v) (by intro k hk; simp only [along]; omega)
        have hi' := he (pivot v+1) (by intro k hk; simp only [along]; omega)
        simp [D3.chain,singletonFactor,D3.Factor.eval,hl σ τ hz he,Spins.side,Spins.path,hz,hi,hi']
  · intro i k hik
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hik)
      refine ⟨h₁,h₂,rfl,?_⟩
      intro σ τ hz he
      simp [D3.chain,singletonFactor,D3.Factor.eval,hr σ τ hz he]
    | cons j l =>
      cases l with
      | cons => simp at hlen
      | nil =>
        cases bk <;> simp [sdRuns] at hik
        obtain ⟨rfl,rfl⟩ := hik
        refine ⟨h₁,h₂,rfl,?_⟩
        intro σ τ hz he
        have hi := he (pivot v) (by intro k hk; simp only [along]; omega)
        simp [D3.chain,singletonFactor,D3.Factor.eval,hr σ τ hz he,Spins.side,hz,hi]
  · intro i k j z hL hR
    cases l with
    | nil => simp [sdRuns] at hL hR; omega
    | cons y l =>
      cases l with
      | cons => simp at hlen
      | nil => cases bk <;> simp [sdRuns] at hL hR


/-- Only the specified subinterval of the gap may affect this multiplier. -/
def Inside (b c : Item d) (lo hi : ℕ) (A : Table d) : Prop :=
  ∀ σ τ, σ.z = τ.z →
    (∀ i, i ≤ b.hi+1 ∨ c.lo ≤ i+1 ∨ lo ≤ i ∧ i ≤ hi → σ.a i = τ.a i) → A σ = A τ

theorem Inside.pair (hw : x.P.live w) (s : Source d x.t) (h : Clear x w g b v c)
    {i j : ℕ} (hl : v.s ≤ i) (hm : i ≤ j) (hr : j ≤ v.e)
    {lo hi : ℕ} (ha : Inside b c lo hi A) (L R : Bool)
    (hL : L = true → i ≤ lo) (hR : R = true → hi ≤ j) :
    PairOK x w s g b v c (if L then some (i,i-v.s) else none)
      (if R then some (j,v.e-j) else none) A := by
  apply pairOK_of_omits hw h
  · intro p k he
    split at he <;> [skip; contradiction]
    specialize hL (by assumption)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    refine ⟨hl,hm.trans hr,rfl,?_⟩
    intro σ τ hz ht
    refine ha σ τ hz fun q hq => ht q ?_
    intro u hu
    obtain ⟨hg,hb,hc,_⟩ := h
    simp only [along,gapB,Item.lo] at hu ⊢
    omega
  · intro p k he
    split at he <;> [skip; contradiction]
    specialize hR (by assumption)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    refine ⟨hl.trans hm,hr,rfl,?_⟩
    intro σ τ hz ht
    refine ha σ τ hz fun q hq => ht q ?_
    intro u hu
    obtain ⟨hg,hb,hc,_⟩ := h
    simp only [along,gapB,Item.hi] at hu ⊢
    omega
  · intro p k q a hp hq
    split at hp <;> [skip; contradiction]
    split at hq <;> [skip; contradiction]
    simp only [Option.some.injEq,Prod.mk.injEq] at hp hq
    omega

theorem Exterior.inside (ha : Exterior b c A) (lo hi : ℕ) : Inside b c lo hi A := by
  intro σ τ hz he
  exact ha _ _ (fun i h => he i (h.imp_right Or.inl)) (fun i _ => congrFun hz i)


variable {lo hi : ℕ}

theorem Inside.mul {B : Table d} (ha : Inside b c lo hi A) (hb : Inside b c lo hi B) :
    Inside b c lo hi (fun σ => A σ * B σ) :=
  fun σ τ hz he => congrArg₂ (· * ·) (ha σ τ hz he) (hb σ τ hz he)

theorem Inside.const (r : ℝ) : Inside b c lo hi (fun _ : Spins d => r) :=
  fun _ _ _ _ => rfl

theorem Inside.side {j : Side d} (hl : lo ≤ j.piv) (hr : j.piv ≤ hi) :
    Inside b c lo hi (fun σ => σ.side j) := by
  intro σ τ hz he
  simp only [Spins.side,hz,he j.piv (Or.inr (Or.inr ⟨hl,hr⟩))]

theorem Inside.project (hd : 2 ≤ d) {y : Site} (hy : y.2 ≠ 0) (F : Table d)
    (hl : lo ≤ v.s) (hr : v.s + width v ≤ hi+1)
    (hl' : v.s ≤ lo → y = (0,d))
    (hr' : hi < v.s + width v → y = (width v - 1,d+1) ∨ (width v - 1,d+1) ∈ pins v) :
    Inside b c lo hi (projected v F y) := by
  intro σ τ hz he
  apply projected_omits v F hy
  ext z
  simp only [mem_erase,Spins.embed,mem_filter]
  by_cases hne : z = y
  · simp [hne]
  by_cases hm : z ∈ Cat.catFree d (width v) (pins v)
  · have hz' := mem_sdiff.mp hm
    have hp (i : ℕ) (hi' : lo ≤ i ∧ i ≤ hi) := he i (Or.inr (Or.inr hi'))
    suffices σ.read v.s z = τ.read v.s z by rw [this]
    have hs := hz'.1
    simp only [Cat.catSites,mem_union,mem_product,mem_range] at hs
    rcases hs with ⟨h₁,h₂⟩|h
    · unfold Spins.read
      rw [hp (v.s+z.1) (by omega)]
      simp only [dif_pos h₂,hz]
    · split at h
      · simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · have h : lo < v.s := lt_of_not_ge fun h => hne (hl' h).symm
          simp [Spins.read,show d ≠ 0 by omega,hp (v.s-1) (by omega)]
        · have h : v.s + width v ≤ hi := by
            by_contra! hh
            exact (hr' hh).elim (fun e => hne e.symm) hz'.2
          simp [Spins.read,hp (v.s + (width v - 1) + 1) (by omega)]
      · contradiction
  · simp [hm]

end Exterior

end CritFPTAS.CA1V2J.P3
end
