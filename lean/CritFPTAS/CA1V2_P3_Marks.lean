import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Support

/-!
# CA-1 v2, P3. Centered priorities through absorption

A centered position remains in an obstacle, a marked unfinished
word, or a completed P. Right joins only inspect the completed type.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N D2 D3
variable {d m t g R : ℕ}

namespace Marks

open SC.Phi.N.lemmaB_inj_aux

def Carries (y : Item d) (i : ℕ) : Prop :=
  y.lo ≤ i ∧ i ≤ y.hi ∧ match y with
  | .ob .. => True
  | .wd v => v.mrk = true ∧ (v.st.unfinished = true ∨ v.st.isCP = true)

def Pres (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d) : Prop :=
  ∀ i, (l = true ∧ Carries b i) ∨ Carries (.wd v) i ∨ (r = true ∧ Carries c i) → Carries y i

variable {b c y : Item d} {l r : Bool} {v : WWord d} {es : List (Ev d)}

private theorem selected {mk : Bool} {n : ℕ} {xs : List (Side d)} {j : Option ℕ}
    {st : WSt d} (h : stOf mk n xs j = some st) (hm : mk = true) :
    st.unfinished = true ∨ st.isCP = true := by
  subst mk
  simp [stOf] at h
  split at h <;> obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp h <;>
    simp [WSt.unfinished,WSt.isCP]

set_option maxHeartbeats 900000 in
private theorem cl_pres {a : SC.Phi.Rec d} {xs : List (Side d)}
    (hb : b.lo ≤ b.hi) (hc : c.lo ≤ c.hi)
    (hL : b.hi < v.s) (hR : v.e < c.lo) (hse : v.s ≤ v.e)
    (hs : a.s ≤ v.s) (he : v.e ≤ a.e)
    (hy : clNew b a v.mrk xs l r c = some y) : Pres b v c l r y := by
  unfold clNew at hy
  split at hy
  · contradiction
  · rename_i hnot
    dsimp only at hy
    split at hy
    · rename_i hj
      cases b <;> cases c <;> cases l <;> cases r <;>
        simp [jo,jw,attNew,SC.Phi.Rec.absorb,Item.lo,Item.hi] at hj hy hb hc hL hR <;>
        subst y <;> simp [Pres,Carries,Item.lo,Item.hi] <;> grind
    · rename_i hn
      obtain ⟨st,hst,rfl⟩ := Option.map_eq_some_iff.mp hy
      have ht := selected hst
      intro i hi
      have hm : (v.mrk || ((jw l b).any fun x => x.mrk) ||
          ((jw r c).any fun x => x.st.isCP)) = true := by
        rcases hi with ⟨rfl,h⟩|h|⟨rfl,h⟩
        · cases b <;> simp [jo,jw,Carries] at hn h ⊢
          exact Or.inl (Or.inr h.2.2.1)
        · simp [h.2.2.1]
        · cases c <;> simp [jo,jw,Carries] at hn h hnot ⊢
          grind
      refine ⟨?_,?_,hm,ht hm⟩
      all_goals
        cases b <;> cases c <;> cases l <;> cases r <;>
          simp [jo,jw,Carries,Item.lo,Item.hi,SC.Phi.Rec.absorb] at hn hi ⊢ <;> grind

private theorem wider (dir : Dir) (a : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir a xs o).1.s ≤ a.s ∧ a.e ≤ (applyRun dir a xs o).1.e := by
  cases dir <;> cases o <;> simp [applyRun,succRec]

private theorem pair_pres {a : SC.Phi.Rec d} {xs : List (Side d)} {ls rs : Option D3.Span}
    (hb : b.lo ≤ b.hi) (hc : c.lo ≤ c.hi)
    (hL : b.hi < v.s) (hR : v.e < c.lo) (hse : v.s ≤ v.e)
    (hs : a.s ≤ v.s) (he : v.e ≤ a.e)
    (hy : nwPair g b v c a xs ls rs es = some y) :
    Pres b v c (jLE es) (jRE es) y := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some y)
      (hl : jLE es = isExh o) (hr : jRE es = isExh o') :
      Pres b v c (jLE es) (jRE es) y := by
    rw [hl,hr]
    have h₁ := wider .L a xs o
    have h₂ := wider .R (applyRun .L a xs o).1 (applyRun .L a xs o).2.1 o'
    simp only [pairNew,applyRun_j] at h
    exact cl_pres hb hc hL hR hse (h₂.1.trans (h₁.1.trans hs)) (he.trans (h₁.2.trans h₂.2)) h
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

private theorem marked_br {B : Br d} (h : brOf v es = some B) (hm : v.mrk = true) :
    match B with
    | .fin _ _ st m => m = true ∧ st.isCP = true
    | .pair .. => True
    | _ => False := by
  unfold brOf at h
  split at h <;> simp_all only [Bool.true_eq_false,Option.some.injEq,reduceCtorEq,
    WSt.isCP] <;> subst_vars <;> simp

theorem nw_pres (hL : b.hi < v.s) (hR : v.e < c.lo) (hse : v.s ≤ v.e)
    (hb : b.lo ≤ b.hi) (hc : c.lo ≤ c.hi) (hy : nw g b v c es = some y) :
    Pres b v c (jLE es) (jRE es) y := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨he,hcl⟩ := brOf_spec hB
  have hm := marked_br hB
  rw [he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp only [brEvs,jLE_of_clean hcl,jRE_of_clean hcl,Pres,Carries,Item.lo,Item.hi,evR]
    grind
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    exact pair_pres (a := evR v ev wi) hb hc hL hR hse le_rfl le_rfl ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · have hu : v.mrk = false := by simpa using hm
      cases c with
      | ob a k att =>
        simp only [tpNew,Option.some.injEq] at ho
        subst y
        simp [Pres,Carries,jLE,jRE,isJL,isJR,hu,evR,Item.lo,Item.hi]
        simp only [Item.lo] at hR
        grind
      | wd w =>
        cases ht : w.st <;> simp [tpNew,ht] at ho <;> subst y <;>
          simp [Pres,Carries,jLE,jRE,isJL,isJR,hu,evR,Item.lo,Item.hi,
            WSt.unfinished,WSt.isCP,ht,SC.Phi.Rec.absorb]
        grind
    · contradiction
  | tm ev i =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · have hu : v.mrk = false := by simpa using hm
      cases b with
      | ob a k att =>
        simp only [tmNew,Option.some.injEq] at ho
        subst y
        simp [Pres,Carries,jLE,jRE,isJL,isJR,hu,evR,Item.lo,Item.hi]
        simp only [Item.hi] at hL
        grind
      | wd w =>
        simp [tmNew] at ho
        obtain ⟨_,rfl⟩ := ho
        simp [Pres,Carries,jLE,jRE,isJL,isJR,hu,evR,Item.lo,Item.hi,
          WSt.unfinished,SC.Phi.Rec.absorb]
        grind
    · contradiction

def Covered (s : Source d t) (xs : List (Item d)) : Prop :=
  ∀ k ∈ s.centered, ∃ y ∈ xs, Carries y k.val

theorem start_covered (g R : ℕ) (P : Finset ℕ) {s : Source d t} (hs : s ∈ sources d t) :
    Covered s (beginReplay g R P s).work := by
  intro k hk
  have hu : k.val ∈ support R s := used_mem hs k (centered_used hs k hk)
  let B := insert 0 (insert t P)
  have hc : k.val ∈ closeSet g t (support R s ∪ B) := by
    have h := mem_union_left B hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),k.val,h,k.val,h,le_rfl,le_rfl,by omega⟩
  obtain ⟨z,hz,h⟩ := exists_interval hc
  refine ⟨item R s B z,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
  unfold item
  split
  · have hm : (freeWord R s z).mrk = true := decide_eq_true ⟨k,hk,h⟩
    refine ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hm,Or.inl ?_⟩
    change (lastState s z.2).unfinished = true
    unfold lastState
    split
    · dsimp only
      split <;> rfl
    · rfl
  · exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,trivial⟩

theorem Covered.step {s : Source d t} {xs pre post : List (Item d)}
    (h : Covered s xs) (he : xs = pre ++ b :: .wd v :: c :: post) (hp : Pres b v c l r y) :
    Covered s (pre ++ wrap b c l r y ++ post) := by
  intro k hk
  obtain ⟨z,hz,hz'⟩ := h k hk
  rw [he] at hz
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with h|h|h|h|h
  · exact ⟨z,by simp [h],hz'⟩
  · subst z
    cases hl : l with
    | false => exact ⟨b,by simp [wrap],hz'⟩
    | true => exact ⟨y,by simp [wrap],hp _ (Or.inl ⟨hl,hz'⟩)⟩
  · subst z
    exact ⟨y,by simp [wrap],hp _ (Or.inr (Or.inl hz'))⟩
  · subst z
    cases hr : r with
    | false => exact ⟨c,by simp [wrap],hz'⟩
    | true => exact ⟨y,by simp [wrap],hp _ (Or.inr (Or.inr ⟨hr,hz'⟩))⟩
  · exact ⟨z,by simp [h],hz'⟩

theorem Covered.omits {s : Source d t} {xs : List (Item d)} (h : Covered s xs)
    (hi : SC.Phi.Inv g xs) (hv : .wd v ∈ xs) (hm : v.mrk = false) :
    ∀ k ∈ s.centered, k.val ∉ Icc v.s v.e := by
  intro k hk hk'
  rw [mem_Icc] at hk'
  obtain ⟨y,hy,hl,hr,hcol⟩ := h k hk
  obtain ⟨pre,post,he⟩ := List.append_of_mem hv
  have hg := Barrier.all_gaps hi.gap hi.lohi
  rw [he] at hg hy
  rcases List.mem_append.mp hy with h|h
  · have hw : y.hi+g < v.s :=
      (List.pairwise_append.mp hg).2.2 y h _ List.mem_cons_self
    omega
  · rcases List.mem_cons.mp h with h|h
    · subst y
      simp [hm] at hcol
    · have hw : v.e+g < y.lo :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hg).2.1).1 y h
      omega

variable (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    {n : ℕ} {a : Replay d x.t}

theorem layer_covered (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n) :
    Covered a.src a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact start_covered L.block.g p.R (permanents x.P w) hs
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
        exact (ih ha').step he (nw_pres (b := b) (c := c) (v := v) (by omega) (by omega)
          (hv.lohi (.wd v) (by rw [he]; simp)) (hv.lohi b (by rw [he]; simp))
          (hv.lohi c (by rw [he]; simp)) hy)
    · rw [List.mem_singleton] at h
      exact h ▸ ih ha'

end Marks

namespace Coordinates

open SC.Phi.N.lemmaB_inj_aux

/-- Only the newly formed factor needs to be examined. -/
def Output (f : D3.Factor d) (z : D2.Span) : Item d → Prop
  | .wd v => OnWord v (f.multiplier v.st)
  | .ob .. => OnSpan z f.eval

variable {s : Source d t} {l : Layer d} {r : Move d}

theorem move_focus (hr : r ∈ moves g l.work) :
    focus l.work = some (r.pre,r.left,r.word,r.right,r.post) ∧
    r.events ∈ coreEvs g r.left r.word r.right ∧
    nw g r.left r.word r.right r.events = some r.result := by
  unfold moves at hr
  cases hf : focus l.work with
  | none => simp [hf] at hr
  | some win =>
    obtain ⟨pre,b,v,c,post⟩ := win
    rw [hf] at hr
    obtain ⟨es,hE,h⟩ := List.mem_filterMap.mp hr
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,hE,hy⟩

theorem move_info (hi : SC.Phi.Inv g l.work) (hr : r ∈ moves g l.work) :
    Barrier.Pres r.left r.right (jLE r.events) (jRE r.events) r.result ∧
    r.left.hi < r.right.lo ∧ r.left.lo ≤ r.left.hi ∧ r.right.lo ≤ r.right.hi := by
  obtain ⟨hf,_,hy⟩ := move_focus hr
  have he := (focus_spec hf).1
  have hgap := hi.gap
  rw [he] at hgap
  have h := gap_win hgap
  have hse : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [he]; simp)
  have hl := hi.lohi r.left (by rw [he]; simp)
  have hh := hi.lohi r.right (by rw [he]; simp)
  exact ⟨Barrier.nw_pres (by omega) (by omega) hse hl hh hy,by omega,hl,hh⟩

theorem holds_move (hi : SC.Phi.Inv g l.work) (hr : r ∈ moves g l.work)
    (i : ℕ) (h : ∃ y ∈ l.work, Barrier.Holds y i) : ∃ y ∈ r.work, Barrier.Holds y i := by
  have he := (focus_spec (move_focus hr).1).1
  have hp := (move_info hi hr).1
  obtain ⟨z,hz,hz'⟩ := h
  rw [he] at hz
  simp only [List.mem_append,List.mem_cons] at hz
  unfold Move.work
  rcases hz with hm|hm|hm|hm|hm
  · exact ⟨z,by simp [hm],hz'⟩
  · subst z
    cases hl : jLE r.events with
    | false => exact ⟨r.left,by simp [wrap],hz'⟩
    | true => exact ⟨r.result,by simp [wrap],hp.1 hl _ hz'⟩
  · subst z; exact False.elim hz'
  · subst z
    cases hr : jRE r.events with
    | false => exact ⟨r.right,by simp [wrap],hz'⟩
    | true => exact ⟨r.result,by simp [wrap],(hp.2 hr _ hz').1⟩
  · exact ⟨z,by simp [hm],hz'⟩

theorem hull_ok (hi : SC.Phi.Inv g l.work) (hr : r ∈ moves g l.work)
    (hi' : SC.Phi.Inv g r.work) {a b : ℕ} {att : List (SC.Phi.Rec d)}
    (hy : r.result = .ob a b att) :
    r.hull.1 ≤ r.hull.2 ∧ ∀ i ∈ Icc r.hull.1 r.hull.2, ∃ y ∈ r.work, Barrier.Holds y i := by
  obtain ⟨hp,hbc,h₁,h₂⟩ := move_info hi hr
  have hmem : r.result ∈ r.work := by simp [Move.work,wrap]
  have h₃ := hi'.lohi _ hmem
  have hh₁ : (jLE r.events && isOb r.left) = true → a ≤ r.left.hi ∧ r.left.hi ≤ b := by
    intro h
    obtain ⟨hl,ho⟩ := Bool.and_eq_true _ _ |>.mp h
    have he := hp.1 hl r.left.hi (by
      revert h₁ ho
      cases r.left <;> simp [isOb,Barrier.Holds,Item.hi,Item.lo])
    rw [hy] at he
    exact he
  have hh₂ : (jRE r.events && isOb r.right) = true → a ≤ r.right.lo ∧ r.right.lo ≤ b := by
    intro h
    obtain ⟨hl,ho⟩ := Bool.and_eq_true _ _ |>.mp h
    have he := (hp.2 hl r.right.lo (by
      revert h₂ ho
      cases r.right <;> simp [isOb,Barrier.Holds,Item.hi,Item.lo])).1
    rw [hy] at he
    exact he
  have ha : r.result.lo = a := by rw [hy]; rfl
  have hb : r.result.hi = b := by rw [hy]; rfl
  simp only [Move.hull,ha,hb] at h₃ ⊢
  constructor
  · split_ifs <;> grind
  · intro i hi
    refine ⟨_,hmem,?_⟩
    rw [hy]
    simp only [mem_Icc] at hi
    change a ≤ i ∧ i ≤ b
    split_ifs at hi <;> grind

theorem Valid.advance (h : Valid s l) (hi : SC.Phi.Inv g l.work)
    (hr : r ∈ moves g l.work) (hi' : SC.Phi.Inv g r.work) (hm : Marks.Covered s r.work)
    (ho : Output (l.product r) r.hull r.result) : Valid s (l.applyMove r) := by
  have hw : (l.applyMove r).work = r.work := by
    unfold Layer.applyMove
    cases r.result <;> rfl
  have old (v : WWord d) (hv : .wd v ∈ r.work) (hne : .wd v ≠ r.result) :
      OnWord v (l.free v) := by
    apply h.mult
    rw [(focus_spec (move_focus hr).1).1]
    unfold Move.work wrap at hv
    split_ifs at hv <;> simp at hv ⊢ <;> tauto
  constructor
  · intro v hv
    rw [hw] at hv
    unfold Layer.applyMove
    cases hy : r.result with
    | ob a b att => exact old _ hv (by rw [hy]; simp)
    | wd u =>
      change OnWord v (Function.update l.free u ((l.product r).multiplier u.st) v)
      by_cases he : v = u
      · subst v
        rw [Function.update_self]
        rw [hy] at ho
        exact ho
      · rw [Function.update_of_ne he]
        exact old _ hv (by simp [hy,he])
  · rw [hw]
    exact fun _ hv => hm.omits hi' hv
  · intro z hz
    have prev (hz : z ∈ l.frozen) := h.fixed z hz
    rw [hw]
    have hp (hz : z ∈ l.frozen) := fun i hi' => holds_move hi hr i ((prev hz).2.2 _ hi')
    unfold Layer.applyMove at hz
    cases hy : r.result with
    | ob a b att =>
      simp only [hy,List.mem_cons] at hz
      rcases hz with hz|hz
      · subst z
        rw [hy] at ho
        exact ⟨ho,hull_ok hi hr hi' hy⟩
      · exact ⟨(prev hz).1,(prev hz).2.1,hp hz⟩
    | wd u =>
      rw [hy] at hz
      exact ⟨(prev hz).1,(prev hz).2.1,hp hz⟩

variable (Q : Quadrature d m) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) {n : ℕ} {a : Replay d x.t}

/-- The local preservation question for the new multiplier, including
the hull in case of attachment. -/
def Outputs (n : ℕ) : Prop :=
  ∀ i < n, ∀ a ∈ layer L p x w i, ∀ l,
    replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l →
    Valid a.src l → ∀ r ∈ moves L.block.g l.work, Output (l.product r) r.hull r.result

theorem layer_valid_of_outputs (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n)
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (ho : Outputs Q p x L w ρ n) : Valid a.src l := by
  induction n generalizing a l with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    change some (D3.initial Q (draw w ρ) (start L p x (permanents x.P w) s)) = some l at hl
    obtain rfl := Option.some.inj hl
    exact initial_valid Q (draw w ρ) (by omega) (perm_bound x w) hs
  | succ n ih =>
    have hi' := (layer_valid p x L w hr hg ha).1
    have hm := Marks.layer_covered p x L w hr hg ha
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    obtain ⟨l',hl',he⟩ := layer_replay Q L p x w ρ n ha'
    have hv := ih ha' hl' (fun i hi => ho i (by omega))
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hr' := List.mem_zipIdx_iff_getElem?.mp hi
      have hr'' : r ∈ moves L.block.g l'.work := he.symm ▸ List.mem_of_getElem? hr'
      have hip : SC.Phi.Inv L.block.g l'.work := by rw [he]; exact (layer_valid p x L w hr hg ha').1
      obtain rfl := Option.some.inj ((advance_ok Q r i hl' he hr').symm.trans hl)
      exact hv.advance hip hr'' hi' hm (ho n (by omega) _ ha' _ hl' hv _ hr'')
    · rw [List.mem_singleton] at h
      subst a
      obtain rfl := Option.some.inj (hl'.symm.trans hl)
      exact hv

end Coordinates

end CritFPTAS.CA1V2J.P3
end
