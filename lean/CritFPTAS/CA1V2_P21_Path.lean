import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P3
import CritFPTAS.CA1V2_D4
import CritFPTAS.d6phiFinal

/-!
# P21. Branch positions under changes of the exterior

Use the actual zipIdx indices of D3 for paths. The event list, word,
result and joined neighbours determine the internal operation. The
omitted exterior data include the index in the branch list, which can
change when the available run lengths change.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.Path
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux D3 P3 P3.Cut
set_option maxHeartbeats 400000
variable {d g a b : ℕ} {xs ys zs l r l' r' : List (Item d)} {u : Move d}

def Sound (g : ℕ) (xs : List (Item d)) : Prop :=
  2 ≤ g ∧ ∃ c₁ src, InitOK g c₁ src ∧ SC.Phi.Reach g src xs

theorem Sound.inv (h : Sound g xs) : SC.Phi.Inv g xs := by
  obtain ⟨hg,_,_,hi,hr⟩ := h
  exact SC.Phi.lemmaI hi hg hr

private theorem move_spec (h : u ∈ moves g xs) :
    focus xs = some (u.pre,u.left,u.word,u.right,u.post) ∧
    u.events ∈ coreEvs g u.left u.word u.right ∧
    nw g u.left u.word u.right u.events = some u.result :=
  Coordinates.move_focus (l := ⟨xs,fun _ _ => 1,[]⟩) h

theorem Sound.advance (h : Sound g xs) (hm : u ∈ moves g xs) : Sound g u.work := by
  obtain ⟨hg,c₁,src,hi,hr⟩ := h
  have hu : unfinishedAny xs = true := by
    obtain ⟨he,hv,_⟩ := focus_spec (move_spec hm).1
    exact List.any_eq_true.mpr ⟨.wd u.word,by rw [he]; simp,hv⟩
  have hw : u.work ∈ (moves g xs).map Move.work := List.mem_map_of_mem hm
  rw [exact_stages _ hu] at hw
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hw
  change o = some u.work at he
  exact ⟨hg,c₁,src,hi,hr.tail (he ▸ ho)⟩

private theorem Sound.total (h : Sound g xs) {p q : List (Item d)} {i j : Item d}
    {w : WWord d} (hf : focus xs = some (p,i,w,j,q)) (es : List (Ev d))
    (hm : es ∈ coreEvs g i w j) : ∃ y, nw g i w j es = some y := by
  obtain ⟨hg,_,_,hi,hr⟩ := h
  have hx := SC.Phi.lemmaX hi hg hr
  obtain ⟨he,hv,_⟩ := focus_spec hf
  have hu : unfinishedAny xs = true :=
    List.any_eq_true.mpr ⟨.wd w,by rw [he]; simp,hv⟩
  rw [SC.Phi.step,if_pos hu,hf] at hx
  simp only [fus_stage] at hx
  cases hy : nw g i w j es with
  | some y => exact ⟨y,rfl⟩
  | none =>
    exfalso
    apply hx
    refine List.mem_map.mpr ⟨out g i w j es,List.mem_map_of_mem hm,?_⟩
    rw [out_eq_nw,hy]
    rfl

abbrev Choice (d : ℕ) := Move d × ℕ

def stamp (z : Choice d) :=
  let m := z.1
  (m.word,m.events,m.result,if jLE m.events then some m.left else none,
    if jRE m.events then some m.right else none)

inductive Route (g : ℕ) : List (Item d) → List (Choice d) → List (Item d) → Prop where
  | nil (xs : List (Item d)) : Route g xs [] xs
  | cons {xs ys : List (Item d)} {z : Choice d} {t : List (Choice d)} : z ∈ (moves g xs).zipIdx → Route g z.1.work t ys → Route g xs (z :: t) ys

theorem Route.sound {t} (h : Route g xs t ys) (hi : Sound g xs) : Sound g ys := by
  induction h with
  | nil => exact hi
  | cons hm _ ih => exact ih (hi.advance (branch_mem hm))

theorem Route.append {t u} (h : Route g xs t ys) (h' : Route g ys u zs) :
    Route g xs (t ++ u) zs := by
  induction h with
  | nil => exact h'
  | cons hm _ ih => exact .cons hm (ih h')

/-- The branch list has no repeated event, including before filtering
to moves whose output lies between the cuts. -/
theorem event_nd (g : ℕ) (xs : List (Item d)) :
    ((moves g xs).zipIdx.map (fun z => z.1.events)).Nodup := by
  have he : ((moves g xs).zipIdx.map fun z => z.1.events) =
      (moves g xs).map Move.events := by
    exact (List.map_map (l := (moves g xs).zipIdx)
      (f := Prod.fst) (g := Move.events)).symm.trans (by rw [List.zipIdx_map_fst])
  rw [he,moves]
  cases hf : focus xs with
  | none => exact List.nodup_nil
  | some v =>
    obtain ⟨p,i,w,j,q⟩ := v
    dsimp only
    refine List.Nodup.sublist ?_ (coreEvs_nd g i w j)
    generalize coreEvs g i w j = l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons e l ih =>
      cases hu : nw g i w j e with
      | none => simp only [List.filterMap_cons,hu,Option.map_none]; exact ih.cons _
      | some y =>
        simp only [List.filterMap_cons,hu,Option.map_some,List.map_cons]
        exact ih.cons_cons _

theorem Route.unique {t t'} (h : Route g xs t ys) (h' : Route g xs t' zs)
    (he : t.map stamp = t'.map stamp) : t = t' ∧ ys = zs := by
  induction h generalizing t' with
  | nil =>
    simp at he
    subst t'
    cases h'
    exact ⟨rfl,rfl⟩
  | @cons xs ys z t hm _ ih =>
    cases h' with
    | nil => contradiction
    | @cons _ _ z' t' hm' hr =>
      obtain ⟨he,ht⟩ := List.cons.inj he
      have e : z = z' := List.inj_on_of_nodup_map (event_nd g xs) hm hm'
        (congrArg (fun q => q.2.1) he)
      subst z'
      obtain ⟨rfl,rfl⟩ := ih hr ht
      exact ⟨rfl,rfl⟩

/- P3.Cut.focus_of is private. Use its reverse-index proof here. -/
private theorem focus_of {pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (hw : w.st.unfinished = true) (hrest : ∀ it ∈ R :: suf, it.isUnf = false) :
    focus (pre ++ L :: .wd w :: R :: suf) = some (pre, L, w, R, suf) := by
  have hfind : (pre ++ L :: .wd w :: R :: suf).reverse.findIdx? Item.isUnf =
      some (suf.length + 1) := by
    have e : (pre ++ L :: .wd w :: R :: suf).reverse =
        (R :: suf).reverse ++ (Item.wd w :: L :: pre.reverse) := by simp
    rw [e, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr, List.findIdx?_cons]
    · simp [Item.isUnf, hw]
    · intro x hx
      simpa using hrest x (List.mem_reverse.mp hx)
  unfold focus
  simp only [hfind]
  have hk : (pre ++ L :: Item.wd w :: R :: suf).length - 1 - (suf.length + 1) = pre.length + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  simp only [hk]
  have h1 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1]? = some (Item.wd w) := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have h2 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length + 1 + 1]? = some R := by
    rw [List.getElem?_append_right (by omega)]
    rw [show pre.length + 1 + 1 - pre.length = 2 by omega]
    rfl
  have h3 : (pre ++ L :: Item.wd w :: R :: suf)[pre.length]? = some L := by
    rw [List.getElem?_append_right (by omega)]
    simp
  simp only [h1, h2, h3]
  have h4 : (pre ++ L :: Item.wd w :: R :: suf).take pre.length = pre := by simp
  have h5 : (pre ++ L :: Item.wd w :: R :: suf).drop (pre.length + 1 + 2) = suf := by
    rw [show pre ++ L :: Item.wd w :: R :: suf = (pre ++ [L, Item.wd w, R]) ++ suf by simp,
      List.drop_left' (by simp)]
  rw [h4, h5]

private theorem peel {v : Item d} {p q : List (Item d)}
    (he : p ++ v :: q = l ++ xs) (hn : v ∉ l) :
    ∃ s, p = l ++ s ∧ xs = s ++ v :: q := by
  induction l generalizing p with
  | nil => exact ⟨p,rfl,he.symm⟩
  | cons i l ih =>
    cases p with
    | nil => exact (hn (List.mem_cons.mpr (.inl (List.cons.inj he).1))).elim
    | cons j p =>
      obtain ⟨rfl,ht⟩ := List.cons.inj he
      obtain ⟨s,rfl,hs⟩ := ih ht (fun h => hn (List.mem_cons_of_mem _ h))
      exact ⟨s,rfl,hs⟩

private theorem locate {v : Item d} {p q : List (Item d)}
    (he : p ++ v :: q = l ++ xs ++ r) (hl : v ∉ l) (hr : v ∉ r) :
    ∃ s t, p = l ++ s ∧ q = t ++ r ∧ xs = s ++ v :: t := by
  rw [List.append_assoc] at he
  obtain ⟨s,hp,he⟩ := peel he hl
  have h : q.reverse ++ v :: s.reverse = r.reverse ++ xs.reverse := by
    simpa using congrArg List.reverse he.symm
  obtain ⟨t,hq,hs⟩ := peel h (by simpa)
  exact ⟨s,t.reverse,hp,by simpa using congrArg List.reverse hq,
    by simpa using congrArg List.reverse hs⟩



private lemma change_end {i : Item d} {q t : List (Item d)} {j : Bool}
    (e : i :: q = t ++ r) (hne : r ≠ [] → r' ≠ [])
    (h : i ∈ r → j = false) :
    ∃ i' q' t', i' :: q' = t ++ r' ∧
      (if j then q else i :: q) = t' ++ r ∧ (if j then q' else i' :: q') = t' ++ r' ∧
      (i' = i ∨ (j = false ∧ i' ∈ r')) := by
  cases t with
  | nil =>
    change i :: q = r at e
    have hj := h (by rw [← e]; simp)
    have hn := hne (by rw [← e]; simp)
    cases r' with
    | nil => contradiction
    | cons k u => exact ⟨k,u,[],rfl,by rw [if_neg (by simp [hj])]; exact e,
        by simp [hj],.inr ⟨hj,List.mem_cons_self⟩⟩
  | cons k t =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨i,t ++ r',if j then t else i :: t,rfl,by cases j <;> rfl,by cases j <;> rfl,.inl rfl⟩

private lemma change_start {i : Item d} {p s : List (Item d)} {j : Bool}
    (e : p ++ [i] = l ++ s) (hne : l ≠ [] → l' ≠ [])
    (h : i ∈ l → j = false) :
    ∃ i' p' s', p' ++ [i'] = l' ++ s ∧
      (if j then p else p ++ [i]) = l ++ s' ∧ (if j then p' else p' ++ [i']) = l' ++ s' ∧
      (i' = i ∨ (j = false ∧ i' ∈ l')) := by
  obtain ⟨i',q',t',h₁,h₂,h₃,h₄⟩ := change_end (r := l.reverse) (r' := l'.reverse)
    (t := s.reverse) (q := p.reverse) (i := i) (j := j)
    (by simpa using congrArg List.reverse e)
    (by simpa using hne) (by simpa using h)
  refine ⟨i',q'.reverse,t'.reverse,by simpa using congrArg List.reverse h₁,?_,?_,by simpa using h₄⟩
  · cases j <;> simpa using congrArg List.reverse h₂
  · cases j <;> simpa using congrArg List.reverse h₃

structure Border (g a b : ℕ) (l r : List (Item d)) : Prop where
  left : ∀ x ∈ l, x.hi + g < a
  right : ∀ x ∈ r, b + g < x.lo
  done : ∀ x ∈ r, x.isUnf = false

def Between (a b : ℕ) (u : Move d) := a ≤ u.result.lo ∧ u.result.hi ≤ b

private lemma work_split (p s l q t r : List (Item d)) (i j y : Item d) (u v : Bool)
    (hp : (if u then p else p ++ [i]) = l ++ s)
    (hq : (if v then q else j :: q) = t ++ r) :
    p ++ wrap i j u v y ++ q = l ++ (s ++ y :: t) ++ r := by
  have e : p ++ wrap i j u v y ++ q =
      (if u then p else p ++ [i]) ++ y :: (if v then q else j :: q) := by
    cases u <;> cases v <;> simp [wrap]
  rw [e,hp,hq]
  simp



/-- The new choice uses the new enumeration index. Its two interfaces
to the retained lists are exactly the original ones. -/
theorem transplant_step (hd : 2 ≤ d)
    (h : Sound g (l ++ xs ++ r)) (h' : Sound g (l' ++ xs ++ r'))
    (ho : Border g a b l r) (ho' : Border g a b l' r')
    (hl : l ≠ [] → l' ≠ []) (hr : r ≠ [] → r' ≠ [])
    {z : Choice d} (hm : z ∈ (moves g (l ++ xs ++ r)).zipIdx) (hb : Between a b z.1) :
    ∃ ys z', z' ∈ (moves g (l' ++ xs ++ r')).zipIdx ∧
      z.1.work = l ++ ys ++ r ∧ z'.1.work = l' ++ ys ++ r' ∧ stamp z = stamp z' := by
  rcases z with ⟨⟨p,i,w,j,q,es,y⟩,idx⟩
  obtain ⟨hf,hE,hy⟩ := move_spec (branch_mem hm)
  dsimp only at hf hE hy
  obtain ⟨he,hu,hdone⟩ := focus_spec hf
  have hw := win h.1 h.inv hf
  obtain ⟨ha,hb⟩ : a ≤ y.lo ∧ y.hi ≤ b := hb
  obtain ⟨h₁,h₂,hL,hR⟩ := edge hd h.1 h.inv hf hE hy
  have hv : w.s ≤ w.e := h.inv.lohi (.wd w) (by rw [he]; simp)
  have he' : (p ++ [i]) ++ .wd w :: j :: q = l ++ xs ++ r := by rw [he]; simp
  have hn : Item.wd w ∉ l := by
    intro hm
    have : w.e + g < a := ho.left _ hm
    omega
  have hn' : Item.wd w ∉ r := by
    intro hm
    have : b + g < w.s := ho.right _ hm
    omega
  obtain ⟨s,t,hp,hq,hx⟩ := locate he' hn hn'
  have hi : i.lo ≤ i.hi := h.inv.lohi i (by rw [he]; simp)
  have hj : j.lo ≤ j.hi := h.inv.lohi j (by rw [he]; simp)
  have hli (h : i ∈ l) : jLE es = false := by
    have := ho.left _ h
    cases e : jLE es with
    | true => have := hL e; omega
    | false => rfl
  have hrj (h : j ∈ r) : jRE es = false := by
    have := ho.right _ h
    cases e : jRE es with
    | true => have := hR e; omega
    | false => rfl
  obtain ⟨i',p',s',hp',he₁,he₁',hi'⟩ := change_start hp hl hli
  obtain ⟨j',q',t',hq',he₂,he₂',hj'⟩ := change_end hq hr hrj
  have room : Room g i j i' j' y (jLE es) (jRE es) := by
    constructor
    · exact hi'.imp_right fun ⟨e,h⟩ => ⟨e,lt_of_lt_of_le (ho'.left _ h) ha⟩
    · exact hj'.imp_right fun ⟨e,h⟩ => ⟨e,lt_of_le_of_lt (Nat.add_le_add_right hb _) (ho'.right _ h)⟩
  have he'' : l' ++ xs ++ r' = p' ++ i' :: .wd w :: j' :: q' := by
    calc
      _ = (l' ++ s) ++ .wd w :: (t ++ r') := by rw [hx]; simp
      _ = _ := by rw [← hp',← hq']; simp
  have hf' : focus (l' ++ xs ++ r') = some (p',i',w,j',q') := by
    rw [he'']
    apply focus_of hu
    rw [hq']
    intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact hdone _ (by rw [hq]; exact List.mem_append_left _ hk)
    · exact ho'.done _ hk
  have hE' := change_neighbor hd hw hE hy room
  obtain ⟨y',hy'⟩ := h'.total hf' es hE'
  have ey := nw_same hy hy' room
  subst y'
  have hm' : (⟨p',i',w,j',q',es,y⟩ : Move d) ∈ moves g (l' ++ xs ++ r') := by
    rw [moves,hf']
    exact List.mem_filterMap.mpr ⟨es,hE',by rw [hy']; rfl⟩
  obtain ⟨⟨u,n⟩,hn,hu⟩ := branch_exists hm'
  dsimp only at hu
  subst u
  refine ⟨s' ++ y :: t',_,hn,work_split _ _ _ _ _ _ _ _ _ _ _ he₁ he₂,
    work_split _ _ _ _ _ _ _ _ _ _ _ he₁' he₂',?_⟩
  simp only [stamp,Prod.mk.injEq,true_and]
  constructor
  · rcases hi' with rfl|⟨e,_⟩
    · rfl
    · simp [e]
  · rcases hj' with rfl|⟨e,_⟩
    · rfl
    · simp [e]



/-- Transfer an entire chronological subpath. It is enough to test the
bounds on the result of each operation, including its joins. -/
theorem transplant (hd : 2 ≤ d)
    (ho : Border g a b l r) (ho' : Border g a b l' r')
    (hl : l ≠ [] → l' ≠ []) (hr : r ≠ [] → r' ≠ [])
    {t : List (Choice d)} (h : Sound g (l ++ xs ++ r)) (h' : Sound g (l' ++ xs ++ r'))
    (hp : Route g (l ++ xs ++ r) t zs) (ht : ∀ i ∈ t, Between a b i.1) :
    ∃ ys t', zs = l ++ ys ++ r ∧ Route g (l' ++ xs ++ r') t' (l' ++ ys ++ r') ∧
      t.map stamp = t'.map stamp := by
  induction t generalizing xs with
  | nil =>
    cases hp
    exact ⟨xs,[],rfl,.nil _,rfl⟩
  | cons z t ih =>
    cases hp with
    | cons hm hu =>
      obtain ⟨us,z',hm',he,he',hs⟩ :=
        transplant_step hd h h' ho ho' hl hr hm (ht z List.mem_cons_self)
      have h₁ := h.advance (branch_mem hm)
      have h₂ := h'.advance (branch_mem hm')
      rw [he] at hu h₁
      rw [he'] at h₂
      obtain ⟨ys,t',he'',hu',hs'⟩ :=
        ih h₁ h₂ hu (fun _ hi => ht _ (List.mem_cons_of_mem _ hi))
      exact ⟨ys,z' :: t',he'',.cons hm' (he'.symm ▸ hu'),by rw [List.map_cons,List.map_cons,hs,hs']⟩

def Branches (g a b : ℕ) (l r xs ys : List (Item d)) :=
  {t : List (Choice d) // Route g (l ++ xs ++ r) t (l ++ ys ++ r) ∧
      ∀ i ∈ t, Between a b i.1}

theorem branches_image (hd : 2 ≤ d)
    (ho : Border g a b l r) (ho' : Border g a b l' r')
    (hl : l ≠ [] → l' ≠ []) (hr : r ≠ [] → r' ≠ [])
    (h : Sound g (l ++ xs ++ r)) (h' : Sound g (l' ++ xs ++ r'))
    (t : Branches g a b l r xs ys) :
    ∃ t' : Branches g a b l' r' xs ys, t.val.map stamp = t'.val.map stamp := by
  obtain ⟨us,t',he,hp,hs⟩ := transplant hd ho ho' hl hr h h' t.property.1 t.property.2
  have e := List.append_cancel_left (List.append_cancel_right he)
  subst us
  refine ⟨⟨t',hp,?_⟩,hs⟩
  intro i hi
  have hm : stamp i ∈ t.val.map stamp := hs.symm ▸ List.mem_map_of_mem hi
  obtain ⟨j,hj,hij⟩ := List.mem_map.mp hm
  have hy : j.1.result = i.1.result := congrArg (fun z => z.2.2.1) hij
  unfold Between
  rw [← hy]
  exact t.property.2 _ hj

/-- Multiplicity at *every* pair of fixed interior endpoints is
preserved. Indices in the old and new branch lists need not agree. -/
theorem branches_equiv (hd : 2 ≤ d)
    (ho : Border g a b l r) (ho' : Border g a b l' r')
    (hl : l ≠ [] ↔ l' ≠ []) (hr : r ≠ [] ↔ r' ≠ [])
    (h : Sound g (l ++ xs ++ r)) (h' : Sound g (l' ++ xs ++ r')) (ys : List (Item d)) :
    ∃ e : Branches g a b l r xs ys ≃ Branches g a b l' r' xs ys,
      ∀ t, t.val.map stamp = (e t).val.map stamp := by
  classical
  have gen := branches_image (ys := ys) hd ho ho' hl.mp hr.mp h h'
  choose f hf using gen
  have hi : Function.Injective f := by
    intro s t he
    refine Subtype.ext (s.property.1.unique t.property.1 ?_).1
    rw [hf s,hf t,he]
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨s,he⟩ := branches_image hd ho' ho hl.mpr hr.mpr h' h t
    exact ⟨s,Subtype.ext ((f s).property.1.unique t.property.1 ((hf s).symm.trans he.symm)).1⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩



section Cuts

def Hereditary (P : Item d → Prop) : Prop :=
  ∀ x y, P y → y.lo ≤ x.lo → x.hi ≤ y.hi → P x

private lemma consumed (hd : 2 ≤ d) (hs : Sound g xs) (hm : u ∈ moves g xs)
    {P : Item d → Prop} (hp : Hereditary P) (hy : P u.result) :
    P (.wd u.word) ∧ (jLE u.events = true → P u.left) ∧
    (jRE u.events = true → P u.right) := by
  obtain ⟨hf,hE,hn⟩ := move_spec hm
  obtain ⟨h₁,h₂,hl,hr⟩ := edge hd hs.1 hs.inv hf hE hn
  have he := (focus_spec hf).1
  have hg := hs.inv.gap
  rw [he] at hg
  have ⟨ha,hb⟩ := gap_win hg
  have hv : u.word.s ≤ u.word.e := hs.inv.lohi (.wd u.word) (by rw [he]; simp)
  exact ⟨hp _ _ hy h₁ h₂,fun h => hp _ _ hy (hl h).le (by omega),
    fun h => hp _ _ hy (by omega) (hr h).ge⟩

theorem Route.backward (hd : 2 ≤ d) {P : Item d → Prop} (hp : Hereditary P)
    {t} (h : Route g xs t ys) (hs : Sound g xs) (hy : ∀ i ∈ ys, P i) :
    (∀ i ∈ xs, P i) ∧ ∀ z ∈ t, P z.1.result := by
  induction h with
  | nil => exact ⟨hy,by simp⟩
  | @cons xs ys z t hm ht ih =>
    have hm' := branch_mem hm
    obtain ⟨hx,ht⟩ := ih (hs.advance hm') hy
    have hu := hx z.1.result (by simp [Move.work,wrap])
    obtain ⟨hw,hl,hr⟩ := consumed hd hs hm' hp hu
    refine ⟨?_,List.forall_mem_cons.mpr ⟨hu,ht⟩⟩
    rw [(focus_spec (move_spec hm').1).1]
    intro i hi
    simp only [List.mem_append,List.mem_cons] at hi
    rcases hi with hi|rfl|rfl|rfl|hi
    · exact hx _ (by simp [Move.work,hi])
    · cases e : jLE z.1.events with
      | true => exact hl e
      | false => exact hx _ (by simp [Move.work,wrap,e])
    · exact hw
    · cases e : jRE z.1.events with
      | true => exact hr e
      | false => exact hx _ (by simp [Move.work,wrap,e])
    · exact hx _ (by simp [Move.work,hi])

theorem Route.preserve (hd : 2 ≤ d) {P : Item d → Prop} (hp : Hereditary P)
    {f : Item d → Bool} (hf : ∀ x, P x → f x = false)
    {t} (h : Route g xs t ys) (hs : Sound g xs) (hy : ∀ z ∈ t, P z.1.result) :
    xs.filter f = ys.filter f := by
  induction h with
  | nil => rfl
  | @cons xs ys z t hm ht ih =>
    have hm' := branch_mem hm
    obtain ⟨hu,ht⟩ := List.forall_mem_cons.mp hy
    obtain ⟨hw,hl,hr⟩ := consumed hd hs hm' hp hu
    refine Eq.trans ?_ (ih (hs.advance hm') ht)
    rw [(focus_spec (move_spec hm').1).1]
    have he := hf _ hu
    have hw' := hf _ hw
    cases el : jLE z.1.events <;> cases er : jRE z.1.events
    · simp [List.filter_cons,Move.work,wrap,el,er,he,hw']
    · simp [List.filter_cons,Move.work,wrap,el,er,he,hw',hf _ (hr er)]
    · simp [List.filter_cons,Move.work,wrap,el,er,he,hw',hf _ (hl el)]
    · simp [Move.work,wrap,el,er,he,hw',hf _ (hl el),hf _ (hr er)]

variable {A B T : ℕ}

def Left (A : ℕ) (x : Item d) := x.hi ≤ A
def Right (B T : ℕ) (x : Item d) := B ≤ x.lo ∧ x.hi ≤ T
def Clear (A B T : ℕ) (x : Item d) := Left A x ∨ Right B T x

theorem left_hered : Hereditary (Left (d := d) A) := fun _ _ h _ hu => le_trans hu h

theorem right_hered : Hereditary (Right (d := d) B T) :=
  fun _ _ h hl hu => ⟨le_trans h.1 hl,le_trans hu h.2⟩

theorem clear_hered : Hereditary (Clear (d := d) A B T) :=
  fun x y h hl hu => h.imp (fun hh => left_hered x y hh hl hu)
    (fun hh => right_hered x y hh hl hu)

/-- A first operation on the left certifies that the right is finished. -/
private lemma only_left (hd : 2 ≤ d) (hs : Sound g xs) (hm : u ∈ moves g xs)
    (hy : Left A u.result) : ∀ i ∈ xs, i.isUnf = true → Left A i := by
  obtain ⟨hf,hE,hN⟩ := move_spec hm
  obtain ⟨he,_,ht⟩ := focus_spec hf
  have hp := separated hs.inv.gap hs.inv.lohi
  have hb : u.word.e ≤ A := (edge hd hs.1 hs.inv hf hE hN).2.1.trans hy
  have hv : u.word.s ≤ u.word.e := hs.inv.lohi (.wd u.word) (by rw [he]; simp)
  have hw : xs = (u.pre ++ [u.left]) ++ .wd u.word :: u.right :: u.post := by rw [he]; simp
  rw [hw] at hp ⊢
  intro i hi hh
  rcases List.mem_append.mp hi with hi|hi
  · have : i.hi + g < u.word.s :=
      (List.pairwise_append.mp hp).2.2 i hi _ List.mem_cons_self
    exact show i.hi ≤ A by omega
  · rcases List.mem_cons.mp hi with rfl|hi
    · exact hb
    · exact (Bool.noConfusion ((ht i hi).symm.trans hh))

private lemma next_left (hm : u ∈ moves g xs)
    (hy : Left A u.result) (hx : ∀ i ∈ xs, i.isUnf = true → Left A i) :
    ∀ i ∈ u.work, i.isUnf = true → Left A i := by
  intro i hi hu
  rcases P3.Cut.old_or_result (l := ⟨xs,fun _ _ => 1,[]⟩) hm hi with hi|rfl
  · exact hx _ hi hu
  · exact hy

private lemma rest_left (hd : 2 ≤ d) (hab : A < B) {t} (h : Route g xs t ys)
    (hs : Sound g xs) (hx : ∀ i ∈ xs, i.isUnf = true → Left A i)
    (ht : ∀ z ∈ t, Clear A B T z.1.result) :
    ∀ z ∈ t, Left A z.1.result := by
  induction h with
  | nil => simp
  | @cons xs ys z t hm _ ih =>
    have hm' := branch_mem hm
    obtain ⟨hu,hr⟩ := List.forall_mem_cons.mp ht
    have hl : Left A z.1.result := by
      rcases hu with h|h
      · exact h
      obtain ⟨hf,hE,hN⟩ := move_spec hm'
      obtain ⟨he,hw,_⟩ := focus_spec hf
      have hv : .wd z.1.word ∈ xs := by rw [he]; simp
      have h₁ : z.1.word.e ≤ A := hx _ hv hw
      have h₂ : z.1.word.s ≤ z.1.word.e := hs.inv.lohi _ hv
      have h₃ := h.1.trans (edge hd hs.1 hs.inv hf hE hN).1
      omega
    exact List.forall_mem_cons.mpr ⟨hl,ih (hs.advance hm') (next_left hm' hl hx) hr⟩

theorem Route.ordered (hd : 2 ≤ d) (hab : A < B) {t} (h : Route g xs t ys)
    (hs : Sound g xs) (ht : ∀ z ∈ t, Clear A B T z.1.result) :
    ∃ u v zs, t = u ++ v ∧ Route g xs u zs ∧ Route g zs v ys ∧
      (∀ z ∈ u, Right B T z.1.result) ∧ ∀ z ∈ v, Left A z.1.result := by
  induction h with
  | nil => exact ⟨[],[],_,rfl,.nil _,.nil _,by simp,by simp⟩
  | @cons xs ys z t hm hr ih =>
    have hm' := branch_mem hm
    obtain ⟨hu,ht⟩ := List.forall_mem_cons.mp ht
    rcases hu with h|h
    · have hx := next_left hm' h (only_left hd hs hm' h)
      exact ⟨[],z :: t,xs,rfl,.nil _,.cons hm hr,by simp,
        List.forall_mem_cons.mpr ⟨h,rest_left hd hab hr (hs.advance hm') hx ht⟩⟩
    · obtain ⟨u,v,zs,rfl,hh,he,h₁,h₂⟩ := ih (hs.advance hm') ht
      exact ⟨z :: u,v,zs,rfl,.cons hm hh,he,List.forall_mem_cons.mpr ⟨h,h₁⟩,h₂⟩

end Cuts



section Divide
variable {A B T : ℕ}

def west (B : ℕ) (xs : List (Item d)) := xs.filter fun x => decide (x.lo < B)
def east (A : ℕ) (xs : List (Item d)) := xs.filter fun x => decide (A < x.hi)

theorem divide (hab : A < B) (hs : Sound g xs)
    (hc : ∀ x ∈ xs, Clear A B T x) :
    xs = west B xs ++ east A xs ∧ (∀ x ∈ west B xs, Left A x) ∧
      ∀ x ∈ east A xs, Right B T x := by
  have hp := separated hs.inv.gap hs.inv.lohi
  have ho := hs.inv.lohi
  clear hs
  induction xs with
  | nil => simp [west,east]
  | cons x xs ih =>
    obtain ⟨hg,hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨hx,hc⟩ := List.forall_mem_cons.mp hc
    obtain ⟨hl,ho⟩ := List.forall_mem_cons.mp ho
    obtain ⟨he,h₁,h₂⟩ := ih hc hp ho
    rcases hx with h|h
    · have h' : x.lo < B := lt_of_le_of_lt (hl.trans h) hab
      have h'' : ¬ A < x.hi := Nat.not_lt.mpr h
      have hw : west B (x :: xs) = x :: west B xs := by simp [west,h']
      have hu : east A (x :: xs) = east A xs := by simp [east,h'']
      rw [hw,hu,List.cons_append]
      exact ⟨congrArg (x :: ·) he,List.forall_mem_cons.mpr ⟨h,h₁⟩,h₂⟩
    · have h' : ¬ x.lo < B := Nat.not_lt.mpr h.1
      have h'' : A < x.hi := lt_of_lt_of_le hab (h.1.trans hl)
      have hw : west B xs = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have := hg _ hi
        simp only [decide_eq_true_eq]
        omega
      have hw' : west B (x :: xs) = [] := by simpa [west,h'] using hw
      have hu : east A (x :: xs) = x :: east A xs := by simp [east,h'']
      rw [hw',hu,List.nil_append]
      rw [hw,List.nil_append] at he
      exact ⟨congrArg (x :: ·) he,by simp,List.forall_mem_cons.mpr ⟨h,h₂⟩⟩

/-- The middle work list at the unique cut consists of the initial
left configuration followed by the final right configuration. -/
theorem Route.cut (hd : 2 ≤ d) (hab : A < B) {t} (h : Route g xs t ys)
    (hs : Sound g xs) (hc : ∀ x ∈ ys, Clear A B T x) :
    ∃ u v, t = u ++ v ∧ Route g xs u (west B xs ++ east A ys) ∧
      Route g (west B xs ++ east A ys) v ys ∧
      (∀ z ∈ u, Between B T z.1) ∧ ∀ z ∈ v, Between 0 A z.1 := by
  obtain ⟨_,ht⟩ := h.backward hd clear_hered hs hc
  obtain ⟨u,v,zs,he,hu,hv,h₁,h₂⟩ := h.ordered hd hab hs ht
  have hz := hu.sound hs
  have hm := (divide hab hz (hv.backward hd clear_hered hz hc).1).1
  have hw : west B xs = west B zs :=
    hu.preserve hd right_hered (fun _ h => decide_eq_false (Nat.not_lt.mpr h.1)) hs h₁
  have hr : east A zs = east A ys :=
    hv.preserve hd left_hered (fun _ h => decide_eq_false (Nat.not_lt.mpr h)) hz h₂
  rw [← hw,hr] at hm
  refine ⟨u,v,he,?_,?_,h₁,fun z h => ⟨Nat.zero_le _,h₂ z h⟩⟩
  · rwa [← hm]
  · rwa [← hm]

end Divide



section Product

variable {A B T : ℕ}

abbrev Paths (g : ℕ) (xs ys : List (Item d)) := {t // Route g xs t ys}
def guardAt (n : ℕ) : List (Item d) := [.ob n n []]

theorem Route.output {t} (h : Route g xs t ys) (hs : Sound g xs) (hd : 2 ≤ d)
    (he : ∀ i ∈ ys, i.hi ≤ T) :
    ∀ z ∈ t, 1 ≤ z.1.result.hi ∧ z.1.result.lo < T ∧ z.1.result.lo ≤ z.1.result.hi := by
  induction h with
  | nil => simp
  | @cons xs ys z t hm hr ih =>
    have hm' := branch_mem hm
    have hs' := hs.advance hm'
    refine List.forall_mem_cons.mpr ⟨?_,ih hs' he⟩
    obtain ⟨hf,hE,hN⟩ := move_spec hm'
    have hw := (focus_spec hf).1
    have hv : .wd z.1.word ∈ xs := by rw [hw]; simp
    have hc : z.1.right ∈ xs := by rw [hw]; simp
    have ht := ((Route.cons hm hr).backward hd (left_hered (A := T)) hs he).1
    have ht' : z.1.right.hi ≤ T := ht _ hc
    have hh := hs.inv.lohi z.1.right hc
    have hp := (hs.inv.pos z.1.word (mem_words hv)).1
    have hn : z.1.word.s ≤ z.1.word.e := hs.inv.lohi _ hv
    obtain ⟨h₁,h₂,_⟩ := edge hd hs.1 hs.inv hf hE hN
    have hg := hs.inv.gap
    rw [hw] at hg
    have := (gap_win hg).2
    omega

structure SplitAt (g A B T : ℕ) (l r l' r' : List (Item d)) : Prop where
  gap : A + g < B
  bound : B ≤ T
  left : ∀ i ∈ l, Left A i
  right : ∀ i ∈ r, Right B T i
  left' : ∀ i ∈ l', Left A i
  right' : ∀ i ∈ r', Right B T i
  lne : l ≠ []
  rne : r' ≠ []
  done : ∀ i ∈ r', i.isUnf = false
  full : Sound g (l ++ r)
  west : Sound g (l ++ guardAt T)
  east : Sound g (guardAt 0 ++ r)

namespace SplitAt

variable (s : SplitAt g A B T l r l' r')
include s

private theorem lower : A < B := by have := s.gap; omega

private theorem right_border : Border g B T l [] :=
  ⟨fun i hi => lt_of_le_of_lt (Nat.add_le_add_right (s.left i hi) _) s.gap,by simp,by simp⟩

private theorem left_border : Border g 0 A [] r' :=
  ⟨by simp,fun i hi => lt_of_lt_of_le s.gap (s.right' i hi).1,s.done⟩

private theorem zero_border : Border (d := d) g B T (guardAt 0) [] := by
  refine ⟨?_,by simp,by simp⟩
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  change 0 + g < B
  have := s.gap
  omega

private theorem last_border : Border (d := d) g 0 A [] (guardAt T) := by
  refine ⟨by simp,?_,?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact lt_of_lt_of_le s.gap s.bound
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl

private theorem right_range (u : Paths g (guardAt 0 ++ r) (guardAt 0 ++ r')) (hd : 2 ≤ d) :
    ∀ z ∈ u.val, Between B T z.1 := by
  have he : ∀ i ∈ guardAt 0 ++ r', Clear 0 B T i := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · obtain rfl := List.mem_singleton.mp h
      exact .inl le_rfl
    · exact .inr (s.right' _ h)
  have hp := (u.property.backward hd clear_hered s.east he).2
  have ho := u.property.output s.east hd (T := T) (fun i hi =>
    (he i hi).elim (fun h => le_trans h (Nat.zero_le _)) And.right)
  intro z hz
  exact (hp z hz).resolve_left (fun h => Nat.not_lt.mpr h (ho z hz).1)

private theorem left_range (v : Paths g (l ++ guardAt T) (l' ++ guardAt T)) (hd : 2 ≤ d) :
    ∀ z ∈ v.val, Between 0 A z.1 := by
  have he : ∀ i ∈ l' ++ guardAt T, Clear A T T i := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact .inl (s.left' _ h)
    · obtain rfl := List.mem_singleton.mp h
      exact .inr ⟨le_rfl,le_rfl⟩
  have hp := (v.property.backward hd clear_hered s.west he).2
  have ho := v.property.output s.west hd (T := T) (fun i hi =>
    (he i hi).elim (fun h => le_trans h ((s.lower.le).trans s.bound)) And.right)
  intro z hz
  exact ⟨Nat.zero_le _,(hp z hz).resolve_right (fun h => Nat.not_le.mpr (ho z hz).2.1 h.1)⟩

private theorem central {t} (h : Route g (l ++ r) t (l' ++ r')) (hd : 2 ≤ d) :
    ∃ u v, t = u ++ v ∧ Route g (l ++ r) u (l ++ r') ∧ Route g (l ++ r') v (l' ++ r') ∧
      (∀ z ∈ u, Between B T z.1) ∧ ∀ z ∈ v, Between 0 A z.1 := by
  have hc : ∀ i ∈ l' ++ r', Clear A B T i := fun i hi =>
    (List.mem_append.mp hi).imp (s.left' _) (s.right' _)
  have hp := (h.sound s.full).inv
  have hw : Path.west B (l ++ r) = l := by
    rw [Path.west,List.filter_append,List.filter_eq_self.mpr,List.filter_eq_nil_iff.mpr,
      List.append_nil]
    · exact fun i hi => by simpa using (s.right i hi).1
    · exact fun i hi => decide_eq_true (lt_of_le_of_lt
        ((s.full.inv.lohi i (List.mem_append_left _ hi)).trans (s.left _ hi)) s.lower)
  have he : Path.east A (l' ++ r') = r' := by
    rw [Path.east,List.filter_append,List.filter_eq_nil_iff.mpr,List.filter_eq_self.mpr,
      List.nil_append]
    · exact fun i hi => decide_eq_true (lt_of_lt_of_le s.lower
        ((s.right' _ hi).1.trans (hp.lohi i (List.mem_append_right _ hi))))
    · exact fun i hi => by simpa using (show i.hi ≤ A from s.left' _ hi)
  have := h.cut hd s.lower s.full hc
  rwa [hw,he] at this

end SplitAt
end Product



section Recombine

variable {A B T : ℕ}

abbrev Pair (g T : ℕ) (l r l' r' : List (Item d)) :=
  Paths g (guardAt 0 ++ r) (guardAt 0 ++ r') × Paths g (l ++ guardAt T) (l' ++ guardAt T)

def combined (t : Pair g T l r l' r') :=
  t.1.val.map stamp ++ t.2.val.map stamp

namespace SplitAt
variable (s : SplitAt g A B T l r l' r')
include s

theorem isolate (hd : 2 ≤ d) (t : Paths g (l ++ r) (l' ++ r')) :
    ∃ p : Pair g T l r l' r', t.val.map stamp = combined p := by
  obtain ⟨u,v,he,hu,hv,h₁,h₂⟩ := s.central t.property hd
  have h : Sound g (l ++ r ++ []) := by simpa using s.full
  have h' : Sound g (guardAt 0 ++ r ++ []) := by simpa using s.east
  have hm := hu.sound s.full
  obtain ⟨u',hu'⟩ := branches_image (ys := r') hd s.right_border s.zero_border
    (fun _ => by simp [guardAt]) id h h' ⟨u,by simpa using hu,h₁⟩
  obtain ⟨v',hv'⟩ := branches_image (ys := l') hd s.left_border s.last_border
    id (fun _ => by simp [guardAt]) (xs := l) hm s.west ⟨v,hv,h₂⟩
  refine ⟨⟨⟨u'.val,by simpa using u'.property.1⟩,⟨v'.val,v'.property.1⟩⟩,?_⟩
  rw [he,List.map_append]
  exact congrArg₂ List.append hu' hv'

theorem join (hd : 2 ≤ d) (p : Pair g T l r l' r') :
    ∃ t : Paths g (l ++ r) (l' ++ r'), combined p = t.val.map stamp := by
  have h : Sound g (guardAt 0 ++ r ++ []) := by simpa using s.east
  have h' : Sound g (l ++ r ++ []) := by simpa using s.full
  obtain ⟨u,hu⟩ := branches_image (ys := r') hd s.zero_border s.right_border
    (fun _ => s.lne) id h h' ⟨p.1.val,by simpa using p.1.property,s.right_range p.1 hd⟩
  have hr : Route g (l ++ r) u.val (l ++ r') := by simpa using u.property.1
  obtain ⟨v,hv⟩ := branches_image (ys := l') hd s.last_border s.left_border
    id (fun _ => s.rne) (xs := l) s.west (hr.sound s.full) ⟨p.2.val,p.2.property,s.left_range p.2 hd⟩
  refine ⟨⟨_,hr.append v.property.1⟩,?_⟩
  change combined p = (u.val ++ v.val).map stamp
  rw [List.map_append]
  exact congrArg₂ List.append hu hv

private lemma combined_inj (hd : 2 ≤ d) :
    Function.Injective (combined (g := g) (T := T) (l := l) (r := r) (l' := l') (r' := r')) := by
  let keep := fun x : WWord d × List (Ev d) × Item d × Option (Item d) × Option (Item d) =>
    decide (B ≤ x.2.2.1.lo)
  have filter (p : Pair g T l r l' r') : (combined p).filter keep = p.1.val.map stamp := by
    rw [combined,List.filter_append,List.filter_eq_self.mpr,List.filter_eq_nil_iff.mpr,List.append_nil]
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      have hr := (s.left_range p.2 hd z hz).2
      have he : ∀ i ∈ l' ++ guardAt T, i.hi ≤ T := by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact le_trans (s.left' i hi) (s.lower.le.trans s.bound)
        · obtain rfl := List.mem_singleton.mp hi
          exact le_rfl
      have ho := (p.2.property.output s.west hd he z hz).2.2
      exact fun h => (Nat.not_le.mpr s.lower) (le_trans
        (show B ≤ z.1.result.lo from of_decide_eq_true h) (ho.trans hr))
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact decide_eq_true (s.right_range p.1 hd z hz).1
  intro p q he
  have hu := (filter p).symm.trans ((congrArg (List.filter keep) he).trans (filter q))
  unfold combined at he
  rw [hu] at he
  exact Prod.ext (Subtype.ext (p.1.property.unique q.1.property hu).1)
    (Subtype.ext (p.2.property.unique q.2.property (List.append_cancel_left he)).1)

/-- A completed path whose final configuration respects the cut splits
uniquely into two paths with new endpoint sentinels. The full sequence
of internal operations is the right path followed by the left one. -/
theorem factor (hd : 2 ≤ d) :
    ∃ e : Paths g (l ++ r) (l' ++ r') ≃ Pair g T l r l' r',
      ∀ t, t.val.map stamp = combined (e t) := by
  classical
  choose f hf using s.isolate hd
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (x.property.unique y.property (by rw [hf x,hf y,h])).1
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨t,he⟩ := s.join hd p
    exact ⟨t,s.combined_inj hd ((hf t).symm.trans he.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

end SplitAt
end Recombine



/-! ### D3 enumeration

The list before projecting away the recipe and branch positions is
duplicate-free. Absorbing iterations are represented by the empty
suffix of a path.
-/

section Enumeration

variable {n t : ℕ}

def enumerate (g : ℕ) : ℕ → List (Item d) → List (List (Choice d))
  | 0, _ => [[]]
  | n+1, xs => if unfinishedAny xs then
      (moves g xs).zipIdx.flatMap fun z => (enumerate g n z.1.work).map (z :: ·)
    else [[]]

theorem enumerate_nd (g n : ℕ) (xs : List (Item d)) : (enumerate g n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate]
    split
    · refine List.nodup_flatMap.mpr ⟨fun z _ => (ih z.1.work).map (by simp [Function.Injective]),?_⟩
      have hn : (moves g xs).zipIdx.Nodup := (event_nd g xs).of_map _
      refine hn.imp fun {x y} hxy z hx hy => ?_
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,he⟩ := List.mem_map.mp hy
      exact hxy (List.cons.inj he).1.symm
    · simp

private lemma moved (hm : u ∈ moves g xs) : unfinishedAny xs = true ∧ pot u.work < pot xs := by
  obtain ⟨he,hv,_⟩ := focus_spec (move_spec hm).1
  have hu : unfinishedAny xs = true :=
    List.any_eq_true.mpr ⟨.wd u.word,by rw [he]; simp,hv⟩
  have hw : u.work ∈ (moves g xs).map Move.work := List.mem_map_of_mem hm
  rw [exact_stages _ hu] at hw
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hw
  change o = some u.work at he
  exact ⟨hu,SC.Phi.N.lemmaT_pot_step (g := g) (he ▸ ho)⟩

theorem enumerate_iff (hn : pot xs ≤ n) {q : List (Choice d)} :
    q ∈ enumerate g n xs ↔ ∃ ys, Route g xs q ys ∧ unfinishedAny ys = false := by
  induction n generalizing xs q with
  | zero =>
    have hu : unfinishedAny xs = false := by
      by_contra! h
      have := pot_pos_of_unf (c := xs) (by simpa using h)
      omega
    simp only [enumerate,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨xs,.nil _,hu⟩
    · rintro ⟨ys,h,_⟩
      cases h with
      | nil => rfl
      | cons hm => exact (Bool.noConfusion (hu.symm.trans (moved (branch_mem hm)).1))
  | succ n ih =>
    rw [enumerate]
    split
    · rename_i hu
      constructor
      · intro h
        obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        have := (moved (branch_mem hz)).2
        obtain ⟨ys,hp,he⟩ := (ih (xs := z.1.work) (by omega)).mp hq
        exact ⟨ys,.cons hz hp,he⟩
      · rintro ⟨ys,h,he⟩
        cases h with
        | nil => rw [hu] at he; contradiction
        | @cons _ _ z q hz hq =>
          have := (moved (branch_mem hz)).2
          exact List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr
            ⟨q,(ih (xs := z.1.work) (by omega)).mpr ⟨_,hq,he⟩,rfl⟩⟩
    · rename_i hu
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨_,.nil _,by simpa using hu⟩
      · rintro ⟨ys,h,_⟩
        cases h with
        | nil => rfl
        | cons hm => exact (hu (moved (branch_mem hm)).1).elim

def perform (g : ℕ) (P : Finset ℕ) (a : Replay d t) (q : List (Choice d)) :=
  q.foldl (fun r z => advance g P r z.1 z.2) a

theorem Route.work {a : Replay d t} {q : List (Choice d)} (h : Route g a.work q ys)
    (P : Finset ℕ) : (perform g P a q).work = ys := by
  induction q generalizing a with
  | nil => cases h; rfl
  | cons z q ih =>
    cases h with
    | cons _ ht => exact ih (a := advance g P a z.1 z.2) ht

theorem perform_steps (g : ℕ) (P : Finset ℕ) (a : Replay d t) (q : List (Choice d)) :
    (perform g P a q).steps = a.steps ++
      q.map (fun z => z.1.record g (insert 0 (insert t P)) z.2) := by
  induction q generalizing a with
  | nil => simp [perform]
  | cons z q ih =>
    change (perform g P (advance g P a z.1 z.2) q).steps = _
    rw [ih]
    simp [advance]

variable (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)

private theorem layers (n : ℕ) (l : List (Replay d x.t)) :
    (fun ys : List (Replay d x.t) => ys.flatMap (reduce L x P))^[n] l =
      l.flatMap fun a => (enumerate L.block.g n a.work).map (perform L.block.g P a) := by
  induction n generalizing l with
  | zero =>
    simp only [Function.iterate_zero_apply,enumerate,List.map_singleton,perform,List.foldl_nil]
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,List.flatMap_assoc]
    apply congrArg (fun f => l.flatMap f)
    funext a
    simp only [reduce,enumerate]
    split
    · simp only [List.flatMap_map,List.map_flatMap,List.map_map]
      rfl
    · rename_i h
      have h' : enumerate L.block.g n a.work = [[]] := by
        cases n <;> simp [enumerate,h]
      simp [h',perform]

abbrev Index (d t : ℕ) := Recipe d t × List (Choice d)

def indices : List (Index d x.t) :=
  (Recipe.all d x.t).flatMap fun s =>
    (enumerate L.block.g (rounds L p x P) (start L p x P s.src).work).map (s,·)

def replayAt (i : Index d x.t) : Replay d x.t :=
  perform L.block.g P (start L p x P i.1.src) i.2

theorem indices_nd : (indices L p x P).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun s _ => (enumerate_nd _ _ _).map (by simp [Function.Injective]),?_⟩
  refine (Recipe.nd d x.t).imp fun {s s'} h z hz hz' => ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨_,_,he⟩ := List.mem_map.mp hz'
  exact h (Prod.mk.inj he).1.symm

theorem mem_indices {i : Index d x.t} :
    i ∈ indices L p x P ↔ i.1.Valid ∧
      ∃ ys, Route L.block.g (start L p x P i.1.src).work i.2 ys ∧ unfinishedAny ys = false := by
  rcases i with ⟨s,q⟩
  constructor
  · intro h
    obtain ⟨s',hs,he⟩ := List.mem_flatMap.mp h
    obtain ⟨q',hq,he⟩ := List.mem_map.mp he
    cases he
    have hv := Recipe.mem_all.mp hs
    exact ⟨hv,(enumerate_iff (initial_bound L p x P hv.mem)).mp hq⟩
  · rintro ⟨hv,h⟩
    exact List.mem_flatMap.mpr ⟨s,Recipe.mem_all.mpr hv,
      List.mem_map.mpr ⟨q,(enumerate_iff (initial_bound L p x P hv.mem)).mpr h,rfl⟩⟩

theorem finals_eq : finals L p x P = (indices L p x P).map (replayAt L p x P) := by
  rw [finals,layers,indices,original,← Recipe.all_map]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map]
  rfl

end Enumeration



section Extract

variable {A B C D T : ℕ} {m m' : List (Item d)}

abbrev Stamp (d : ℕ) :=
  WWord d × List (Ev d) × Item d × Option (Item d) × Option (Item d)

def internal (B C : ℕ) (s : Stamp d) : Bool := D4.inside (B,C) s.1.s

private lemma origins {t : List (Choice d)} (hd : 2 ≤ d) (h : Route g xs t ys)
    (hs : Sound g xs) : ∀ z ∈ t, z.1.result.lo ≤ z.1.word.s ∧ z.1.word.s ≤ z.1.result.hi := by
  induction h with
  | nil => simp
  | @cons xs ys z t hm _ ih =>
    have hm' := branch_mem hm
    obtain ⟨hf,hE,hN⟩ := move_spec hm'
    have hv : z.1.word.s ≤ z.1.word.e :=
      hs.inv.lohi (.wd z.1.word) (by rw [(focus_spec hf).1]; simp)
    obtain ⟨hl,hr,_⟩ := edge hd hs.1 hs.inv hf hE hN
    exact List.forall_mem_cons.mpr ⟨⟨hl,hv.trans hr⟩,ih (hs.advance hm')⟩

/-- Remove or insert one bounded free segment. The equivalence retains
the joined neighbours and the complete chronological order of both
projections. The two cuts may have different amounts of slack. -/
theorem extract (hd : 2 ≤ d)
    (s₁ : SplitAt g A B T l (m ++ r) l' (m' ++ r'))
    (s₂ : SplitAt g C D T (guardAt 0 ++ m) r (guardAt 0 ++ m') r')
    (s₃ : SplitAt g A D T l r l' r') :
    ∃ e : Paths g (l ++ (m ++ r)) (l' ++ (m' ++ r')) ≃
        Paths g (l ++ r) (l' ++ r') ×
          Paths g (guardAt 0 ++ m ++ guardAt T) (guardAt 0 ++ m' ++ guardAt T),
      ∀ t, (t.val.map stamp).filter (internal B C) = (e t).2.val.map stamp ∧
        (t.val.map stamp).filter (fun z => !(internal B C z)) = (e t).1.val.map stamp := by
  obtain ⟨e₁,h₁⟩ := s₁.factor hd
  obtain ⟨e₂,h₂⟩ := s₂.factor hd
  obtain ⟨e₃,h₃⟩ := s₃.factor hd
  let e := e₁.trans ((Equiv.prodCongr e₂ (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr e₃.symm (Equiv.refl _))))))
  refine ⟨e,fun t => ?_⟩
  let u := (e₂ (e₁ t).1).1
  let v := (e₂ (e₁ t).1).2
  let w := (e₁ t).2
  have hs : (e₁ t).1.val.map stamp = u.val.map stamp ++ v.val.map stamp := h₂ (e₁ t).1
  have he : t.val.map stamp = (u.val.map stamp ++ v.val.map stamp) ++ w.val.map stamp := by
    rw [h₁,combined,hs]
  have hf : (e t).1.val.map stamp = u.val.map stamp ++ w.val.map stamp := by
    change (e₃.symm (u,w)).val.map stamp = _
    rw [h₃,Equiv.apply_symm_apply]; rfl
  have hu : ∀ z ∈ u.val.map stamp, internal B C z = false := by
    intro z hz
    obtain ⟨z,hz₀,rfl⟩ := List.mem_map.mp hz
    have hl := (s₂.right_range u hd z hz₀).1
    have ho := (origins hd u.property s₂.east z hz₀).1
    have := s₂.gap
    change decide (B ≤ z.1.word.s ∧ z.1.word.s ≤ C) = false
    exact decide_eq_false (by omega)
  have hw : ∀ z ∈ w.val.map stamp, internal B C z = false := by
    intro z hz
    obtain ⟨z,hz₀,rfl⟩ := List.mem_map.mp hz
    have hr := (s₁.left_range w hd z hz₀).2
    have ho := (origins hd w.property s₁.west z hz₀).2
    have := s₁.gap
    change decide (B ≤ z.1.word.s ∧ z.1.word.s ≤ C) = false
    exact decide_eq_false (by omega)
  have hv : ∀ z ∈ v.val.map stamp, internal B C z = true := by
    intro z hz
    have hm : z ∈ (e₁ t).1.val.map stamp := by
      rw [hs]; exact List.mem_append_right _ hz
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp hm
    have hlow := (s₁.right_range (e₁ t).1 hd i hi).1.trans
      (origins hd (e₁ t).1.property s₁.east i hi).1
    have hlow' : B ≤ z.1.s := by rw [← ei]; exact hlow
    obtain ⟨j,hj,ej⟩ := List.mem_map.mp hz
    have hup := (origins hd v.property s₂.west j hj).2.trans (s₂.left_range v hd j hj).2
    have hup' : z.1.s ≤ C := by rw [← ej]; exact hup
    exact decide_eq_true ⟨hlow',hup'⟩
  have drop {xs : List (Stamp d)} {p : Stamp d → Bool} (h : ∀ i ∈ xs, p i = false) :
      xs.filter p = [] := List.filter_eq_nil_iff.mpr fun i hi => by simp [h i hi]
  rw [he,hf]
  simp only [List.filter_append,drop hu,drop hw,List.filter_eq_self.mpr hv,
    List.filter_eq_self.mpr (show ∀ z ∈ u.val.map stamp, (!internal B C z) = true from
      fun z hz => by simp [hu z hz]),
    List.filter_eq_self.mpr (show ∀ z ∈ w.val.map stamp, (!internal B C z) = true from
      fun z hz => by simp [hw z hz]),
    drop (show ∀ z ∈ v.val.map stamp, (!internal B C z) = false from
      fun z hz => by simp [hv z hz]),List.nil_append,List.append_nil]
  exact ⟨rfl,trivial⟩

end Extract



section Initialized

variable {A B C D T c₁ : ℕ} {m m' : List (Item d)}

private theorem gaps : ∀ {ys : List (Item d)},
    ys.Pairwise (fun i j => i.hi + g < j.lo) → GapRule g ys
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h =>
    ⟨(List.pairwise_cons.mp h).1 _ List.mem_cons_self,gaps (List.pairwise_cons.mp h).2⟩

private theorem clean_end (hn : l ≠ []) (hn' : r ≠ [])
    (h : InitOK g c₁ (l ++ r)) :
    (∃ a b, l.head? = some (.ob a b [])) ∧ (∃ a b, r.getLast? = some (.ob a b [])) := by
  constructor
  · have hh := h.1
    cases l with
    | nil => contradiction
    | cons => exact hh
  · have hh := h.2.1
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hn')
    rw [hp] at hh ⊢
    simpa using hh

private theorem guarded (hg : 2 ≤ g)
    (hl : l ≠ []) (hr : r ≠ []) (h : InitOK g c₁ (l ++ r))
    (hp : ∀ x ∈ l, x.hi + g < T) (hq : ∀ x ∈ r, g < x.lo) :
    InitOK g c₁ (l ++ guardAt T) ∧ InitOK g c₁ (guardAt 0 ++ r) := by
  have hs : Sound g (l ++ r) := ⟨hg,c₁,_,h,.refl⟩
  obtain ⟨hh,he⟩ := clean_end hl hr h
  obtain ⟨gl,gr,_⟩ := List.pairwise_append.mp (separated hs.inv.gap hs.inv.lohi)
  have gt (k : ℕ) : (guardAt (d := d) k).Pairwise (fun i j => i.hi + g < j.lo) := by
    simp [guardAt]
  have hv (k : ℕ) (i : Item d) (hi : i ∈ guardAt k) : InitItem c₁ i := by
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨le_rfl,rfl⟩
  constructor
  · refine ⟨?_,⟨T,T,by simp [guardAt]⟩,gaps (List.pairwise_append.mpr ⟨gl,gt T,?_⟩),?_⟩
    · cases l with
      | nil => contradiction
      | cons => exact hh
    · intro i hi j hj
      obtain rfl := List.mem_singleton.mp hj
      exact hp _ hi
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun h' => h.2.2.2 _ (List.mem_append_left _ h')) (hv T _)
  · refine ⟨⟨0,0,rfl⟩,?_,gaps (List.pairwise_append.mpr ⟨gt 0,gr,?_⟩),?_⟩
    · obtain ⟨a,b,he⟩ := he
      obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp he
      exact ⟨a,b,by rw [hp]; simp⟩
    · intro i hi j hj
      obtain rfl := List.mem_singleton.mp hi
      change 0 + g < _
      rw [zero_add]
      exact hq _ hj
    · intro i hi
      exact (List.mem_append.mp hi).elim (hv 0 _)
        (fun h' => h.2.2.2 _ (List.mem_append_right _ h'))

theorem split_initialized (hg : 2 ≤ g)
    (hl : l ≠ []) (hr : r ≠ []) (hr' : r' ≠ []) (h : InitOK g c₁ (l ++ r))
    (hab : A + g < B) (ht : B ≤ T)
    (h₁ : ∀ x ∈ l, Left A x) (h₂ : ∀ x ∈ r, Right B T x)
    (h₃ : ∀ x ∈ l', Left A x) (h₄ : ∀ x ∈ r', Right B T x)
    (hd : ∀ x ∈ r', x.isUnf = false) : SplitAt g A B T l r l' r' := by
  have he := guarded (T := T) hg hl hr h
    (fun x hx => lt_of_le_of_lt (Nat.add_le_add_right (h₁ _ hx) _) (hab.trans_le ht))
    (fun x hx => lt_of_lt_of_le (show g < B by omega) (h₂ _ hx).1)
  exact ⟨hab,ht,h₁,h₂,h₃,h₄,hl,hr',hd,⟨hg,_,_,h,.refl⟩,⟨hg,_,_,he.1,.refl⟩,
    ⟨hg,_,_,he.2,.refl⟩⟩

/-- Starting from a single initialized list, all auxiliary sentinels
in the two-cut factorization can be installed without new assumptions
about reachability or gap tests. -/
theorem extract_init (hd : 2 ≤ d) (hg : 2 ≤ g) (h : InitOK g c₁ (l ++ (m ++ r)))
    (hl : l ≠ []) (hr : r ≠ []) (hr' : r' ≠ [])
    (hab : A + g < B) (hbc : B ≤ C) (hcd : C + g < D) (ht : D ≤ T)
    (h₁ : ∀ x ∈ l, Left A x) (h₂ : ∀ x ∈ r, Right D T x)
    (h₃ : ∀ x ∈ l', Left A x) (h₄ : ∀ x ∈ r', Right D T x)
    (hm : ∀ x ∈ m, Right B C x) (hm' : ∀ x ∈ m', Right B C x)
    (hu : ∀ x ∈ m' ++ r', x.isUnf = false) :
    ∃ e : Paths g (l ++ (m ++ r)) (l' ++ (m' ++ r')) ≃
        Paths g (l ++ r) (l' ++ r') ×
          Paths g (guardAt 0 ++ m ++ guardAt T) (guardAt 0 ++ m' ++ guardAt T),
      ∀ t, (t.val.map stamp).filter (internal B C) = (e t).2.val.map stamp ∧
        (t.val.map stamp).filter (fun z => !(internal B C z)) = (e t).1.val.map stamp := by
  have hr₀ : m ++ r ≠ [] := by simp [hr]
  have hr₁ : m' ++ r' ≠ [] := by simp [hr']
  have right {ys zs : List (Item d)} (hy : ∀ i ∈ ys, Right B C i)
      (hz : ∀ i ∈ zs, Right D T i) : ∀ i ∈ ys ++ zs, Right B T i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact ⟨(hy i hi).1,(hy i hi).2.trans (by omega)⟩
    · exact ⟨le_trans (by omega : B ≤ D) (hz i hi).1,(hz i hi).2⟩
  have left {ys : List (Item d)} (hy : ∀ i ∈ ys, Right B C i) :
      ∀ i ∈ guardAt 0 ++ ys, Left C i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain rfl := List.mem_singleton.mp hi
      exact Nat.zero_le _
    · exact (hy _ hi).2
  have hu' : ∀ x ∈ r', x.isUnf = false := fun _ hx => hu _ (List.mem_append_right _ hx)
  have hguard := (guarded (T := T) hg hl hr₀ h
    (fun x hx => lt_of_le_of_lt (Nat.add_le_add_right (h₁ _ hx) _) (by omega))
    (fun x hx => lt_of_lt_of_le (show g < B by omega) (right hm h₂ _ hx).1)).2
  have hrest : InitOK g c₁ (l ++ r) := by
    obtain ⟨hh,he⟩ := clean_end hl hr₀ h
    have hlast : ∃ a b, r.getLast? = some (.ob a b []) :=
      (clean_end (l := l ++ m) (r := r) (by simp [hl]) hr (by rw [List.append_assoc]; exact h)).2
    have hs : Sound g (l ++ (m ++ r)) := ⟨hg,_,_,h,.refl⟩
    have hp := separated hs.inv.gap hs.inv.lohi
    have hsub : (l ++ r).Sublist (l ++ (m ++ r)) :=
      (List.sublist_append_right m r).append_left _
    refine ⟨?_,?_,gaps (hp.sublist hsub),fun i hi => h.2.2.2 i (hsub.subset hi)⟩
    · cases l with
      | nil => contradiction
      | cons => exact hh
    · obtain ⟨a,b,he⟩ := hlast
      obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp he
      exact ⟨a,b,by rw [hp]; simp⟩
  exact extract hd
    (split_initialized hg hl hr₀ hr₁ h hab (by omega) h₁ (right hm h₂) h₃ (right hm' h₄) hu)
    (split_initialized hg (by simp [guardAt]) hr hr' hguard hcd ht (left hm) h₂ (left hm') h₄ hu')
    (split_initialized hg hl hr hr' hrest (by omega) ht h₁ h₂ h₃ h₄ hu')

end Initialized

end CritFPTAS.CA1V2J.P21.Path
end
