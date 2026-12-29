import CritFPTAS.CA1V2_P22K_TransitHistI

/-! Transport of a single grouped D3 route, in both directions. The common
coordinate system uses a nonnegative translation on each side. Unjoined
neighbors outside the buffered span may change. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
open private P4.Has P4.region P4.eaten P4.window P4.new_list from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
open private P7.core_gaps from CritFPTAS.CA1V2_P7_Frontier
open private A22.Back.enabled_step from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order
open private A22.Back.word_after A22.Back.paid_after A22.Back.sites A22.Back.sites_iff
  from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus
open private A22.Back.tracked A22.Back.first_reachable from CritFPTAS.CA1V2_P22K_A2_2b2_cx
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t g k K T lo hi : ℕ} {P Q : Finset ℕ} {z : D2.Span}
  {a b : CA2.Replay d t} {u v : D3.Move d}

namespace Single

structure Half (K T : ℕ) (a b : CA2.Replay d t) : Prop where
  free : ∀ w, Item.wd w ∈ a.work → ∃ w', Item.wd w' ∈ b.work ∧ shW K w = shW T w'
  wall : ∀ n, Paid a n → ∃ n', Paid b n' ∧ n + K = n' + T
  att : ∀ r, r ∈ attached a.work → ∃ r' ∈ attached b.work, shR K r = shR T r'

def Both (K T : ℕ) (a b : CA2.Replay d t) := Half K T a b ∧ Half T K b a

private theorem both_iff : Both k 0 a b ↔ ItemMatch k a b := by
  unfold Both ItemMatch
  constructor
  · rintro ⟨h,f⟩
    refine ⟨fun w => ⟨fun hw => ?_,?_⟩,fun n => ⟨fun hn => ?_,?_⟩,fun r => ⟨fun hr => ?_,?_⟩⟩
    · obtain ⟨v,hv,he⟩ := f.free _ hw
      exact ⟨_,hv,he.symm.trans (shW_zero _)⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu,he⟩ := h.free _ hv
      rwa [he,shW_zero]
    · obtain ⟨i,hi,he⟩ := f.wall _ hn
      exact ⟨_,hi,he.symm⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,he⟩ := h.wall _ hi
      exact he.symm ▸ hj
    · obtain ⟨s,hs,he⟩ := f.att _ hr
      exact ⟨_,hs,he.symm.trans (shR_zero _)⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨p,hp,he⟩ := h.att _ hs
      rwa [he,shR_zero]
  · rintro ⟨h,f,e⟩
    refine ⟨⟨fun w hw => ⟨_,(h _).mpr ⟨w,hw,rfl⟩,(shW_zero _).symm⟩,
      fun n hn => ⟨_,(f _).mpr ⟨n,hn,rfl⟩,rfl⟩,
      fun r hr => ⟨_,(e _).mpr ⟨r,hr,rfl⟩,(shR_zero _).symm⟩⟩,⟨?_,?_,?_⟩⟩
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := (h _).mp hw
      exact ⟨_,hv,shW_zero _⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := (f _).mp hn
      exact ⟨_,hi,rfl⟩
    · intro r hr
      obtain ⟨s,hs,rfl⟩ := (e _).mp hr
      exact ⟨_,hs,shR_zero _⟩

def Border (g t K T lo hi : ℕ) (P Q : Finset ℕ) :=
  ∀ n, n ∈ P → n ≤ t → lo ≤ n + K + g → n + K ≤ hi + g →
    ∃ n' ∈ Q, n + K = n' + T

structure Scope (g t K T lo hi : ℕ) (P Q : Finset ℕ) : Prop where
  source : hi ≤ t + K
  target : hi ≤ t + T
  fwd : Border g t K T lo hi P Q
  bwd : Border g t T K lo hi Q P

private theorem Scope.swap (h : Scope g t K T lo hi P Q) : Scope g t T K lo hi Q P :=
  ⟨h.target,h.source,h.bwd,h.fwd⟩

private theorem scope (h : Chart g t k z P Q) : Scope g t k 0 (z.1+k) (z.2+k) P Q := by
  have hi := h.room.interior
  have hb := h.room.bound
  refine ⟨by omega,by omega,?_,?_⟩
  · intro n hn ht hl hr
    exact ⟨_,(h.pins n (by omega) (by omega)).mp hn,rfl⟩
  · intro n hn ht hl hr
    have he : n-k+k = n := by omega
    refine ⟨n-k,(h.pins _ (by omega) (by omega)).mpr ?_,by omega⟩
    rwa [he]

private theorem word_info {w w' : WWord d} (h : shW K w = shW T w') :
    w.s + K = w'.s + T ∧ w.e + K = w'.e + T ∧ w.st.unfinished = w'.st.unfinished := by
  have hs := congrArg (fun y : WWord d => y.s) h
  have he := congrArg (fun y : WWord d => y.e) h
  have hm := congrArg (fun y : WWord d => y.st.unfinished) h
  exact ⟨hs,he,by simpa using hm⟩

private theorem Half.mark (h : Half K T a b) (ha : Good g P a)
    (hp : Border g t K T lo hi P Q) {n : ℕ} (hn : Mark P a n)
    (hl : lo ≤ n + K + g) (hr : n + K ≤ hi + g) :
    ∃ n', Mark Q b n' ∧ n + K = n' + T := by
  have hb : n ≤ t := by
    obtain ⟨y,hy,hh⟩ := ha.mark hn
    exact (mem_Icc.mp hh).2.trans (ha.bound _ hy)
  rcases hn with (hn|hn)|⟨w,hw,hn⟩
  · obtain ⟨m,hm,e⟩ := hp _ hn hb hl hr
    exact ⟨_,.inl (.inl hm),e⟩
  · obtain ⟨m,hm,e⟩ := h.wall _ hn
    exact ⟨_,.inl (.inr hm),e⟩
  · obtain ⟨w',hw',e⟩ := h.free _ hw
    have := word_info e
    rw [mem_Icc] at hn
    exact ⟨n+K-T,.inr ⟨_,hw',mem_Icc.mpr (by omega)⟩,by omega⟩

private theorem face_at (h : Both K T a b) (ha : Good g P a) (hb : Good g Q b)
    {n m : ℕ} {i j : Item d} (hi : i ∈ a.work) (hj : j ∈ b.work)
    (hn : n ∈ Icc i.lo i.hi) (hm : m ∈ Icc j.lo j.hi) (e : n+K = m+T) :
    face (shI K i) = face (shI T j) := by
  cases i with
  | wd w =>
    obtain ⟨w',hw',eq⟩ := h.1.free _ hi
    have := word_info eq
    change n ∈ Icc w.s w.e at hn
    rw [mem_Icc] at hn
    have eq' := hb.point hw' hj (show m ∈ Icc w'.s w'.e from mem_Icc.mpr (by omega)) hm
    rw [← eq',shI,shI,eq]
  | ob =>
    cases j with
    | ob => rfl
    | wd w =>
      obtain ⟨w',hw',eq⟩ := h.2.free _ hj
      have := word_info eq
      change m ∈ Icc w.s w.e at hm
      rw [mem_Icc] at hm
      cases ha.point hi hw' hn (show n ∈ Icc w'.s w'.e from mem_Icc.mpr (by omega))

private theorem Half.unfinished (h : Half K T a b) (hu : unfinishedAny a.work = true) :
    unfinishedAny b.work = true := by
  obtain ⟨i,hi,hu⟩ := List.any_eq_true.mp hu
  cases i with
  | ob => contradiction
  | wd w =>
    obtain ⟨w',hw',eq⟩ := h.free _ hi
    exact List.any_eq_true.mpr ⟨.wd w',hw',(word_info eq).2.2.symm.trans hu⟩

private theorem focus_word (h : Both K T a b) {l r l' r' : Item d} {w w' : WWord d}
    (ha : Focused g P a l w r) (hb : Focused g Q b l' w' r') : shW K w = shW T w' := by
  obtain ⟨v,hv,e⟩ := h.1.free _ ha.word
  obtain ⟨v',hv',e'⟩ := h.2.free _ hb.word
  obtain ⟨hs,_,hu⟩ := word_info e
  obtain ⟨hs',_,hu'⟩ := word_info e'
  rcases hb.last _ hv (hu.symm.trans ha.unf) with rfl|hlt
  · exact e
  rcases ha.last _ hv' (hu'.symm.trans hb.unf) with rfl|hlt'
  · exact e'.symm
  · omega

private theorem shifted_pos (K : ℕ) {w : WWord d} (h : w.StPos) : (shW K w).StPos := by
  have inj : Function.Injective (shS (d := d) K) := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp [shS]
  unfold WWord.StPos at *
  cases e : w.st <;> simpa [shSt,e,inj.eq_iff] using h

private theorem shifted_win (K : ℕ) {l r : Item d} {w : WWord d} (h : P3.Coordinates.Window g l w r) :
    P3.Coordinates.Window g (shI K l) (shW K w) (shI K r) := by
  obtain ⟨hg,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨hg,?_,?_,?_,?_,?_,shifted_pos K h₆⟩ <;> simp only [shI_hi,shI_lo,shW_s,shW_e] <;> omega

private theorem shifted_nw (K : ℕ) (ha : Good g P a) (hm : u ∈ D3.moves g a.work) :
    nw g (shI K u.left) (shW K u.word) (shI K u.right) u.events = some (shI K u.result) := by
  obtain ⟨hf,_,hy⟩ := P21.Path.move_spec hm
  have hw := win ha.sound.1 ha.inv hf
  have hg := hw.g2
  have hl := hw.left
  have hr := hw.right
  rw [nw_sh K _ _ _ _ _ (by omega) (by omega) hw.pos (by omega),hy,Option.map_some]

private theorem shifted_menu (hd : 2 ≤ d) (ha : Good g P a) (hm : u ∈ D3.moves g a.work)
    {w : WWord d} {l r : Item d} (hw : shW K u.word = shW T w)
    (hl : l.hi+T = u.left.hi+K ∨ (jLE u.events = false ∧ l.hi+T+g < u.result.lo+K))
    (hr : r.lo+T = u.right.lo+K ∨ (jRE u.events = false ∧ u.result.hi+K+g < r.lo+T)) :
    u.events ∈ coreEvs g l w r := by
  obtain ⟨hf,he,_⟩ := P21.Path.move_spec hm
  let l' := if l.hi+T = u.left.hi+K then shI K u.left else shI T l
  let r' := if r.lo+T = u.right.lo+K then shI K u.right else shI T r
  have ll : (shI T l).hi = l'.hi := by unfold l'; split <;> simp_all only [shI_hi]
  have rr : (shI T r).lo = r'.lo := by unfold r'; split <;> simp_all only [shI_lo]
  have room : P3.Cut.Room g (shI K u.left) (shI K u.right) l' r' (shI K u.result)
      (jLE u.events) (jRE u.events) := by
    constructor
    · unfold l'
      split
      · exact .inl rfl
      · right; rw [shI_hi,shI_lo]; exact hl.resolve_left (by assumption)
    · unfold r'
      split
      · exact .inl rfl
      · right; rw [shI_hi,shI_lo]; exact hr.resolve_left (by assumption)
  rw [← core_shifted T,← hw,P7.core_gaps g ll rr]
  exact change_neighbor hd (shifted_win K (win ha.sound.1 ha.inv hf))
    (by rw [core_shifted]; exact he) (shifted_nw K ha hm) room

structure AlignedMove (K T : ℕ) (u v : D3.Move d) : Prop where
  word : shW K u.word = shW T v.word
  events : u.events = v.events
  left : jLE u.events = true → A22.Back.Matches Item.hi (shI K u.left) (shI T v.left)
  right : jRE u.events = true → A22.Back.Matches Item.lo (shI K u.right) (shI T v.right)

private theorem move (hd : 2 ≤ d) (ha : Good g P a) (hb : Good g Q b)
    (h : Both K T a b) (hs : Scope g t K T lo hi P Q) (hm : u ∈ D3.moves g a.work)
    (hlow : lo ≤ u.hull.1+K) (hhigh : u.hull.2+K ≤ hi)
    {pre post : List (Item d)} {l r : Item d} {w : WWord d}
    (hf : focus b.work = some (pre,l,w,r,post)) :
    ∃ z' ∈ (D3.moves g b.work).zipIdx, AlignedMove K T u z'.1 := by
  obtain ⟨hf₀,he,hy⟩ := P21.Path.move_spec hm
  have h₀ := ha.focused hf₀
  have h₁ := hb.focused hf
  have hw := focus_word h h₀ h₁
  obtain ⟨hsw,hew,_⟩ := word_info hw
  have h₂ := swept_span hd ha.sound.1 ha.inv hm
  obtain ⟨_,_,hel,her⟩ := edge hd ha.sound.1 ha.inv hf₀ he hy
  have g₁ := h₁.gapL
  have g₂ := h₁.gapR
  have f₁ := h₀.gapL
  have f₂ := h₀.gapR
  have ha₁ := ha.inv.lohi _ h₀.left
  have ha₂ := ha.inv.lohi _ h₀.right
  have ho : u.word.s ≤ u.word.e := ha.inv.lohi _ h₀.word
  have hhit : u.hull.1 ≤ u.word.s ∧ u.word.s ≤ u.hull.2 := h₂.hit
  have hword : u.word.e ≤ u.hull.2 := (h₂.within _ (by simp [P4.eaten])).2
  have leq : l.hi+T = u.left.hi+K ∨
      (u.left.hi+K+g < u.hull.1+K ∧ l.hi+T+g < u.hull.1+K) := by
    have left : lo ≤ u.left.hi+K+g → u.left.hi+K ≤ l.hi+T := by
      intro e
      obtain ⟨n,hn,eq⟩ := h.1.mark ha hs.fwd (ha.edges h₀.left).2 e (by omega)
      have := h₁.closestL _ hn (by omega)
      omega
    have right : lo ≤ l.hi+T+g → l.hi+T ≤ u.left.hi+K := by
      intro e
      obtain ⟨n,hn,eq⟩ := h.2.mark hb hs.bwd (hb.edges h₁.left).2 e (by omega)
      have := h₀.closestL _ hn (by omega)
      omega
    omega
  have req : r.lo+T = u.right.lo+K ∨
      (u.hull.2+K+g < u.right.lo+K ∧ u.hull.2+K+g < r.lo+T) := by
    have left : u.right.lo+K ≤ hi+g → r.lo+T ≤ u.right.lo+K := by
      intro e
      obtain ⟨n,hn,eq⟩ := h.1.mark ha hs.fwd (ha.edges h₀.right).1 (by omega) e
      have := h₁.closestR _ hn (by omega)
      omega
    have right : r.lo+T ≤ hi+g → u.right.lo+K ≤ r.lo+T := by
      intro e
      obtain ⟨n,hn,eq⟩ := h.2.mark hb hs.bwd (hb.edges h₁.right).1 (by omega) e
      have := h₀.closestR _ hn (by omega)
      omega
    omega
  have left (hj : jLE u.events = true) : A22.Back.Matches Item.hi (shI K u.left) (shI T l) := by
    have ie : u.hull.1 ≤ u.left.hi := by
      unfold D3.Move.hull
      simp only [hj,Bool.true_and,hel hj]
      split <;> first | exact le_rfl | exact ha₁
    have eq : u.left.hi+K = l.hi+T := by omega
    exact ⟨by rw [shI_hi,shI_hi,eq],face_at h ha hb h₀.left h₁.left
      (mem_Icc.mpr ⟨ha₁,le_rfl⟩) (mem_Icc.mpr ⟨hb.inv.lohi _ h₁.left,le_rfl⟩) eq⟩
  have right (hj : jRE u.events = true) : A22.Back.Matches Item.lo (shI K u.right) (shI T r) := by
    have ie : u.right.lo ≤ u.hull.2 := by
      unfold D3.Move.hull
      simp only [hj,Bool.true_and,her hj]
      split <;> first | exact le_rfl | exact ha₂
    have eq : u.right.lo+K = r.lo+T := by omega
    exact ⟨by rw [shI_lo,shI_lo,eq],face_at h ha hb h₀.right h₁.right
      (mem_Icc.mpr ⟨le_rfl,ha₂⟩) (mem_Icc.mpr ⟨le_rfl,hb.inv.lohi _ h₁.right⟩) eq⟩
  have he' : Enabled g b.work (w.s,u.events) := by
    refine ⟨pre,l,w,r,post,hf,rfl,shifted_menu hd ha hm hw ?_ ?_⟩
    · by_cases hj : jLE u.events = true
      · left; simpa only [shI_hi] using (left hj).1.symm
      have e : u.hull.1 = u.result.lo := by simp [D3.Move.hull,hj]
      exact leq.imp_right fun hh => ⟨Bool.eq_false_iff.mpr hj,by omega⟩
    · by_cases hj : jRE u.events = true
      · left; simpa only [shI_lo] using (right hj).1.symm
      have e : u.hull.2 = u.result.hi := by simp [D3.Move.hull,hj]
      exact req.imp_right fun hh => ⟨Bool.eq_false_iff.mpr hj,by omega⟩
  obtain ⟨z',hz',hkey⟩ := A22.Back.enabled_step hb.sound he'
  obtain ⟨_,el,ew,er,_⟩ := (by
    simpa only [Prod.mk.injEq] using Option.some.inj
      ((P21.Path.move_spec (branch_mem hz')).1.symm.trans hf) :
    z'.1.pre = pre ∧ z'.1.left = l ∧ z'.1.word = w ∧ z'.1.right = r ∧ z'.1.post = post)
  refine ⟨z',hz',?_,(Prod.mk.inj hkey).2.symm,by rw [el]; exact left,by rw [er]; exact right⟩
  rwa [ew]

def Added (k : ℕ) (u : D3.Move d) (rs : List (SC.Phi.Rec d)) :=
  attOf (shI k u.result) = (if jLE u.events then attOf (shI k u.left) else []) ++ rs ++
    (if jRE u.events then attOf (shI k u.right) else [])

private theorem att_after (hm : u ∈ D3.moves g a.work) {rs : List (SC.Phi.Rec d)}
    (he : Added k u rs) (r : SC.Phi.Rec d) :
    r ∈ (attached u.work).map (shR k) ↔ r ∈ (attached a.work).map (shR k) ∨ r ∈ rs := by
  have hw := P4.window (r := u) (focus_spec (P21.Path.move_spec hm).1).1
  rw [P4.new_list,hw]
  have eq (xs : List (Item d)) : attached xs = xs.flatMap attOf := by
    unfold attached
    congr 1
  have eq' (z : Item d) : (attOf z).map (shR k) = attOf (shI k z) := by cases z <;> rfl
  unfold Added at he
  simp only [eq,List.flatMap_append,List.flatMap_cons,List.map_append,eq',he,List.mem_append,P4.eaten]
  split_ifs <;> simp only [List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_nil,eq',
    List.mem_append,List.not_mem_nil,show attOf (shI k (.wd u.word)) = [] from rfl] <;> tauto

private theorem close_map {s r : Finset ℕ} {n : ℕ}
    (h : ∀ i ∈ s, ∃ j ∈ r, i+K = j+T) (hb : ∀ j ∈ r, j ≤ t)
    (hn : n ∈ D2.closeSet g t s) : ∃ j ∈ D2.closeSet g t r, n+K = j+T := by
  obtain ⟨_,x,hx,y,hy,hn⟩ := mem_filter.mp hn
  obtain ⟨x',hx',ex⟩ := h _ hx
  obtain ⟨y',hy',ey⟩ := h _ hy
  have := hb _ hy'
  refine ⟨n+K-T,mem_filter.mpr ⟨mem_range.mpr (by omega),x',hx',y',hy',by omega⟩,by omega⟩

private theorem Half.step (h : Half K T a b) (hd : 2 ≤ d) (ha : Good g P a) (hb : Good g Q b)
    (hm : u ∈ D3.moves g a.work) (hn : v ∈ D3.moves g b.work)
    (hf : face (shI K u.result) = face (shI T v.result))
    (hl : u.hull.1+K = v.hull.1+T) (hr : u.hull.2+K = v.hull.2+T) (ht : v.hull.2 ≤ t)
    {rs : List (SC.Phi.Rec d)} (he : Added K u rs) (he' : Added T v rs) (i j : ℕ) :
    Half K T (D3.advance g P a u i) (D3.advance g Q b v j) := by
  constructor
  · intro w hw
    change Item.wd w ∈ u.work at hw
    change ∃ w', Item.wd w' ∈ v.work ∧ _
    rcases (A22.Back.word_after hd ha hm w).mp hw with hw|⟨hw,hout⟩
    · have heq : shI T v.result = .wd (shW K w) := by
        rw [← face_eq,← hf,hw]; rfl
      generalize hv : v.result = y at heq
      cases y with
      | ob => contradiction
      | wd w' =>
        exact ⟨_,(A22.Back.word_after hd hb hn _).mpr (.inl hv),(Item.wd.inj heq).symm⟩
    · obtain ⟨w',hw',eq⟩ := h.free _ hw
      have := (word_info eq).1
      refine ⟨_,(A22.Back.word_after hd hb hn _).mpr (.inr ⟨hw',?_⟩),eq⟩
      rw [mem_Icc] at hout ⊢
      omega
  · intro n hpay
    have eq : isOb u.result = isOb v.result := by
      generalize u.result = x at hf ⊢
      generalize v.result = y at hf ⊢
      cases x <;> cases y <;> first | rfl | contradiction
    rw [A22.Back.paid_after,eq] at hpay
    simp only [A22.Back.paid_after]
    split at hpay <;> rename_i ho
    · simp only [if_pos ho]
      refine close_map (fun m hmem => ?_) (fun m hmem => ?_) hpay
      · rw [mem_union,A22.Back.sites_iff] at hmem
        rcases hmem with hmem|hmem
        · rw [mem_Icc] at hmem
          exact ⟨m+K-T,mem_union.mpr (.inl (mem_Icc.mpr (by omega))),by omega⟩
        · obtain ⟨m',hm',eq'⟩ := h.wall _ hmem
          exact ⟨_,mem_union.mpr (.inr (A22.Back.sites_iff.mpr hm')),eq'⟩
      · rw [mem_union,A22.Back.sites_iff] at hmem
        exact hmem.elim (fun hm => (mem_Icc.mp hm).2.trans ht) (fun hm => hb.paid_le hm)
    · simp only [if_neg ho]
      exact h.wall _ hpay
  · intro r hr
    have hmem : shR K r ∈ (attached u.work).map (shR K) := List.mem_map_of_mem hr
    have htgt : shR K r ∈ (attached v.work).map (shR T) := by
      rw [att_after hm he] at hmem
      rw [att_after hn he']
      refine hmem.imp_left ?_
      intro hmem
      obtain ⟨s,hs,es⟩ := List.mem_map.mp hmem
      obtain ⟨s',hs',es'⟩ := h.att _ hs
      exact List.mem_map.mpr ⟨_,hs',es'.symm.trans es⟩
    obtain ⟨s,hs,es⟩ := List.mem_map.mp htgt
    exact ⟨_,hs,es.symm⟩

private theorem ob_sh (k : ℕ) (y : Item d) : isOb (shI k y) = isOb y := by cases y <;> rfl

private theorem hull_left (k : ℕ) (u : D3.Move d) :
    u.hull.1 + k = if jLE u.events && isOb (shI k u.left)
      then (shI k u.left).hi else (shI k u.result).lo := by
  simp only [D3.Move.hull,ob_sh,shI_lo,shI_hi]
  split <;> rfl

private theorem hull_right (k : ℕ) (u : D3.Move d) :
    u.hull.2 + k = if jRE u.events && isOb (shI k u.right)
      then (shI k u.right).lo else (shI k u.result).hi := by
  simp only [D3.Move.hull,ob_sh,shI_lo,shI_hi]
  split <;> rfl

private theorem step (h : Both K T a b) (hd : 2 ≤ d) (ha : Good g P a) (hb : Good g Q b)
    (hs : Scope g t K T lo hi P Q) (hhi : u.hull.2+K ≤ hi)
    (hm : u ∈ D3.moves g a.work) (hn : v ∈ D3.moves g b.work)
    (e : AlignedMove K T u v) (i j : ℕ) :
    Both K T (D3.advance g P a u i) (D3.advance g Q b v j) := by
  have hy := shifted_nw T hb hn
  rw [← e.word,← e.events] at hy
  obtain ⟨hf,hl,hr,rs,h₁,h₂⟩ := nw_update (shifted_nw K ha hm) hy e.left e.right
  have el : u.hull.1+K = v.hull.1+T := by rw [hull_left,hull_left,← e.events,hl]
  have er : u.hull.2+K = v.hull.2+T := by rw [hull_right,hull_right,← e.events,hr]
  have ha' := hs.source
  have hb' := hs.target
  rw [e.events] at h₂
  exact ⟨h.1.step hd ha hb hm hn hf el er (by omega) h₁ h₂ i j,
    h.2.step hd hb ha hn hm hf.symm el.symm er.symm (by omega) h₂ h₁ j i⟩

structure RecordMatch (K T : ℕ) (s s' : CA2.Step) : Prop where
  origin : s.origin + K = s'.origin + T
  events : D4.events s = D4.events s'
  runs : s.runs.map (entryShift K) = s'.runs.map (entryShift T)

private theorem recordMatch (g : ℕ) (P Q : Finset ℕ) (i j : ℕ) (h : AlignedMove K T u v) :
    RecordMatch K T (u.record g P i) (v.record g Q j) := by
  refine ⟨(word_info h.word).1,by rw [P7.record_events,P7.record_events,h.events],?_⟩
  have he : u.runs.map (shRun K) = v.runs.map (shRun T) := by
    change (P3.eventRuns u.word u.events).map _ = (P3.eventRuns v.word v.events).map _
    rw [← runs_shift,← runs_shift,h.word,h.events]
  have h' := congrArg (List.map D3.Run.entry) he
  simp only [D3.Move.record,List.map_map] at h' ⊢
  exact h'

private theorem RecordMatch.shift {s s' : CA2.Step} (h : RecordMatch k 0 s s') : StepShift k s s' := by
  refine ⟨h.origin.symm,h.events.symm,?_⟩
  have e : entryShift 0 = id := rfl
  simpa only [e,List.map_id] using h.runs.symm

private theorem RecordMatch.swap {s s' : CA2.Step} (h : RecordMatch K T s s') : RecordMatch T K s' s :=
  ⟨h.origin.symm,h.events.symm,h.runs.symm⟩

private theorem snoc {ss ts : List CA2.Step} {s s' : CA2.Step}
    (h : List.Forall₂ (RecordMatch K T) ss ts) (hs : RecordMatch K T s s') :
    List.Forall₂ (RecordMatch K T) (ss ++ [s]) (ts ++ [s']) := by
  induction h with
  | nil => exact .cons hs .nil
  | cons e _ ih => exact .cons e ih

private theorem shift_steps {ss ts : List CA2.Step} (h : List.Forall₂ (RecordMatch k 0) ss ts) :
    List.Forall₂ (StepShift k) ss ts := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.shift ih

private theorem swap_steps {ss ts : List CA2.Step} (h : List.Forall₂ (RecordMatch K T) ss ts) :
    List.Forall₂ (RecordMatch T K) ts ss := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.swap ih

section
variable {L : Plan d} {p : Par} {x : Instc d} {s w : Word d x.t} {B : D4.Block d}
  {a b : CA2.Replay d x.t} {q : List (Path.Choice d)}

private theorem walk (ha : Track L p x s [B] a q) (hb : Reachable L p x w b)
    (hs : Scope L.block.g x.t K T (B.span.1+K) (B.span.2+K)
      (permanents x.P s) (permanents x.P w))
    (h : Both K T a b) (hr : List.Forall₂ (RecordMatch K T) a.steps b.steps) :
    ∃ q' ys, Route L.block.g b.work q' ys ∧ unfinishedAny ys = false ∧
      Both K T (finishAt L x s a q) (finishAt L x w b q') ∧
      List.Forall₂ (RecordMatch K T) (finishAt L x s a q).steps (finishAt L x w b q').steps := by
  induction q generalizing a b with
  | nil =>
    obtain ⟨ys,ht,he⟩ := ha.route
    cases ht
    refine ⟨[],_,.nil _,Bool.eq_false_iff.mpr ?_,h,hr⟩
    exact fun hu => Bool.noConfusion ((h.2.unfinished hu).symm.trans he)
  | cons z q ih =>
    obtain ⟨hz,ha'⟩ := ha.head
    have hm := branch_mem hz
    have hf := ha.reach.good.focused (P21.Path.move_spec hm).1
    have hu : unfinishedAny a.work = true := List.any_eq_true.mpr ⟨.wd _,hf.word,hf.unf⟩
    obtain ⟨n,hn⟩ := hb.mem
    obtain ⟨pre,l,v,r,post,hf',_⟩ := P3.layer_focus p x L w hb.hr hb.hg hn (h.1.unfinished hu)
    have hhit := (swept_span hb.hd hb.hg ha.reach.good.inv hm).hit
    have hcov := (ha.reach.back hz ha'.start).2
    have hreg (n) (hn : n ∈ P4.region z.1.hull) : B.span.1 ≤ n ∧ n ≤ B.span.2 := by
      simpa [InBlocks,P4.Has,P4.region] using hcov n hn
    have hl : B.span.1+K ≤ z.1.hull.1+K :=
      Nat.add_le_add_right (hreg _ (mem_Icc.mpr ⟨le_rfl,hhit.1.trans hhit.2⟩)).1 _
    have hh : z.1.hull.2+K ≤ B.span.2+K :=
      Nat.add_le_add_right (hreg _ (mem_Icc.mpr ⟨hhit.1.trans hhit.2,le_rfl⟩)).2 _
    obtain ⟨y,hy,he⟩ := move hb.hd ha.reach.good hb.good h hs hm hl hh hf'
    have hadv : Both K T (nextAt L x s a z) (nextAt L x w b y) :=
      step h hb.hd ha.reach.good hb.good hs hh hm (branch_mem hy) he z.2 y.2
    have hsteps : List.Forall₂ (RecordMatch K T) (nextAt L x s a z).steps
        (nextAt L x w b y).steps :=
      snoc hr (recordMatch _ _ _ _ _ he)
    obtain ⟨q',ys,ht,hend,hf,hs'⟩ := ih ha' (hb.step hy) hadv hsteps
    exact ⟨y::q',ys,.cons hy ht,hend,hf,hs'⟩

private theorem lift_route (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Gp L p x s [B]) {r : Recipe d x.t} (hv : r.Valid)
    (hs : Scope L.block.g x.t K T (B.span.1+K) (B.span.2+K)
      (permanents x.P s) (permanents x.P w))
    (h : Both K T (CA1V2J.start L p x (permanents x.P s) i.val.1.src)
      (CA1V2J.start L p x (permanents x.P w) r.src)) :
    ∃ j ∈ Path.indices L p x (permanents x.P w), j.1 = r ∧
      Both K T (runAt L p x s i.val) (runAt L p x w j) ∧
      List.Forall₂ (RecordMatch K T) (runAt L p x s i.val).steps (runAt L p x w j).steps := by
  have ha := (A22.Back.tracked hd Q hr hg i).1
  have hb := A22.Back.first_reachable (w := w) hd hr hg hv
  obtain ⟨q,ys,ht,he,hf,hr⟩ := walk ha hb hs h .nil
  exact ⟨(r,q),(Path.mem_indices ..).mpr ⟨hv,ys,ht,he⟩,rfl,hf,hr⟩

end
end Single

open Single

theorem simulate (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) :
    Simulate hd Q ε h p x := by
  intro hx v w _ _ B i rev k z he hc r hv hb
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  cases rev <;> simp only [turn,Bool.false_eq_true,if_false,if_true] at he hc hb ⊢
  · have hs : Scope L.block.g x.t k 0 (B.span.1+k) (B.span.2+k)
        (permanents x.P v) (permanents x.P w) := by
      rw [he]
      exact scope hc
    obtain ⟨j,hj,he',hm,hs'⟩ := lift_route hd Q hx.1 hg i hv hs (both_iff.mpr hb.2.1)
    exact ⟨_,hj,he',both_iff.mp hm,shift_steps hs'⟩
  · have hs : Scope L.block.g x.t 0 k (B.span.1+0) (B.span.2+0)
        (permanents x.P v) (permanents x.P w) := by
      rw [he]
      exact (scope hc).swap
    have h' := both_iff.mpr hb.2.1
    obtain ⟨j,hj,he',hm,hs'⟩ := lift_route hd Q hx.1 hg i hv hs ⟨h'.2,h'.1⟩
    exact ⟨_,hj,he',both_iff.mp ⟨hm.2,hm.1⟩,shift_steps (swap_steps hs')⟩

#print axioms simulate
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
