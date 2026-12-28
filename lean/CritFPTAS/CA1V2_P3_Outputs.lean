import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Primary


/-! # P3. Extremal positions and the integrations before joining -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Coordinates
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d g : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}

structure Window (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) : Prop where
  g2 : 2 ≤ g
  bl : b.lo ≤ b.hi
  cr : c.lo ≤ c.hi
  left : b.hi + g < v.s
  right : v.e + g < c.lo
  se : v.s ≤ v.e
  pos : v.StPos

def Bound (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d) :=
  y.lo ≤ v.s ∧ v.e ≤ y.hi ∧ (l = true → y.lo = b.lo) ∧ (r = true → y.hi = c.hi)

theorem cl_edge {a : SC.Phi.Rec d} {xs : List (Side d)} {mk : Bool}
    (hb : b.lo ≤ b.hi) (hc : c.lo ≤ c.hi)
    (hl : b.hi < a.s) (hr : a.e < c.lo) (he : a.s ≤ a.e)
    (h : clNew b a mk xs l r c = some y) :
    y.lo = (if l then b.lo else a.s) ∧ y.hi = (if r then c.hi else a.e) := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · rename_i hj
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jo,jw,attNew,SC.Phi.Rec.absorb,Item.lo,Item.hi] at hj h hb hc hl hr <;>
      subst y <;> simp [Item.lo,Item.hi] <;> omega
  · rename_i hn
    obtain ⟨st,_,rfl⟩ := Option.map_eq_some_iff.mp h
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jo,jw,SC.Phi.Rec.absorb,Item.lo,Item.hi] at hn hb hc hl hr ⊢ <;> omega

def endL (s : ℕ) : ROut d → ℕ
  | .succ _ x => min s x.piv
  | _ => s

def endR (e : ℕ) : ROut d → ℕ
  | .succ _ x => max e x.piv
  | _ => e

def LS (b : Item d) (l : Bool) (s : ℕ) := if l then b.hi+2 else s
def RS (c : Item d) (r : Bool) (e : ℕ) := if r then c.lo-2 else e

variable {p q : ℕ} {o : ROut d}

def Left (g : ℕ) (b : Item d) (v : WWord d) (p : ℕ) (o : ROut d) (rs : List (D3.Run d)) :=
  b.hi + g < endL v.s o ∧ endL v.s o ≤ v.s ∧
    Box (LS b (isExh o) (endL v.s o)) (p-1) (runProduct rs) []

def Right (g : ℕ) (c : Item d) (v : WWord d) (q : ℕ) (o : ROut d) (rs : List (D3.Run d)) :=
  endR v.e o + g < c.lo ∧ v.e ≤ endR v.e o ∧
    Box (q+1) (RS c (isExh o) (endR v.e o)) (runProduct rs) []

theorem left_run (h : Window g b v c) (hp : v.s ≤ p) {e : Ev d} (rr : Option D3.Span)
    (he : decRun g p (p-v.s) (gapB b (.wd v)) .L e = some o) :
    Left g b v p o ([e].filterMap (runEvent (some (p,p-v.s)) rr)) := by
  have h₁ := h.left
  have h₂ := h.g2
  cases e <;> simp only [decRun] at he <;> try contradiction
  all_goals split_ifs at he with hh
  all_goals obtain ⟨rfl,hh₁⟩ := hh
  all_goals simp only [gapB,Item.lo] at hh₁
  all_goals cases he
  all_goals simp only [Left,List.filterMap_cons,runEvent,if_true,Option.map_some,
    List.filterMap_nil,endL,LS,isExh,Bool.false_eq_true,if_false]
  all_goals refine ⟨by omega,by omega,Box.run ?_ ?_ ?_ ?_⟩
  all_goals simp [D3.Run.pos] <;> intros <;> omega

theorem right_run (h : Window g b v c) (hq : q ≤ v.e) {e : Ev d} (ls : Option D3.Span)
    (he : decRun g q (v.e-q) (gapB (.wd v) c) .R e = some o) :
    Right g c v q o ([e].filterMap (runEvent ls (some (q,v.e-q)))) := by
  have h₁ := h.right
  have h₂ := h.g2
  cases e <;> simp only [decRun] at he <;> try contradiction
  all_goals split_ifs at he with hh
  all_goals obtain ⟨rfl,hh₁⟩ := hh
  all_goals simp only [gapB,Item.hi] at hh₁
  all_goals cases he
  all_goals simp only [Right,List.filterMap_cons,runEvent,reduceCtorEq,if_true,if_false,Option.map_some,
    List.filterMap_nil,endR,RS,isExh,Bool.false_eq_true]
  all_goals refine ⟨by omega,by omega,Box.run ?_ ?_ ?_ ?_⟩
  all_goals simp [D3.Run.pos] <;> intros <;> omega


def LocalBox (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d)
    (f : D3.Factor d) :=
  ∃ s e, b.hi+g < s ∧ s ≤ v.s ∧ v.e ≤ e ∧ e+g < c.lo ∧
    y.lo = (if l then b.lo else s) ∧ y.hi = (if r then c.hi else e) ∧
    Box (LS b l s) (RS c r e) f []

theorem pair_box (h : Window g b v c) {a : SC.Phi.Rec d} {xs : List (Side d)}
    (hs : a.s = v.s) (he : a.e = v.e) {f : D3.Factor d}
    {ls rs : Option D3.Span} (hp : v.s ≤ p) (hpq : p ≤ q) (hq : q ≤ v.e)
    (hl : ls = none ∨ ls = some (p,p-v.s)) (hr : rs = none ∨ rs = some (q,v.e-q))
    (hf : Box p q f []) (hy : nwPair g b v c a xs ls rs es = some y) :
    LocalBox g b v c (jLE es) (jRE es) y (f.times (runProduct (es.filterMap (runEvent ls rs)))) := by
  have hl₀ : Left g b v p .none [] := ⟨h.left,le_rfl,Box.unit _ _⟩
  have hr₀ : Right g c v q .none [] := ⟨h.right,le_rfl,Box.unit _ _⟩
  have main {o o' : ROut d} {r₁ r₂ : List (D3.Run d)} (h₁ : Left g b v p o r₁)
      (h₂ : Right g c v q o' r₂) (hy : pairNew b v c a xs o o' = some y) :
      LocalBox g b v c (isExh o) (isExh o') y (f.times (runProduct (r₁ ++ r₂))) := by
    obtain ⟨hl,hs',hb⟩ := h₁
    obtain ⟨hr,he',hc⟩ := h₂
    have hg := h.g2
    have hu := h.left
    have hw := h.right
    let a' := (applyRun .R (applyRun .L a xs o).1 (applyRun .L a xs o).2.1 o').1
    have hsa : a'.s = endL v.s o := by
      cases o <;> cases o' <;> simp [a',applyRun,succRec,endL,hs]
    have hea : a'.e = endR v.e o' := by
      cases o <;> cases o' <;> simp [a',applyRun,succRec,endR,he]
    simp only [pairNew,applyRun_j] at hy
    have ha := cl_edge (a := a') h.bl h.cr (by omega) (by omega) (by omega) hy
    rw [hsa,hea] at ha
    refine ⟨_,_,hl,hs',he',hr,ha.1,ha.2,Box.runPair hf hb hc (by omega) hpq ?_ ?_⟩
    · unfold LS; split <;> omega
    · unfold RS; split <;> omega
  unfold nwPair at hy
  split at hy
  · exact main hl₀ hr₀ hy
  · obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hl
    obtain ⟨rfl,rfl⟩ := hl
    have hc := main (left_run h hp none ho) hr₀ hy₁
    rw [List.append_nil] at hc
    simpa only [isExh,List.nil_append,jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,(decRun_L ho).1,(decRun_L ho).2] using hc
  · obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hr
    obtain ⟨rfl,rfl⟩ := hr
    have hc := main hl₀ (right_run h hq none ho) hy₁
    simpa only [isExh,List.nil_append,jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,(decRun_R ho).1,(decRun_R ho).2] using hc
  · rename_i i r j s e e'
    obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',hy₂⟩ := Option.bind_eq_some_iff.mp hy₁
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hl hr
    obtain ⟨rfl,rfl⟩ := hl
    obtain ⟨rfl,rfl⟩ := hr
    have hc := main (left_run h hp (some (j,v.e-j)) ho) (right_run h hq (some (i,i-v.s)) ho') hy₂
    rw [← List.filterMap_append] at hc
    simpa only [List.cons_append,List.nil_append,jLE,jRE,List.any_cons,List.any_nil,
      Bool.or_false,Bool.false_or,(decRun_L ho).1,(decRun_L ho).2,(decRun_R ho').1,(decRun_R ho').2] using hc
  · contradiction

end CritFPTAS.CA1V2J.P3.Coordinates
end



/-! # P3. New factors and the paid hull of an attachment -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Coordinates
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d m t g : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}
  {f : D3.Factor d} {L : Layer d} {s : Source d t}

def Good (L : Layer d) (b : Item d) := ∀ v, b = .wd v → OnWord v (L.free v) ∧ v.StPos

theorem Good.neighbor (hb : Good L b) (l : Bool) :
    Box b.lo b.hi (L.neighbor l b) (L.neighbor l b).forward := by
  cases l <;> cases b <;> first | exact Box.unit _ _ | exact Box.expose (hb _ rfl).1 (hb _ rfl).2

def startL (b : Item d) (l : Bool) (s : ℕ) :=
  if l && isOb b then b.hi else if l then b.lo else s

def stopR (c : Item d) (r : Bool) (e : ℕ) :=
  if r && isOb c then c.lo else if r then c.hi else e

theorem Box.right (hc : Good L c) (h : c.lo ≤ c.hi) {s e : ℕ} (h₁ : s ≤ e) (h₂ : e+2 < c.lo)
    (hf : Box s (RS c r e) f []) :
    Box s (stopR c r e) (f.times (L.neighbor r c)) (L.neighbor r c).forward := by
  cases r with
  | false => exact hf.emptyR
  | true =>
    cases c with
    | ob a b att =>
      change Box s (a-2) f [] at hf
      simp only [Item.lo] at h₂
      exact (hf.widen le_rfl (Nat.sub_le _ _)).emptyR
    | wd v =>
      change Box s (v.s-2) f [] at hf
      change v.s ≤ v.e at h
      change e+2 < v.s at h₂
      exact hf.join (hc.neighbor true) (by simp only [Item.lo]; omega)
        (by simp only [Item.lo]; omega) (by change v.s-2 ≤ v.e; omega)

theorem Box.left (hb : Good L b) (h : b.lo ≤ b.hi) {s e : ℕ} (h₁ : s ≤ e) (h₂ : b.hi+2 < s)
    {K : List (ℕ × FM)} (hf : Box (LS b l s) e f K) :
    Box (startL b l s) e (f.times (L.neighbor l b)) K := by
  cases l with
  | false => exact hf.emptyR
  | true =>
    cases b with
    | ob a b att =>
      change Box (b+2) e f K at hf
      exact (hf.widen (Nat.le_add_right _ _) le_rfl).emptyR
    | wd v =>
      change Box (v.e+2) e f K at hf
      change v.s ≤ v.e at h
      change v.e+2 < s at h₂
      exact ((hb.neighbor true).forget.join hf (by simp only [Item.hi]; omega)
        (by simp only [Item.lo]; omega) (by simp only [Item.hi]; omega)).swap

def Result (L : Layer d) (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d)
    (f : D3.Factor d) :=
  Bound b v c l r y ∧
    Output ((f.times (L.neighbor r c)).times (L.neighbor l b))
      (if l && isOb b then b.hi else y.lo, if r && isOb c then c.lo else y.hi) y

theorem finish (h : Window g b v c) (hb : Good L b) (hc : Good L c)
    (hs : Supplies (f.sides ++ (L.neighbor r c).sides) (L.neighbor r c).forward y)
    (hl : l = true → ∀ i, Barrier.Holds b i → Barrier.Holds y i)
    (hr : r = true → ∀ i, Barrier.Holds c i → Barrier.Holds y i ∧ y.hi = c.hi)
    (hf : LocalBox g b v c l r y f) :
    Result L b v c l r y f := by
  obtain ⟨i,j,hi,hl',hr',hj,hy,hz,hf⟩ := hf
  have hg := h.g2
  have he := h.se
  have hx := h.bl
  have hw := h.cr
  have h₁ : i ≤ stopR c r j := by unfold stopR; split_ifs <;> omega
  have h₂ : LS b l i ≤ j := by unfold LS; split <;> omega
  have hu := Box.left (l := l) hb hx h₁ (by omega) (Box.right hc hw h₂ (by omega) hf)
  constructor
  · simp only [Bound,hy,hz]; split_ifs <;> grind
  · rw [hy,hz]
    refine hu.output (hs.mono (List.sublist_append_left ..).subperm (List.Subperm.refl _)) ?_
    intro u hu
    have hl₁ : (l && isOb b) = false := by
      by_contra! ht
      have ht' : (l && isOb b) = true := by simpa using ht
      obtain ⟨h',h''⟩ := (Bool.and_eq_true _ _).mp ht'
      have := hl h' b.hi (by revert h'' hx; cases b <;> simp [isOb,Barrier.Holds,Item.lo,Item.hi])
      rw [hu] at this
      contradiction
    have hr₁ : (r && isOb c) = false := by
      by_contra! ht
      have ht' : (r && isOb c) = true := by simpa using ht
      obtain ⟨h',h''⟩ := (Bool.and_eq_true _ _).mp ht'
      have := (hr h' c.lo (by revert h'' hw; cases c <;> simp [isOb,Barrier.Holds,Item.lo,Item.hi])).1
      rw [hu] at this
      contradiction
    rw [hu] at hy hz
    simp only [startL,stopR,hl₁,hr₁,Bool.false_eq_true,if_false,← hy,← hz]; rfl


theorem result (hd : 2 ≤ d) (h : Window g b v c) (hb : Good L b) (hc : Good L c)
    (hv : OnWord v (L.free v)) (hE : es ∈ coreEvs g b v c) (hy : nw g b v c es = some y) :
    Result L b v c (jLE es) (jRE es) y
      ((primary v (L.free v) es).times (runProduct (eventRuns v es))) := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.se
  have h₄ := h.bl
  have h₅ := h.cr
  have hg := h.g2
  have hh := Barrier.nw_pres (by omega) (by omega) h₃ h₄ h₅ hy
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  have hm := primary_emits (L.free v) hB
  have hf := primary_box hd h.pos hv hE hB
  obtain ⟨he,hcl⟩ := brOf_spec hB
  let f := primary v (L.free v) es
  unfold eventRuns
  rw [hB]
  cases B with
  | fin ev wi st mk =>
    have hj : jLE es = false := by rw [he,brEvs,jLE_of_clean (show clean ev from hcl)]
    have hk : jRE es = false := by rw [he,brEvs,jRE_of_clean (show clean ev from hcl)]
    rw [hj,hk]
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    refine ⟨⟨le_rfl,le_rfl,by simp,by simp⟩,?_⟩
    have ht : Box v.s v.e f f.forward := hf
    have hs : Supplies f.sides f.forward (.wd ⟨evR v ev wi,st,mk⟩) := hm
    exact ht.emptyRuns.emptyR.emptyR.output
      (hs.mono (by simp [D3.Factor.times,runProduct]; exact List.Subperm.refl _) (List.Subperm.refl _))
      (by intro u hu; cases hu; rfl)
  | pair ev wi xs a z tail =>
    have hj : jLE es = jLE tail := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]
    have hk : jRE es = jRE tail := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]
    rw [hj,hk] at hh ⊢
    obtain ⟨i,j,hi,hij,hj,hl,hr,hf⟩ := hf
    have ht := pair_box h (a := evR v ev wi) rfl rfl hi hij hj hl hr hf ho
    refine finish h hb hc ?_ hh.1 hh.2 ht
    change xs = f.sides at hm
    have hu := pair_supply L (r := evR v ev wi) (a := a) (z := z) (xs := xs) ho
    rw [hm] at hu
    exact hu
  | tp ev =>
    have hj : jLE es = false := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]; rfl
    have hk : jRE es = true := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]; rfl
    rw [hj,hk] at hh ⊢
    simp only [nwBr] at ho
    split at ho
    · have ht : Box v.s v.e f [] := hf
      have hs := plus_supply L ho
      refine finish h hb hc (hs.mono (List.sublist_append_right ..).subperm (List.Subperm.refl _))
        hh.1 hh.2 ?_
      · have he : y.lo = v.s ∧ y.hi = c.hi := by
          cases c with
          | ob => cases ho; exact ⟨rfl,rfl⟩
          | wd u =>
            cases hu : u.st <;> simp [tpNew,hu] at ho <;> subst y <;>
              simp [SC.Phi.Rec.absorb,evR,Item.lo,Item.hi] at * <;> omega
        exact ⟨v.s,v.e,h₁,le_rfl,le_rfl,h₂,he.1,he.2,
          ht.emptyRuns.widen le_rfl (by simp [RS]; omega)⟩
    · contradiction
  | tm ev i =>
    have hj : jLE es = true := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]; rfl
    have hk : jRE es = false := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]; rfl
    rw [hj,hk] at hh ⊢
    simp only [nwBr] at ho
    split at ho
    · have ht : Box (v.s-1) v.e f f.forward := hf
      have hs := minus_supply f ho hm
      have he : y.lo = b.lo ∧ y.hi = v.e := by
        cases b with
        | ob => cases ho; exact ⟨rfl,rfl⟩
        | wd u =>
          simp only [tmNew] at ho
          split at ho
          · cases ho
            simp [SC.Phi.Rec.absorb,evR,Item.lo,Item.hi] at *
            omega
          · contradiction
      refine ⟨⟨by omega,by omega,fun _ => he.1,by simp⟩,?_⟩
      have hr := Box.left (l := true) hb h₄ h₃ (by omega)
        (ht.emptyRuns.emptyR.widen (show LS b true v.s ≤ v.s-1 by simp [LS]; omega) le_rfl)
      rw [he.1,he.2]
      refine hr.output (hs.mono ?_ (List.Subperm.refl _)) ?_
      · simp [D3.Factor.times,runProduct]
        exact (List.sublist_append_left ..).subperm
      · intro u hu
        have hn : isOb b = false := by
          cases b with
          | wd => rfl
          | ob a b' att =>
            have := hh.1 rfl b' (show a ≤ b' ∧ b' ≤ b' from ⟨h₄,le_rfl⟩)
            rw [hu] at this
            contradiction
        rw [hu] at he
        simp only [startL,hn,Bool.and_false,Bool.false_eq_true,if_false,if_true,← he.1,← he.2]; rfl
    · contradiction

theorem result_move (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g L.work)
    (hv : Valid s L) {z : Move d} (hz : z ∈ moves g L.work) :
    Bound z.left z.word z.right (jLE z.events) (jRE z.events) z.result ∧
      Output (L.product z) z.hull z.result := by
  obtain ⟨hf,hE,hy⟩ := move_focus hz
  have hw := (focus_spec hf).1
  have hl := hi.gap
  rw [hw] at hl
  have hh := gap_win hl
  have hm : .wd z.word ∈ L.work := by rw [hw]; simp
  have hb : z.left ∈ L.work := by rw [hw]; simp
  have hc : z.right ∈ L.work := by rw [hw]; simp
  have good (b) (h : b ∈ L.work) : Good L b := by
    rintro v rfl
    exact ⟨hv.mult _ h,(hi.pos v (mem_words h)).2⟩
  exact result hd ⟨hg,hi.lohi _ hb,hi.lohi _ hc,hh.1,hh.2,hi.lohi _ hm,(hi.pos _ (mem_words hm)).2⟩
    (good _ hb) (good _ hc) (hv.mult _ hm) hE hy

theorem outputs (hd : 2 ≤ d) (Q : Quadrature d m) (p : Par) (x : Instc d) (L : Plan d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (n : ℕ) :
    Outputs Q p x L w ρ n := by
  intro i _ a ha l hl hv r hmove
  obtain ⟨l',hl',he⟩ := layer_replay Q L p x w ρ i ha
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hi : SC.Phi.Inv L.block.g l'.work := by
    rw [he]
    exact (layer_valid p x L w hr hg ha).1
  exact (result_move hd hg hi hv hmove).2

end CritFPTAS.CA1V2J.P3.Coordinates
end
