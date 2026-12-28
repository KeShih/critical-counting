import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Events
import CritFPTAS.CA1V2_P3_Advance

/-! # P3. Pair each surviving event in both directions -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d m n t g k : ℕ} {C : Cut} {b c y : Item d} {v : WWord d} {es : List (Ev d)}
    {l r : Bool} {pre post : List (Item d)}

def region (C : Cut) (g a b k : ℕ) :=
  (b+g < C.i ∧ k = 0) ∨ (C.j+1+g < a ∧ k = 0) ∨ (C.i ≤ a ∧ b ≤ C.j ∧ k = 1)

theorem region_of_fit {z : Item d} (hz : C.fits g 0 z) (ho : z.lo ≤ z.hi) :
    C.region g z.lo z.hi (C.offset z.lo) := by
  unfold fits away at hz
  unfold region offset
  split <;> omega

theorem zone {u : Item d} (hz : C.fits g 1 u) (hv : C.region g v.s v.e k) (hs : v.s ≤ v.e)
    (hl : u.lo ≤ v.s+k) (hr : v.e+k ≤ u.hi) : C.region g (u.lo-k) (u.hi-k) k ∧ k ≤ u.lo := by
  unfold fits away at hz
  unfold region at *
  omega

theorem down {z : Item d} (hz : C.fits g 1 (shI k z)) (hv : C.region g v.s v.e k)
    (hs : v.s ≤ v.e) (hl : (shI k z).lo ≤ v.s+k) (hr : v.e+k ≤ (shI k z).hi) :
    C.fits g 0 z := by
  have h := (zone hz hv hs hl hr).1
  have he : isOb (shI k z) = isOb z := by cases z <;> rfl
  unfold fits away at hz ⊢
  simp only [region,shI_lo,shI_hi,Nat.add_sub_cancel,he] at h hz hl hr hv
  rcases h with h|h|⟨h₁,h₂,hk⟩
  · exact Or.inl (Or.inl h.1)
  · exact Or.inl (Or.inr h.1)
  rcases hz with hz|hz
  · omega
  · exact Or.inr ⟨h₁,h₂,hz.2.2⟩

theorem region_left {s e : ℕ} (hb : C.region g b.lo b.hi (C.offset b.lo))
    (hw : Window g b v c) (hy : C.region g s e k) (_hl : s ≤ v.s) (hr : v.e ≤ e)
    (hn : C.offset b.lo ≠ k) : b.hi+g < s := by
  have h₁ := hw.bl
  have h₂ := hw.left
  have h₃ := hw.se
  unfold region at *
  omega

theorem region_right {s e : ℕ} (hc : C.region g c.lo c.hi (C.offset c.lo))
    (hw : Window g b v c) (hy : C.region g s e k) (hl : s ≤ v.s) (_hr : v.e ≤ e)
    (hn : C.offset c.lo ≠ k) : e+g < c.lo := by
  have h₁ := hw.cr
  have h₂ := hw.right
  have h₃ := hw.se
  unfold region at *
  omega

theorem room_up (hw : Window g b v c) (hb : C.fits g 0 b) (hc : C.fits g 0 c)
    (hy : C.fits g 0 y) (h : Bound b v c l r y) (hk : k = C.offset v.s) :
    Room g (shI k b) (shI k c) (C.move b) (C.move c) (shI k y) l r := by
  obtain ⟨hl,hr,h₁,h₂⟩ := h
  have h₃ := hw.se
  have hy' : C.region g y.lo y.hi k := by
    rw [hk,offset_eq hy hl (by omega)]
    exact region_of_fit hy (by omega)
  have hb' := region_of_fit hb hw.bl
  have hc' := region_of_fit hc hw.cr
  constructor
  · by_cases hn : C.offset b.lo = k
    · left; rw [move,hn]
    have hh := region_left hb' hw hy' hl hr hn
    have ho := hw.bl
    right
    refine ⟨by cases l <;> simp_all; omega,?_⟩
    rw [move_hi,shI_lo]
    unfold region at hb' hy'
    omega
  · by_cases hn : C.offset c.lo = k
    · left; rw [move,hn]
    have hh := region_right hc' hw hy' hl hr hn
    have ho := hw.cr
    right
    refine ⟨by cases r <;> simp_all; omega,?_⟩
    rw [move_lo,shI_hi]
    unfold region at hc' hy'
    omega

theorem room_down (hw : Window g b v c) (hb : C.fits g 0 b) (hc : C.fits g 0 c)
    (hv : C.region g v.s v.e k) (hy : C.fits g 1 y)
    (h : Bound (C.move b) (shW k v) (C.move c) l r y) :
    Room g (C.move b) (C.move c) (shI k b) (shI k c) y l r := by
  obtain ⟨hl,hr,h₁,h₂⟩ := h
  rw [shW_s] at hl
  rw [shW_e] at hr
  have h₃ := hw.se
  obtain ⟨hy',ho⟩ := zone hy hv h₃ hl hr
  have hb' := region_of_fit hb hw.bl
  have hc' := region_of_fit hc hw.cr
  constructor
  · by_cases hn : C.offset b.lo = k
    · left; rw [move,hn]
    have hh := region_left hb' hw hy' (by omega) (by omega) hn
    have ho' := hw.bl
    right
    rw [shI_hi]
    refine ⟨?_,by omega⟩
    cases l
    · rfl
    specialize h₁ rfl
    rw [move_lo] at h₁
    unfold region at hb' hy'
    omega
  · by_cases hn : C.offset c.lo = k
    · left; rw [move,hn]
    have hh := region_right hc' hw hy' (by omega) (by omega) hn
    have ho' := hw.cr
    right
    rw [shI_lo]
    refine ⟨?_,by omega⟩
    cases r
    · rfl
    specialize h₂ rfl
    rw [move_hi] at h₂
    unfold region at hc' hy'
    omega


theorem win {xs : List (Item d)} (hg : 2 ≤ g) (hi : SC.Phi.Inv g xs)
    (hf : focus xs = some (pre,b,v,c,post)) : Window g b v c := by
  have hw := (focus_spec hf).1
  have hgap := hi.gap
  rw [hw] at hgap
  have h := gap_win hgap
  have hv : .wd v ∈ xs := by rw [hw]; simp
  exact ⟨hg,hi.lohi _ (by rw [hw]; simp),hi.lohi _ (by rw [hw]; simp),h.1,h.2,
    hi.lohi _ hv,(hi.pos _ (mem_words hv)).2⟩

theorem edge {xs : List (Item d)} (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g xs)
    (hf : focus xs = some (pre,b,v,c,post)) (hE : es ∈ coreEvs g b v c)
    (hy : nw g b v c es = some y) : Bound b v c (jLE es) (jRE es) y := by
  let l : Layer d := ⟨xs,fun _ _ => 1,[]⟩
  have good (z) (hz : z ∈ xs) : Good l z := by
    rintro v rfl
    exact ⟨fun _ _ _ _ => rfl,(hi.pos _ (mem_words hz)).2⟩
  have hw := (focus_spec hf).1
  exact (result hd (win hg hi hf) (good _ (by rw [hw]; simp)) (good _ (by rw [hw]; simp))
    (fun _ _ _ _ => rfl) hE hy).1

theorem live_iff {xs : List (Item d)} {r : Move d} (ha : ∀ z ∈ xs, C.fits g k z)
    (hm : r ∈ moves g xs) : C.live g k r ↔ C.fits g k r.result := by
  constructor
  · exact fun h => h _ (by simp [Move.work,wrap])
  · intro h z hz
    exact (old_or_result (l := ⟨xs,fun _ _ => 1,[]⟩) hm hz).elim (ha z) (fun he => he.symm ▸ h)

theorem nw_same {b' c' y' : Item d}
    (h : nw g b v c es = some y) (h' : nw g b' v c' es = some y')
    (hr : Room g b c b' c' y (jLE es) (jRE es)) : y = y' := by
  exact nw_ind h h' (fun hj => (hr.1.resolve_right (by simp [hj])).symm)
    (fun hj => (hr.2.resolve_right (by simp [hj])).symm)

theorem pairs (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (a : Replay d x.t) (ha : a ∈ layer L p x w n) (a' : Replay d x.t) (ha' : a' ∈ layer L p x w n)
    (h₁ : C.accepts L.block.g 0 a) (h₂ : C.accepts L.block.g 1 a')
    (he : a'.work = a.work.map C.move) (hu : unfinishedAny a.work) :
    C.Pairs L.block.g a.work a'.work := by
  have hu' : unfinishedAny a'.work := by rw [he,unfinished_map,hu]
  have hi := (layer_valid p x L w hr hg ha).1
  have hi' := (layer_valid p x L w hr hg ha').1
  obtain ⟨pre,b,v,c,post,hf,_,hL,hse,hR,ht⟩ := layer_focus p x L w hr hg ha hu
  let k := C.offset v.s
  have hf' := focus_move C hf
  rw [← he] at hf'
  have ht' : ∀ es ∈ coreEvs L.block.g (C.move b) (shW k v) (C.move c),
      ∃ y, nw L.block.g (C.move b) (shW k v) (C.move c) es = some y := by
    obtain ⟨_,_,_,_,_,hf₂,_,_,_,_,hh⟩ := layer_focus p x L w hr hg ha' hu'
    rw [hf'] at hf₂
    cases hf₂
    exact hh
  have hw := win hg hi hf
  have hw' := win hg hi' hf'
  have ha₀ := (focus_spec hf).1
  have hb := h₁.1 b (by rw [ha₀]; simp)
  have hc := h₁.1 c (by rw [ha₀]; simp)
  have hv : C.region L.block.g v.s v.e k := region_of_fit
    (h₁.1 (.wd v) (by rw [ha₀]; simp)) hse
  have hk : Window L.block.g (shI k b) (shW k v) (shI k c) := by
    have h₃ := hw.bl
    have h₄ := hw.cr
    exact ⟨hg,by simp; omega,by simp; omega,by simp; omega,by simp; omega,hw'.se,hw'.pos⟩
  have shift (es) := nw_sh k L.block.g b v c es (by omega) (by omega) hw.pos (by omega)
  constructor
  · intro r hm h
    have hy := (live_iff h₁.1 hm).mp h
    rw [moves,hf] at hm
    obtain ⟨es,hE,h'⟩ := List.mem_filterMap.mp hm
    obtain ⟨y,hny,rfl⟩ := Option.map_eq_some_iff.mp h'
    have hbound := edge hd hg hi hf hE hny
    have hroom := room_up hw hb hc hy hbound (k := k) rfl
    have hn := shift es
    rw [hny,Option.map_some] at hn
    have hE' := change_neighbor hd hk (by rw [core_shifted]; exact hE) hn hroom
    obtain ⟨y',hny'⟩ := ht' es hE'
    obtain rfl := nw_same hn hny' hroom
    let z : Move d := ⟨pre.map C.move,C.move b,shW k v,C.move c,post.map C.move,es,shI k y⟩
    have hz : z ∈ moves L.block.g a'.work := by
      rw [moves,hf']
      exact List.mem_filterMap.mpr ⟨es,hE',by rw [hny']; rfl⟩
    refine ⟨z,hz,(live_iff h₂.1 hz).mpr ?_,rfl⟩
    change C.fits L.block.g 0 y at hy
    have hl := hbound.1
    have hr := hbound.2.1
    have h₀ : k = C.offset y.lo := offset_eq hy hl (by omega)
    change C.fits L.block.g 1 (shI k y)
    rw [h₀]
    exact fits_move hy (by omega)
  · intro r hm h
    have hy := (live_iff h₂.1 hm).mp h
    rw [moves,hf'] at hm
    obtain ⟨es,hE,h'⟩ := List.mem_filterMap.mp hm
    obtain ⟨y,hny,rfl⟩ := Option.map_eq_some_iff.mp h'
    have hbound := edge hd hg hi' hf' hE hny
    have hroom := room_down hw hb hc hv hy hbound
    have hE' := change_neighbor hd hw' hE hny hroom
    rw [core_shifted] at hE'
    obtain ⟨z,hnz⟩ := ht es hE'
    have hn := shift es
    rw [hnz,Option.map_some] at hn
    have he' := nw_same hny hn hroom
    subst y
    let r : Move d := ⟨pre,b,v,c,post,es,z⟩
    have hz : r ∈ moves L.block.g a.work := by
      rw [moves,hf]
      exact List.mem_filterMap.mpr ⟨es,hE',by rw [hnz]; rfl⟩
    exact ⟨r,hz,(live_iff h₁.1 hz).mpr (down hy hv hse hbound.1 hbound.2.1),rfl⟩

end CritFPTAS.CA1V2J.P3.Cut
end
