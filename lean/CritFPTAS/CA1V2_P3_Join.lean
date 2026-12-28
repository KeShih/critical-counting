import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Step

/-! # P3. A preserved cut gives a common translation on each join -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d m t g n k : ℕ} {C : Cut} {l l' : Layer d} {s : Source d t} {r r' : Move d}

theorem offset_eq {y : Item d} {i : ℕ} (hy : C.fits g 0 y)
    (hl : y.lo ≤ i) (hr : i ≤ y.hi) : C.offset i = C.offset y.lo := by
  unfold fits away at hy
  unfold offset
  split_ifs <;> omega

theorem offset_inj {y z : Item d} (hy : C.fits g 0 y) (hz : C.fits g 0 z)
    (ho : y.lo ≤ y.hi) (ho' : z.lo ≤ z.hi)
    (he : (C.move y).lo = (C.move z).lo) : C.offset y.lo = C.offset z.lo := by
  unfold fits away at hy hz
  simp only [move_lo,offset] at he ⊢
  split_ifs at he ⊢ <;> omega

def translated (C : Cut) (r : Move d) : Move d :=
  ⟨r.pre.map C.move,C.move r.left,shW (C.offset r.word.s) r.word,C.move r.right,
    r.post.map C.move,r.events,C.move r.result⟩

theorem translated_work (C : Cut) (r : Move d) :
    (C.translated r).work = r.work.map C.move := by
  cases hl : jLE r.events <;> cases hr : jRE r.events <;>
    simp [translated,Move.work,wrap,hl,hr]

structure Common (C : Cut) (r : Move d) : Prop where
  output : C.offset r.result.lo = C.offset r.word.s
  left : jLE r.events = true → C.offset r.left.lo = C.offset r.word.s
  right : jRE r.events = true → C.offset r.right.lo = C.offset r.word.s
  ob : isOb r.result = true → C.offset r.word.s = 0

theorem common (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g l.work) (hv : Valid s l)
    (h : r ∈ moves g l.work) (hy : C.live g 0 r) : C.Common r := by
  obtain ⟨h₁,h₂,hl,hr⟩ := (result_move hd hg hi hv h).1
  have ht := hy r.result (by simp [Move.work,wrap])
  have hw := (focus_spec (move_focus h).1).1
  have hs : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp)
  have hc := hi.lohi r.right (by rw [hw]; simp)
  have hh := hi.gap
  rw [hw] at hh
  have hh' := (gap_win hh).2
  have ho := offset_eq ht h₁ (hs.trans h₂)
  refine ⟨ho.symm,fun hj => by rw [← hl hj,ho],fun hj => ?_,fun hb => ?_⟩
  · exact (offset_eq ht (by omega) (hc.trans (hr hj).ge)).trans ho.symm
  · simp [fits,away,hb] at ht
    rw [offset,if_neg (by omega)]

theorem matched (hg : 2 ≤ g) (hi : SC.Phi.Inv g l.work) (h : r ∈ moves g l.work)
    (h' : r' ∈ moves g l'.work) (hw : l'.work = l.work.map C.move)
    (hc : C.Common r) (he : r.events = r'.events) : r' = C.translated r := by
  obtain ⟨hf,_,hy⟩ := move_focus h
  obtain ⟨hf',_,hy'⟩ := move_focus h'
  have ht := focus_move C hf
  rw [← hw,hf'] at ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (by simpa only [Option.some.injEq,Prod.mk.injEq] using ht :
    r'.pre = r.pre.map C.move ∧ r'.left = C.move r.left ∧
    r'.word = shW (C.offset r.word.s) r.word ∧ r'.right = C.move r.right ∧
    r'.post = r.post.map C.move)
  have hh := hi.gap
  have hw₀ := (focus_spec hf).1
  rw [hw₀] at hh
  obtain ⟨hb,hd⟩ := gap_win hh
  have hp := (hi.pos _ (mem_words (show .wd r.word ∈ l.work by rw [hw₀]; simp))).2
  have hq := nw_sh (C.offset r.word.s) g r.left r.word r.right r.events (by omega)
    (by omega) hp (by omega)
  rw [hy,Option.map_some] at hq
  rw [h₂,h₃,h₄,← he] at hy'
  have he' : r'.result = C.move r.result := by
    rw [move,hc.output]
    exact nw_ind hy' hq (fun hj => by rw [move,hc.left hj]) (fun hj => by rw [move,hc.right hj])
  cases r'
  simp only [translated] at *
  subst_vars
  rfl


theorem old_or_result (h : r ∈ moves g l.work) {z} (hz : z ∈ r.work) :
    z ∈ l.work ∨ z = r.result := by
  rw [(focus_spec (move_focus h).1).1]
  cases hl : jLE r.events <;> cases hr : jRE r.events <;>
    simp [Move.work,wrap,hl,hr] at hz ⊢ <;> tauto

theorem common_hull (hc : C.Common r) (ho : isOb r.result = true) :
    (C.translated r).hull = r.hull := by
  have hb := hc.ob ho
  have hy : C.move r.result = r.result := by rw [move,hc.output,hb,shI_zero]
  simp only [Move.hull,translated,hy]
  congr 1
  · cases hj : jLE r.events with
    | false => rfl
    | true => rw [move,hc.left hj,hb,shI_zero]
  · cases hj : jRE r.events with
    | false => rfl
    | true => rw [move,hc.right hj,hb,shI_zero]

theorem fits_move {y : Item d} (hy : C.fits g 0 y) (ho : y.lo ≤ y.hi) :
    C.fits g 1 (C.move y) := by
  rcases hy with h|⟨hl,hr,hn⟩
  · rw [outside_move ho h]
    exact Or.inl h
  · right
    have he : C.offset y.lo = 1 := by rw [offset,if_pos (by omega)]
    rw [move_lo,move_hi,he]
    exact ⟨by omega,by omega,by cases y <;> exact hn⟩

theorem live_of_live (hr : C.live g 0 r) (hi : SC.Phi.Inv g r.work) :
    C.live g 1 (C.translated r) := by
  intro z hz
  rw [translated_work] at hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact fits_move (hr _ hy) (hi.lohi _ hy)

theorem child_inv (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) {a : Replay d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n) (hu : unfinishedAny a.work)
    (h : r ∈ moves L.block.g a.work) : SC.Phi.Inv L.block.g r.work := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  have hm : advance L.block.g (permanents x.P w) a r i ∈ layer L p x w (n+1) := by
    rw [layer_succ]
    refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
    rw [reduce,if_pos hu]
    exact List.mem_map.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
  exact (layer_valid p x L w hr hg hm).1

end CritFPTAS.CA1V2J.P3.Cut
end
