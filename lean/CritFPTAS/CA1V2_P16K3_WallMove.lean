import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P7_Reduction

/-! # Expansion of a paid wall in a single D3 move

The W3 runs account for every new position past the two initial margins.
This follows P3.Coordinates' local box proof, retaining the two costs.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 P3 P3.Coordinates

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d t g p q : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}
  {o : ROut d}

private def leftCost (g : ℕ) (b : Item d) (v : WWord d) (o : ROut d) (rs : List (D3.Run d)) :=
  b.hi + g < endL v.s o ∧ endL v.s o ≤ v.s ∧
    v.s - (if isExh o then b.hi else endL v.s o) ≤ g + 1 + (rs.map D3.Run.len).sum

private def rightCost (g : ℕ) (c : Item d) (v : WWord d) (o : ROut d) (rs : List (D3.Run d)) :=
  endR v.e o + g < c.lo ∧ v.e ≤ endR v.e o ∧
    (if isExh o then c.lo else endR v.e o) - v.e ≤ g + 1 + (rs.map D3.Run.len).sum

private def fee (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (l r : Bool)
    (y : Item d) (rs : List (D3.Run d)) :=
  (v.s - (if l then b.hi else y.lo)) + ((if r then c.lo else y.hi) - v.e) ≤
    2 * (g+1) + (rs.map D3.Run.len).sum

private theorem left_run (h : Window g b v c) (hp : v.s ≤ p) {e : Ev d} (rr : Option D3.Span)
    (he : decRun g p (p-v.s) (gapB b (.wd v)) .L e = some o) :
    leftCost g b v o ([e].filterMap (runEvent (some (p,p-v.s)) rr)) := by
  have h₁ := h.left
  have h₂ := h.g2
  cases e <;> simp only [decRun] at he <;> try contradiction
  all_goals split_ifs at he with hh
  all_goals obtain ⟨rfl,hh₁⟩ := hh
  all_goals simp only [gapB,Item.lo] at hh₁
  all_goals cases he

  all_goals simp [leftCost,runEvent,endL,isExh]; omega

private theorem right_run (h : Window g b v c) (hq : q ≤ v.e) {e : Ev d} (ls : Option D3.Span)
    (he : decRun g q (v.e-q) (gapB (.wd v) c) .R e = some o) :
    rightCost g c v o ([e].filterMap (runEvent ls (some (q,v.e-q)))) := by
  have h₁ := h.right
  have h₂ := h.g2
  cases e <;> simp only [decRun] at he <;> try contradiction
  all_goals split_ifs at he with hh
  all_goals obtain ⟨rfl,hh₁⟩ := hh
  all_goals simp only [gapB,Item.hi] at hh₁
  all_goals cases he

  all_goals simp [rightCost,runEvent,endR,isExh]; omega

private theorem pair_box (h : Window g b v c) {a : SC.Phi.Rec d} {xs : List (Side d)}
    (hs : a.s = v.s) (he : a.e = v.e)
    {ls rs : Option D3.Span} (hp : v.s ≤ p) (hq : q ≤ v.e)
    (hl : ls = none ∨ ls = some (p,p-v.s)) (hr : rs = none ∨ rs = some (q,v.e-q))
    (hy : nwPair g b v c a xs ls rs es = some y) :
    fee g b v c (jLE es) (jRE es) y (es.filterMap (runEvent ls rs)) := by
  have hl₀ : leftCost g b v .none [] := ⟨h.left,le_rfl,by simp [endL,isExh]⟩
  have hr₀ : rightCost g c v .none [] := ⟨h.right,le_rfl,by simp [endR,isExh]⟩
  have main {o o' : ROut d} {r₁ r₂ : List (D3.Run d)} (h₁ : leftCost g b v o r₁)
      (h₂ : rightCost g c v o' r₂) (hy : pairNew b v c a xs o o' = some y) :
      fee g b v c (isExh o) (isExh o') y (r₁ ++ r₂) := by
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
    have hv := h.se
    have ha := cl_edge (a := a') h.bl h.cr (by omega) (by omega) (by omega) hy
    rw [hsa,hea] at ha
    simp only [fee,ha.1,ha.2,List.map_append,List.sum_append]
    split_ifs at hb hc ⊢ <;> omega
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



private theorem result_fee (hd : 2 ≤ d) (h : Window g b v c)
    (hE : es ∈ coreEvs g b v c) (hy : nw g b v c es = some y) :
    fee g b v c (jLE es) (jRE es) y (eventRuns v es) := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.se
  have h₄ := h.bl
  have h₅ := h.cr
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  have hf := primary_box hd h.pos (show OnWord v (fun _ => 0) by
    intro _ _ _ _
    rfl) hE hB
  obtain ⟨he,hcl⟩ := brOf_spec hB
  unfold eventRuns
  rw [hB]
  cases B with
  | fin ev wi st mk =>
    have hj : jLE es = false := by rw [he,brEvs,jLE_of_clean (show clean ev from hcl)]
    have hk : jRE es = false := by rw [he,brEvs,jRE_of_clean (show clean ev from hcl)]
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp [fee,hj,hk,Item.lo,Item.hi,evR]
  | pair ev wi xs a z tail =>
    have hj : jLE es = jLE tail := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]
    have hk : jRE es = jRE tail := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]
    rw [hj,hk]
    obtain ⟨i,j,hi,_,hj,hl,hr,_⟩ := hf
    exact pair_box h (a := evR v ev wi) rfl rfl hi hj hl hr ho
  | tp ev =>
    have hj : jLE es = false := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]; rfl
    have hk : jRE es = true := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]; rfl
    simp only [nwBr] at ho
    split at ho
    · rename_i hgap
      have ht : y.lo = v.s := by
        cases c with
        | ob => cases ho; rfl
        | wd u =>
          cases hu : u.st <;> simp [tpNew,hu] at ho <;> subst y <;>
            simp [SC.Phi.Rec.absorb,evR,Item.lo,Item.hi] at * <;> omega
      simp only [gapB,Item.hi] at hgap
      simp [fee,hj,hk,ht]
      omega
    · contradiction
  | tm ev i =>
    have hj : jLE es = true := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]; rfl
    have hk : jRE es = false := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]; rfl
    simp only [nwBr] at ho
    split at ho
    · rename_i hgap
      have ht : y.hi = v.e := by
        cases b with
        | ob => cases ho; rfl
        | wd u =>
          simp only [tmNew] at ho
          split at ho
          · cases ho
            simp [SC.Phi.Rec.absorb,evR,Item.lo,Item.hi] at *
            omega
          · contradiction
      simp only [gapB,Item.lo] at hgap
      simp [fee,hj,hk,ht]
      omega
    · contradiction

def west (u : Move d) := if jLE u.events then u.left.hi else u.result.lo

def east (u : Move d) := if jRE u.events then u.right.lo else u.result.hi

theorem fee_le (hd : 2 ≤ d) (hg : 2 ≤ g) {xs : List (Item d)} (hi : SC.Phi.Inv g xs)
    {u : Move d} (hu : u ∈ moves g xs) :
    u.word.s - west u + (east u - u.word.e) ≤ 2 * (g+1) + (u.runs.map D3.Run.len).sum := by
  obtain ⟨hf,hE,hy⟩ := move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hu
  change focus xs = _ at hf
  have hw := (focus_spec hf).1
  have hl := hi.gap
  rw [hw] at hl
  have hh := gap_win hl
  have hm : .wd u.word ∈ xs := by rw [hw]; simp
  have hb : u.left ∈ xs := by rw [hw]; simp
  have hc : u.right ∈ xs := by rw [hw]; simp
  exact result_fee hd ⟨hg,hi.lohi _ hb,hi.lohi _ hc,hh.1,hh.2,hi.lohi _ hm,
    (hi.pos _ (mem_words hm)).2⟩ hE hy


end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
