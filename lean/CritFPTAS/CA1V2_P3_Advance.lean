import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Join
import CritFPTAS.CA1V2_P3_Transport

/-! # P3. Translation of the tables after a paired move -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d m t g n : ℕ} {C : Cut} {l l' : Layer d} {s : Source d t} {r r' : Move d}

theorem Related.neighbor (h : C.Related l l') {z : Item d} (hz : z ∈ l.work) {k : ℕ}
    {j : Bool} (hj : j = true → C.offset z.lo = k) :
    l'.neighbor j (C.move z) = transport k (l.neighbor j z) := by
  cases j with
  | false => rfl
  | true =>
    rw [← hj rfl]
    cases z with
    | ob => rfl
    | wd v =>
      simp only [move_wd,Layer.neighbor,shW_st,show (Item.wd v).lo = v.s from rfl,
        funext (h.free _ hz),trans_expose]

theorem Related.product (h : C.Related l l') (hg : 2 ≤ g) (hi : SC.Phi.Inv g l.work)
    (hm : r ∈ moves g l.work) (hc : C.Common r) :
    l'.product (C.translated r) = transport (C.offset r.word.s) (l.product r) := by
  obtain ⟨hf,_,hy⟩ := move_focus hm
  have hw := (focus_spec hf).1
  have hv : .wd r.word ∈ l.work := by rw [hw]; simp
  have hb : r.left ∈ l.work := by rw [hw]; simp
  have hr : r.right ∈ l.work := by rw [hw]; simp
  obtain ⟨hs,hp⟩ := hi.pos r.word (mem_words hv)
  have h₁ := runs_safe hg hs hp hy
  let k := C.offset r.word.s
  change (((primary (shW k r.word) (l'.free (shW k r.word)) r.events).times
    (runProduct (eventRuns (shW k r.word) r.events))).times
    (l'.neighbor (jRE r.events) (C.move r.right))).times (l'.neighbor (jLE r.events) (C.move r.left)) = _
  rw [h.neighbor hb hc.left,h.neighbor hr hc.right,funext (h.free _ hv),runs_shift,
    trans_runProduct _ h₁,primary_shift _ hs hp,trans_times,trans_times,trans_times]
  rfl

theorem related_apply (h : C.Related l l') (hg : 2 ≤ g) (hi : SC.Phi.Inv g l.work)
    (hm : r ∈ moves g l.work) (hc : C.Common r) (hy : C.live g 0 r) (hi' : SC.Phi.Inv g r.work) :
    C.Related (l.applyMove r) (l'.applyMove (C.translated r)) := by
  have hp := h.product hg hi hm hc
  have hw (l : Layer d) (r : Move d) : (l.applyMove r).work = r.work := by
    unfold Layer.applyMove
    cases r.result <;> rfl
  have hy₁ : r.result ∈ r.work := by simp [Move.work,wrap]
  constructor
  · rw [hw,hw,translated_work]
  · have hr : (C.translated r).result = C.move r.result := rfl
    unfold Layer.applyMove
    rw [hr,hp]
    cases he : r.result with
    | ob =>
      have ho : isOb r.result = true := by rw [he]; rfl
      rw [common_hull hc ho,hc.ob ho,transport_zero]
      exact congrArg (List.cons _) h.frozen
    | wd => exact h.frozen
  · rw [hw]
    intro v hv σ
    have hr : (C.translated r).result = C.move r.result := rfl
    unfold Layer.applyMove
    rw [hr,hp]
    by_cases hv' : .wd v = r.result
    · have he : C.offset v.s = C.offset r.word.s := by rw [← hc.output,← hv']; rfl
      rw [← hv',move_wd]
      simp only [Function.update_self,shW_st,he,sh_multiplier]
    · have ht := h.free v ((old_or_result hm hv).resolve_right hv') σ
      cases he : r.result with
      | ob => exact ht
      | wd u =>
        have hn : v ≠ u := by rw [he] at hv'; exact fun h => hv' (congrArg _ h)
        have hn' : shW (C.offset v.s) v ≠ shW (C.offset u.s) u := by
          intro h
          rw [he] at hy₁
          have h₁ : C.offset v.s = C.offset u.s :=
            offset_inj (hy _ hv) (hy _ hy₁) (hi'.lohi _ hv) (hi'.lohi _ hy₁)
              (by rw [move_wd,move_wd,h])
          have hs := congrArg (fun w : WWord d => w.s) h
          simp only [shW_s,h₁,Nat.add_right_cancel_iff] at hs
          have hp := Barrier.all_gaps hi'.gap hi'.lohi
          have h₀ : v.s ≤ v.e := hi'.lohi _ hv
          have h₂ : u.s ≤ u.e := hi'.lohi _ hy₁
          obtain ⟨pre,post,hw'⟩ := List.append_of_mem hv
          rw [hw'] at hp hy₁
          rcases List.mem_append.mp hy₁ with h|h
          · have : u.e+g < v.s := (List.pairwise_append.mp hp).2.2 _ h _ List.mem_cons_self
            omega
          rcases List.mem_cons.mp h with h|h
          · exact hn (Item.wd.inj h.symm)
          · have : v.e+g < u.s := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 _ h
            omega
        simp only [move_wd,Function.update_of_ne hn,Function.update_of_ne hn']
        exact ht


theorem advances (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hp : ∀ a ∈ layer L p x w n, ∀ b ∈ layer L p x w n, C.accepts L.block.g 0 a →
      C.accepts L.block.g 1 b → b.work = a.work.map C.move → unfinishedAny a.work →
      C.Pairs L.block.g a.work b.work) : C.Advances Q L p x w ρ n := by
  intro a ha b hb h₁ h₂ hl hu
  refine ⟨hp a ha b hb h₁ h₂ (Link.work Q L p x w ρ hl ha hb) hu,?_⟩
  intro i hi j hj hA _ hk
  obtain ⟨l,hL,he⟩ := layer_replay Q L p x w ρ n ha
  obtain ⟨l',hL',he'⟩ := layer_replay Q L p x w ρ n hb
  have hv := layer_valid_of_outputs Q p x L w ρ hr hg ha hL (outputs hd Q p x L w ρ hr hg n)
  have hw := hl.tables l l' hL hL'
  have hi₀ : SC.Phi.Inv L.block.g l.work := by rw [he]; exact (layer_valid p x L w hr hg ha).1
  have h₃ : i.1 ∈ moves L.block.g l.work := by rw [he]; exact branch_mem hi
  have h₄ : j.1 ∈ moves L.block.g l'.work := by rw [he']; exact branch_mem hj
  have hc := common hd hg hi₀ hv h₃ hA
  have heq := matched hg hi₀ h₃ h₄ hw.work hc hk
  refine ⟨hl.sign,hl.deg,hl.cen,?_⟩
  intro l₁ l₂ hL₁ hL₂
  have h₅ := advance_ok Q i.1 i.2 hL he (List.mem_zipIdx_iff_getElem?.mp hi)
  have h₆ := advance_ok Q j.1 j.2 hL' he' (List.mem_zipIdx_iff_getElem?.mp hj)
  rw [Option.some.inj (hL₁.symm.trans h₅),Option.some.inj (hL₂.symm.trans h₆),heq]
  exact related_apply hw hg hi₀ h₃ hc hA (child_inv L p x w hr hg ha hu (branch_mem hi))

end CritFPTAS.CA1V2J.P3.Cut
end
