import CritFPTAS.CA1V2_P16K3_WallReserve

/-! # Amortized cost of the event labels along a D3 path -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
open P3 P3.Coordinates P12.altCodex
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d g : ℕ} {u : Move d} {ws : List (Item d)}

def budget (ws : List (Item d)) : ℕ := ((words ws).map freeSlots).sum

private lemma budget_append (xs ys : List (Item d)) : budget (xs ++ ys) = budget xs + budget ys := by
  simp [budget, words, List.filterMap_append]

private lemma budget_wrap (l r y : Item d) (jl jr : Bool) :
    budget (wrap l r jl jr y) + prepaid freeSlots jl l + prepaid freeSlots jr r =
      budget [l] + budget [y] + budget [r] := by
  unfold wrap
  cases jl <;> cases jr <;> cases l <;> cases r <;> cases y <;>
    simp [budget, words, prepaid] <;> ring

private lemma budget_five (xs ys : List (Item d)) (a b c : Item d) :
    budget (xs ++ a :: b :: c :: ys) = budget xs + budget [a] + budget [b] + budget [c] + budget ys := by
  cases a <;> cases b <;> cases c <;> simp [budget, words, List.filterMap_append] <;> ring

private theorem edge_credit (hu : u ∈ moves g ws) {w : WWord d} (he : u.result = .wd w)
    (hb : Bound u.left u.word u.right (jLE u.events) (jRE u.events) u.result)
    (hl : jLE u.events = true → ∀ z, u.left = .wd z → z.wint = [])
    (hr : jRE u.events = true → ∀ z, u.right = .wd z → z.wint = []) :
    w.span ≤ u.word.span + prepaid freeSlots (jLE u.events) u.left +
      prepaid freeSlots (jRE u.events) u.right + (u.word.s - west u + (east u - u.word.e)) := by
  obtain ⟨_,_,hbl,hbr⟩ := hb
  obtain ⟨hs₁,hs₂,_⟩ := step_data hu he
  have ha : west u ≤ w.s + prepaid freeSlots (jLE u.events) u.left := by
    unfold west
    split
    · rename_i hj
      obtain ⟨z,hz⟩ := hs₁ hj
      have hi := hl hj z hz
      have hq := hbl hj
      simp only [he,hz,Item.lo] at hq
      simp only [hz,hj,Item.hi,prepaid,freeSlots,hi,if_true,SC.Phi.Rec.span]
      omega
    · simp [he,Item.lo]
  have hc : w.e ≤ east u + prepaid freeSlots (jRE u.events) u.right := by
    unfold east
    split
    · rename_i hj
      obtain ⟨z,hz⟩ := hs₂ hj
      have hi := hr hj z hz
      have hq := hbr hj
      simp only [he,hz,Item.hi] at hq
      simp only [hz,hj,Item.lo,prepaid,freeSlots,hi,if_true,SC.Phi.Rec.span]
      omega
    · simp [he,Item.hi]
  unfold SC.Phi.Rec.span
  omega

theorem credit (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g ws)
    (hw : ∀ v ∈ words ws, lemmaN_WI v) (hu : u ∈ moves g ws) :
    budget u.work + (u.events.map lengthE).sum ≤
      budget ws + 2*(g+1) + 2*(u.runs.map Run.len).sum := by
  let L : Layer d := ⟨ws,fun _ _ => 0,[]⟩
  obtain ⟨hf,hE,hy⟩ := move_focus (l := L) hu
  change focus ws = _ at hf
  have hws := (focus_spec hf).1
  have hl := hi.gap
  rw [hws] at hl
  have hh := gap_win hl
  have hm : .wd u.word ∈ ws := by rw [hws]; simp
  have hb : u.left ∈ ws := by rw [hws]; simp
  have hc : u.right ∈ ws := by rw [hws]; simp
  have good (b) (h : b ∈ ws) : Good L b := by
    rintro v rfl
    exact ⟨fun _ _ _ _ => rfl,(hi.pos v (mem_words h)).2⟩
  have hpos := (hi.pos _ (mem_words hm)).2
  have hbound := (Coordinates.result hd ⟨hg,hi.lohi _ hb,hi.lohi _ hc,
    hh.1,hh.2,hi.lohi _ hm,hpos⟩ (good _ hb) (good _ hc) (fun _ _ _ _ => rfl) hE hy).1
  obtain ⟨hs,hj⟩ := event_bound hpos (hw _ (mem_words hm)) hE hy
  have hrun : eventRuns u.word u.events = u.runs := rfl
  rw [hrun] at hs hj
  have hfee := fee_le hd hg hi hu
  have h₀ := budget_wrap u.left u.right u.result (jLE u.events) (jRE u.events)
  rw [Move.work,budget_append,budget_append,hws,budget_five]
  have h₁ : budget [.wd u.word] = freeSlots u.word := by simp [budget,words]
  cases he : u.result with
  | ob a b att =>
    have hz : budget [u.result] = 0 := by simp [he,budget,words]
    rw [he] at h₀ hz
    omega
  | wd w =>
    rw [he] at h₀
    by_cases hiw : w.wint = []
    · obtain ⟨hcl,heq,hleft,hright⟩ := hj _ he hiw
      have hlc := edge_credit hu he hbound hleft hright
      have hz : budget [.wd w] = w.span := by simp [budget,words,freeSlots,hiw]
      rw [show freeSlots u.word = u.word.span by simp [freeSlots,hcl]] at h₁
      omega
    · have hz : budget [.wd w] = 0 := by simp [budget,words,freeSlots,hiw]
      omega

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
