import CritFPTAS.CA1V2_P16K3_WallEvents
import CritFPTAS.CA1V2_P16K3_WallMove
import CritFPTAS.CA1V2_P12_alt_codex_Moves

/-! # Charging the unbounded offsets once

An active word can emit a row B1, C1, or C3 only when its working
interval list is empty. The event appends a working interval. A join
preserves every such interval, so it cannot restore the credit.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
open P3 P3.Coordinates P12.altCodex
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d g : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}
  {o : ROut d} {B : Br d} {u : WWord d}

private def mark : Br d → List (ℕ × ℕ)
  | .fin _ wi _ _ | .pair _ wi _ _ _ _ => wi
  | _ => []

def freeSlots (v : WWord d) := if v.wint = [] then v.span else 0

private def rowBound (v : WWord d) (B : Br d) :=
  ((brPre B).map lengthE).sum ≤ freeSlots v ∧
    (mark B = [] → ((brPre B).map lengthE).sum = 0)

private theorem chain_bound {p : ℕ} {row : Ev d} (he : lengthE row = 0)
    (h : chBr v [row] p es = some B) : rowBound v B := by
  have hz : ((brPre B).map lengthE).sum = 0 := by
    rcases chBr_pre h with heq|⟨e,hc,heq⟩
    · simp [heq,he]
    have : lengthE e = 0 := by cases e <;> first | rfl | contradiction
    simp [heq,he,this]
  simp [rowBound,hz]

private theorem row_bound (hp : v.StPos) (hw : lemmaN_WI v)
    (hc : es ∈ coreEvs g b v c) (hb : brOf v es = some B) : rowBound v B := by
  cases ht : v.st <;> cases hm : v.mrk <;>
    simp only [coreEvs,hm,ht,List.mem_append,List.mem_map,List.mem_flatMap,
      List.mem_singleton] at hc <;>
    simp only [WWord.StPos,ht] at hp
  case U1.false x =>
    rcases hc with ((⟨tail,_,rfl⟩|⟨j,h,rfl⟩)|⟨tail,_,rfl⟩)|⟨tail,_,rfl⟩
    · simp only [brOf,hm,ht] at hb
      exact chain_bound rfl hb
    · have hpos := side_mem_iff.mp (List.mem_filter.mp h).1
      have hi := hw.2.1 (by simp [ht,lemmaN_clean])
      simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp [rowBound,mark,brPre,lengthE,freeSlots,hi,SC.Phi.Rec.span]
      omega
    all_goals
      simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp [rowBound,mark,brPre,lengthE]
  case U2.false i flag =>
    have hi := hw.2.1 (by simp [ht,lemmaN_clean])
    rcases hc with ((h|h)|⟨j,h,tail,_,rfl⟩)|⟨tail,_,rfl⟩
    · cases flag with
      | F =>
        change es ∈ (chainEvs g b v c i).map (.rowC0 :: ·) at h
        obtain ⟨tail,_,rfl⟩ := List.mem_map.mp h
        simp only [brOf,hm,ht] at hb
        exact chain_bound rfl hb
      | M =>
        obtain rfl := List.mem_singleton.mp h
        simp only [brOf,hm,ht,Option.some.injEq] at hb
        subst B
        simp [rowBound,mark,brPre,lengthE]
    · cases flag with
      | F => contradiction
      | M =>
        simp only [List.mem_append,List.mem_map,List.mem_flatMap] at h
        rcases h with ⟨l,_,j,hj,rfl⟩|⟨l,_,tail,_,rfl⟩
        · have hpos := side_mem_iff.mp hj
          simp only [brOf,hm,ht,Option.some.injEq] at hb
          subst B
          simp [rowBound,mark,brPre,lengthE,freeSlots,hi,SC.Phi.Rec.span]
          omega
        · simp only [brOf,hm,ht,Option.some.injEq] at hb
          subst B
          simp [rowBound,mark,brPre,lengthE]
    · have hpos := side_mem_iff.mp h
      simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp [rowBound,mark,brPre,lengthE,freeSlots,hi,SC.Phi.Rec.span]
      omega
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp [rowBound,mark,brPre,lengthE]
  case U2.true i flag =>
    rcases hc with h|⟨tail,_,rfl⟩
    · cases flag with
      | F => contradiction
      | M =>
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        simp only [brOf,hm,ht,Option.some.injEq] at hb
        subst B
        simp [rowBound,mark,brPre,lengthE]
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp [rowBound,mark,brPre,lengthE]
  case U3.false x i =>
    rcases hc with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      simp only [brOf,hm,ht,Option.some.injEq] at hb <;>
      subst B <;> simp [rowBound,mark,brPre,lengthE]
  all_goals subst es; simp only [brOf,hm,ht,Option.some.injEq] at hb; try contradiction
  all_goals subst B; simp [rowBound,mark,brPre,lengthE]

private def Saved (b c : Item d) (l r : Bool) (y : Item d) (wi : List (ℕ × ℕ)) :=
  ∀ w, y = .wd w → w.wint = [] → wi = [] ∧
    (l = true → ∀ z, b = .wd z → z.wint = []) ∧
    (r = true → ∀ z, c = .wd z → z.wint = [])

private theorem save_close {a : SC.Phi.Rec d} {xs : List (Side d)} {mk : Bool}
    (h : clNew b a mk xs l r c = some y) : Saved b c l r y a.wint := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · intro w hw
    subst y
    cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at h
  · obtain ⟨st,_,rfl⟩ := Option.map_eq_some_iff.mp h
    intro w hw
    obtain rfl := Item.wd.inj hw
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jw,SC.Phi.Rec.absorb]
    tauto

private theorem run_info {p n k : ℕ} {dir : Dir} {e : Ev d}
    {ls rs : Option (ℕ × ℕ)} (hs : (if dir = .L then ls else rs) = some (p,k))
    (h : decRun g p k n dir e = some o) :
    ∃ z, runEvent ls rs e = some z ∧ z.len = lengthE e := by
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals
    split at h
    · rename_i h₁
      obtain ⟨rfl,_⟩ := h₁
      cases Option.some.inj h
      simp [runEvent,hs,lengthE]
    · contradiction

private theorem save_pair {a : SC.Phi.Rec d} {xs : List (Side d)}
    {ls rs : Option (ℕ × ℕ)} (h : nwPair g b v c a xs ls rs es = some y) :
    Saved b c (jLE es) (jRE es) y a.wint ∧
    ((es.filterMap (runEvent ls rs)).map D3.Run.len).sum = (es.map lengthE).sum := by
  have main {o o' : ROut d} (h : pairNew b v c a xs o o' = some y)
      (ll : jLE es = isExh o) (rr : jRE es = isExh o') :
      Saved b c (jLE es) (jRE es) y a.wint := by
    rw [ll,rr]
    simp only [pairNew,applyRun_j] at h
    have he := save_close h
    have eq : (applyRun .R (applyRun .L a xs o).1 (applyRun .L a xs o).2.1 o').1.wint = a.wint := by
      cases o <;> cases o' <;> rfl
    rwa [eq] at he
  unfold nwPair at h
  split at h
  · exact ⟨main h rfl rfl,rfl⟩
  · rename_i p b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := run_info (ls:=some (p,b')) (rs:=none) rfl ho
    exact ⟨main h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh]),
      by simp [hz,he]⟩
  · rename_i q b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := run_info (ls:=none) (rs:=some (q,b')) rfl ho
    exact ⟨main h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1]),
      by simp [hz,he]⟩
  · rename_i p b' q c' e e'
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := run_info (ls:=some (p,b')) (rs:=some (q,c')) rfl ho
    obtain ⟨z',hz',he'⟩ := run_info (ls:=some (p,b')) (rs:=some (q,c')) rfl ho'
    exact ⟨main h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1]),
      by simp [hz,hz',he,he']⟩
  · contradiction

private theorem local_save (hB : brOf v es = some B) (ho : nwBr g b v c B = some y) :
    Saved b c (jLE es) (jRE es) y (v.wint ++ mark B) ∧
      (es.map lengthE).sum = ((brPre B).map lengthE).sum + ((eventRuns v es).map Run.len).sum := by
  obtain ⟨he,hcl⟩ := brOf_spec hB
  unfold eventRuns
  rw [hB,he]
  cases B with
  | fin ev wi st mk =>
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp [Saved,mark,brPre,brEvs,evR,jLE_of_clean (show clean ev from hcl),
      jRE_of_clean (show clean ev from hcl)]
  | pair ev wi xs a z tail =>
    obtain ⟨hw,heq⟩ := save_pair ho
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    exact ⟨hw, by simp [brPre,heq]⟩
  | tp ev =>
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    refine ⟨?_,by simp [brPre,lengthE]⟩
    simp only [nwBr] at ho
    split at ho
    · cases c with
      | ob => cases ho; simp [Saved]
      | wd u =>
        cases hu : u.st <;> simp [tpNew,hu] at ho <;> subst y <;>
          simp [Saved,jLE,jRE,isJL,isJR,mark,SC.Phi.Rec.absorb,evR]
    · contradiction
  | tm ev i =>
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    refine ⟨?_,by simp [brPre,lengthE]⟩
    simp only [nwBr] at ho
    split at ho
    · cases b with
      | ob => cases ho; simp [Saved]
      | wd u =>
        simp only [tmNew] at ho
        split at ho
        · cases ho
          simp [Saved,jLE,jRE,isJL,isJR,mark,SC.Phi.Rec.absorb,evR]
        · contradiction
    · contradiction

theorem event_bound (hp : v.StPos) (hw : lemmaN_WI v) (hc : es ∈ coreEvs g b v c)
    (hy : nw g b v c es = some y) :
    (es.map lengthE).sum ≤ freeSlots v + ((eventRuns v es).map Run.len).sum ∧
    (∀ w, y = .wd w → w.wint = [] → v.wint = [] ∧
      (es.map lengthE).sum = ((eventRuns v es).map Run.len).sum ∧
      (jLE es = true → ∀ z, b = .wd z → z.wint = []) ∧
      (jRE es = true → ∀ z, c = .wd z → z.wint = [])) := by
  have hdec := Option.bind_eq_some_iff.mp hy
  obtain ⟨hB,ho⟩ := Classical.choose_spec hdec
  obtain ⟨hs,he⟩ := local_save hB ho
  obtain ⟨hl,hm⟩ := row_bound hp hw hc hB
  refine ⟨he.le.trans (Nat.add_le_add_right hl _),?_⟩
  intro w hy hw
  obtain ⟨hwr,hjl,hjr⟩ := hs w hy hw
  obtain ⟨hv,hz⟩ := List.append_eq_nil_iff.mp hwr
  exact ⟨hv,by rw [he,hm hz,zero_add],hjl,hjr⟩

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
