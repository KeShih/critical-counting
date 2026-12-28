import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12

/-! # P12. Local accounting at a clean move

We use the same decoder as P4. For spin bounds we also keep the
length of the integrated runs and distinguish the final bare direction.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D3 P3 P3.Barrier
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {d g : ℕ} {b c : Item d} {v u : WWord d} {l r : Bool} {es : List (Ev d)}

def prepaid (f : WWord d → ℕ) (j : Bool) (b : Item d) :=
  match j, b with
  | true, .wd w => f w
  | _, _ => 0

def countRun : ROut d → ℕ
  | .none => 0
  | .succ a _ | .exh a => a

private lemma run_rec (dir : Dir) (a : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir a xs o).1.deg = a.deg ∧
    (applyRun dir a xs o).1.l = a.l + countRun o := by
  cases dir <;> cases o <;> exact ⟨rfl,rfl⟩

-- Specialize the runEvent calculation of P12_alt_agy_Layer.
private lemma run_len {p b n : ℕ} {dir : Dir} {e : Ev d} {o : ROut d}
    {ls rs : Option (ℕ × ℕ)} (hs : (if dir = .L then ls else rs) = some (p,b))
    (h : decRun g p b n dir e = some o) :
    ∃ z, runEvent ls rs e = some z ∧ z.len = countRun o := by
  cases e with
  | succ dir' a j =>
    simp only [decRun] at h
    split at h
    · rename_i h1
      obtain ⟨rfl,_⟩ := h1
      cases Option.some.inj h
      simp [runEvent,hs,countRun]
    · contradiction
  | exh dir' a =>
    simp only [decRun] at h
    split at h
    · rename_i h1
      obtain ⟨rfl,_⟩ := h1
      cases Option.some.inj h
      simp [runEvent,hs,countRun]
    · contradiction
  | _ => simp [decRun] at h

def ScalarStage (v : WWord d) (es : List (Ev d)) (u : WWord d) : Prop :=
  (∃ x, v.st = .U1 x ∧ es = [.rowB0,.sM] ∧ u.st = .CD x.piv) ∨
  (∃ i, v.st = .U2 i .F ∧ es = [.rowC0,.sM] ∧ u.st = .CD i) ∨
  (∃ i, v.st = .U2 i .M ∧ es = [.rowC0] ∧ u.st = .CD i)

structure StepData (b : Item d) (v : WWord d) (c : Item d) (u : WWord d) (l r : Bool)
    (es : List (Ev d)) (rs : List (D3.Run d)) : Prop where
  left : l = true → ∃ y, b = .wd y
  right : r = true → ∃ y, c = .wd y
  deg : u.deg = v.deg + prepaid (·.deg) l b + prepaid (·.deg) r c
  len : u.l = v.l + (rs.map D3.Run.len).sum + prepaid (·.l) l b + prepaid (·.l) r c
  two : rs.length ≤ 2
  bare : u.st.cdPiv.isSome → l = false ∧ r = false ∧ rs = [] ∧ ScalarStage v es u

private lemma no_cd {mk : Bool} {s : ℕ} {ord : List (Side d)} {j : Option ℕ}
    {st : WSt d} (h : stOf mk s ord j = some st) : st.cdPiv.isSome = false := by
  unfold stOf at h
  split at h
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  split at h
  · split at h
    · cases h; rfl
    · contradiction
  split at h
  · split at h <;> first | contradiction | cases h; rfl
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

private lemma cl_data {a : SC.Phi.Rec d} {xs : List (Side d)} {rs : List (D3.Run d)}
    (ha : a.deg = v.deg) (hl : a.l = v.l + (rs.map D3.Run.len).sum)
    (hn : rs.length ≤ 2) (hy : clNew b a v.mrk xs l r c = some (.wd u)) :
    StepData b v c u l r es rs := by
  unfold clNew at hy
  split at hy
  · contradiction
  dsimp only at hy
  split at hy
  · cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at hy
  · rename_i hno
    obtain ⟨st,hst,h⟩ := Option.map_eq_some_iff.mp hy
    cases Item.wd.inj h
    refine ⟨?_,?_,?_,?_,hn,fun hp => Bool.false_ne_true ((no_cd hst).symm.trans hp) |>.elim⟩
    · intro he
      cases b <;> simp [jo,he] at hno ⊢
    · intro he
      cases c <;> simp [jo,he] at hno ⊢
    all_goals cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jw,SC.Phi.Rec.absorb,prepaid,ha,hl] <;> omega


private lemma pair_data {a : SC.Phi.Rec d} {xs : List (Side d)} {ls rs : Option D2.Span}
    {ev : List (Ev d)}
    (ha : a.deg = v.deg) (hl : a.l = v.l)
    (hy : nwPair g b v c a xs ls rs es = some (.wd u)) :
    StepData b v c u (jLE es) (jRE es) ev (es.filterMap (runEvent ls rs)) := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some (.wd u))
      (ll : jLE es = isExh o) (rr : jRE es = isExh o')
      (hn : (es.filterMap (runEvent ls rs)).length ≤ 2)
      (hc : ((es.filterMap (runEvent ls rs)).map D3.Run.len).sum = countRun o + countRun o') :
      StepData b v c u (jLE es) (jRE es) ev (es.filterMap (runEvent ls rs)) := by
    rw [ll,rr]
    simp only [pairNew,applyRun_j] at h
    refine cl_data ?_ ?_ hn h
    · rw [(run_rec ..).1,(run_rec ..).1,ha]
    · rw [(run_rec ..).2,(run_rec ..).2,hl,hc,add_assoc]
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl (by simp) rfl
  · rename_i p b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨y,hy,he⟩ := run_len (ls:=some (p,b')) (rs:=none) rfl ho
    exact hp o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
      (by simp [hy]) (by simp [hy,he,countRun])
  · rename_i q b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨y,hy,he⟩ := run_len (ls:=none) (rs:=some (q,b')) rfl ho
    exact hp .none o h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
      (by simp [hy]) (by simp [hy,he,countRun])
  · rename_i p b' q c' e e'
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,he⟩ := run_len (ls:=some (p,b')) (rs:=some (q,c')) rfl ho
    obtain ⟨z,hz,he'⟩ := run_len (ls:=some (p,b')) (rs:=some (q,c')) rfl ho'
    exact hp o o' h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
      (by simp [hy,hz]) (by simp [hy,hz,he,he'])
  · contradiction

private lemma ch_fin {pre : List (Ev d)} {p : ℕ} {ev wi st mk}
    (h : chBr v pre p es = some (.fin ev wi st mk)) (hn : st.cdPiv.isSome) :
    ev = pre ++ [.sM] ∧ st = .CD p := by
  unfold chBr at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · split at h
    · split at h <;> cases h
      contradiction
    · cases h
  all_goals cases h

private lemma fin_cd {ev wi st mk}
    (h : brOf v es = some (.fin ev wi st mk)) (hn : st.cdPiv.isSome)
    (he : u.st = st) : ScalarStage v ev u := by
  unfold brOf at h
  split at h <;> try (cases h <;> contradiction)
  · obtain ⟨hh,ht⟩ := ch_fin h hn
    exact Or.inl ⟨_,by assumption,hh,he.trans ht⟩
  · cases h
    exact Or.inr (Or.inr ⟨_,by assumption,rfl,he⟩)
  · obtain ⟨hh,ht⟩ := ch_fin h hn
    exact Or.inr (Or.inl ⟨_,by assumption,hh,he.trans ht⟩)

variable {w : List (Item d)} {m : Move d}

theorem step_data (hm : m ∈ moves g w) (hu : m.result = .wd u) :
    StepData m.left m.word m.right u (jLE m.events) (jRE m.events) m.events m.runs := by
  have h := (Coordinates.move_focus (l := ⟨w,fun _ _ => 1,[]⟩) hm).2.2
  rw [hu] at h
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he,hcl⟩ := brOf_spec hB
  unfold Move.runs
  rw [hB,he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp only [nwBr,Option.some.injEq,Item.wd.injEq] at ho
    subst u
    rw [brEvs,jLE_of_clean hcl,jRE_of_clean hcl]
    exact ⟨by simp,by simp,rfl,rfl,Nat.zero_le _,fun hn => ⟨rfl,rfl,rfl,fin_cd hB hn rfl⟩⟩
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    exact pair_data (a:=evR m.word ev wi) rfl rfl ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases hc : m.right with
      | ob => simp [hc,tpNew] at ho
      | wd y =>
        cases hy : y.st <;> simp [hc,tpNew,hy] at ho <;> subst u <;>
          exact ⟨by simp [jLE,isJL],fun _ => ⟨y,rfl⟩,rfl,rfl,Nat.zero_le _,by simp [WSt.cdPiv]⟩
    · contradiction
  | tm ev j =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases hb : m.left with
      | ob => simp [hb,tmNew] at ho
      | wd y =>
        simp only [hb,tmNew] at ho
        split at ho
        · obtain rfl := Item.wd.inj (Option.some.inj ho)
          exact ⟨fun _ => ⟨y,rfl⟩,by simp [jRE,isJR],rfl,rfl,Nat.zero_le _,by simp [WSt.cdPiv]⟩
        · contradiction
    · contradiction

theorem finishes_without_join (hm : m ∈ moves g w) (hu : m.result = .wd u)
    (hl : jLE m.events = false) (hr : jRE m.events = false) :
    u.st.unfinished = false := by
  have hf : focus w = some (m.pre,m.left,m.word,m.right,m.post) :=
    (Coordinates.move_focus (l:=⟨w,fun _ _ => 1,[]⟩) hm).1
  obtain ⟨he,hv,_⟩ := focus_spec hf
  have h0 : unfinishedAny w = true := List.any_eq_true.mpr
    ⟨.wd m.word,by rw [he]; simp,hv⟩
  have hw : m.work ∈ (moves g w).map Move.work := List.mem_map_of_mem hm
  rw [exact_stages _ h0] at hw
  obtain ⟨o,ho,he'⟩ := List.mem_filterMap.mp hw
  change o = some m.work at he'
  subst o
  have hp := lemmaT_pot_step ho
  rw [he,Move.work,hu,hl,hr] at hp
  cases hx : u.st.unfinished
  · rfl
  · simp [pot,wrap,Item.free,Item.unf,hv,hx] at hp

end CritFPTAS.CA1V2J.P12.altCodex
end
