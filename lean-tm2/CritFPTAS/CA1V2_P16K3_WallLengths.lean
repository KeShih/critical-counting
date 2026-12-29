import CritFPTAS.CA1V2_P16K3_WallRoutes
import CritFPTAS.CA1V2_P16K3_RunDecay
import CritFPTAS.CA1V2_P7K_S4_b_Walls

/-! # Run lengths of the frozen attachments

Count the lengths of all living words and every attachment before
slicing the result. Each step increments this sum by its run time.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Frozen
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 D3 P3 P3.Coordinates P12.altCodex P21.Path
open private P12.altCodex.run_len P12.altCodex.run_rec from CritFPTAS.CA1V2_P12_alt_codex_Moves
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d g t : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}

private def hoursI : Item d → ℕ
  | .wd x => x.l
  | .ob _ _ att => (att.map (·.l)).sum

private def earned (b c : Item d) (l r : Bool) (y : Item d) (n : ℕ) : Prop :=
  hoursI y = n + (if l then hoursI b else 0) + (if r then hoursI c else 0)

private theorem close_hours {a : SC.Phi.Rec d} {xs : List (Side d)} {mk : Bool}
    (h : clNew b a mk xs l r c = some y) : earned b c l r y a.l := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · cases b <;> cases c <;> cases l <;> cases r <;>
      simp [attNew] at h <;> subst y <;>
      simp [earned,hoursI,jw,SC.Phi.Rec.absorb] <;> omega
  · rename_i hq
    obtain ⟨st,_,rfl⟩ := Option.map_eq_some_iff.mp h
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [earned,hoursI,jw,jo,SC.Phi.Rec.absorb] at hq ⊢
    omega

private theorem pair_hours {a : SC.Phi.Rec d} {xs : List (Side d)}
    {ls rs : Option (ℕ × ℕ)} (h : nwPair g b v c a xs ls rs es = some y) :
    earned b c (jLE es) (jRE es) y
      (a.l + ((es.filterMap (runEvent ls rs)).map D3.Run.len).sum) := by
  have main {o o' : ROut d} (h : pairNew b v c a xs o o' = some y)
      (ll : jLE es = isExh o) (rr : jRE es = isExh o')
      (hc : ((es.filterMap (runEvent ls rs)).map D3.Run.len).sum = countRun o + countRun o') :
      earned b c (jLE es) (jRE es) y
        (a.l + ((es.filterMap (runEvent ls rs)).map D3.Run.len).sum) := by
    rw [ll,rr,hc,← Nat.add_assoc]
    simp only [pairNew,applyRun_j] at h
    have he := close_hours h
    rwa [(P12.altCodex.run_rec ..).2,(P12.altCodex.run_rec ..).2] at he
  unfold nwPair at h
  split at h
  · exact main h rfl rfl rfl
  · rename_i p b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := P12.altCodex.run_len (ls:=some (p,b')) (rs:=none) rfl ho
    exact main h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
      (by simp [hz,he,countRun])
  · rename_i q b' e
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := P12.altCodex.run_len (ls:=none) (rs:=some (q,b')) rfl ho
    exact main h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
      (by simp [hz,he,countRun])
  · rename_i p b' q c' e e'
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,he⟩ := P12.altCodex.run_len (ls:=some (p,b')) (rs:=some (q,c')) rfl ho
    obtain ⟨z',hz',he'⟩ := P12.altCodex.run_len (ls:=some (p,b')) (rs:=some (q,c')) rfl ho'
    exact main h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1]) (by simp [hz,hz',he,he'])
  · contradiction

private theorem local_hours (hy : nw g b v c es = some y) :
    earned b c (jLE es) (jRE es) y (v.l + ((eventRuns v es).map D3.Run.len).sum) := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨he,hcl⟩ := brOf_spec hB
  unfold eventRuns
  rw [hB,he]
  cases B with
  | fin ev wi st mk =>
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp [earned,hoursI,brEvs,evR,jLE_of_clean (show clean ev from hcl),
      jRE_of_clean (show clean ev from hcl)]
  | pair ev wi xs a z tail =>
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    exact pair_hours (a := evR v ev wi) ho
  | tp ev =>
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    simp only [nwBr] at ho
    split at ho
    · cases c with
      | ob => cases ho; simp [earned,hoursI,jLE,jRE,isJL,isJR,evR]
      | wd u =>
        cases hu : u.st <;> simp [tpNew,hu] at ho <;> subst y <;>
          simp [earned,hoursI,jLE,jRE,isJL,isJR,SC.Phi.Rec.absorb,evR]
    · contradiction
  | tm ev i =>
    simp only [brEvs,jLE_clean (show clean ev from hcl),jRE_clean (show clean ev from hcl)]
    simp only [nwBr] at ho
    split at ho
    · cases b with
      | ob => cases ho; simp [earned,hoursI,jLE,jRE,isJL,isJR,evR,add_comm]
      | wd u =>
        simp only [tmNew] at ho
        split at ho
        · cases ho
          simp [earned,hoursI,jLE,jRE,isJL,isJR,SC.Phi.Rec.absorb,evR]
        · contradiction
    · contradiction

private theorem move_hours {xs : List (Item d)} {m : Move d} (hm : m ∈ moves g xs) :
    (m.work.map hoursI).sum = (xs.map hoursI).sum + (m.runs.map D3.Run.len).sum := by
  obtain ⟨hf,_,hy⟩ := move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hm
  change focus xs = _ at hf
  have he := local_hours hy
  rw [show eventRuns m.word m.events = m.runs from rfl] at he
  unfold earned at he
  rw [(focus_spec hf).1,Move.work]
  unfold wrap
  split_ifs at he ⊢ <;>
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    <;> simp only [show hoursI (.wd m.word) = m.word.l from rfl] <;> omega

private theorem route_hours {xs ys : List (Item d)} {q : List (P21.Path.Choice d)}
    (hr : Route g xs q ys) :
    (ys.map hoursI).sum = (xs.map hoursI).sum + Spread.duration q := by
  induction hr with
  | nil => rfl
  | @cons xs ys z q hz _ ih =>
    have hm : z.1 ∈ moves g xs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)
    rw [ih,move_hours hm]
    simp [Spread.duration,add_assoc]

private theorem duration_eq (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (i : P21.Path.Index d x.t) :
    WallRun.time (replayAt L p x P i) = Spread.duration i.2 := by
  unfold WallRun.time replayAt
  rw [perform_steps,show (start L p x P i.1.src).steps = [] from rfl,List.nil_append,
    List.map_map,Spread.duration]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_def,WallRun.hours,Move.record,List.map_map]
  rfl

private theorem filter_bound (att : List (SC.Phi.Rec d)) (p : SC.Phi.Rec d → Bool) :
    ((att.filter p).map (·.l)).sum ≤ (att.map (·.l)).sum := by
  induction att with
  | nil => exact le_rfl
  | cons u att ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

private theorem mem_hours {xs : List (Item d)} (h : y ∈ xs) :
    hoursI y ≤ (xs.map hoursI).sum := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem lengths (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    {i : P21.Path.Index d x.t} (hi : i ∈ indices L p x P)
    {bs : List (D4.Block d)} {B : D4.Block d} {lo hi' : ℕ} {att : List (SC.Phi.Rec d)}
    (hbs : bs ∈ D4.group L.block.g (replayAt L p x P i) (replayAt L p x P i).work [])
    (hb : B ∈ bs) (he : B.terminal = .ob lo hi' att) :
    (att.map (·.l)).sum ≤ Spread.duration i.2 ∧
      WallRun.time (replayAt L p x P i) = Spread.duration i.2 := by
  obtain ⟨_,ys,hr,_⟩ := (mem_indices L p x P).mp hi
  have heq : (replayAt L p x P i).work = ys := hr.work (a := start L p x P i.1.src) P
  have hz : ((start L p x P i.1.src).work.map hoursI).sum = 0 := by
    let S := insert 0 (insert x.t P)
    let U := D2.support p.R i.1.src
    change (((spans L.block.g x.t (U ∪ S)).map (item p.R i.1.src S)).map hoursI).sum = 0
    generalize spans L.block.g x.t (U ∪ S) = zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.add_zero]
      unfold item
      split <;> rfl
  have ht := route_hours hr
  rw [hz,zero_add,← heq] at ht
  obtain ⟨l,r,rs,_,hu,_,rfl⟩ := P7K.S4.wall_terminal _ _ _ hbs _ hb lo hi' att he
  exact ⟨(filter_bound _ _).trans ((mem_hours hu).trans ht.le),duration_eq L p x P i⟩

end CritFPTAS.CA1V2J.P16.P16K3.Frozen
end
