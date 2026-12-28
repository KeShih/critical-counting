import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Join

/-! # P3. Preservation of the event list on translating a window -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d g : ℕ} {b c b' c' y : Item d} {v : WWord d} {es : List (Ev d)}

private theorem run_tape (g p p' i n : ℕ) (dir : Dir) :
    ((runOut g p i n dir : List (ROut d)).map (runEv dir)) =
    ((runOut g p' i n dir : List (ROut d)).map (runEv dir)) := by
  unfold runOut
  split <;> simp only [List.map_append,List.map_flatMap,List.map_map] <;> rfl

private theorem pair_tape (g : ℕ) (b : Item d) (v : WWord d) (c : Item d)
    (ls rs : Option D3.Span) :
    pairEvs g b v c ls rs = ((oLs g b v ls).map (runEv .L)).flatMap
      fun l => ((oRs g v c rs).map (runEv .R)).map fun r => l ++ r := by
  simp only [pairEvs,List.flatMap_map,List.map_map,Function.comp_def]

theorem pair_shifted (k g : ℕ) (b : Item d) (v : WWord d) (c : Item d)
    (ls rs : Option D3.Span) :
    pairEvs g (shI k b) (shW k v) (shI k c) (ls.map (shP k)) (rs.map (shP k)) =
      pairEvs g b v c ls rs := by
  have h₁ : (oLs g (shI k b) (shW k v) (ls.map (shP k))).map (runEv .L) =
      (oLs g b v ls).map (runEv .L) := by
    rcases ls with _|⟨p,i⟩
    · rfl
    · simp only [Option.map_some,shP,oLs,gapB_shL]
      exact run_tape ..
  have h₂ : (oRs g (shW k v) (shI k c) (rs.map (shP k))).map (runEv .R) =
      (oRs g v c rs).map (runEv .R) := by
    rcases rs with _|⟨p,i⟩
    · rfl
    · simp only [Option.map_some,shP,oRs,gapB_shR]
      exact run_tape ..
  rw [pair_tape,h₁,h₂,← pair_tape]

theorem chain_shifted (k g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (p : ℕ) :
    chainEvs g (shI k b) (shW k v) (shI k c) (p+k) = chainEvs g b v c p := by
  have hs (x) : sdEvs g (shI k b) (shW k v) (shI k c) (p+k) x = sdEvs g b v c p x := by
    unfold sdEvs
    rw [sdRuns_sh]
    simp only [pair_shifted]
  simp only [chainEvs,gapB_shL,gapB_shR,hs]

theorem sides_shifted (d k i n : ℕ) :
    sidesRange d (i+k) n = (sidesRange d i n).map (shS k) := by
  induction n generalizing i with
  | zero => simp [sidesRange]
  | succ n ih =>
    unfold sidesRange at *
    rw [List.range'_succ,List.range'_succ,List.flatMap_cons,List.flatMap_cons,List.map_append,
      show i+k+1 = i+1+k by omega,ih,List.map_map]
    rfl

private theorem filtered (k i n : ℕ) (x : Side d) :
    ((sidesRange d (i+k) n).filter fun y => decide (y ≠ shS k x)) =
      ((sidesRange d i n).filter fun y => decide (y ≠ x)).map (shS k) := by
  have he (z : Side d) : shS k z ≠ shS k x ↔ z ≠ x := by
    cases z; cases x; simp [shS]
  rw [sides_shifted,List.filter_map]
  simp only [Function.comp_def,he]

theorem core_shifted (k g : ℕ) (b : Item d) (v : WWord d) (c : Item d) :
    coreEvs g (shI k b) (shW k v) (shI k c) = coreEvs g b v c := by
  have hp (i j p q : ℕ) :
      pairEvs g (shI k b) (shW k v) (shI k c) (some (i+k,p)) (some (j+k,q)) =
        pairEvs g b v c (some (i,p)) (some (j,q)) :=
    pair_shifted k g b v c (some (i,p)) (some (j,q))
  have hl (i p : ℕ) :
      pairEvs g (shI k b) (shW k v) (shI k c) (some (i+k,p)) none =
        pairEvs g b v c (some (i,p)) none :=
    pair_shifted k g b v c (some (i,p)) none
  have hr (i p : ℕ) :
      pairEvs g (shI k b) (shW k v) (shI k c) none (some (i+k,p)) =
        pairEvs g b v c none (some (i,p)) :=
    pair_shifted k g b v c none (some (i,p))
  have he : v.e+k+1-(v.s+k) = v.e+1-v.s := by omega
  cases hm : v.mrk <;> cases ht : v.st
  all_goals try casesm FM
  all_goals simp only [coreEvs,shW_mrk,hm,shW_st,ht,shSt,shS_piv,shW_s,shW_e,he,
    Nat.add_sub_add_right,chain_shifted,hp,hl,hr]
  all_goals try rw [filtered]
  all_goals simp only [sides_shifted,List.map_map,List.flatMap_map,Function.comp_def,shS_piv,
    shS_lab,Nat.add_sub_add_right]


/-- Only the branch-specific run budgets or equality tests can change
when an unjoined neighbour moves. -/
def permits (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) : Br d → Prop
  | .pair _ _ _ ls rs tail => tail ∈ pairEvs g b v c ls rs
  | .tp _ => gapB (.wd v) c = g
  | .tm .. => gapB b (.wd v) = g
  | .fin .. => True

private theorem chain_change {ev : List (Ev d)} {p : ℕ}
    (h : es ∈ chainEvs g b v c p)
    (hp : ∀ B, chBr v ev p es = some B → permits g b' v c' B) : es ∈ chainEvs g b' v c' p := by
  simp only [chainEvs,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map] at h ⊢
  rcases h with (rfl|⟨⟨js,bk,fw⟩,hj,tail,ht,rfl⟩)|h|h
  · exact Or.inl (Or.inl rfl)
  · refine Or.inl (Or.inr ⟨(js,bk,fw),hj,tail,?_,rfl⟩)
    rcases js with _ | ⟨j,_|⟨j',js⟩⟩
    · exact hp _ (by rw [chBr]; simp)
    · exact hp _ (by rw [chBr]; simp)
    · exact ht
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Or.inr (Or.inl (by rw [if_pos (show gapB (.wd v) c' = g from hp _ rfl)]; simp))
    · contradiction
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Or.inr (Or.inr (by rw [if_pos (show gapB b' (.wd v) = g from hp _ rfl)]; simp))
    · contradiction

theorem core_change (h : es ∈ coreEvs g b v c)
    (hp : ∀ B, brOf v es = some B → permits g b' v c' B) : es ∈ coreEvs g b' v c' := by
  cases hm : v.mrk <;> cases ht : v.st
  all_goals try casesm FM
  all_goals simp only [coreEvs,hm,ht,List.mem_append,List.mem_flatMap,List.mem_map] at h ⊢
  all_goals try exact h
  all_goals simp only [brOf,hm,ht] at hp
  case false.U1 =>
    rcases h with ((⟨t,h,rfl⟩|h)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨_,chain_change h hp,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨_,hp _ rfl,rfl⟩)
    · exact Or.inr ⟨_,hp _ rfl,rfl⟩
  case false.U2.F =>
    rcases h with ((⟨t,h,rfl⟩|h)|⟨j,hj,t,_,rfl⟩)|⟨t,_,rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨_,chain_change h hp,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨_,hj,_,hp _ rfl,rfl⟩)
    · exact Or.inr ⟨_,hp _ rfl,rfl⟩
  case false.U2.M =>
    rcases h with ((h|(h|⟨j,hj,t,_,rfl⟩))|⟨j,hj,t,_,rfl⟩)|⟨t,_,rfl⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨_,hj,_,hp _ rfl,rfl⟩)))
    · exact Or.inl (Or.inr ⟨_,hj,_,hp _ rfl,rfl⟩)
    · exact Or.inr ⟨_,hp _ rfl,rfl⟩
  all_goals
    rcases h with h|⟨t,_,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,hp _ rfl,rfl⟩


def Room (g : ℕ) (b c b' c' y : Item d) (l r : Bool) : Prop :=
  (b' = b ∨ (l = false ∧ b'.hi+g < y.lo)) ∧
  (c' = c ∨ (r = false ∧ y.hi+g < c'.lo))

private theorem dec_mem {g p i n : ℕ} {dir : Dir} {e : Ev d} {o : ROut d}
    (h : decRun g p i n dir e = some o) : o ∈ runOut g p i n dir ∧ runEv dir o = [e] := by
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with ht
  all_goals obtain ⟨rfl,h₁⟩ := ht
  all_goals cases h
  · rename_i a j
    refine ⟨?_,rfl⟩
    rw [runOut,if_pos (by omega)]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨j,by simp [SC.Phi.labels],rfl⟩⟩)
  · obtain ⟨hn,rfl⟩ := h₁
    exact ⟨by simp [runOut,hn],rfl⟩

private theorem adjustL {p : ℕ} {e : Ev d} {o : ROut d} (hp : v.s ≤ p)
    (h : decRun g p (p-v.s) (gapB b (.wd v)) .L e = some o)
    (hr : b' = b ∨ isExh o = false ∧ b'.hi+g < endL v.s o) :
    o ∈ oLs g b' v (some (p,p-v.s)) := by
  apply (dec_mem (e := e) (dir := .L) (g := g) (p := p) (i := p-v.s)
    (n := gapB b' (.wd v)) (o := o) ?_).1
  rcases hr with rfl|⟨hl,hr⟩
  · exact h
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with ht
  all_goals obtain ⟨rfl,h₁⟩ := ht
  all_goals cases h
  · simp only [endL] at hr
    simp only [decRun,true_and]
    rw [if_pos (by simp only [gapB,Item.lo]; omega)]
  · contradiction

private theorem adjustR {q : ℕ} {e : Ev d} {o : ROut d} (hq : q ≤ v.e)
    (h : decRun g q (v.e-q) (gapB (.wd v) c) .R e = some o)
    (hr : c' = c ∨ isExh o = false ∧ endR v.e o+g < c'.lo) :
    o ∈ oRs g v c' (some (q,v.e-q)) := by
  apply (dec_mem (e := e) (dir := .R) (g := g) (p := q) (i := v.e-q)
    (n := gapB (.wd v) c') (o := o) ?_).1
  rcases hr with rfl|⟨hl,hr⟩
  · exact h
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with ht
  all_goals obtain ⟨rfl,h₁⟩ := ht
  all_goals cases h
  · simp only [endR] at hr
    simp only [decRun,true_and]
    rw [if_pos (by simp only [gapB,Item.hi]; omega)]
  · contradiction


private theorem pair_change {p q : ℕ} (h : Window g b v c) {a : SC.Phi.Rec d} {xs : List (Side d)}
    (hs : a.s = v.s) (he : a.e = v.e)
    {ls rs : Option D3.Span} (hp : v.s ≤ p) (hpq : p ≤ q) (hq : q ≤ v.e)
    (hl : ls = none ∨ ls = some (p,p-v.s)) (hr : rs = none ∨ rs = some (q,v.e-q))
    (hm : Room g b c b' c' y (jLE es) (jRE es)) (hy : nwPair g b v c a xs ls rs es = some y) :
    es ∈ pairEvs g b' v c' ls rs := by
  have hl₀ : Left g b v p .none [] := ⟨h.left,le_rfl,Box.unit _ _⟩
  have hr₀ : Right g c v q .none [] := ⟨h.right,le_rfl,Box.unit _ _⟩
  have main {o o' : ROut d} {r₁ r₂ : List (D3.Run d)} (h₁ : Left g b v p o r₁)
      (h₂ : Right g c v q o' r₂) (hy : pairNew b v c a xs o o' = some y) :
      Room g b c b' c' y (isExh o) (isExh o') →
      (b' = b ∨ isExh o = false ∧ b'.hi+g < endL v.s o) ∧
      (c' = c ∨ isExh o' = false ∧ endR v.e o'+g < c'.lo) := by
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
    intro ht
    constructor
    · rcases ht.1 with h|⟨h,h₀⟩
      · exact Or.inl h
      · rw [ha.1,h] at h₀
        exact Or.inr ⟨h,h₀⟩
    · rcases ht.2 with h|⟨h,h₀⟩
      · exact Or.inl h
      · rw [ha.2,h] at h₀
        exact Or.inr ⟨h,h₀⟩
  unfold nwPair at hy
  split at hy
  · simp [pairEvs,oLs,oRs,runEv]
  · obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hl
    obtain ⟨rfl,rfl⟩ := hl
    have hc := main (left_run h hp none ho) hr₀ hy₁
      (by simpa only [isExh,jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,(decRun_L ho).1,(decRun_L ho).2] using hm)
    exact List.mem_flatMap.mpr ⟨o,adjustL hp ho hc.1,List.mem_map.mpr
      ⟨.none,List.mem_cons_self,by rw [(dec_mem ho).2]; rfl⟩⟩
  · obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hr
    obtain ⟨rfl,rfl⟩ := hr
    have hc := main hl₀ (right_run h hq none ho) hy₁
      (by simpa only [isExh,jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,(decRun_R ho).1,(decRun_R ho).2] using hm)
    exact List.mem_flatMap.mpr ⟨.none,List.mem_cons_self,List.mem_map.mpr
      ⟨o,adjustR hq ho hc.2,by rw [(dec_mem ho).2]; rfl⟩⟩
  · rename_i i r j s e e'
    obtain ⟨o,ho,hy₁⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',hy₂⟩ := Option.bind_eq_some_iff.mp hy₁
    simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_or] at hl hr
    obtain ⟨rfl,rfl⟩ := hl
    obtain ⟨rfl,rfl⟩ := hr
    have hc := main (left_run h hp (some (j,v.e-j)) ho) (right_run h hq (some (i,i-v.s)) ho') hy₂
      (by simpa only [jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,Bool.false_or,
        (decRun_L ho).1,(decRun_L ho).2,(decRun_R ho').1,(decRun_R ho').2] using hm)
    exact List.mem_flatMap.mpr ⟨o,adjustL hp ho hc.1,List.mem_map.mpr
      ⟨o',adjustR hq ho' hc.2,by rw [(dec_mem ho).2,(dec_mem ho').2]; rfl⟩⟩
  · contradiction

theorem change_neighbor (hd : 2 ≤ d) (h : Window g b v c)
    (hE : es ∈ coreEvs g b v c) (hy : nw g b v c es = some y)
    (hm : Room g b c b' c' y (jLE es) (jRE es)) :
    es ∈ coreEvs g b' v c' := by
  refine core_change hE ?_
  intro B hB
  rw [nw,hB,Option.bind_some] at hy
  have hf := primary_box hd h.pos (F := fun _ => 1) (by intro σ τ h₁ h₂; rfl) hE hB
  obtain ⟨he,hcl⟩ := brOf_spec hB
  cases B with
  | fin => trivial
  | pair ev wi xs a z tail =>
    have hj : jLE es = jLE tail := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]
    have hk : jRE es = jRE tail := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]
    rw [hj,hk] at hm
    obtain ⟨i,j,hi,hij,hj,hl,hr,_⟩ := hf
    exact pair_change h (a := evR v ev wi) (xs := xs) (ls := a) (rs := z) rfl rfl hi hij hj hl hr hm hy
  | tp ev =>
    have hk : jRE es = true := by rw [he,brEvs,jRE_clean (show clean ev from hcl)]; rfl
    have hc : c' = c := hm.2.resolve_right (by simp [hk])
    rw [hc]
    simp only [nwBr] at hy
    split at hy
    · assumption
    · contradiction
  | tm ev i =>
    have hk : jLE es = true := by rw [he,brEvs,jLE_clean (show clean ev from hcl)]; rfl
    have hb : b' = b := hm.1.resolve_right (by simp [hk])
    rw [hb]
    simp only [nwBr] at hy
    split at hy
    · assumption
    · contradiction

end CritFPTAS.CA1V2J.P3.Cut
end
