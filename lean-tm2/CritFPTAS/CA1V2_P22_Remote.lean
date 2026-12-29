import CritFPTAS.CA1V2_P22_Contour
import CritFPTAS.CA1V2_P22_Windows

/-!
# CA-1 v2, P22. Remote factors and visible segments

Enumerate flag and opened contributions separately in R13. The flag
pays for the first width subsequent vertices. An opening pays in
addition for its own endpoint, and each later default before freezing
pays once. In R14 the closing site contributes its difference, with
no default on that step.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.Remote
open AH ReadoutAsm CA2 Finset D11
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

section Algebra

/-- An earlier witness may pay the flag or open at a second witness.
The suffix following the open contributes its default product. -/
def early (B : ℕ) : List ℂ → ℂ
  | [] => 0
  | z::l =>
    let flag := (z-1) * (l.take B).prod
    let opened := flag * CA1B.first (l.drop B)
    (if B ≤ l.length then flag + opened else 0) + early B l

theorem early_eq (B : ℕ) (l : List ℂ) :
    early B l = (l.take (l.length-B)).prod * (l.drop (l.length-B)).prod -
      (l.drop (l.length-B)).prod := by
  induction l with
  | nil => simp [early]
  | cons z l ih =>
    rw [early,ih,← List.prod_append, List.take_append_drop]
    rw [← List.prod_append, List.take_append_drop]
    dsimp only
    by_cases h : B ≤ l.length
    · rw [if_pos h,CA1B.first_eq,List.length_cons,Nat.succ_sub h,
        List.drop_succ_cons,List.prod_cons]
      have hp : (l.take B).prod * (l.drop B).prod = l.prod := by
        rw [← List.prod_append,List.take_append_drop]
      rw [← hp]
      ring
    · rw [if_neg h,List.length_cons,Nat.sub_eq_zero_of_le (show l.length + 1 ≤ B by omega),
        Nat.sub_eq_zero_of_le (show l.length ≤ B by omega)]
      simp

/-- One later witness, or the first and last with defaults strictly between. -/
def late : List ℂ → ℂ
  | [] => 0
  | z::l => (z-1) + (z-1) * CA1B.last l + late l

theorem late_eq (l : List ℂ) : late l = CA1B.later l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [late,CA1B.later,ih]

end Algebra

variable {d : ℕ} (x : Instc d) (w : Word d x.t) (a : Probe x.V)

def before := windowValues x w a 0 (atSite x w a.center)

def beyond :=
  let i := atSite x w a.center
  let j := i + min (x.t+1-i) (a.width+1)
  windowValues x w a j (x.t+1-j)

theorem early_remote :
    early a.width (before x w a) = remote13 x w a := by
  let i := atSite x w a.center
  have he : before x w a = windowValues x w a 0 (i-a.width) ++ preceding x w a := by
    simp only [before,preceding,windowValues,← List.map_append]
    have ht := @List.range'_append_1 0 (i-a.width) (min i a.width)
    rw [Nat.zero_add,show i-a.width + min i a.width = i by omega] at ht
    exact congrArg (List.map _) ht.symm
  have hl : (before x w a).length = i := by simp [before,windowValues,i]
  have hp : (windowValues x w a 0 (i-a.width)).length = i-a.width := by simp [windowValues]
  rw [early_eq,hl,← hp,he,List.take_left,List.drop_left]
  unfold remote13
  rw [near13_eq]
  change _ = CA1B.earlier a.width (windowValues x w a 0 (i-a.width)) * _
  rw [← CA1B.r13 a.width (windowValues x w a 0 (i-a.width))]
  ring

/-- Contract the demand after matching its later phase. The result is
one exactly when the guessed bit is correct on this path. -/
def resolve (want : Bool) : ℂ :=
  let after := if a.full then near14 x w a * (1 + late (beyond x w a)) else 1
  (if want then near13 x w a * after else 1 - near13 x w a * after) +
    early a.width (before x w a) * (if want then after else -after)

theorem resolve_iff (want : Bool) :
    resolve x w a want =
      if want = absent x w ⟨atSite x w a.center,a,∅⟩ then 1 else 0 := by
  have hi : atSite x w a.center ≤ x.t+1 := by
    unfold atSite
    cases h : (List.range (x.t+1)).find? (fun i => D6.vertex x w i == a.center) with
    | none => exact le_rfl
    | some i => exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le
  have he := absence_eq x w a hi
  have ht : late (beyond x w a) = remote14 x w a := late_eq _
  unfold resolve
  rw [ht,early_remote]
  cases want
  · simp only [Bool.false_eq_true,if_false,mul_neg,← sub_eq_add_neg,sub_sub,
      ← add_mul,he]
    cases absent x w ⟨atSite x w a.center,a,∅⟩ <;> simp
  · simp only [if_true,← add_mul,he,eq_comm (a := true)]

theorem demands_resolve (L : Plan d) (p : Par) (r : Record L p x) :
    ((demands L p x w r).map fun q => resolve x w q.1 q.2).prod = 1 := by
  apply List.prod_eq_one
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
  exact (resolve_iff x w b _).trans (if_pos rfl)

section Access
open Reports
open D10 (Code)

private theorem old_snap (n : ℕ) (hn : n ≤ x.t) (s : Code d) (v : x.V) (a : MoveType x.V d) :
    oldMove x (snap x w n hn s) v = some a ↔
    v ∈ AH.decode x.P (D6.vertex x w n) s ∧ x.P.pastType (SCB25.wordPref w n hn) v = some a := by
  let f := x.P.pastType (SCB25.wordPref w n hn)
  have he : ∀ vs : List x.V,
      (((vs.map fun u => (u,f u)).find? fun t => t.1 == v).bind Prod.snd = some a) ↔
      v ∈ vs ∧ f v = some a := by
    intro vs
    induction vs with
    | nil => simp
    | cons u vs ih =>
      by_cases h : u = v
      · subst u; simp
      · simp only [List.map_cons,List.find?_cons,show (u == v) = false from by simp [h],ih,
          List.mem_cons,Ne.symm h,false_or]
  exact he _

theorem target (hw : x.P.live w) (i : ℕ) (hi : i < x.t) :
    dummyTarget x.P (D6.previous x w i) (D6.vertex x w i)
      (w (Fin.rev ⟨i,hi⟩)) = some (D6.vertex x w (i+1)) := by
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.mp (livePref x w hw i hi.le)
  obtain ⟨st',hst'⟩ := Option.isSome_iff_exists.mp (livePref x w hw (i+1) hi)
  rw [← pred x w _ _ hst,← cur x w _ _ hst,← cur x w _ _ hst']
  rw [SCB25.wordPref_succ] at hst'
  exact AH.N.revLab_law_dummyTarget x.P _ hst _ hst'

def chain (i k : ℕ) : List x.V :=
  (List.range' i (k+1)).map (D6.vertex x w)

theorem chain_succ (i k : ℕ) :
    chain x w i (k+1) = D6.vertex x w i :: chain x w (i+1) k := by
  simp only [chain,List.range'_succ,List.map_cons]

theorem chain_len (i k : ℕ) : (chain x w i k).length = k+1 := by
  simp [chain]

/-- A successful segment is contiguous in the strict past, and conversely
any such segment visited by the proposal can be read in full. -/
theorem segment_iff (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t) (s : Code d)
    (k : ℕ) (v : x.V) (A : List x.V) :
    D11.segment x (snap x w n hn s) k v = some A ↔
      ∃ i, i+k < n ∧ v = D6.vertex x w i ∧ A = chain x w i k ∧
        A ⊆ AH.decode x.P (D6.vertex x w n) s := by
  induction k generalizing v A with
  | zero =>
    rw [D11.segment,Option.map_eq_some_iff]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨hv,hp⟩ := (old_snap x w n hn s v a).mp ha
      obtain ⟨i,hi,he⟩ := (past x w hw n hn v a).mp hp
      have he' : D6.vertex x w i = v := congrArg Prod.fst he
      exact ⟨i,hi,he'.symm,by simp [chain,he'],by simpa using hv⟩
    · rintro ⟨i,hi,rfl,rfl,hv⟩
      have hi' : i < x.t := by omega
      refine ⟨(D6.previous x w i,w (Fin.rev ⟨i,hi'⟩)),(old_snap x w n hn s _ _).mpr
        ⟨hv (by simp [chain]),(past x w hw n hn _ _).mpr
          ⟨i,hi,by simp [Reports.raw,hi']⟩⟩,by simp [chain]⟩
  | succ k ih =>
    rw [D11.segment]
    constructor
    · intro h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs,hs,h⟩ := Option.bind_eq_some_iff.mp h
      have ht : v :: vs = A := Option.some.inj h
      subst A
      obtain ⟨hv,hp⟩ := (old_snap x w n hn s v a).mp ha
      obtain ⟨i,hi,he⟩ := (past x w hw n hn v a).mp hp
      have hi' : i < x.t := hi.trans_le hn
      simp only [Reports.raw,dif_pos hi',Prod.mk.injEq,Option.some.injEq] at he
      rw [← he.1,← he.2.1,← he.2.2,target x w hw i hi'] at hz
      obtain ⟨j,hj,hv',rfl,hs'⟩ := (ih z vs).mp hs
      have hj' := simple x w hw (i+1) j hi' (by omega) ((Option.some.inj hz).trans hv')
      subst j
      refine ⟨i,by omega,he.1.symm,by rw [chain_succ,he.1],?_⟩
      exact List.cons_subset.mpr ⟨hv,hs'⟩
    · rintro ⟨i,hi,rfl,rfl,hv⟩
      have hi' : i < x.t := by omega
      rw [chain_succ] at hv ⊢
      obtain ⟨h₀,h₁⟩ := List.cons_subset.mp hv
      refine Option.bind_eq_some_iff.mpr ⟨(D6.previous x w i,w (Fin.rev ⟨i,hi'⟩)),
        (old_snap x w n hn s _ _).mpr ⟨h₀,(past x w hw n hn _ _).mpr
          ⟨i,by omega,by simp [Reports.raw,hi']⟩⟩,?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,target x w hw i hi',?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨_,(ih _ _).mpr ⟨i+1,by omega,rfl,rfl,h₁⟩,rfl⟩

theorem chain_bounds (i k j : ℕ) (h : j ∈ List.range' i (k+1)) :
    i ≤ j ∧ j ≤ i+k := by
  obtain ⟨m,hm,rfl⟩ := List.mem_range'.mp h
  simp only [Nat.one_mul]
  omega

theorem chain_safe (hw : x.P.live w) (i k n : ℕ) (hi : i+k < n) (hn : n ≤ x.t) :
    (chain x w i k).Nodup ∧ D6.vertex x w n ∉ chain x w i k := by
  constructor
  · refine List.Nodup.map_on ?_ List.nodup_range'
    intro j hj l hl he
    have := (chain_bounds i k j hj).2
    have := (chain_bounds i k l hl).2
    exact simple x w hw j l (by omega) (by omega) he
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have := (chain_bounds i k j hj).2
    have hj' := simple x w hw j n (by omega) hn he
    omega

theorem flag_factor (i : ℕ) :
    a.b (D6.vertex x w i) * ((chain x w i a.width).tail.map a.u).prod =
      (a.u (D6.vertex x w i) - 1) * (windowValues x w a (i+1) a.width).prod := by
  simp only [chain,List.range'_succ,List.map_cons,List.tail_cons,List.map_map,
    Function.comp_def,windowValues,Probe.b]

variable (L : Plan d) (p : Par)

/-- Exact visibility criterion for an auxiliary. The contour determines
the entire segment, so the starting site and the width suffice. -/
theorem auxiliary_iff (hd : 2 ≤ d) (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t)
    (s t : Code d) (ht : t ∈ pieces s) (mode : Mode) (start : x.V)
    (z : Trace.Step L p x) :
    let g := snap x w n hn s
    Trace.auxStep L p x g t mode a start = some z ↔
      ∃ (j : D7.Descriptor L p x) (i : ℕ),
        desc L p x a = some j ∧ i+a.width < n ∧ start = D6.vertex x w i ∧
        auxCode L p x g mode a start (chain x w i a.width) = some t ∧
        z = ⟨[auxWrite L p x j mode],
          [Trace.remote L p x a j g.site start (chain x w i a.width) mode]⟩ := by
  let g := snap x w n hn s
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i,hi,hv,rfl,_⟩ := (segment_iff x w hw n hn s a.width start A).mp hA
    have hs : (chain x w i a.width).Nodup ∧ g.site ∉ chain x w i a.width :=
      chain_safe x w hw i a.width n hi hn
    change (do
      guard ((chain x w i a.width).Nodup ∧ g.site ∉ chain x w i a.width)
      guard (auxCode L p x g mode a start (chain x w i a.width) = some t)
      return (⟨[auxWrite L p x j mode],
        [Trace.remote L p x a j g.site start (chain x w i a.width) mode]⟩ : Trace.Step L p x)) = some z at h
    by_cases hc : auxCode L p x g mode a start (chain x w i a.width) = some t
    · exact ⟨j,i,hj,hi,hv,hc,by simpa [guard,hs,hc,eq_comm] using h⟩
    · simp [guard,hs,hc] at h
  · rintro ⟨j,i,hj,hi,hv,hc,rfl⟩
    have ha := Contour.frame_asks p x _ hd (show
      D11.frame p x g.site (insert g.site (chain x w i a.width).toFinset) {start}
        [(a.center,.descriptor,spelling L p x a)] (modeBits mode) (fun _ => []) = some t from hc)
    have hs : (chain x w i a.width).Nodup ∧ g.site ∉ chain x w i a.width :=
      chain_safe x w hw i a.width n hi hn
    have hh : D11.segment x g a.width start = some (chain x w i a.width) := by
      refine (segment_iff x w hw n hn s a.width start _).mpr ⟨i,hi,hv,rfl,?_⟩
      intro v hv
      apply (piece_le x g.site ht).2
      have hm : v ∈ D10.asks x g.site t := by simp [ha,hv]
      unfold D10.asks at hm
      split at hm
      · exact List.mem_toFinset.mp hm
      · exact List.mem_toFinset.mp (mem_inter.mp hm).1
    change Trace.auxStep L p x g t mode a start = _
    change auxCode L p x g mode a start (chain x w i a.width) = some t at hc
    simp [Trace.auxStep,hj,hh,hs,guard,hc] <;> rfl

end Access

end CritFPTAS.CA1V2J.P22.Remote
end
