import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P22_Bounds
import CritFPTAS.CA1V2_P22_Projection
import CritFPTAS.CA1V2_P22_Proposal

/-!
# CA-1 v2, P22. Explicit weights on the register paths

Annotate the actions with their lists of W indices, positive phases,
full-test conjugates and negative signs. Coefficients may still depend
on the matrix reads. Retain all summands of a Boolean complement.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 440000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

section FixedReads
set_option maxHeartbeats 800000
variable (a : D6.Sample L p x) (z : D7.Cover L p x) (y : D7.Fourier L p x)
  (s s₀ : D7.Signs L p x) (r r₀ : D7.Phases L p x × D7.Collisions L p x)
local notation "η₁" => ((a,z,y,s,r) : Ω L p x)
local notation "η₀" => ((a,z,y,s₀,r₀) : Ω L p x)

variable (hmatrix : D8.matrixW L p x (a,z,y,s,r) = D8.matrixW L p x (a,z,y,s₀,r₀))
include hmatrix

private lemma depth_fixed :
    D8.atDepth L p x w η₁ = D8.atDepth L p x w η₀ := by
  funext I q i n v
  have he : D8.cube L p x η₁ = D8.cube L p x η₀ := rfl
  simp only [D8.atDepth, D8.status, D8.vacancy, D8.output, he, D8.phase, hmatrix]

private lemma change_fixed (u : D8.Request x) :
    D8.change L p x η₁ u = D8.change L p x η₀ u := by
  funext B v
  simp only [D8.change, depth_fixed L p x u.path a z y s s₀ r r₀ hmatrix]

private lemma before_fixed :
    D8.before L p x w η₁ = D8.before L p x w η₀ := by
  funext I q i
  have hf : D8.first L p x w η₁ = D8.first L p x w η₀ := by
    funext j g R reach
    have he : D8.retained L p x w η₁ = D8.retained L p x w η₀ := rfl
    simp only [D8.first, he]
  simp only [D8.before, hf, D8.vacancy, depth_fixed L p x w a z y s s₀ r r₀ hmatrix]

private lemma row_fixed : D8.row L p x w η₁ = D8.row L p x w η₀ := by
  have hd : D8.deformation L p x η₁ = D8.deformation L p x η₀ := by
    funext u v
    simp only [D8.deformation, D8.low, D8.high, D8.difference, D8.testProduct,
      D8.read, D8.frequency, D7.fourier, D8.response, D8.remainder, change_fixed L p x a z y s s₀ r r₀ hmatrix]
  funext I q v
  simp only [D8.row, hd, before_fixed L p x w a z y s s₀ r r₀ hmatrix]

omit hmatrix in
private lemma emission_fixed : D8.emit L p x w η₁ = D8.emit L p x w η₀ := by
  have hf : D8.frequency L p x η₁ = D8.frequency L p x η₀ := by
    funext u B k
    simp only [D8.frequency,D7.fourier]
  have he : D8.entries L p x η₁ = D8.entries L p x η₀ := by
    have hl : D8.lowPhase L p x η₁ = D8.lowPhase L p x η₀ := by
      funext u n B j
      simp only [D8.lowPhase, hf]
    funext u
    simp only [D8.entries, hl]
  have hp : D8.phaseAt L p x η₁ = D8.phaseAt L p x η₀ := by
    funext b
    simp only [D8.phaseAt,D8.dictionary,he]
  funext I
  simp only [D8.emit,hp]

lemma jet_fixed : jet Q L p x w ρ η₁ = jet Q L p x w ρ η₀ := by
  have he : D8.scalar L p x w η₁ Q ρ = D8.scalar L p x w η₀ Q ρ := by
    funext I v
    simp only [D8.scalar, row_fixed L p x w a z y s s₀ r r₀ hmatrix, emission_fixed L p x w a z y s s₀ r r₀,
      D8.coverFactor,D8.tagValue,D7.cover,D8.replayFactor]
  funext I
  simp only [jet,he]

private lemma multiplier_fixed : D9.multiplier L p x w η₁ = D9.multiplier L p x w η₀ := by
  have hrow : D9.staticRow L p x w η₁ = D9.staticRow L p x w η₀ := by
    funext I q
    simp only [D9.staticRow, D8.vacancy, row_fixed L p x w a z y s s₀ r r₀ hmatrix]
  funext dir I
  simp only [D9.multiplier,hrow,emission_fixed L p x w a z y s s₀ r r₀,D8.coverFactor,
    D8.tagValue,D7.cover,D9.replay]

lemma unsigned_fixed (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    unsigned Q L p x w ρ c F η₁ = unsigned Q L p x w ρ c F η₀ := by
  have hf (n : Name L p x) : forecast L p x w n η₁ = forecast L p x w n η₀ := by
    unfold forecast
    split <;> rfl
  have hm (w' : Word d x.t) := multiplier_fixed L p x w' a z y s s₀ r r₀ hmatrix
  simp only [unsigned, piece, jet_fixed Q L p x w ρ a z y s s₀ r r₀ hmatrix, free, entry, hm, hf]

end FixedReads

namespace Trace
open D7

structure Term where
  ids : List (Identifier L p x) := []
  opens : List (Descriptor L p x) := []
  full : List (Descriptor L p x) := []
  neg : List (SignAddr L p x) := []
  pol : RPol

abbrev Expr := List (Term L p x)

structure Step where
  writes : List (D11.Write (Descriptor L p x))
  e : Expr L p x

variable {L p x}

def Term.scale (t : Term L p x) (r : Slots L p x) : ℂ :=
  let pz := fun i => unitRoot (order L p x) (r.2.1 i)
  let ph := (t.opens.map pz).prod * (t.full.map fun i => 1 + (starRingEnd ℂ) (pz i)).prod
  let sg := (t.neg.map fun i => -(starRingEnd ℂ) (unitRoot 2 (r.1 i))).prod
  let wt := (t.ids.map fun i => wV (occurrences L p x) (r.2.2 i)).prod
  sg * (ph * wt)

def Term.eval (r : Slots L p x) (t : Term L p x) : RPol :=
  MvPolynomial.C (t.scale r) * t.pol

def Term.join (s t : Term L p x) : Term L p x :=
  ⟨s.ids ++ t.ids, s.opens ++ t.opens, s.full ++ t.full, s.neg ++ t.neg, s.pol * t.pol⟩

def eval (r : Slots L p x) (l : Expr L p x) : RPol := (l.map (Term.eval r)).sum

def times (s t : Expr L p x) : Expr L p x :=
  s.flatMap fun i => t.map (Term.join i)

def pureTerm (a : RPol) : Expr L p x := [{ pol := a }]

def specialize (s : Expr L p x) : Expr L p x :=
  s.map fun t => {t with pol := AH.setE1 t.pol}

def prodExpr (s : List (Expr L p x)) : Expr L p x :=
  s.foldr times (pureTerm 1)

def Step.realize (r : Slots L p x) (a : Step L p x) : D11.Act L p x :=
  ⟨a.writes,eval r a.e⟩

def combine (s : List (Step L p x)) : Step L p x :=
  ⟨s.flatMap Step.writes, prodExpr (s.map Step.e)⟩

section Operations
variable (r : Slots L p x)

theorem eval_join (s t : Term L p x) :
    Term.eval r (s.join t) = Term.eval r s * Term.eval r t := by
  have he : (s.join t).scale r = s.scale r * t.scale r := by
    simp only [Term.scale,Term.join,List.map_append,List.prod_append]
    ring
  rw [Term.eval, he,map_mul,Term.eval,Term.eval]
  exact mul_mul_mul_comm _ _ _ _

theorem eval_pure (a : RPol) : eval r (pureTerm a) = a := by
  simp [eval,pureTerm,Term.eval,Term.scale]

theorem eval_append (s t : Expr L p x) : eval r (s ++ t) = eval r s + eval r t := by
  simp [eval]

theorem eval_flat {α : Type} (s : List α) (f : α → Expr L p x) :
    eval r (s.flatMap f) = (s.map fun i => eval r (f i)).sum :=
  by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]

theorem eval_times (s t : Expr L p x) : eval r (times s t) = eval r s * eval r t := by
  rw [times,eval_flat,eval,eval,← List.sum_map_mul_right]
  simp only [eval,List.map_map,Function.comp_def,eval_join,List.sum_map_mul_left]

theorem eval_specialize (s : Expr L p x) : eval r (specialize s) = AH.setE1 (eval r s) := by
  simp only [specialize,eval,List.map_map,map_list_sum,Function.comp_def,Term.eval,
    map_mul,rd5i_setE1_C]
  rfl

theorem eval_prod (s : List (Expr L p x)) :
    eval r (prodExpr s) = (s.map (eval r)).prod := by
  induction s with
  | nil => exact eval_pure r _
  | cons e es ih =>
    simp only [prodExpr,List.foldr_cons,eval_times,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]

theorem realize_combine (s : List (Step L p x)) :
    Step.realize r (combine s) = D11.Action.combine (s.map (Step.realize r)) := by
  simp only [Step.realize,combine,eval_prod,D11.Action.combine,List.flatMap_map,
    List.map_map,Function.comp_def]

theorem product_natural {α β : Type} (f : α → β) (s : List (List α)) :
    D4.product (s.map (List.map f)) = (D4.product s).map (List.map f) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [D4.product,List.map_cons,ih,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]

theorem combine_natural (s : List (List (Step L p x))) :
    ((D4.product s).map combine).map (Step.realize r) =
      (D4.product (s.map (List.map (Step.realize r)))).map D11.Action.combine := by
  simp only [product_natural,List.map_map,Function.comp_def,realize_combine]

end Operations

variable (L p x)

abbrev Base := D6.Sample L p x × Cover L p x × Fourier L p x × Collisions L p x
variable {L p x}

def Base.fixed (u : Base L p x) : Ω L p x :=
  (u.1,u.2.1,u.2.2.1,0,(fun _ => ⟨0,Nat.succ_pos _⟩),u.2.2.2)

def Base.draw (u : Base L p x) (r : Slots L p x) : Ω L p x :=
  (u.1,u.2.1,u.2.2.1,resample L p x u.2.2.2 r)

theorem fixed_jet (u : Base L p x) (r : Slots L p x) :
    jet Q L p x w ρ (Base.draw u r) = jet Q L p x w ρ (Base.fixed u) :=
  jet_fixed Q L p x w ρ _ _ _ r.1 0 (r.2.1,mix L p x u.2.2.2 r.2.2)
    ((fun _ => ⟨0,Nat.succ_pos _⟩),u.2.2.2) (matrix_mix L p x _ _ _ _ _ _ _ _ _)

variable (L p x)

section Designation

def readTerm (t : ℕ × Tape) : Expr L p x :=
  match D11.readAddr L p x w t with
  | none => []
  | some i => [{ids := [.inr (.inr (.inl i))],pol := 1}]

def markTerm (a : D11.Record L p x) : Expr L p x :=
  [{ids := ((D11.marks L p x w a).toList.map Sum.inl ++
      a.neg.toList.map fun i => Sum.inr (Sum.inl i)), neg := a.neg.toList, pol := 1}]

def value (u : Base L p x) (h : D11.Priorities x m) (a : D11.Record L p x) : Expr L p x :=
  let U := D11.required L p x w a.parts a.neg
  let σ : Fin x.t → Fin m := fun j =>
    let k := AH.depKey x.P w j
    if k.1 ∈ U then h k else ⟨0,Nat.zero_lt_of_lt (h k).isLt⟩
  times (times (markTerm L p x w a)
    (prodExpr ((D11.baseReads L x w a.parts).map (readTerm L p x w))))
    (pureTerm (a.parts.map (jet Q L p x w σ (Base.fixed u))).prod)

variable (u : Base L p x) (r : Slots L p x)

private theorem read_eval (a : D11.Record L p x) (t : ℕ × Tape)
    (ht : t ∈ D11.baseReads L x w a.parts) :
    eval r (readTerm L p x w t) =
      MvPolynomial.C (match D11.readAddr L p x w t with
        | some i => W L p x (Base.draw u r) (.inr (.inr (.inl i)))
        | none => 0) := by
  unfold readTerm
  cases h : D11.readAddr L p x w t with
  | none => simp [eval]
  | some i =>
    have he : mix L p x u.2.2.2 r.2.2 (.inr (.inr (.inl i))) = r.2.2 (.inr (.inr (.inl i))) :=
      if_neg (by simp [read_nonmatrix L p x w a.parts ht h])
    simp only [eval,Term.eval,Term.scale,List.map_cons,List.map_nil,List.prod_nil,
      List.prod_cons,one_mul,mul_one,List.sum_cons,List.sum_nil,add_zero,W,collisions,
      Base.draw,resample,he]

private theorem mark_eval (a : D11.Record L p x) :
    eval r (markTerm L p x w a) = MvPolynomial.C
      ((∏ v ∈ D11.marks L p x w a, W L p x (Base.draw u r) (.inl v)) *
      ∏ i ∈ a.neg, -star (sign L p x (Base.draw u r) i) *
        W L p x (Base.draw u r) (.inr (.inl i))) := by
  simp only [markTerm,eval,Term.eval,Term.scale,List.map_cons,List.map_nil,List.prod_nil,
    List.prod_cons,one_mul,mul_one,List.sum_cons,List.sum_nil,add_zero,List.map_append,
    List.prod_append,List.map_map,Function.comp_def,Finset.prod_map_toList,
    Finset.prod_mul_distrib,W,collisions,Base.draw,resample,sign,signs,mix,matrix,
    Bool.false_eq_true,if_false]
  exact congrArg MvPolynomial.C (mul_left_comm _ _ _)

theorem value_eval (h : D11.Priorities x m) (a : D11.Record L p x) :
    eval r (value Q L p x w u h a) = D11.value Q L p x w (Base.draw u r) h a := by
  have hr : eval r (prodExpr ((D11.baseReads L x w a.parts).map (readTerm L p x w))) =
      MvPolynomial.C (((D11.baseReads L x w a.parts).map fun t =>
        match D11.readAddr L p x w t with
        | some i => W L p x (Base.draw u r) (.inr (.inr (.inl i)))
        | none => 0).prod) := by
    rw [eval_prod,List.map_map,map_list_prod,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun t ht => read_eval L p x w u r a t ht)
  simp only [value,eval_times,eval_pure,hr,mark_eval L p x w u,D11.value,D11.collisionFactor,
    fixed_jet Q w _ u r,← map_mul]
  rfl

def demand (a : D11.Probe x.V) (want : Bool) : List (Step L p x) :=
  (D11.desc L p x a).toList.flatMap fun j =>
    let id : Expr L p x := [{ids := [.inr (.inr (.inr j))], pol := 1}]
    let after : Expr L p x :=
      if a.full then times (pureTerm (MvPolynomial.C (D11.near14 x w a)))
        [{full := [j], pol := 1}]
      else pureTerm 1
    let val := times (pureTerm (MvPolynomial.C (D11.near13 x w a))) after
    let rem := if want then after else times (pureTerm (-1)) after
    let basic := if want then val else pureTerm 1 ++ times (pureTerm (-1)) val
    [⟨[.early j .empty .empty],times id basic⟩,
     ⟨[.early j .frozen .empty],times id rem⟩,
     ⟨[.early j .flag .empty],times id rem⟩]

theorem demand_eval (a : D11.Probe x.V) (want : Bool) :
    (demand L p x w a want).map (Step.realize r) =
      D11.consume L p x w (Base.draw u r) a want := by
  unfold demand D11.consume
  cases D11.desc L p x a with
  | none => rfl
  | some i =>
    cases ha : a.full <;> cases want <;>
      simp only [ha,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.map_cons,List.map_nil,Step.realize,eval_times,eval_pure,eval_append,
        Bool.false_eq_true,if_false,if_true] <;>
      simp [eval,Term.eval,Term.scale,phase,phases,W,collisions,Base.draw,resample,
        mix,matrix,sub_eq_add_neg]

def designate (h : D11.Priorities x m) (a : D11.Record L p x) : List (Step L p x) :=
  let ds := (D11.demands L p x w a).map fun z => demand L p x w z.1 z.2
  ((D4.product ds).map combine).map fun e =>
    ⟨e.writes, times (value Q L p x w u h a) e.e⟩

theorem designate_eval (h : D11.Priorities x m) (a : D11.Record L p x) :
    (designate Q L p x w u h a).map (Step.realize r) =
      D11.designate Q L p x w (Base.draw u r) h a := by
  let ds := (D11.demands L p x w a).map fun z => demand L p x w z.1 z.2
  have he := combine_natural r ds
  simp only [ds,List.map_map,Function.comp_def,demand_eval L p x w u r] at he
  simp only [designate,List.map_map,Function.comp_def,Step.realize,eval_times,
    value_eval Q L p x w u r,D11.designate]
  simp only [Step.realize] at he
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map fun e =>
    (⟨e.writes, D11.value Q L p x w (Base.draw u r) h a * e.weight⟩ : D11.Act L p x)) he

end Designation
section Selection
open D10 (Trial Code)
variable (u : Base L p x) (h : D11.Priorities x m) (g : D11.Context x)
  (b : Trial) (s : Code d)

def lookup : List (Step L p x) :=
  let rows := (D11.liveWords x).map fun v => (v,D11.matching L p x v g s)
  match rows.find? (fun z => !z.2.isEmpty) with
  | none => []
  | some (v,rs) => rs.flatMap (designate Q L p x v u h)

def remote (a : D11.Probe x.V) (j : Descriptor L p x) (v start : x.V)
    (seg : List x.V) (mode : D11.Mode) : Term L p x :=
  let remote := a.b start * (seg.tail.map a.u).prod
  match mode with
  | .flag => {pol := MvPolynomial.C remote}
  | .open13 => {pol := MvPolynomial.C (remote * a.b v)}
  | .single | .open14 => {opens := [j], pol := MvPolynomial.C (a.b v)}
  | .close14 => {pol := MvPolynomial.C (a.b v)}

def auxStep (mode : D11.Mode) (a : D11.Probe x.V) (i : x.V) : Option (Step L p x) := do
  let j ← D11.desc L p x a
  let A ← D11.segment x g a.width i
  guard (A.Nodup ∧ g.site ∉ A)
  guard (D11.auxCode L p x g mode a i A = some s)
  return ⟨[D11.auxWrite L p x j mode],[remote L p x a j g.site i A mode]⟩

def auxiliaries : List (Step L p x) :=
  (D11.modes (trialKind b)).flatMap fun mode =>
    (D11.probes L p x).toList.flatMap fun a =>
      (D11.sources x a g.site mode).toList.filterMap (auxStep L p x g s mode a)

def menu : List (Step L p x) :=
  match trialKind b with
  | .rcd => lookup Q L p x u h g s
  | _ => auxiliaries L p x g b s

open Classical in
def select : List (Step L p x) :=
  if D11.hit L p x (Base.fixed u) g b s ∧ D11.canonical s ∧
    D11.separate L p x g b (D11.pieces s) then
    (D4.product ((D11.pieces s).map (menu Q L p x u h g b))).map combine
  else []

variable (r : Slots L p x)

theorem lookup_eval :
    (lookup Q L p x u h g s).map (Step.realize r) =
      D11.lookupRecords Q L p x (Base.draw u r) h g s := by
  unfold lookup D11.lookupRecords
  dsimp only
  split <;> rename_i he <;> rw [he]
  · rfl
  · simp only [List.map_flatMap,designate_eval Q L p x _ u r]

theorem remote_eval (a : D11.Probe x.V) (j : Descriptor L p x) (v start : x.V)
    (seg : List x.V) (mode : D11.Mode) :
    eval r [remote L p x a j v start seg mode] =
      MvPolynomial.C (D11.auxFactor L p x (Base.draw u r) a j v start seg mode) := by
  cases mode <;> simp [remote,eval,Term.eval,Term.scale,D11.auxFactor,phase,phases,
    Base.draw,resample]
  all_goals exact mul_comm _ _

theorem auxStep_eval (mode : D11.Mode) (a : D11.Probe x.V) (i : x.V) :
    (auxStep L p x g s mode a i).map (Step.realize r) =
      D11.auxiliary L p x (Base.draw u r) g s mode a i := by
  unfold auxStep D11.auxiliary
  cases D11.desc L p x a with
  | none => rfl
  | some j =>
    cases D11.segment x g a.width i with
    | none => rfl
    | some A =>
      by_cases ht : A.Nodup ∧ g.site ∉ A
      · by_cases hs : D11.auxCode L p x g mode a i A = some s
        · simp [guard,ht,hs,Step.realize,remote_eval L p x u r]
        · simp [guard,ht,hs]
      · simp [guard,ht]

theorem auxiliaries_eval :
    (auxiliaries L p x g b s).map (Step.realize r) =
      D11.lookupAux L p x (Base.draw u r) g b s := by
  simp only [auxiliaries,D11.lookupAux,List.map_flatMap,List.map_filterMap,
    Function.comp_def,auxStep_eval L p x u g s r]

theorem menu_eval :
    (menu Q L p x u h g b s).map (Step.realize r) = D11.menu Q L p x (Base.draw u r) h g b s := by
  unfold menu D11.menu
  cases trialKind b <;> first | exact lookup_eval Q L p x u h g s r |
    exact auxiliaries_eval L p x u g b s r

theorem select_eval :
    (select Q L p x u h g b s).map (Step.realize r) =
      D11.selected Q L p x (Base.draw u r) h g b s := by
  classical
  have hh : D11.hit L p x (Base.draw u r) g b s = D11.hit L p x (Base.fixed u) g b s := rfl
  unfold select D11.selected
  by_cases htest : D11.hit L p x (Base.fixed u) g b s ∧ D11.canonical s ∧
      D11.separate L p x g b (D11.pieces s)
  · simp only [hh,if_pos htest]
    rw [combine_natural]
    simp only [List.map_map,Function.comp_def,menu_eval Q L p x u h g b _ r]
  · simp only [hh,if_neg htest,List.map_nil]

end Selection
section Paths
open D10 (Trial)
open D11 (State Bank byKey project)

private theorem act_weight (k : ReqKind) (v : x.V)
    (ws : List (D11.Write (Descriptor L p x))) (a : RPol) (B : Bank L p x) :
    D11.applyAction L p x k v ⟨ws,a⟩ B =
      (D11.applyAction L p x k v ⟨ws,1⟩ B).map (fun t => (t.1,t.2*a)) := by
  let before : Bank L p x × ℂ := match k with
    | .f13 => D11.default13 L p x v B
    | .r14 => (B,D11.default14 L p x v B (ws.map D11.Write.addr))
    | _ => (B,1)
  simp only [D11.applyAction,guard,Option.bind_eq_bind,pure]
  split
  · simp only [Option.bind_some,mul_one]
    change (ws.foldlM D11.Write.apply before.1).bind (fun C => some (C,MvPolynomial.C before.2*a)) =
      ((ws.foldlM D11.Write.apply before.1).bind (fun C => some (C,MvPolynomial.C before.2))).map _
    cases ws.foldlM D11.Write.apply before.1 <;> rfl
  · rfl

private theorem shift_weight (α : ℂ) (k : ReqKind) (v : x.V) (q : ℕ) (z : State L p x)
    (ws : List (D11.Write (Descriptor L p x))) (a : RPol) :
    D11.shift L p x α k v q z ⟨ws,a⟩ =
      (D11.shift L p x α k v q z ⟨ws,1⟩).map (fun t => (t.1,t.2*a)) := by
  unfold D11.shift
  split
  · rw [act_weight L p x k v ws a z.2]
    cases D11.applyAction L p x k v ⟨ws,1⟩ z.2 with
    | none => rfl
    | some t =>
      rcases t with ⟨B,n⟩
      simp [mul_assoc]
  · rfl

def branch (α : ℂ) (b : Trial) (v : x.V) (q : ℕ) (z : State L p x)
    (f : State L p x → Expr L p x) (a : Step L p x) : Expr L p x :=
  match D11.shift L p x α (trialKind b) v q z ⟨a.writes,1⟩ with
  | none => []
  | some (z',m) => times (pureTerm (AH.setE1 m)) (times (specialize a.e) (f z'))

variable (u : Base L p x) (r : Slots L p x) (j : Fin x.t)

theorem branch_eval (α : ℂ) (b : Trial) (v : x.V) (q : ℕ) (z : State L p x)
    (f : State L p x → Expr L p x) (a : Step L p x) :
    eval r (branch L p x α b v q z f a) =
      test AH.setE1 (fun y => eval r (f y))
        (D11.shift L p x α (trialKind b) v q z (a.realize r)).toList := by
  unfold branch Step.realize
  rw [shift_weight L p x α (trialKind b) v q z a.writes (eval r a.e)]
  cases D11.shift L p x α (trialKind b) v q z ⟨a.writes,1⟩ with
  | none => rfl
  | some t =>
    rcases t with ⟨B,n⟩
    simp [eval_times,eval_specialize,eval_pure,test,mul_assoc]

private theorem many_eval (b : Trial) (v : x.V) (q : ℕ) (z : State L p x)
    (f : State L p x → Expr L p x) (as : List (Step L p x)) :
    eval r (as.flatMap (branch L p x (p.B : ℂ)⁻¹ b v q z f)) =
      test AH.setE1 (fun y => eval r (f y))
        ((as.map (Step.realize r)).filterMap (plain L p x b v q z)) := by
  induction as with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons,eval_append,branch_eval,ih,List.map_cons,List.filterMap_cons]
    unfold plain
    cases D11.shift L p x (p.B : ℂ)⁻¹ (trialKind b) v q z (a.realize r) <;> simp [test]

def options (b : Trial) (f : State L p x → Expr L p x) (z : State L p x) : Expr L p x :=
  match frame p x w j b with
  | none => f z
  | some (v,G) =>
    branch L p x 1 b v 0 z f ⟨[],pureTerm 1⟩ ++
    (univ : Finset (Label p x)).toList.flatMap fun a =>
      (select Q L p x u (byKey x w ρ j) (G a) b (List.ofFn a.2)).flatMap
        (branch L p x (p.B : ℂ)⁻¹ b v a.1.val z f)

theorem options_eval (b : Trial) (f : State L p x → Expr L p x) (z : State L p x) :
    eval r (options Q L p x w ρ u j b f z) =
      choices Q L p x w ρ (Base.draw u r) j b (fun y => eval r (f y)) z := by
  unfold options choices
  cases frame p x w j b with
  | none => rfl
  | some t =>
    rcases t with ⟨v,G⟩
    simp only [eval_append,branch_eval,Step.realize,eval_pure]
    refine congrArg (_ + ·) ?_
    rw [eval_flat,Finset.sum_map_toList]
    refine sum_congr rfl fun a _ => ?_
    rw [many_eval,select_eval]

theorem options_fold (bs : List Trial) (f : State L p x → Expr L p x) (z : State L p x) :
    eval r (bs.foldr (options Q L p x w ρ u j) f z) =
      bs.foldr (choices Q L p x w ρ (Base.draw u r) j) (fun y => eval r (f y)) z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons,List.foldr_cons,options_eval]
    simp_rw [ih]

def step (f : Tape → Expr L p x) (t : Tape) : Expr L p x :=
  match D11.decode L p x t with
  | none => []
  | some z =>
    (List.finRange (4+4)).foldr (options Q L p x w ρ u j)
      (fun y => f (project L p x j y)) z

theorem step_eval (f : Tape → Expr L p x) (t : Tape) :
    eval r (step Q L p x w ρ u j f t) =
      unpriced Q L p x w ρ (Base.draw u r) j (fun t => eval r (f t)) t := by
  unfold step unpriced
  cases D11.decode L p x t with
  | none => rfl
  | some z => exact options_fold Q L p x w ρ u r j _ _ z

def paths (js : List (Fin x.t)) (t : Tape) : Expr L p x :=
  js.foldr (step Q L p x w ρ u) (fun y => pureTerm (terminal y)) t

theorem paths_eval (js : List (Fin x.t)) (t : Tape) :
    eval r (paths Q L p x w ρ u js t) =
      js.foldr (unpriced Q L p x w ρ (Base.draw u r)) terminal t := by
  induction js generalizing t with
  | nil => exact eval_pure r _
  | cons j js ih =>
    change eval r (step Q L p x w ρ u j (paths Q L p x w ρ u js) t) = _
    rw [step_eval,List.foldr_cons]
    simp_rw [ih]

end Paths
end Trace
end CritFPTAS.CA1V2J.P22
end
