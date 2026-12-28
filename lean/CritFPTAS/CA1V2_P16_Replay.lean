import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P4

/-!
# CA-1 v2, P16. Pulling priority factors through a local replay

Each table carries the list of initial spans whose raw factors it uses.
A joined free neighbour contributes its list. Frozen factors retain theirs.
This argument also applies when a pivot has vanishing priority factor.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16
open Finset AH AH.N.RD8S ReadoutAsm CA2
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Initial
open SC.Phi SC.Words
variable (Q : Quadrature d m) (s : Source d t) (e : D3.Draw d m t)

/-- The scalar at an unmarked owner is independent of the slot.
This is also true at the empty row, where D3 uses one. -/
def rawFactor (k : Fin t) : ℝ :=
  if k ∈ s.centered then D9.residual Q (D2.row s k) (e k) else D9.meanFactor Q (D2.row s k)

lemma row_factor (xs : List (Side d)) (σ : D3.Spins d) (k : Fin t) :
    D3.rowWeight Q s e xs σ k = rawFactor Q s e k * D9.sideProduct s xs σ k := by
  have hd := (slotL (e k).1).isLt
  have hd' : 0 < d := by omega
  simp only [D3.rowWeight,rawFactor,D9.residual,D9.sideProduct,D9.meanFactor,dif_pos hd']
  rw [P3.mean_slot Q (D2.row s k) ⟨0,hd'⟩ (slotL (e k).1)]

/-- Pull the priority out before the W4 projection. The span is
arbitrary, and all incidences retained by the state appear on both sides. -/
lemma initial_factor (z : D4.Span) (xs : List (Side d)) (ys : List (ℕ × FM))
    (σ : D3.Spins d) :
    D3.initialTable Q s e z xs ys σ =
      (∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), rawFactor Q s e k) *
      D9.spinTable s z xs ys σ := by
  simp only [D3.initialTable,D9.spinTable,row_factor,prod_mul_distrib]
  ring

lemma all_factors (w : Word d t) (ρ : Fin t → Fin m) :
    ∏ k, rawFactor Q s (D3.draw w ρ) k = D9.priorityFactor Q s w ρ := by
  let f := fun k => D9.residual Q (D2.row s k) (D3.draw w ρ k)
  let g := fun k => D9.meanFactor Q (D2.row s k)
  unfold D9.priorityFactor
  have he (k : Fin t) : rawFactor Q s (D3.draw w ρ) k =
      (if k ∈ s.centered then f k else 1) * (if k ∈ univ \ s.centered then g k else 1) := by
    by_cases h : k ∈ s.centered <;> simp [h,rawFactor,f,g]
  simp only [he,prod_mul_distrib,prod_ite_mem_eq,f,g]

end Initial


namespace ReplayScale
open SC.Phi SC.Words D3
variable (c : ℝ) (w : WWord d) (u : Table d)

lemma mean_mul : mean w (c • u) = c * mean w u := by
  simp only [mean,restriction,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma solve_mul (y : Site) : solve w (c • u) y = c • solve w u y := by
  have h : (fun i => restriction w (c • u) i - mean w (c • u)) =
      c • (fun i => restriction w u i - mean w u) := by
    ext i
    simp only [mean_mul,Pi.smul_apply,smul_eq_mul,mul_sub,restriction]
  unfold solve
  rw [h]
  simp only [CA1B.solve4,Cat.w4dec,Cat.w4Solve,map_smul,← smul_sub,smul_sum]

lemma projected_mul (y : Site) : projected w (c • u) y = c • projected w u y := by
  funext σ
  simp only [projected,solve_mul,Pi.smul_apply,smul_eq_mul]
  split
  · exact (mul_zero _).symm
  rw [mul_sub]
  congr 1 <;> unfold SCAn.Poisson.gExt <;> split <;> simp

def scale (f : D3.Factor d) : D3.Factor d := { f with mul := c • f.mul }

lemma eval (f : D3.Factor d) (σ : Spins d) :
    (scale c f).eval σ = c * f.eval σ := by
  simp [scale,D3.Factor.eval,mul_assoc]

lemma multiplier (f : D3.Factor d) (st : WSt d) :
    (scale c f).multiplier st = c • f.multiplier st := by
  funext σ
  simp [scale,D3.Factor.multiplier,D3.Factor.eval,mul_assoc]

lemma times (a : ℝ) (f g : D3.Factor d) :
    (scale c f).times (scale a g) = scale (c*a) (f.times g) := by
  simp only [scale,D3.Factor.times,Pi.smul_apply,smul_eq_mul]
  congr 1
  funext σ
  change c * f.mul σ * (a * g.mul σ) = c * a * (f.mul σ * g.mul σ)
  ring

lemma chain_mul (i : ℕ) (e f : ℝ) (es : List (Ev d)) :
    chain i (c*e) (c*f) es = scale c (chain i e f es) := by
  rcases es with _|⟨ev,es⟩
  · simp [chain,scale]
  cases ev <;> simp [chain,scale,singletonFactor]
  all_goals funext σ; simp only [Pi.smul_apply,smul_eq_mul]; (try split_ifs) <;> ring

lemma pair_mul (ev : Ev d) (a : ℝ) (xs : List (Side d)) :
    pairFactor w (c • u) ev a xs = scale c (pairFactor w u ev a xs) := by
  simp only [pairFactor,projected_mul,scale,Pi.smul_apply,smul_eq_mul]
  congr 1
  funext σ
  exact mul_left_comm _ _ _

lemma primary_mul (es : List (Ev d)) :
    primary w (c • u) es = scale c (primary w u es) := by
  have left (i : ℕ) (z q : ℝ) (xs : List (Ev d)) :
      chain i (c * z / q) 0 xs = scale c (chain i (z / q) 0 xs) := by
    simpa only [mul_zero,mul_div_assoc] using chain_mul c i (z / q) 0 xs
  have right (i : ℕ) (z : ℝ) (xs : List (Ev d)) :
      chain i 0 (c * z) xs = scale c (chain i 0 z xs) := by
    simpa only [mul_zero] using chain_mul c i 0 z xs
  rcases es with _|⟨ev,es⟩
  · simp [primary,scale]
  cases ht : w.st
  all_goals try casesm FM
  all_goals cases ev
  all_goals simp only [primary,ht,mean_mul,left,right,pair_mul]
  all_goals first | rfl | simp [scale]
  all_goals funext σ; exact mul_left_comm _ _ _


open SC.Phi.N.lemmaB_inj_aux

structure Trace (d : ℕ) where
  free : WWord d → List D4.Span
  frozen : List D4.Span

def Trace.nextTo (r : Trace d) (joined : Bool) (i : Item d) : List D4.Span :=
  match joined, i with
  | true, .wd v => r.free v
  | _, _ => []

def Trace.merge (r : Trace d) (b : Move d) :=
  (r.free b.word ++ r.nextTo (jRE b.events) b.right) ++ r.nextTo (jLE b.events) b.left

def Trace.move (r : Trace d) (b : Move d) : Trace d :=
  match b.result with
  | .wd v => ⟨Function.update r.free v (r.merge b), r.frozen⟩
  | .ob .. => ⟨r.free, r.merge b ++ r.frozen⟩

def Trace.run (g : ℕ) (r : Trace d) (work : List (Item d)) : List Step → Trace d
  | [] => r
  | s :: ss => match D4.localMove g work s with
    | none => r
    | some b => Trace.run g (r.move b) b.work ss

def Trace.output (r : Trace d) (a : Replay d t) :=
  (SC.Phi.words a.work).flatMap r.free ++ r.frozen

def spans (L : Plan d) (p : Par) (a : Replay d t) : List D4.Span :=
  let b := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
  let r : Trace d := ⟨fun v => [(v.s,v.e)],a.fixed⟩
  (Trace.run L.block.g r b.work a.steps).output a

variable (f : D4.Span → ℝ)

def mult (zs : List D4.Span) : ℝ := (zs.map f).prod

lemma append (xs ys : List D4.Span) : mult f (xs ++ ys) = mult f xs * mult f ys := by
  simp [mult]

structure Rel (r : Trace d) (l l' : Layer d) : Prop where
  work : l.work = l'.work
  free : ∀ v, l.free v = mult f (r.free v) • l'.free v
  frozen : ∀ σ, (l.frozen.map fun z => z.2 σ).prod =
    mult f r.frozen * (l'.frozen.map fun z => z.2 σ).prod

variable {f} {r : Trace d} {l l' : Layer d}

lemma Rel.nextTo (h : Rel f r l l') (j : Bool) (i : Item d) :
    l.neighbor j i = scale (mult f (r.nextTo j i)) (l'.neighbor j i) := by
  cases j <;> cases i <;> simp [Layer.neighbor,Trace.nextTo,h.free,scale,expose,mult]

lemma Rel.merge (h : Rel f r l l') (b : Move d) :
    l.product b = scale (mult f (r.merge b)) (l'.product b) := by
  have one (a : ℝ) (u v : D3.Factor d) :
      (scale a u).times v = scale a (u.times v) := by
    simpa [scale] using times a 1 u v
  simp only [Layer.product,h.free,primary_mul,h.nextTo,Trace.merge,append]
  rw [one,times,times]

lemma Rel.move (h : Rel f r l l') (b : Move d) :
    Rel f (r.move b) (l.applyMove b) (l'.applyMove b) := by
  cases hb : b.result
  all_goals simp only [Trace.move,Layer.applyMove,hb,h.merge]
  all_goals refine ⟨rfl,?_,?_⟩
  all_goals first | exact h.free | exact h.frozen | skip
  all_goals first
    | (intro σ; simp only [List.map_cons,List.prod_cons,eval,h.frozen,append]; ring)
    | (intro v; simp only [Function.update_apply,multiplier]; split <;> simp_all only [h.free])

lemma Rel.evaluate (h : Rel f r l l') (a : Replay d t) (σ : Spins d) :
    D9.evaluate a l σ = mult f (r.output a) * D9.evaluate a l' σ := by
  have hs (xs : List (WWord d)) :
      (xs.map fun v => l.free v σ).prod =
      mult f (xs.flatMap r.free) * (xs.map fun v => l'.free v σ).prod := by
    induction xs with
    | nil => simp [mult]
    | cons v xs ih =>
      simp only [List.flatMap_cons,append,List.map_cons,List.prod_cons,ih]
      rw [h.free v,Pi.smul_apply,smul_eq_mul]
      ring
  simp only [D9.evaluate,Trace.output,append,hs,h.frozen]
  ring

def Both (f : D4.Span → ℝ) (r : Trace d) : Option (Layer d) → Option (Layer d) → Prop
  | none, none => True
  | some l, some l' => Rel f r l l'
  | _, _ => False

def run (g : ℕ) (ss : List Step) (l : Layer d) :=
  ss.foldlM (fun v s => (D4.localMove g v.work s).map v.applyMove) l

lemma Rel.run (h : Rel f r l l') (g : ℕ) (ss : List Step) :
    Both f (Trace.run g r l.work ss) (run g ss l) (run g ss l') := by
  induction ss generalizing r l l' with
  | nil => exact h
  | cons s ss ih =>
    simp only [run,List.foldlM_cons,Trace.run,← h.work]
    cases hmv : D4.localMove g l.work s with
    | none => exact True.intro
    | some b =>
      have hw : (l.applyMove b).work = b.work := by
        unfold Layer.applyMove
        split <;> rfl
      have h' := ih (h.move b)
      rw [hw] at h'
      exact h'

def perSpan (Q : Quadrature d m) (s : Source d t) (e : D3.Draw d m t)
    (z : D4.Span) : ℝ :=
  ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc z.1 z.2), rawFactor Q s e k

variable (Q : Quadrature d m) (L : Plan d) (p : Par)

lemma layers (a : Replay d t) (e : D3.Draw d m t) :
    let b := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
    let r : Trace d := ⟨fun v => [(v.s,v.e)],a.fixed⟩
    Both (perSpan Q a.src e) (Trace.run L.block.g r b.work a.steps)
      (D4.localLayer Q L.block.g p.R e a) (D9.layer L p a) := by
  let b := D2.beginReplay L.block.g p.R (D4.blockers a) a.src
  let r : Trace d := ⟨fun v => [(v.s,v.e)],a.fixed⟩
  let start' : Layer d := ⟨b.work,fun v => D9.spinTable a.src (v.s,v.e)
      (keptSides v.st) (keptForward v.st),a.fixed.map fun z => (z,D9.spinTable a.src z [] [])⟩
  suffices h : Rel (perSpan Q a.src e) r (D3.initial Q e {b with fixed := a.fixed}) start' from
    h.run L.block.g a.steps
  refine ⟨rfl,?_,?_⟩
  · intro v
    funext σ
    change initialTable Q a.src e _ _ _ σ =
      mult (perSpan Q a.src e) [(v.s,v.e)] * D9.spinTable a.src _ _ _ σ
    rw [initial_factor]
    simp only [mult,List.map_singleton,List.prod_singleton,perSpan]
  · intro σ
    let f := perSpan Q a.src e
    have aux (zs : List D4.Span) :
        (zs.map fun z => initialTable Q a.src e z [] [] σ).prod =
          mult f zs * (zs.map fun z => D9.spinTable a.src z [] [] σ).prod := by
      induction zs with
      | nil => simp [mult]
      | cons z zs ih =>
        simp only [List.map_cons,List.prod_cons,ih]
        rw [initial_factor]
        simp only [mult,f,perSpan,List.map_cons,List.prod_cons]
        ring
    simpa only [D3.initial,start',r,List.map_map,Function.comp_def,f,
      show b.src = a.src from rfl] using aux a.fixed

def weight (a : Replay d t) (e : D3.Draw d m t) : ℝ :=
  mult (perSpan Q a.src e) (spans L p a)

variable (x : Instc d) (w : Word d x.t) (η : Ω L p x) (ρ : Fin x.t → Fin m)

/-- Factoring the replay commutes with the joint permutation
indicator, with no condition on the number of selected sides. -/
theorem replay (I : Part d x.t) :
    D8.replayFactor L p x w η Q ρ I =
      (weight Q L p I.hist (D3.draw w ρ) : ℂ) * D9.replay L p x w η false I := by
  have h := layers Q L p I.hist (D3.draw w ρ)
  unfold D8.replayFactor D9.replay
  cases hl : D4.localLayer Q L.block.g p.R (D3.draw w ρ) I.hist <;>
    cases hr : D9.layer L p I.hist <;> rw [hl,hr] at h
  · exact (mul_zero _).symm
  · exact False.elim h
  · exact False.elim h
  rename_i l l'
  let b := D2.beginReplay L.block.g p.R (D4.blockers I.hist) I.hist.src
  let r : Trace d := ⟨fun v => [(v.s,v.e)],I.hist.fixed⟩
  have he (σ : Spins d) : D9.evaluate I.hist l σ =
      weight Q L p I.hist (D3.draw w ρ) * D9.evaluate I.hist l' σ :=
    Rel.evaluate (r := Trace.run L.block.g r b.work I.hist.steps)
      (f := perSpan Q I.hist.src (D3.draw w ρ)) (l := l) (l' := l') h I.hist σ
  let c := weight Q L p I.hist (D3.draw w ρ)
  let v (u : Layer d) (β : D3.Beta d x.t) :=
    if (D8.sides I.hist).map (D8.imageSlot x w I.hist.src β) = (D8.resolved I).map some then
      D9.evaluate I.hist u (D3.physical x w I.hist.src β η.1.1)
    else 0
  have hv (β : D3.Beta d x.t) : v l β = c * v l' β := by
    unfold v
    split
    · exact he _
    · exact (mul_zero _).symm
  let n := (Fintype.card (D3.Beta d x.t) : ℝ)
  let s := PhiIn.sgnC I.recd.base.sgn
  change s * (((∑ β, v l β) / n : ℝ) : ℂ) = (c : ℂ) * (s * (((∑ β, v l' β) / n : ℝ) : ℂ))
  simp_rw [hv,← mul_sum,mul_div_assoc,Complex.ofReal_mul]
  ring

/-- An individual interval with its priority factor removed. The
entire cover, emission and row products remain in this coefficient. -/
def stripped (I : Part d x.t) (u : U3) (z v : ℂ) : ℂ :=
  mon I.intrinsic u * z^I.cost *
    (D9.replay L p x w η false I * D8.coverFactor L p x w η I * D8.emit L p x w η I *
     ((D4.rows I.recd).map fun q => D8.row L p x w η I.recd q v).prod)

lemma full_factor (I : Part d x.t) (u : U3) (z v : ℂ) :
    full Q L p x w ρ η I u z v =
      (weight Q L p I.hist (D3.draw w ρ) : ℂ) * stripped L p x w η I u z v := by
  simp only [full,D8.scalar,replay,stripped]
  ring

section Owners

/-- A priority row contributes a label precisely when the reference
mean may differ from one or a centered factor is requested. -/
abbrev Label (d : ℕ) := Bool × D2.Row d

def entry (s : Source d t) (k : Fin t) : List (Label d) :=
  if k ∈ s.centered then [(true, D2.row s k)] else
    if (D2.labels (D2.row s k)).Nonempty then [(false,D2.row s k)] else []

def evalLabel (e : Letter d × Fin m) (a : Label d) : ℝ :=
  if a.1 then D9.residual Q a.2 e else D9.meanFactor Q a.2

lemma at_entry (s : Source d t) (e : D3.Draw d m t) (k : Fin t) :
    ((entry s k).map (evalLabel Q (e k))).prod = rawFactor Q s e k := by
  by_cases hk : k ∈ s.centered
  · simp [entry,hk,evalLabel,rawFactor]
  by_cases ha : (D2.labels (D2.row s k)).Nonempty
  · simp [entry,hk,ha,evalLabel,rawFactor]
  simp [entry,hk,ha,rawFactor,D9.meanFactor]

def collect (s : Source d t) (zs : List D4.Span) (k : Fin t) :=
  zs.flatMap fun z => if k.val ∈ Icc z.1 z.2 then entry s k else []

def owners (xs : List (Part d t)) (k : Fin t) :=
  xs.flatMap fun I => collect I.hist.src (spans L p I.hist) k

/-- An equality of lists at each time, recording multiplicity but
ignoring the placements of unused (identically unit) priorities. -/
def Accounts (xs : List (Part d t)) (s : Source d t) : Prop :=
  ∀ k, owners L p xs k = entry s k

lemma at_spans (s : Source d t) (e : D3.Draw d m t) (zs : List D4.Span) :
    mult (perSpan Q s e) zs =
      ∏ k, ((collect s zs k).map (evalLabel Q (e k))).prod := by
  induction zs with
  | nil => simp [mult,collect]
  | cons z zs ih =>
    change perSpan Q s e z * mult (perSpan Q s e) zs = _
    rw [ih,perSpan,prod_filter,← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k.val ∈ Icc z.1 z.2 <;>
      simp only [collect,List.flatMap_cons,hk,if_true,if_false,List.map_append,
        List.prod_append,at_entry,List.map_nil,List.prod_nil]

def weights (xs : List (Part d t)) (e : D3.Draw d m t) : ℝ :=
  (xs.map fun I => weight Q L p I.hist e).prod

lemma at_owners (xs : List (Part d t)) (e : D3.Draw d m t) :
    weights Q L p xs e = ∏ k, ((owners L p xs k).map (evalLabel Q (e k))).prod := by
  induction xs with
  | nil => simp [weights,owners]
  | cons I xs ih =>
    change weight Q L p I.hist e * weights Q L p xs e = _
    rw [ih,weight,at_spans,← prod_mul_distrib]
    simp only [owners,List.flatMap_cons,List.map_append,List.prod_append]

lemma weights_eq {xs : List (Part d t)} {s : Source d t} (ha : Accounts L p xs s)
    (e : D3.Draw d m t) : weights Q L p xs e = ∏ k, rawFactor Q s e k := by
  simp only [at_owners,ha _,at_entry]

lemma list_factor (xs : List (Part d x.t)) (u : U3) (z v : ℂ) :
    (xs.map fun I => full Q L p x w ρ η I u z v).prod =
      (weights Q L p xs (D3.draw w ρ) : ℂ) *
      (xs.map fun I => stripped L p x w η I u z v).prod := by
  induction xs with
  | nil => simp [weights]
  | cons I xs ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [full_factor]
    simp only [weights,List.map_cons,List.prod_cons,Complex.ofReal_mul]
    ring

end Owners
end ReplayScale
end CritFPTAS.CA1V2J.P16
end
