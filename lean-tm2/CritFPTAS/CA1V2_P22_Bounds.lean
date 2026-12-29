import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P8
import CritFPTAS.CA1V2_P6
import CritFPTAS.ahm2bN_rd5_identity

/-!
# CA-1 v2, P22. Integrability of both register expressions

We adapt P21's private finite polynomial expansion to the list induction
of P26 (CA1V2_P26.lean:150–410). The extra invariant needed here is boundedness
of each scalar coefficient, including across the branches selected by
discrete observations. No estimate uniform in the instance is necessary.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P8
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

section Polynomial

variable {α ι : Type} [MeasurableSpace α]

/-- Fixed polynomials with bounded measurable scalar coefficients
(CA1V2_P8_Weights.lean:106–129). -/
inductive Poly : (α → RPol) → Prop
  | term {a : α → ℂ} (ha : BM a) (p : RPol) : Poly (fun η => MvPolynomial.C (a η) * p)
  | add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun η => f η + g η)

namespace Poly
variable {f g : α → RPol}

lemma const (p : RPol) : Poly (fun _ : α => p) := by
  simpa using term (BM.const (α := α) 1) p

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun η => f η * g η) := by
  induction hf with
  | add _ _ ih ik => simp_rw [add_mul]; exact ih.add ik
  | term ha p =>
    induction hg with
    | add _ _ ih ik => simp_rw [mul_add]; exact ih.add ik
    | term hb q =>
      convert term (ha.mul hb) (p * q) using 1
      funext η
      rw [map_mul, mul_mul_mul_comm]

lemma sum (s : Finset ι) {F : ι → α → RPol} (h : ∀ i ∈ s, Poly (F i)) :
    Poly (fun η => ∑ i ∈ s, F i η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 0
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

lemma prod (s : Finset ι) {F : ι → α → RPol} (h : ∀ i ∈ s, Poly (F i)) :
    Poly (fun η => ∏ i ∈ s, F i η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 1
  | insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

lemma listSum (s : List ι) {F : ι → α → RPol} (h : ∀ i, Poly (F i)) :
    Poly (fun η => (s.map fun i => F i η).sum) := by
  induction s with
  | nil => exact const 0
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using (h i).add ih

lemma listProd (s : List ι) {F : ι → α → RPol} (h : ∀ i, Poly (F i)) :
    Poly (fun η => (s.map fun i => F i η).prod) := by
  induction s with
  | nil => exact const 1
  | cons i s ih => simpa only [List.map_cons, List.prod_cons] using (h i).mul ih

lemma ret (hf : Poly f) (a : A3) (k b : ℕ) :
    BM (fun η => coefRet a k b (f η)) := by
  simp only [rd5i_coefRet_eq]
  induction hf with
  | term ha p =>
    simp only [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    exact ha.mul (BM.const _)
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik


lemma comp [MeasurableSpace ι] {u : ι → α} (hf : Poly f) (hu : Measurable u) :
    Poly (fun y => f (u y)) := by
  induction hf with
  | term ha p => exact term (ha.comp hu) p
  | add _ _ ih ik => exact ih.add ik

lemma sub (hf : Poly f) (hg : Poly g) : Poly (fun y => f y - g y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma specialize (hf : Poly f) : Poly (fun y => AH.setE1 (f y)) := by
  induction hf with
  | term ha p =>
    simp only [map_mul,rd5i_setE1_C]
    exact term ha _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

end Poly
end Polynomial

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

namespace Bounds

private abbrev Trace :=
  Finset x.V × Finset x.V × ((D6.hidden x L p).toV2.St → Bool) ×
    D7.Cover L p x × D7.Signs L p x × D7.Phases L p x × D7.Collisions L p x

private def proj (η : Ω L p x) : Trace L p x :=
  (η.1.1,η.1.2.1,η.1.2.2.1,η.2.1,η.2.2.2)

private def fix (s : Trace L p x) (η : Ω L p x) : Ω L p x :=
  ((s.1,s.2.1,s.2.2.1,η.1.2.2.2),s.2.2.2.1,η.2.2.1,s.2.2.2.2)

private theorem fix_meas (s : Trace L p x) : Measurable (fix L p x s) := by
  unfold fix
  fun_prop


private theorem liftTrace (f : Ω L p x → RPol)
    (hf : ∀ s, Poly (fun η => f (fix L p x s η))) : Poly f := by
  classical
  have hp : Measurable (proj L p x) := by unfold proj; fun_prop
  have h : Poly (fun η => ∑ s : Trace L p x,
      MvPolynomial.C (if proj L p x η = s then (1 : ℂ) else 0) * f (fix L p x s η)) := by
    refine Poly.sum _ fun s _ => Poly.mul ?_ (hf s)
    simpa only [mul_one] using
      Poly.term (BM.of_fintype (fun z => if z = s then (1 : ℂ) else 0) hp) 1
  have he (η : Ω L p x) : fix L p x (proj L p x η) η = η := rfl
  simpa [apply_ite MvPolynomial.C, ite_mul, he] using h

section Lists
variable {α β γ : Type}

private inductive Batch (P : (α → β) → Prop) : (α → List β) → Prop
  | nil : Batch P (fun _ => [])
  | cons {f fs} (h : P f) (hs : Batch P fs) : Batch P (fun a => f a :: fs a)

namespace Batch
variable {P : (α → β) → Prop} {R : (α → γ) → Prop} {f g : α → List β}

private theorem const (l : List β) (h : ∀ b, P (fun _ => b)) : Batch P (fun _ => l) := by
  induction l with
  | nil => exact nil
  | cons b l ih => exact cons (h b) ih

private theorem append (hf : Batch P f) (hg : Batch P g) :
    Batch P (fun a => f a ++ g a) := by
  induction hf with
  | nil => exact hg
  | cons h _ ih => exact cons h ih

private theorem map (hf : Batch P f) (k : α → β → γ)
    (hk : ∀ v, P v → R (fun a => k a (v a))) :
    Batch R (fun a => (f a).map (k a)) := by
  induction hf with
  | nil => exact nil
  | cons h _ ih => exact cons (hk _ h) ih

private theorem flatMap (hf : Batch P f) (k : α → β → List γ)
    (hk : ∀ v, P v → Batch R (fun a => k a (v a))) :
    Batch R (fun a => (f a).flatMap (k a)) := by
  induction hf with
  | nil => exact nil
  | cons h _ ih => exact (hk _ h).append ih

private theorem filterMap (hf : Batch P f) (k : β → Option γ)
    (hk : ∀ v, P v → Batch R (fun a => (k (v a)).toList)) :
    Batch R (fun a => (f a).filterMap k) := by
  simpa only [List.filterMap_eq_flatMap_toList] using hf.flatMap (fun _ b => (k b).toList) hk

private theorem product (l : List γ) (k : α → γ → List β)
    (hk : ∀ b, Batch P (fun a => k a b)) :
    Batch (Batch P) (fun a => D4.product (l.map (k a))) := by
  induction l with
  | nil => exact cons nil nil
  | cons b l ih =>
    simp only [List.map_cons,D4.product]
    exact (hk b).flatMap _ fun v hv => ih.map _ fun w hw => cons hv hw

private theorem fold (l : List γ) (k : α → List β → γ → List β)
    (hk : ∀ u, Batch P u → ∀ b, Batch P (fun a => k a (u a) b)) (hf : Batch P f) :
    Batch P (fun a => l.foldl (k a) (f a)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons b l ih => exact ih (hk _ hf b)

end Batch

variable [MeasurableSpace α]

private inductive Entry (α β : Type) [MeasurableSpace α] : (α → β × RPol) → Prop
  | mk (b : β) {f : α → RPol} (hf : Poly f) : Entry α β (fun a => (b, f a))

private inductive Act (α β : Type) [MeasurableSpace α] : (α → D11.Action β) → Prop
  | mk (w : List (D11.Write β)) {f : α → RPol} (hf : Poly f) : Act α β (fun a => ⟨w, f a⟩)

private theorem combine {f : α → List (D11.Action β)} (hf : Batch (Act α β) f) :
    Act α β (fun a => D11.Action.combine (f a)) := by
  induction hf with
  | nil => exact .mk [] (.const 1)
  | @cons b bs hb _ ih =>
    cases hb with
    | mk w hp =>
      have eq (a : α) (z : RPol) : D11.Action.combine (D11.Action.mk w z :: bs a) =
          ⟨w ++ (D11.Action.combine (bs a)).writes, z * (D11.Action.combine (bs a)).weight⟩ :=
        rfl
      simp only [eq]
      generalize he : (fun a => D11.Action.combine (bs a)) = g at ih
      cases ih with
      | mk ws h =>
        simp only [congrFun he]
        exact .mk _ (hp.mul h)

end Lists

/-! ## Sparse transitions (CA1V2_D11.lean:467–739) -/

private def point (s : Trace L p x) : Ω L p x :=
  ((s.1,s.2.1,s.2.2.1,fun _ => (false,0),fun _ => 0,fun _ => 0,fun _ => 0),
    s.2.2.2.1,fun _ _ => 0,s.2.2.2.2)

private theorem flatConst {α β γ : Type} {P : (α → β) → Prop}
    (l : List γ) {k : γ → α → List β} (hk : ∀ b, Batch P (k b)) :
    Batch P (fun a => l.flatMap fun b => k b a) := by
  induction l with
  | nil => exact .nil
  | cons b l ih => exact (hk b).append ih

private theorem fixedActs {α β : Type} [MeasurableSpace α] (l : List (D11.Action β)) :
    Batch (Act α β) (fun _ => l) :=
  .const l fun b => .mk b.writes (.const b.weight)

private theorem fixedEntries {α β : Type} [MeasurableSpace α] (l : List (β × RPol)) :
    Batch (Entry α β) (fun _ => l) :=
  .const l fun b => .mk b.1 (.const b.2)

open D10 (Trial Code)
open D11 (State Context Priorities Des Letters Reports)

variable (s : Trace L p x)
local notation "η₀" => point L p x s
local notation "atS" => fix L p x s

private def Jets : Prop :=
  ∀ w ρ I, Poly (fun η => jet Q L p x w ρ η I)

section Register
variable (hj : Jets Q L p x)
include hj

private theorem designate (w : Word d x.t) (h : Priorities x m) (r : D11.Record L p x) :
    Batch (Act (Ω L p x) (Des L p x))
      (fun η => D11.designate Q L p x w (atS η) h r) := by
  have hv : Poly (fun η => D11.value Q L p x w (atS η) h r) := by
    simp only [D11.value]
    refine (Poly.const (MvPolynomial.C (D11.collisionFactor L p x w η₀ r))).mul ?_
    exact Poly.listProd _ fun I => (hj w _ I).comp (fix_meas L p x s)
  let bs := D4.product ((D11.demands L p x w r).map fun z =>
    D11.consume L p x w η₀ z.1 z.2)
  have hk := Batch.const (P := fun f : Ω L p x → List (D11.Act L p x) =>
    ∃ b, f = fun _ => b) bs (fun b => ⟨b,rfl⟩)
  refine hk.map (fun η b => D11.Action.mk (D11.Action.combine b).writes (
    D11.value Q L p x w (atS η) h r * (D11.Action.combine b).weight)) ?_
  rintro _ ⟨b,rfl⟩
  exact .mk _ (hv.mul (.const _))

private theorem menu (h : Priorities x m) (g : Context x) (b : Trial) (c : Code d) :
    Batch (Act (Ω L p x) (Des L p x)) (fun η => D11.menu Q L p x (atS η) h g b c) := by
  unfold D11.menu
  split
  · unfold D11.lookupRecords
    dsimp only
    split
    · exact .nil
    · exact flatConst _ fun r => designate Q L p x s hj _ h r
  · exact fixedActs (D11.lookupAux L p x η₀ g b c)

private theorem selected (h : Priorities x m) (g : Context x) (b : Trial) (c : Code d) :
    Batch (Act (Ω L p x) (Des L p x)) (fun η => D11.selected Q L p x (atS η) h g b c) := by
  classical
  change Batch _ (fun η =>
    if D11.hit L p x η₀ g b c ∧ D11.canonical c ∧ D11.separate L p x g b (D11.pieces c)
    then (D4.product ((D11.pieces c).map (D11.menu Q L p x (atS η) h g b))).map
      D11.Action.combine else [])
  split
  · exact (Batch.product (D11.pieces c) (fun η => D11.menu Q L p x (atS η) h g b)
      (menu Q L p x s hj h g b)).map (fun _ => D11.Action.combine) fun _ hf => combine hf
  · exact .nil

omit hj in
private theorem shift {α : Type} [MeasurableSpace α] (a : ℂ) (k : ReqKind) (v : x.V)
    (q : ℕ) (z : State L p x) (f : α → D11.Act L p x) (hf : Act α (Des L p x) f) :
    Batch (Entry α (State L p x)) (fun η => (D11.shift L p x a k v q z (f η)).toList) := by
  cases hf with
  | mk w hw =>
    unfold D11.shift
    dsimp only
    split
    · simp only [D11.applyAction, guard, Option.bind_eq_bind, pure]
      split
      · simp only [Option.bind_some]
        generalize w.foldlM D11.Write.apply _ = o
        cases o with
        | none => exact .nil
        | some b =>
          simp only [Option.bind_some, Option.toList_some]
          exact .cons (.mk _ ((Poly.const _).mul ((Poly.const _).mul hw))) .nil
      · exact .nil
    · exact .nil

private theorem trial (a : ℂ) (h : Priorities x m) (g : Context x) (b : Trial)
    (c : Code d) (z : State L p x) :
    Batch (Entry (Ω L p x) (State L p x))
      (fun η => D11.trial Q L p x (atS η) a h g b c z) := by
  simp only [D11.trial]
  exact (fixedEntries _).append ((selected Q L p x s hj h g b c).filterMap _
    (shift L p x a _ _ _ z))

private theorem step (a : ℂ) (h : Priorities x m) (n : ℕ) (pre : Option x.V)
    (u : x.V) (ℓ : Letter d) (X : Letters p x) (o : Reports x) (z : State L p x) :
    Batch (Entry (Ω L p x) (State L p x))
      (fun η => D11.localStep Q L p x (atS η) a h n pre u ℓ X o z) := by
  have hb : Batch (Entry (Ω L p x) (State L p x)) (fun η =>
      (List.finRange (4+4)).foldl (D11.block Q L p x (atS η) a h n pre u ℓ X o) [(z,1)]) := by
    refine Batch.fold _ _ ?_ (fixedEntries _)
    intro zs hz b
    unfold D11.block
    split
    · exact hz
    · next g _ =>
      refine hz.flatMap _ ?_
      intro y hy
      cases hy with
      | mk z' hp =>
        refine (trial Q L p x s hj a h g b (List.ofFn (X b).2) z').map _ ?_
        intro t ht
        cases ht with
        | mk z'' hq => exact .mk z'' (hp.mul hq)
  refine hb.map (fun _ r => (r.1, AH.setE1 r.2)) ?_
  intro r hr
  cases hr with
  | mk t hp => exact .mk t hp.specialize


private theorem restored (w : Word d x.t) (ρ : Fin x.t → Fin m) (j : Fin x.t)
    (X : Letters p x) (t : Tape) :
    Batch (Entry (Ω L p x) Tape) (fun η => updates Q L p x w ρ (atS η) j X t) := by
  simp only [updates,D11.replay]
  refine flatConst _ fun z => ?_
  refine (step Q L p x s hj 1 (D11.byKey x w ρ j) (Fin.rev j).val
    (AH.depKey x.P w j).2.1 (AH.depKey x.P w j).1 (w j) X (D11.replayReports p x w j X) z).map
      (fun _ r => (D11.project L p x j r.1,r.2)) ?_
  intro y hy
  cases hy with
  | mk b hp => exact .mk (D11.project L p x j b) hp

omit hj in
private theorem emptySum {α : Type} [MeasurableSpace α] {f : α → List (Tape × RPol)}
    (hf : Batch (Entry α Tape) f) :
    Poly (fun η => (((f η).filter fun b => b.1.isEmpty).map Prod.snd).sum) := by
  induction hf with
  | nil => exact .const 0
  | cons h _ ih =>
    cases h with
    | mk b hp =>
      cases hb : b.isEmpty
      · simp only [List.filter_cons,hb,Bool.false_eq_true,if_false]
        exact ih
      · simp only [List.filter_cons,hb,if_true,List.map_cons,List.sum_cons]
        exact hp.add ih

private theorem deltaPoly (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (X : CA2.Labels d x.t (cutL p.CQ x.n x.s)) :
    Poly (fun η => delta Q L p x w ρ (atS η) X) := by
  simp only [delta]
  refine Poly.sub (emptySum ?_) (.const 1)
  refine Batch.fold _ _ ?_ (fixedEntries _)
  intro zs hz j
  refine hz.flatMap _ ?_
  intro y hy
  cases hy with
  | mk z hp =>
    refine (restored Q L p x s hj w ρ j (X j) z).map _ ?_
    intro r hr
    cases hr with
    | mk b hq => exact .mk b (hp.mul hq)

end Register
end Bounds

section Terms
variable (w : Word d x.t) (ρ : Fin x.t → Fin m)

def piece (c : List (Part d x.t)) (η : Ω L p x) : RPol :=
  (c.map (jet Q L p x w ρ η)).prod

open Classical in
def allowed (c : List (Part d x.t)) : Finset (Finset (Name L p x)) :=
  univ.filter fun F => sep (kit Q L p x).tpl F ∧ ∀ i ∈ F, ¬ ban L p x w c i

/-- Terminal multiplier of CA1V2JA.lean:282–286. -/
def forecast (n : Name L p x) (η : Ω L p x) : ℂ :=
  match kind L p x n with
  | .D j =>
    (1 - (d : ℂ) * (if slotChron w (procTime (iv L p x n)) = some j then 1 else 0)) *
      bs L p x w η (procTime (iv L p x n)) j
  | _ => fore L p x w η n

/-- One unsigned static summand, with its actual forecast and Taylor grade zero. -/
def entry (n : Name L p x) (I : Part d x.t) (η : Ω L p x) : RPol :=
  let a := iv L p x n
  let v := (D9.priorityFactor Q I.hist.src w ρ : ℂ) *
    D9.multiplier L p x (D9.slots a w) η a.cls I
  MvPolynomial.C (forecast L p x w n η * v) * RD12L.d7Mono I.intrinsic I.cost 0 0

def free (n : Name L p x) (η : Ω L p x) : RPol :=
  let f := fiber L p x n
  ∑ j : Fin f.length, entry Q L p x w ρ n (f.get j) η

def factor (n : Name L p x) (η : Ω L p x) : ℂ :=
  1 + D7.sign L p x η (D9.address L p x w n)

private lemma factor_move (f s u v : ℂ) (z : RPol) :
    MvPolynomial.C f * (MvPolynomial.C (s * u * v) * z) =
      MvPolynomial.C s * (MvPolynomial.C (f * (u * v)) * z) := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc s u v, mul_left_comm f]

lemma weight_eq (n : Name L p x) (η : Ω L p x) :
    (kit Q L p x).weight w ρ η n =
      MvPolynomial.C (factor L p x w n η) * free Q L p x w ρ n η := by
  trans MvPolynomial.C (forecast L p x w n η) * coef Q L p x w ρ η n
  · simp only [Engine.weight, kit, forecast]
    cases kind L p x n <;> rfl
  simp only [coef, free, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  exact factor_move _ _ _ _ _

lemma poly_piece (c : List (Part d x.t))
    (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I)) :
    Poly (piece Q L p x w ρ c) := by
  unfold piece
  refine Poly.listProd _ fun I => ?_
  simp only [jet]
  split
  · exact Poly.sum _ fun b _ => Poly.term ((hs I).taylor b) _
  · exact Poly.const 0

private abbrev State := Finset x.V × Finset x.V × ((D6.hidden x L p).toV2.St → Bool)
private def state (η : Ω L p x) : State L p x := (η.1.1,η.1.2.1,η.1.2.2.1)
private def fix (s : State L p x) : Ω L p x :=
  ((s.1, s.2.1, s.2.2, (basePoint L p x).1.2.2.2), (basePoint L p x).2)

private lemma finite_state (f : Ω L p x → ℂ)
    (h : ∀ η, f (fix L p x (state L p x η)) = f η) : BM f := by
  have hm : Measurable (state L p x) := by unfold state; fun_prop
  simpa only [h] using BM.of_fintype (fun s => f (fix L p x s)) hm

private lemma bm_forecast (n : Name L p x) : BM (forecast L p x w n) := by
  apply finite_state
  intro η
  unfold forecast
  split <;> rfl

private lemma bm_row (I : IRec2 d) (q : D4.Inc d) (hq : q.1.isStatic = true) :
    BM (fun η => D9.staticRow L p x w η I q) := by
  have ht : q.1.term = .static := by simp [RowD.isStatic] at hq; exact hq.1.1.1
  apply finite_state
  intro η
  simp only [D9.staticRow]
  split
  · next he =>
    split
    · simp only [D8.row, ht, reduceCtorEq, if_false]
      split
      · rfl
      · simp only [D8.before, he, ht]
        simp only [D8.atDepth, he]
        rfl
    · rfl
  · rfl
  · rfl


private lemma bm_mul (dir : Bool) (I : Part d x.t) (hi : I.recd.base.implicitShape = true) :
    BM (fun η => D9.multiplier L p x w η dir I) := by
  have hr : BM (fun η => D9.replay L p x w η dir I) :=
    finite_state L p x _ (fun _ => rfl)
  unfold D9.multiplier
  refine ((hr.mul (P8.cover L p x w I)).mul (bounded_emit L p x w I)).mul ?_
  have ha : ∀ q ∈ D4.rows I.recd, q.1.isStatic = true := by
    intro q hq
    simp only [IRec.implicitShape, Bool.and_eq_true, List.all_eq_true] at hi
    exact hi.1.1.2 q.1 (List.of_mem_zip hq).1
  generalize D4.rows I.recd = s at ha ⊢
  induction s with
  | nil => exact BM.const 1
  | cons q s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (bm_row L p x w I.recd q (ha q (by simp))).mul
      (ih fun r hr => ha r (List.mem_cons_of_mem _ hr))

lemma poly_free (n : Name L p x) : Poly (free Q L p x w ρ n) := by
  unfold free
  refine Poly.sum _ fun j _ => ?_
  have hi := ((D9.mem_fiber L p x n _).mp (List.get_mem _ j)).2.1
  exact Poly.term ((bm_forecast L p x w n).mul
    ((BM.const _).mul (bm_mul L p x _ _ _ hi))) _

private lemma bm_factor (n : Name L p x) : BM (factor L p x w n) := by
  refine (BM.const 1).add (BM.of_fintype (fun a : Fin 2 => unitRoot 2 a)
    (g := fun η : Ω L p x => D7.signs L p x η (D9.address L p x w n)) ?_)
  unfold D7.signs
  fun_prop

def unsigned (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) : RPol :=
  piece Q L p x w ρ c η * ∏ n ∈ F, free Q L p x w ρ n η

def signed (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) : RPol :=
  piece Q L p x w ρ c η * ∏ n ∈ F, (kit Q L p x).weight w ρ η n

lemma signed_eq (c : List (Part d x.t)) (F : Finset (Name L p x)) (η : Ω L p x) :
    signed Q L p x w ρ c F η =
      MvPolynomial.C (∏ n ∈ F, factor L p x w n η) * unsigned Q L p x w ρ c F η := by
  simp only [signed, weight_eq, prod_mul_distrib, unsigned, map_prod]
  exact mul_left_comm _ _ _

variable (hs : ∀ I, Sep 0 (fun η => localVal Q L p x w ρ η I))
include hs in
lemma poly_unsigned (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    Poly (unsigned Q L p x w ρ c F) :=
  (poly_piece Q L p x w ρ c hs).mul (Poly.prod F fun i _ => poly_free Q L p x w ρ i)

include hs in
lemma poly_signed (c : List (Part d x.t)) (F : Finset (Name L p x)) :
    Poly (signed Q L p x w ρ c F) := by
  rw [show signed Q L p x w ρ c F = _ from funext (signed_eq Q L p x w ρ c F)]
  have hp := Poly.term (BM.prod F fun i _ => bm_factor L p x w i) 1
  simp only [mul_one] at hp
  exact hp.mul (poly_unsigned Q L p x w ρ hs c F)


lemma poly_weight (n : Name L p x) :
    Poly (fun η : Ω L p x => (kit Q L p x).weight w ρ η n) := by
  simp only [weight_eq]
  have h := Poly.term (bm_factor L p x w n) 1
  simp only [mul_one] at h
  exact h.mul (poly_free Q L p x w ρ n)

end Terms

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)
variable (w : Word d x.t) (ρ : Fin x.t → Fin m)

theorem poly_delta (X : Labels d x.t (cutL p.CQ x.n x.s)) :
    Poly (fun η => delta Q L₀ p x w ρ η X) := by
  have hj : Bounds.Jets Q L₀ p x := by
    intro v σ I
    simp only [jet]
    split
    · exact Poly.sum _ fun b _ => Poly.term ((P8.zero_sep hd Q ε h p x v σ I).taylor b) _
    · exact Poly.const 0
  exact Bounds.liftTrace L₀ p x _ fun t => Bounds.deltaPoly Q L₀ p x t hj w ρ X

theorem filter_eq {α : Type} (f : α → Prop) (D E : DecidablePred f) (s : Finset α) :
    @Finset.filter α f D s = @Finset.filter α f E s := by
  rw [Subsingleton.elim D E]

theorem middle_eq (η : Ω L₀ p x) :
    middle D₀ A₀ w ρ η = ((recorded L₀ p x w).map fun c =>
      ∑ F ∈ allowed Q L₀ p x w c, signed Q L₀ p x w ρ c F η).sum := by
  simp only [middle, signed, Finset.mul_sum, make, aux, allowed, piece]
  apply congrArg List.sum
  refine List.map_congr_left fun c _ => ?_
  refine sum_congr ?_ fun F _ => rfl
  exact filter_eq _ _ _ _

theorem poly_middle : Poly (fun η : Ω L₀ p x => middle D₀ A₀ w ρ η) := by
  simp_rw [middle_eq hd Q ε h p x]
  refine Poly.listSum _ fun c => Poly.sum _ fun F _ => ?_
  exact poly_signed Q L₀ p x w ρ (P8.zero_sep hd Q ε h p x w ρ) c F

theorem poly_read : Poly (fun η : Ω L₀ p x => readSum D₀ w ρ η) := by
  unfold readSum avg
  refine Poly.mul (Poly.add (Poly.const 1) (Poly.sum _ fun X _ => ?_)) ?_
  · simp only [MvPolynomial.smul_eq_C_mul]
    exact (Poly.const _).mul (poly_delta hd Q ε h p x w ρ X)
  · exact Poly.sum _ fun F _ => Poly.prod F fun i _ => poly_weight Q L₀ p x w ρ i

theorem integrable_middle (a : A3) (k b : ℕ) :
    Integrable (fun η : Ω L₀ p x => coefRet a k b (middle D₀ A₀ w ρ η)) (μ L₀ p x) :=
  ((poly_middle hd Q ε h p x w ρ).ret a k b).integrable

theorem integrable_read (a : A3) (k b : ℕ) :
    Integrable (fun η : Ω L₀ p x => coefRet a k b (readSum D₀ w ρ η)) (μ L₀ p x) :=
  ((poly_read hd Q ε h p x w ρ).ret a k b).integrable

end Plan
end CritFPTAS.CA1V2J.P22
end
