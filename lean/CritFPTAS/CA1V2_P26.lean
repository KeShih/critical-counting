import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D7
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D10
import CritFPTAS.CA1V2_D11
import CritFPTAS.CA1V2_D12
import CritFPTAS.CA1V2_P26_Scalar

/-!
# CA-1 v2, P26. Measurability of the readout

CA1V2JSelected.lean:171–172 and ReadoutAsmDefs.lean:428–448.
Fixing the discrete coordinates makes the whole list of register transitions
independent of the continuous coordinates except for its polynomial weights.
We track every occurrence of a transition through both folds.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace P26

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-- Component expression for the model in J:171–172. -/
abbrev engine : LocalKit Q p x where
  Ω := Ω L p x
  ms := ms L p x
  μ := μ L p x
  prob := prob L p x
  Name := Name L p x
  ft := ft L p x
  de := de L p x
  iv := iv L p x
  kind := kind L p x
  shape := shape L p x
  coef := coef Q L p x
  fore := fore L p x
  env := env L p x
  bs := bs L p x
  phi := phi Q L p x
  du := du L p x
  dz := dz L p x
  dom := dom L
  succ := succ L p x
  delta := delta Q L p x
  sd := sd Q L p x
  E := E L p x
  ng := ng L p x
  ip := ip L p x
  u := u L p x
  v := v L p x
  op := op Q L p x
  mark := mark L p x
  scale := scale L p x

/-! ## Discrete decisions -/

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

private theorem byTrace {β : Type} [MeasurableSpace β] (f : Ω L p x → β)
    (hf : ∀ s, Measurable (fun η => f (fix L p x s η))) : Measurable f := by
  have hg : Measurable (fun z : Trace L p x × Ω L p x => f (fix L p x z.1 z.2)) :=
    measurable_from_prod_countable_right hf
  have hp : Measurable (proj L p x) := by unfold proj; fun_prop
  exact hg.comp (hp.prodMk measurable_id)

private theorem byTraceSet (f : Ω L p x → Prop)
    (hf : ∀ s, MeasurableSet {η | f (fix L p x s η)}) : MeasurableSet {η | f η} := by
  exact measurableSet_setOfPred.mpr (byTrace L p x f fun s => measurableSet_setOfPred.mp (hf s))

/-! ## Polynomial weights

Testing against all algebra homomorphisms also permits specialization
of the private variable during each step (AHRDModel.lean:81).
-/

section Weights
variable {α β : Type} [MeasurableSpace α]

private def PM (f : α → RPol) := ∀ e : RPol →ₐ[ℂ] ℂ, Measurable (fun a => e (f a))

namespace PM

variable {f g : α → RPol}

private theorem const (c : RPol) : PM (fun _ : α => c) := fun _ => measurable_const

private theorem C {c : α → ℂ} (hc : Measurable c) : PM (fun a => MvPolynomial.C (c a)) := by
  intro e
  have he (z : ℂ) : e (MvPolynomial.C z) = z := e.commutes z
  simp_rw [he]
  exact hc

private theorem mul (hf : PM f) (hg : PM g) : PM (fun a => f a * g a) := by
  intro e
  simp only [map_mul]
  exact (hf e).mul (hg e)

private theorem add (hf : PM f) (hg : PM g) : PM (fun a => f a + g a) := by
  intro e
  simp only [map_add]
  exact (hf e).add (hg e)

private theorem sub (hf : PM f) (hg : PM g) : PM (fun a => f a - g a) := by
  intro e
  simp only [map_sub]
  exact (hf e).sub (hg e)

private theorem sum (s : Finset β) {F : β → α → RPol} (h : ∀ i ∈ s, PM (F i)) :
    PM (fun a => ∑ i ∈ s, F i a) := by
  intro e
  simp only [map_sum]
  exact Finset.measurable_fun_sum _ fun i hi => h i hi e

private theorem prod (s : Finset β) {F : β → α → RPol} (h : ∀ i ∈ s, PM (F i)) :
    PM (fun a => ∏ i ∈ s, F i a) := by
  intro e
  simp only [map_prod]
  exact Finset.measurable_fun_prod _ fun i hi => h i hi e

private theorem listProd (s : List β) {F : β → α → RPol} (h : ∀ i, PM (F i)) :
    PM (fun a => (s.map fun i => F i a).prod) := by
  induction s with
  | nil => exact const 1
  | cons b s ih => exact (h b).mul ih

private theorem comp [MeasurableSpace β] {u : β → α} (hf : PM f) (hu : Measurable u) :
    PM (fun b => f (u b)) := fun e => (hf e).comp hu

end PM
end Weights

/-! ## Lists with fixed discrete data -/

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
  | mk (b : β) {f : α → RPol} (hf : PM f) : Entry α β (fun a => (b, f a))

private inductive Act (α β : Type) [MeasurableSpace α] : (α → D11.Action β) → Prop
  | mk (w : List (D11.Write β)) {f : α → RPol} (hf : PM f) : Act α β (fun a => ⟨w, f a⟩)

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
  ∀ w ρ I, PM (fun η => jet Q L p x w ρ η I)

section Register
variable (hj : Jets Q L p x)
include hj

private theorem designate (w : Word d x.t) (h : Priorities x m) (r : D11.Record L p x) :
    Batch (Act (Ω L p x) (Des L p x))
      (fun η => D11.designate Q L p x w (atS η) h r) := by
  have hv : PM (fun η => D11.value Q L p x w (atS η) h r) := by
    simp only [D11.value]
    refine (PM.const (MvPolynomial.C (D11.collisionFactor L p x w η₀ r))).mul ?_
    exact PM.listProd _ fun I => (hj w _ I).comp (fix_meas L p x s)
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
          exact .cons (.mk _ ((PM.const _).mul ((PM.const _).mul hw))) .nil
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
  | mk t hp => exact .mk t (fun e => hp (e.comp AH.setE1))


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
    PM (fun η => (((f η).filter fun b => b.1.isEmpty).map Prod.snd).sum) := by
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

private theorem deltaPM (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (X : CA2.Labels d x.t (cutL p.CQ x.n x.s)) :
    PM (fun η => delta Q L p x w ρ (atS η) X) := by
  simp only [delta]
  refine PM.sub (emptySum ?_) (.const 1)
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


/-! ## Labelled products (CA1V2_D12.lean:177–275 and AHHit.lean:617–628)

Work directly on the input vector. This only needs measurable projections
and finite linear combinations in the register, including repeated rows.
-/

section Vectors
variable {α S F : Type} [MeasurableSpace α] [Fintype S] [DecidableEq S]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [MeasurableSpace F]

private theorem vector (y : Fin 6 → ℂ) {f : α → List (S × RPol)}
    (hf : Batch (Entry α S) f) : Measurable (fun a => D12.vector y (f a)) := by
  unfold D12.vector
  induction hf with
  | nil => exact measurable_const
  | cons h _ ih =>
    cases h with
    | mk b hp =>
      simp only [List.map_cons,List.sum_cons]
      exact ((hp (MvPolynomial.aeval y)).smul measurable_const).add ih

private theorem matrix (y : Fin 6 → ℂ) (f : α → S → List (S × RPol))
    (hf : ∀ b, Batch (Entry α S) (fun a => f a b)) (z : α → EuclideanSpace ℂ S)
    (hz : Measurable z) : Measurable (fun a => D12.matrix y (f a) (z a)) := by
  simp only [D12.matrix_apply]
  refine Finset.measurable_fun_sum _ fun b _ => ?_
  exact ((EuclideanSpace.proj b (𝕜 := ℂ)).continuous.measurable.comp hz).smul (vector y (hf b))

private theorem block [BorelSpace F] [SecondCountableTopology F]
    (W : ℂ) (i : ℕ) (M : α → F →L[ℂ] F)
    (hM : ∀ z : α → F, Measurable z → Measurable (fun a => M a (z a)))
    (z : α → D12.Space F) (hz : Measurable z) :
    Measurable (fun a => D12.block W i (M a) (z a)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ F
  have h := e.continuous.measurable.comp hz
  have h' := hM _ h.snd
  unfold D12.block
  split
  · exact e.symm.continuous.measurable.comp ((measurable_const.mul h.fst).prodMk
      (measurable_const.smul h'))
  · exact e.symm.continuous.measurable.comp ((measurable_const.mul h.fst).prodMk h')

private theorem chain (n : ℕ) (M : α → Fin n → F →L[ℂ] F)
    (hM : ∀ j (z : α → F), Measurable z → Measurable (fun a => M a j (z a)))
    (r : F) : Measurable (fun a => (List.ofFn (M a)).prod r) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact measurable_const
  | succ n ih =>
    simp only [List.ofFn_succ,List.prod_cons,mul_apply_eq_comp]
    exact hM 0 _ (ih (fun a j => M a j.succ) (fun j => hM j.succ))

end Vectors


open D12 (Hd Interval)
private theorem joint (hj : Jets Q L p x) (Hh : Priorities x m) (h : Hd L p x)
    (y : Fin 6 → ℂ) (w : Word d x.t) (D : Fin x.t → Fin (D12.Table p x).k → List x.V)
    (X : Fin x.t → D12.Lab p x) :
    Measurable (fun η => inner ℂ (v L p x)
      (labJointProd x.P (op Q L p x (atS η) Hh h y) x.t w D X (u L p x))) := by
  have hi : Continuous (fun z : E L p x => inner ℂ (v L p x) z) :=
    continuous_const.inner continuous_id
  suffices hh : Measurable (fun η =>
      labJointProd x.P (op Q L p x (atS η) Hh h y) x.t w D X (u L p x)) from hi.measurable.comp hh
  unfold labJointProd
  refine chain _ _ ?_ _
  intro j z hz
  simp only [labStepMat]
  split
  · simp only [op,D12.transition]
    refine block _ _ _ ?_ z hz
    exact matrix y _ (step Q L p x s hj _ _ _ _ _ _ _ _)
  · exact hz


/-! ## Polynomial coefficients (CA1V2_D8.lean:633–640 and CA1V2_D9.lean:199–227) -/

private theorem constM {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (b : β) :
    Measurable (fun _ : α => b) := measurable_const

private theorem listProduct {α β : Type} [MeasurableSpace α] (l : List β)
    {f : β → α → ℂ} (hf : ∀ b, Measurable (f b)) :
    Measurable (fun a => (l.map fun b => f b a).prod) := by
  induction l with
  | nil => exact measurable_const
  | cons b l ih => exact (hf b).mul ih

private def Coefficients : Prop :=
  ∀ w ρ n, PM (fun η => coef Q L p x w ρ (atS η) n)

section Plan
variable (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
local notation "L₀" => (plan hd Q ε hε)

private theorem jets : Jets Q L₀ p x := by
  intro w ρ I
  simp only [jet]
  split
  · exact PM.sum _ fun b _ =>
      (PM.C (Scalar.taylor_meas p x w hd Q ε hε ρ I b)).mul (.const _)
  · exact PM.const 0

private theorem coefficients (t : Trace L₀ p x) : Coefficients Q L₀ p x t := by
  let z := point L₀ p x t
  let f := fix L₀ p x t
  have hf : Measurable f := fix_meas L₀ p x t
  have hr (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) :
      Measurable (fun η => D9.staticRow L₀ p x w (f η) I q) := by
    unfold D9.staticRow
    split
    · split
      · exact (Scalar.row_meas p x w hd Q ε hε I q).comp hf
      · exact measurable_const
    · exact constM (D8.vacancy L₀ p x w z q.1.pos)
    · exact measurable_const
  have hm (w : Word d x.t) (dir : Bool) (I : Part d x.t) :
      Measurable (fun η => D9.multiplier L₀ p x w (f η) dir I) :=
    ((constM (D9.replay L₀ p x w z dir I * D8.coverFactor L₀ p x w z I)).mul
      ((Scalar.meas_emit L₀ p x w I).comp hf)).mul
        (listProduct _ (hr w I.recd))
  intro w ρ n
  simp only [coef,D9.scalar]
  refine PM.sum _ fun j _ => PM.mul (PM.C ?_) (PM.const _)
  exact (constM ((1 + D7.sign L₀ p x z (D9.address L₀ p x w n)) *
    (D9.priorityFactor Q ((fiber L₀ p x n).get j).hist.src w ρ : ℂ))).mul
      (hm _ _ _)

end Plan


/-! ## Scheduled products and their local realizations

The forecast and the slot factor are fixed on a trace. The same name
weight appears in the class sum and in the local lookup.
-/

section Scheduled
variable (hc : Coefficients Q L p x s)
include hc

private theorem weightPM (w : Word d x.t) (ρ : Fin x.t → Fin m) (n : Name L p x) :
    PM (fun η => (engine Q L p x).weight w ρ (atS η) n) := by
  let a : ℂ := match kind L p x n with
    | .D k => (1 - (d : ℂ) * (if slotChron w (procTime (iv L p x n)) = some k then 1 else 0)) *
        bs L p x w η₀ (procTime (iv L p x n)) k
    | _ => fore L p x w η₀ n
  exact (PM.const (MvPolynomial.C a)).mul (hc w ρ n)

private theorem scheduled (w : Word d x.t) (ρ : Fin x.t → Fin m) (h : Hd L p x)
    (hits : Fin (x.t + 1) → Fin (H p x + 1)) :
    PM (fun η => (engine Q L p x).model.base.Sb p.ξ w ρ (atS η) h hits) ∧
    PM (fun η => (engine Q L p x).model.Db2 p.ξ w ρ (atS η) h hits) := by
  constructor
  · unfold RDModel.Sb
    refine PM.prod _ fun a _ => (PM.const 1).add ?_
    have ha : PM (fun η => (engine Q L p x).model.base.Xa w ρ (atS η) h a) := by
      unfold RDModel.Xa
      exact PM.sum _ fun n _ => (weightPM Q L p x s hc w ρ n).mul (.const _)
    unfold RDModel.zS
    split
    · exact (PM.const _).mul ha
    · split
      · exact (PM.const _).mul ha
      · exact PM.const 0
  · unfold RDModel2.Db2
    refine PM.prod _ fun a _ => (PM.const 1).add ?_
    unfold RDModel2.wD2
    refine PM.sum _ fun k _ => (PM.const (MvPolynomial.C
      ((1 - (d : ℂ) * (if slotChron w (procTime a) = some k then 1 else 0)) *
        bs L p x w η₀ (procTime a) k))).mul ?_
    unfold RDModel.cHat
    exact (PM.const _).mul (PM.sum _ fun n _ => (PM.const _).mul ((hc w ρ n).mul (.const _)))

omit hc in
private theorem lookup {α β : Type} [MeasurableSpace α] (v : Option β)
    {f : α → β → RPol} (hf : ∀ b, PM (fun a => f a b)) :
    PM (fun a => (v.map (f a)).getD 0) := by
  cases v with
  | none => exact PM.const 0
  | some b => exact hf b

private theorem increment (Hh : Priorities x m) (h : Hd L p x) (dir : Bool)
    (a : Interval p x) (g : Context x) :
    PM (fun η => D12.increment Q L p x (atS η) Hh h dir a g) := by
  unfold D12.increment
  split
  · unfold D12.dInc
    refine PM.sum _ fun k _ => (PM.const _).mul ((PM.const _).mul (PM.sum _ fun n _ => ?_))
    have hx := lookup (D12.lookup x true (shape L p x n).2.2 g)
      (f := fun η => D12.directional Q L p x (atS η) Hh h a k n)
      (fun w => (PM.const (MvPolynomial.C (bs L p x w η₀ (procTime a) k))).mul
        ((hc w (D12.priorities x Hh w) n).mul (.const (D12.phase L p x h n))))
    simp only [D12.dTerm]
    split
    · exact hx
    · split
      · exact (PM.const _).mul hx
      · exact PM.const 0
  · have hx := lookup (D12.lookup x false (a.len - 1) g)
      (f := fun η => D12.classSum Q L p x (atS η) Hh h a)
      (fun w => PM.sum (D12.names L p x a) fun n _ =>
        (weightPM Q L p x s hc w (D12.priorities x Hh w) n).mul (.const (D12.phase L p x h n)))
    simp only [D12.sInc]
    split
    · exact (PM.const _).mul hx
    · split
      · exact (PM.const _).mul hx
      · exact PM.const 0

private theorem localSD (dir : Bool) (Hh : Priorities x m) (h : Hd L p x)
    (y : Fin 6 → ℂ) (i : ℕ) (pre : Option x.V) (c : x.V) (ℓ : Letter d) (o : D12.Reports p x) :
    Measurable (fun η => sd Q L p x dir (atS η) Hh h y i pre c ℓ o) := by
  simp only [sd]
  split
  · refine PM.prod _ (fun a _ => (PM.const 1).add ?_) (MvPolynomial.aeval y)
    exact increment Q L p x s hc Hh h dir a _
  · exact measurable_const

end Scheduled


/-! ## Readout fields (ReadoutAsmDefs.lean:428–448) -/

private theorem rest (hj : Jets Q L p x) (hc : ∀ t, Coefficients Q L p x t) :
    FieldMeasRest (engine Q L p x).model p.ξ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro w ρ h hits y
    exact ⟨byTrace L p x _ fun t =>
      (scheduled Q L p x t (hc t) w ρ h hits).1 (MvPolynomial.aeval y),
      byTrace L p x _ fun t =>
      (scheduled Q L p x t (hc t) w ρ h hits).2 (MvPolynomial.aeval y)⟩
  · intro w ρ h X y
    refine byTrace L p x _ fun t => ?_
    exact ((PM.const 1).add ((deltaPM Q L p x t hj w ρ X).mul
      (.const (MvPolynomial.C (D12.W₀ L p x h))))) (MvPolynomial.aeval y)
  · intro w ρ h j X
    exact byTraceSet L p x _ fun t =>
      MeasurableSet.const ((engine Q L p x).model.base.hitb w ρ (point L p x t) h j X)
  · intro Hh h y i pre c ℓ o
    exact ⟨byTrace L p x _ fun t => localSD Q L p x t (hc t) false Hh h y i pre c ℓ o,
      byTrace L p x _ fun t => localSD Q L p x t (hc t) true Hh h y i pre c ℓ o⟩
  · intro Hh h y w D X
    exact byTrace L p x _ fun t => joint Q L p x t hj Hh h y w D X
  · intro Hh h w D X M
    exact byTraceSet L p x _ fun t => MeasurableSet.const
      (labHitCount x.P (mark L p x (point L p x t) Hh h) x.t w D X ≤ M)

private theorem vals : FieldMeasVals (engine Q L p x).model := by
  constructor
  · intro w j k
    exact byTrace L p x _ fun t => constM (env L p x w (point L p x t) j k)
  · intro w j k
    exact byTrace L p x _ fun t => constM (bs L p x w (point L p x t) j k)

end P26

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The two estimators, the sparse polynomial update, the hit events,
and the scalar and labelled path realizations (J:171). -/
theorem out.measR_proof : OK (L₀).K ε p x →
    FieldMeasRest (P26.engine Q L₀ p x).model p.ξ :=
  fun _ => P26.rest Q L₀ p x (P26.jets Q p x hd ε h) (P26.coefficients Q p x hd ε h)

/-- The window envelope and slot baseline use only the finite draw (J:172). -/
theorem out.measV_proof : OK (L₀).K ε p x →
    FieldMeasVals (P26.engine Q L₀ p x).model :=
  fun _ => P26.vals Q L₀ p x

alias measR_proof := out.measR_proof
alias measV_proof := out.measV_proof

end CritFPTAS.CA1V2J
end
