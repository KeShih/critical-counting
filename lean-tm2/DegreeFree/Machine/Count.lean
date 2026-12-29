import DegreeFree.Machine.Storage

/-! One complete integer table per step, with a common denominator.
The input to the recurrence consists of the edge table, terminal
address, forbidden labels and number of steps. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin

namespace FPTASBoth.Ising.Uniform

abbrev CountData := Input × Addr × List ℕ × ℕ
abbrev encCount := encProd encInput (encProd encAddr (encProd (encList encUnary) encUnary))
abbrev Numbers := Tab ℕ
abbrev encNumbers := encTab encNat

def free (w : Option Port) (l : List ℕ) : Bool :=
  w.elim true fun b => !(decide (b.1 ∈ l))

def avoidSet (x : Input) (l : List ℕ) : Finset (Ix x) :=
  Finset.univ.filter fun e => e.val ∈ l

theorem free_eq (x : Input) (l : List ℕ) (k : Cell x) :
    free (scan x (addr k)) l = true ↔ allowed ((layout x).slot k) (avoidSet x l) := by
  rw [scan_eq]
  cases (layout x).slot k <;> simp [free,allowed,freeze,avoidSet,port]

def base (p : CountData) : Numbers :=
  (keys p.1).map fun k => (k, if k = p.2.1 then block p.1 - k.2.2 else 0)

def countAt (p : CountData) (t : Numbers) (k : Addr) : ℕ :=
  if free (scan p.1 k) p.2.2.1 then
    (block p.1)^2 * ahead 0 p.1 t k + (group 0 p.1 t (nextPort p.1 k)).sum
  else 0

def advance (p : CountData) (t : Numbers) : Numbers :=
  (keys p.1).map fun k => (k,countAt p t k)

theorem base_poly : ComputableInPolyTime base encCount encNumbers := by
  have h := ComputableInPolyTime.fst encCount encAddr
  have k := ComputableInPolyTime.snd encCount encAddr
  have hi := k.decide_eq' h.snd'.fst'
  have hv := unary_to_binary.comp (unary_sub' (block_poly.comp h.fst') k.snd'.snd')
  have hl := keys_poly.comp (ComputableInPolyTime.fst encInput (encProd encAddr
    (encProd (encList encUnary) encUnary)))
  exact mapWith (k.prod (ite_decide hi hv (const 0))) id' hl

theorem free_poly {A : Type} {e : A ↪ List Bool} {o : A → Option Port} {l : A → List ℕ}
    (ho : ComputableInPolyTime o e (encSilentOption encPort))
    (hl : ComputableInPolyTime l e (encList encUnary)) :
    ComputableInPolyTime (fun p => free (o p) (l p)) e encBool :=
  optionElimWithInput (body := fun a (b : Port) => !(decide (b.1 ∈ l a))) ho (const true)
    (bool_not.comp (decide_mem (hl.comp (ComputableInPolyTime.fst e encPort))
      (ComputableInPolyTime.snd e encPort).fst'))

theorem advance_poly : ComputableInPolyTime (fun p : CountData × Numbers => advance p.1 p.2)
    (encProd encCount encNumbers) encNumbers := by
  let e := encProd encCount encNumbers
  have h := ComputableInPolyTime.fst e encAddr
  have k := ComputableInPolyTime.snd e encAddr
  have hx := h.fst'.fst'
  have hd := unary_to_binary.comp ((unary_pow 2).comp (block_poly.comp hx))
  have hf := free_poly (scan_poly hx k) h.fst'.snd'.snd'.fst'
  have ha := ahead_poly 0 hx h.snd' k
  have hg := group_poly 0 hx h.snd' (nextPort_poly hx k)
  have hv := binary_add' (binary_mul.comp (hd.prod ha)) (binary_sum.comp hg)
  have hl := keys_poly.comp (ComputableInPolyTime.fst encCount encNumbers).fst'
  exact mapWith (k.prod (ComputableInPolyTime.ite hf hv (const 0))) id' hl

structure Counter where
  x : Input
  b : Cell x
  l : List ℕ
  h : ℕ

namespace Counter

def data (c : Counter) : CountData := (c.x,addr c.b,c.l,c.h)
def vector (c : Counter) (i : ℕ) := (layout c.x).count c.b (avoidSet c.x c.l) i
def tape (c : Counter) (i : ℕ) := dump c.x (c.vector i)

theorem base_eq (c : Counter) : base c.data = c.tape 0 := by
  simp [base,data,keys,tape,dump,vector,Layout.count,List.map_map,Function.comp_def,space,
    show ∀ k : Cell c.x, (addr k).2.2 = k.2.2.val from fun _ => rfl]

theorem countAt_eq (c : Counter) (i : ℕ) (k : Cell c.x) :
    countAt c.data (c.tape i) (addr k) = c.vector (i+1) k := by
  have ha : ahead 0 c.x (c.tape i) (addr k) = forward 0 (c.vector i) k :=
    ahead_eq id 0 c.x (c.vector i) k
  have hg : group 0 c.x (c.tape i) (nextPort c.x (addr k)) =
      List.ofFn ((layout c.x).restart (c.vector i) k) := by
    rw [List.ofFn_eq_map,nextPort_eq]
    exact group_eq id 0 c.x (c.vector i) _
  simp only [countAt,data,free_eq,ha,hg]
  rfl

theorem advance_eq (c : Counter) (i : ℕ) :
    advance c.data (c.tape i) = c.tape (i+1) := by
  rw [advance,keys,List.map_map]
  exact List.map_congr_left fun k _ => Prod.ext rfl (countAt_eq c i k)

theorem realize : Realize encCount data encNumbers (fun c => c.tape c.h) := by
  have hp : ComputableInPolyTime id encCount encCount := id'
  have hb := tabSize_poly hp.fst' (wordSize_poly hp.fst' hp.snd'.snd'.snd')
  refine Realize.traceU (state := tape) (n := Counter.h)
    ⟨_,hp.snd'.snd'.snd',fun _ => rfl⟩ ⟨_,base_poly,base_eq⟩
    ⟨_,advance_poly,fun z => advance_eq z.val.1 z.val.2⟩ hb ?_
  exact fun c i hi => count_length c.x c.b (avoidSet c.x c.l) hi

#print axioms realize
end Counter
end FPTASBoth.Ising.Uniform
