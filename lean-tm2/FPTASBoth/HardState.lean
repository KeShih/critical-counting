import FPTASBoth.HardKeysEncoding
import FPTASBoth.BitLength

/-! Complete serialization of both components of a layered iterate.
Widths, empty lists and both parts of each certificate are recorded. -/

open CritFPTAS CriticalCounting.Ising.Cost Turing.MultiTapeTM
namespace FPTASBoth.HardInput.Store
open Keys

abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Entry := Key × Mat × Mat × Vec
abbrev Comp := ℕ × List Entry × Vec × Vec
abbrev Mix := List (ℚ × Comp)
abbrev Levels := List Mix
abbrev State := Levels × Levels

abbrev encV := encList encRat
abbrev encM := encList encV
abbrev encEntry : Entry ↪ List Bool :=
  encProd encKey (encProd encM (encProd encM encV))
abbrev encComp : Comp ↪ List Bool :=
  encProd encUnary (encProd (encList encEntry) (encProd encV encV))
abbrev encMix : Mix ↪ List Bool := encList (encProd encRat encComp)
abbrev encLevels : Levels ↪ List Bool := encList encMix
abbrev encState : State ↪ List Bool := encProd encLevels encLevels

variable {d n r m t : ℕ}

def matrix (x : Matrix (Fin r) (Fin r) ℚ) : Mat := List.ofFn fun i => List.ofFn (x i)
def entry (a : CEntry (Fin n) d r) : Entry :=
  (packKey a.key, matrix a.A, matrix a.L, List.ofFn a.D)
def comp (x : CPRepT (Fin n) d) : Comp :=
  (x.r, x.ent.map entry, List.ofFn x.u, List.ofFn x.v)
def mix (x : MixRepT (Fin n) d) : Mix := List.ofFn fun i => (x.coef i, comp (x.comp i))
def levels (x : LRep (Fin n) d n) : Levels := List.ofFn fun i => mix (x i)
def state (x : LPair (Fin n) d n) : State := (levels x.1, levels x.2)

def listCap (n b : ℕ) := n * (2 * b + 1)
def pairCap (a b : ℕ) := 2 * a + 1 + b
def rationalCap (m : ℕ) := 2 * m + 2
def vectorCap (m : ℕ) := listCap m (rationalCap m)
def matrixCap (m : ℕ) := listCap m (vectorCap m)
def entryCap (m : ℕ) :=
  pairCap (keyWidth m) (pairCap (matrixCap m) (pairCap (matrixCap m) (vectorCap m)))
def compCap (m : ℕ) :=
  pairCap m (pairCap (listCap m (entryCap m)) (pairCap (vectorCap m) (vectorCap m)))
def mixCap (m : ℕ) := listCap m (pairCap (rationalCap m) (compCap m))
def stateCap (m : ℕ) := pairCap (listCap m (mixCap m)) (listCap m (mixCap m))

theorem pair_length {A C : Type} {ea : A ↪ List Bool} {ec : C ↪ List Bool}
    {a : A} {c : C} {u v : ℕ} (ha : (ea a).length ≤ u) (hc : (ec c).length ≤ v) :
    (encProd ea ec (a,c)).length ≤ pairCap u v := by
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) hc

theorem array_length {A : Type} (ea : A ↪ List Bool) {f : Fin r → A} {u : ℕ}
    (hr : r ≤ m) (hf : ∀ i, (ea (f i)).length ≤ u) :
    (encList ea (List.ofFn f)).length ≤ listCap m u := by
  apply BitLength.framed _ (by simpa using hr)
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact hf i

theorem vector_length {x : Fin r → ℚ} (hr : r ≤ m) (hx : ∀ i, sizeQ (x i) ≤ m) :
    (encV (List.ofFn x)).length ≤ vectorCap m :=
  array_length encRat hr (fun i => BitLength.of_size (hx i))

theorem matrix_length {x : Matrix (Fin r) (Fin r) ℚ} (hr : r ≤ m)
    (hx : ∀ i j, sizeQ (x i j) ≤ m) :
    (encM (matrix x)).length ≤ matrixCap m :=
  array_length encV hr (fun i => vector_length hr (hx i))

theorem below_sum {α : Type} [Fintype α] (f : α → ℕ) (i : α) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable (hn : n ≤ m) (hd : trials d ≤ m)
include hn hd

theorem entry_length (a : CEntry (Fin n) d r) (hr : r ≤ m) (ha : a.size ≤ m)
    (hk : a.key.2.2.2.2.length = trials d) :
    (encEntry (entry a)).length ≤ entryCap m := by
  let f (i j : Fin r) := sizeQ (a.A i j) + sizeQ (a.L i j)
  have bound : a.key.size + (∑ i, ∑ j, f i j) + (∑ i, sizeQ (a.D i)) ≤ m := ha
  have h (i j : Fin r) : sizeQ (a.A i j) + sizeQ (a.L i j) ≤ m := by
    have h₀ := (below_sum (f i) j).trans (below_sum (fun t => ∑ s, f t s) i)
    exact h₀.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans bound))
  have hb : a.key.size ≤ m := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans bound)
  refine pair_length (key_bound hn hd a.key hb hk)
    (pair_length (matrix_length (x := a.A) hr ?_)
      (pair_length (matrix_length (x := a.L) hr ?_) (vector_length (x := a.D) hr ?_)))
  · exact fun i j => (Nat.le_add_right _ _).trans (h i j)
  · exact fun i j => (Nat.le_add_left _ _).trans (h i j)
  · exact fun i => (below_sum (fun j => sizeQ (a.D j)) i).trans
      ((Nat.le_add_left _ _).trans bound)

theorem comp_length (x : CPRepT (Fin n) d) (hx : x.size ≤ m)
    (hk : ProductOK t (trials d) x) :
    (encComp (comp x)).length ≤ compCap m := by
  have hr := x.r_le_size.trans hx
  have hu : (Turing.MultiTapeTM.encUnary x.r).length ≤ m := by
    simpa only [encUnary_apply,List.length_replicate] using hr
  have he : (encList encEntry (x.ent.map entry)).length ≤ listCap m (entryCap m) := by
    apply BitLength.framed _ (by rw [List.length_map]; exact x.len_ent_le_size.trans hx)
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact entry_length hn hd a hr ((x.entry_size_le_size ha).trans hx) (hk a ha).2
  have hv (i : Fin x.r) : sizeQ (x.u i) + sizeQ (x.v i) ≤ m :=
    (below_sum (fun j => sizeQ (x.u j) + sizeQ (x.v j)) i).trans
      ((Nat.le_add_left _ _).trans hx)
  exact pair_length hu (pair_length he
    (pair_length (vector_length (x := x.u) hr (fun i => (Nat.le_add_right _ _).trans (hv i)))
      (vector_length (x := x.v) hr (fun i => (Nat.le_add_left _ _).trans (hv i)))))

theorem mix_length (x : MixRepT (Fin n) d) (hx : x.size ≤ m) (hk : MixOK t (trials d) x) :
    (encMix (mix x)).length ≤ mixCap m := by
  apply array_length _ (x.len_le_size.trans hx)
  intro i
  exact pair_length (BitLength.of_size ((x.sizeQ_coef_le_size i).trans hx))
    (comp_length hn hd (x.comp i) ((Nat.le_add_left _ _).trans ((x.term_le_size i).trans hx)) (hk i))

theorem levels_length (x : LRep (Fin n) d n) (hx : x.size ≤ m) (hk : LevelsOK x) :
    (encLevels (levels x)).length ≤ listCap m (mixCap m) := by
  apply array_length _ hn
  intro i
  exact mix_length hn hd (x i) ((below_sum (fun t => (x t).size) i).trans hx) (hk i)

theorem state_length (x : LPair (Fin n) d n) (hx : x.1.size + x.2.size ≤ m)
    (hk : StateOK x) : (encState (state x)).length ≤ stateCap m :=
  pair_length (levels_length hn hd x.1 ((Nat.le_add_right _ _).trans hx) hk.1)
    (levels_length hn hd x.2 ((Nat.le_add_left _ _).trans hx) hk.2)

omit hn hd
section
variable {E : Type} {L U W : E → ℕ}

theorem listCap_poly (hu : PolyBounded L U) (hw : PolyBounded L W) :
    PolyBounded L (fun x => listCap (U x) (W x)) :=
  hu.mul (((PolyBounded.const 2).mul hw).add (.const 1))

theorem pairCap_poly (hu : PolyBounded L U) (hw : PolyBounded L W) :
    PolyBounded L (fun x => pairCap (U x) (W x)) :=
  (((PolyBounded.const 2).mul hu).add (.const 1)).add hw

theorem stateCap_poly (hm : PolyBounded L W) :
    PolyBounded L (fun x => stateCap (W x)) := by
  have hq := ((PolyBounded.const 2).mul hm).add (.const 2)
  have hv := listCap_poly hm hq
  have ha := listCap_poly hm hv
  have he := pairCap_poly (keyWidth_poly hm) (pairCap_poly ha (pairCap_poly ha hv))
  have hc := pairCap_poly hm (pairCap_poly (listCap_poly hm he) (pairCap_poly hv hv))
  have hl := listCap_poly hm (listCap_poly hm (pairCap_poly hq hc))
  exact pairCap_poly hl hl

end

#print axioms state_length
#print axioms stateCap_poly
end FPTASBoth.HardInput.Store
