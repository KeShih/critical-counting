import FPTASBoth.Comp.CovEval
import CritFPTAS.klakitN_aggQ_grid

/-! Relate the objective's accounting measure to its actual binary encoding.
The KLA common denominator covers every prefix of the aggregate computation.
For all other raw inputs we use the length guard in Realize.trace. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT TKey)
open CriticalCounting.Ising.Cost (sizeQ)
open CriticalCounting.Walks.Cost (gsz gsz_mono)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Eval

variable {n d r w : ℕ}

private theorem charged {α β : Type} (enc : β ↪ List Bool) (f : α → β) (c : α → ℕ)
    (h : ∀ a, c a ≤ (enc (f a)).length) (l : List α) :
    l.length + (l.map c).sum ≤ (encList enc (l.map f)).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a
    simp only [List.map_cons,List.length_cons,List.sum_cons,encList_cons,
      List.length_append,length_delimit]
    omega

private theorem vec_size (x : Fin w → ℚ) :
    ∑ i, sizeQ (x i) ≤ (encV (LA.vec x)).length := by
  have h := charged encRat id sizeQ
    (fun q => (Nat.le_add_right _ 3).trans (BitLength.bounds q).1) (List.ofFn x)
  rw [map_array x sizeQ,Fin.sum_ofFn,List.map_id] at h
  exact (Nat.le_add_left _ _).trans h

private theorem mat_size (A : Matrix (Fin r) (Fin w) ℚ) :
    ∑ i, ∑ j, sizeQ (A i j) ≤ (encM (LA.mat A)).length := by
  have h := charged encV (LA.vec (n := w)) (fun x => ∑ i, sizeQ (x i))
    (fun x => vec_size x) (List.ofFn (fun i => A i))
  rw [map_array,map_array,Fin.sum_ofFn] at h
  exact (Nat.le_add_left _ _).trans h

private theorem key_size (k : TKey (Fin n) d) : k.size ≤ (Keys.encKey (Keys.packKey k)).length := by
  have hr := charged (encList Keys.encReading) (Keys.packReport (n := n) (d := d))
    List.length (fun a => by
      have h := SizedListEncoding.length_le (encA := Keys.encReading)
        (encL := encList Keys.encReading) (Keys.packReport a)
      simpa only [Keys.packReport,List.length_map] using h) k.2.2.2.2
  simp only [TKey.size,Keys.encKey,Keys.packKey,length_encProd,encUnary_apply,List.length_replicate]
  omega

private theorem item_size (a : TKey (Fin n) d × ObjMerge.Core r) :
    a.1.size + (∑ i, ∑ j, sizeQ (a.2 i j)) ≤
      (ObjMerge.encItem (ObjMerge.item a)).length := by
  rw [ObjMerge.encItem,length_encProd]
  refine Nat.add_le_add ?_ (mat_size a.2)
  have h := key_size a.1
  change a.1.size ≤ 2 * (Keys.encKey (Keys.packKey a.1)).length + 1
  omega

theorem obj_size (o : ObjRepT (Fin n) d) : o.size ≤ (encObj (obj o)).length := by
  have he := charged ObjMerge.encItem (ObjMerge.item (n := n) (d := d) (r := o.r))
    (fun a => a.1.size + (∑ i, ∑ j, sizeQ (a.2 i j))) item_size o.ent
  have hf := vec_size o.f
  have hg := vec_size o.e
  change o.size ≤ (encObj (o.r,o.ent.map ObjMerge.item,LA.vec o.f,LA.vec o.e)).length
  simp only [ObjRepT.size,Finset.sum_add_distrib,encObj,length_encProd,encUnary_apply,
    List.length_replicate]
  let items := (o.ent.map fun a => a.1.size + ∑ i, ∑ j, sizeQ (a.2 i j)).sum
  have hi : o.ent.length + items ≤ (encList ObjMerge.encItem (o.ent.map ObjMerge.item)).length := he
  change o.r + o.ent.length + items + (_ + _) ≤ 2 * o.r + 1 +
    (2 * (encList ObjMerge.encItem (o.ent.map ObjMerge.item)).length + 1 +
      (2 * (encV (LA.vec o.f)).length + 1 + (encV (LA.vec o.e)).length))
  omega

def volume (x : Job d) := (encArgs (args x)).length

theorem input_bounds (x : Job d) :
    x.o.size ≤ volume x ∧ x.t ≤ volume x ∧ x.w ≤ volume x ∧
    (∀ i p q, sizeQ (x.A i p q) ≤ volume x) ∧
    (∀ k, sizeQ (x.u k) ≤ volume x) := by
  have ho := obj_size x.o
  have hw : x.w ≤ (encV (LA.vec x.u)).length := by
    simpa only [LA.length_vec] using
      SizedListEncoding.length_le (encA := encRat) (encL := encV) (LA.vec x.u)
  have hbounds : (encObj (obj x.o)).length ≤ volume x ∧ x.t ≤ volume x ∧
      (encV (LA.vec x.u)).length ≤ volume x ∧
      (encList encM (mats x.A)).length ≤ volume x := by
    simp only [volume,encArgs,args,length_encProd,encUnary_apply,List.length_replicate]
    omega
  obtain ⟨ho',ht,hv,ha⟩ := hbounds
  refine ⟨ho.trans ho',ht,hw.trans hv,?_,?_⟩
  · intro i p q
    have hm : LA.mat (x.A i) ∈ mats x.A := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hi := SizedListEncoding.length_elem_le (encA := encM) (encL := encList encM)
      (mats x.A) _ hm
    exact (below_sum (fun q => sizeQ (x.A i p q)) q).trans
      ((below_sum (fun p => ∑ q, sizeQ (x.A i p q)) p).trans
        ((mat_size (x.A i)).trans (hi.trans ha)))
  · intro k
    exact (below_sum (fun k => sizeQ (x.u k)) k).trans ((vec_size x.u).trans hv)

def maxBits (C L : ℕ) : ℕ := 3 * (4 * L + 2) ^ C + 2

theorem bits (d : ℕ) : ∃ C : ℕ, ∀ (x : Job d) (j : ℕ), j ≤ x.t →
    ∀ p k, sizeQ (CritFPTAS.KLA.aggQ x.o x.A x.u j p k) ≤ maxBits C (volume x) := by
  obtain ⟨C,hC⟩ := CritFPTAS.KLA.N.aggQ_grid (d := d)
  refine ⟨C, fun x j hj p k => ?_⟩
  obtain ⟨ho,ht,hw,hA,hu⟩ := input_bounds x
  obtain ⟨D,hD,hd,hgrid⟩ := hC (Fin x.n) x.o x.t x.w (volume x) x.A x.u hA hu
  have hp := Nat.pow_le_pow_left
    (show x.o.size + x.t + x.w + volume x + 2 ≤ 4 * volume x + 2 by omega) C
  refine ((hgrid j hj p k).sizeQ_le hD).trans ((gsz_mono hd le_rfl).trans ?_)
  unfold gsz maxBits
  rw [← pow_add,Nat.size_pow,Nat.size_pow]
  omega

def cap (C L : ℕ) : ℕ := 2 * L + 1 + L * (2 * (L * (4 * maxBits C L + 5)) + 1)

theorem cap_poly (C : ℕ) : PolyBounded (fun x : ℕ => x) (cap C) := by
  have hn : PolyBounded (fun n : ℕ => n) (fun n => n) := .self
  have hq := ((PolyBounded.const 3).mul
    ((((PolyBounded.const 4).mul hn).add (.const 2)).pow C)).add (.const 2)
  have hv := hn.mul (((PolyBounded.const 4).mul hq).add (.const 5))
  exact (((PolyBounded.const 2).mul hn).add (.const 1)).add
    (hn.mul (((PolyBounded.const 2).mul hv).add (.const 1)))

theorem stage_bound (d : ℕ) :
    ∃ P : Polynomial ℕ, ∀ (x : Job d) (j : ℕ), j ≤ x.t →
      (encStage (stage x j)).length ≤ P.eval (volume x) := by
  obtain ⟨C,hC⟩ := bits d
  obtain ⟨P,hP⟩ := (cap_poly C).exists_polynomial
  refine ⟨P,fun x j hj => le_trans ?_ (hP (volume x))⟩
  obtain ⟨ho,ht,hw,_,_⟩ := input_bounds x
  have hr : x.o.r ≤ volume x := by
    apply le_trans _ ho
    unfold ObjRepT.size
    omega
  simp only [stage,encStage,length_encProd,encUnary_apply,List.length_replicate,cap]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hj.trans ht)) 1) ?_
  unfold LA.mat
  refine array_length encV (u := volume x * (4 * maxBits C (volume x) + 5)) hr (fun p => ?_)
  apply BitLength.vector (l := LA.vec (CritFPTAS.KLA.aggQ x.o x.A x.u j p))
    (n := volume x) (b := maxBits C (volume x))
    (by simpa only [LA.length_vec] using hw)
  intro q hq
  unfold LA.vec at hq
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
  exact hC x j hj p k

/-- One uniform aggregate computation for all vertex counts and widths. -/
theorem realize (d : ℕ) : Realize encArgs (args (d := d)) encM
    (fun x => (stage x x.t).2) := by
  obtain ⟨P,hP⟩ := stage_bound d
  have ha : ComputableInPolyTime (fun a : Args => a) encArgs encArgs := id'
  have h : Realize encArgs (args (d := d)) encStage (fun x => stage x x.t) :=
    Realize.trace (state := stage) (n := fun x : Job d => x.t)
      ⟨_,ha.snd'.snd'.snd',fun _ => rfl⟩
      ⟨init,init_poly,fun x => init_eq x⟩
      ⟨_,advance_poly,fun z => advance_eq z.val.1 z.val.2⟩ P hP
  exact h.post (ComputableInPolyTime.snd encUnary encM)

#print axioms obj_size
#print axioms bits
#print axioms stage_bound
#print axioms realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Eval
