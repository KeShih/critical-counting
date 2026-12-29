import FPTASBoth.CIT.CenterData
import FPTASBoth.LA.Poly
import CritFPTAS.citnN_cuts_core

/-! From a precomputed table of core estimates to the square padded core.
The final layer uses one row indexed by the root record. The two matrix
products at other layers have an explicit output width, including when one
of the lists of centres is empty. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN CritFPTAS.KEnum

namespace FPTASBoth.HardInput.CIT

def wNormRaw (a : LA.Mat) : ℚ :=
  (LA.sumQ a.length fun k => LA.sumQ a.length fun i => |LA.readM a k i|) + 1

theorem wNorm_eq {V : Type} {d : ℕ} (c : CutD V d) :
    wNormRaw (LA.mat c.W) = wNorm c := by
  simp only [wNormRaw,wNorm,LA.length_mat,LA.sumQ_eq,LA.readM_eq]

theorem wNormPoly {X : Type} {e : X ↪ List Bool} {a : X → LA.Mat}
    (ha : ComputableInPolyTime a e LA.encMat) :
    ComputableInPolyTime (fun x => wNormRaw (a x)) e encRat := by
  have habs : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
    (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
      fun q => congrArg encRat (abs_eq_max_neg (a := q))
  have hx := ComputableInPolyTime.fst e encUnary
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hc := habs.comp (LA.readM_poly (ha.comp hz.fst') hz.snd' hi)
  have hr := LA.sumQ_poly (f := fun z : X × ℕ => fun i => |LA.readM (a z.1) z.2 i|)
    (length_list' (ha.comp hx)) hc
  exact rat_add' (LA.sumQ_poly
    (f := fun x k => LA.sumQ (a x).length fun i => |LA.readM (a x) k i|)
    (length_list' ha) hr) (const 1)

namespace CoreAssembly

def pad (r N m n : ℕ) (a : LA.Mat) : LA.Mat :=
  LA.tabMat r r fun k i =>
    if k < m then (if i < n then rndC N (LA.readM a k i) else 0) else 0

theorem pad_eq {m n : ℕ} (r N : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) :
    pad r N m n (LA.mat A) =
      LA.mat (m := r) (n := r) (fun k i =>
        if hk : k.val < m then
          if hi : i.val < n then rndC N (A ⟨k.val,hk⟩ ⟨i.val,hi⟩) else 0
        else 0) := by
  rw [pad,LA.tabMat_eq]
  apply congrArg (LA.mat (m := r) (n := r))
  funext k i
  by_cases hk : k.val < m
  · rw [if_pos hk,dif_pos hk]
    by_cases hi : i.val < n
    · rw [if_pos hi,dif_pos hi]
      exact congrArg (rndC N) (LA.readM_eq A ⟨k.val,hk⟩ ⟨i.val,hi⟩)
    · rw [if_neg hi,dif_neg hi]
  · rw [if_neg hk,dif_neg hk]

section Cost

variable {X : Type} {e : X ↪ List Bool} {r N m n : X → ℕ} {a : X → LA.Mat} {y : X → ℚ}

theorem round_poly (hN : ComputableInPolyTime N e encUnary)
    (hy : ComputableInPolyTime y e encRat) :
    ComputableInPolyTime (fun x => rndC (N x) (y x)) e encRat := by
  have hd := rat_natCast.comp (unary_to_binary.comp hN)
  have hv := rat_max.comp ((const (-2 : ℚ)).prod (rat_min.comp ((const 2).prod hy)))
  exact rat_div' (rat_intCast.comp (rat_floor' (rat_mul' hv hd))) hd

theorem pad_poly (hr : ComputableInPolyTime r e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (ha : ComputableInPolyTime a e LA.encMat) :
    ComputableInPolyTime (fun x => pad (r x) (N x) (m x) (n x) (a x)) e LA.encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hq := round_poly (hN.comp hz.fst') (LA.readM_poly (ha.comp hz.fst') hz.snd' hi)
  exact LA.tabMat_poly (f := fun x k i =>
    if k < m x then (if i < n x then rndC (N x) (LA.readM (a x) k i) else 0) else 0) hr hr
    (ite_decide (unary_lt' hz.snd' (hm.comp hz.fst'))
      (ite_decide (unary_lt' hi (hn.comp hz.fst')) hq (const 0)) (const 0))

end Cost
end CoreAssembly

def assemble (last : Bool) (r N : ℕ) (a b G : LA.Mat) : LA.Mat :=
  let D := LA.mul b.length G (LA.transpose b.length b)
  if last then CoreAssembly.pad r N 1 b.length D
  else CoreAssembly.pad r N a.length b.length (LA.mul b.length a D)

theorem assemble_poly {X : Type} {e : X ↪ List Bool} {last : X → Bool}
    {r N : X → ℕ} {a b G : X → LA.Mat}
    (hl : ComputableInPolyTime last e encBool)
    (hr : ComputableInPolyTime r e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (ha : ComputableInPolyTime a e LA.encMat) (hb : ComputableInPolyTime b e LA.encMat)
    (hg : ComputableInPolyTime G e LA.encMat) :
    ComputableInPolyTime (fun x => assemble (last x) (r x) (N x) (a x) (b x) (G x)) e LA.encMat := by
  have hn := length_list' hb
  have hd := LA.mul_poly hn hg (LA.transpose_poly hn hb)
  exact ComputableInPolyTime.ite hl (CoreAssembly.pad_poly hr hN (const 1) hn hd)
    (CoreAssembly.pad_poly hr hN (length_list' ha) hn (LA.mul_poly hn ha hd))

namespace CoreAssembly

theorem last_eq {n : ℕ} (r N : ℕ) (a : LA.Mat) (B : Matrix (Fin n) (Fin n) ℚ)
    (g : Fin n → ℚ) :
    assemble true r N a (LA.mat B) (LA.mat (m := 1) (n := n) fun _ i => g i) =
      LA.mat (m := r) (n := r) (fun k i =>
        if hi : i.val < n then
          if k.val = 0 then rndC N (∑ j, g j * B ⟨i.val,hi⟩ j) else 0
        else 0) := by
  let G : Matrix (Fin 1) (Fin n) ℚ := fun _ i => g i
  have hg (s : Fin 1) (j : Fin n) : G s j = g j := rfl
  change assemble true r N a (LA.mat B) (LA.mat G) = _
  simp only [assemble,if_true,LA.length_mat,LA.transpose_eq,LA.mul_eq,pad_eq]
  apply congrArg (LA.mat (m := r) (n := r))
  funext k i
  by_cases hk : k.val < 1
  · have hz : k.val = 0 := by omega
    simp only [dif_pos hk,if_pos hz,Matrix.mul_apply,Matrix.transpose_apply,hg]
  · have hz : k.val ≠ 0 := by omega
    by_cases hi : i.val < n <;> simp [hk,hz,hi]

theorem mid_eq {m n : ℕ} (r N : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin n) (Fin n) ℚ) (G : Matrix (Fin m) (Fin n) ℚ) :
    assemble false r N (LA.mat A) (LA.mat B) (LA.mat G) =
      LA.mat (m := r) (n := r) (fun k i =>
        if hk : k.val < m then
          if hi : i.val < n then
            rndC N (∑ p, ∑ j, A ⟨k.val,hk⟩ p * G p j * B ⟨i.val,hi⟩ j)
          else 0
        else 0) := by
  simp only [assemble,Bool.false_eq_true,if_false,LA.length_mat,LA.transpose_eq,
    LA.mul_eq,pad_eq,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,← mul_assoc]

theorem one_map {Y : Type} (ys : List Y) (f : Y → ℚ) :
    [ys.map f] = LA.mat (m := 1) (n := ys.length) (fun _ i => f (ys.get i)) := by
  unfold LA.mat LA.vec
  rw [List.ofFn_succ,List.ofFn_zero]
  exact congrArg (fun v => [v]) (List.ofFn_getElem_eq_map ys f).symm

theorem two_map {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → ℚ) :
    (xs.map fun x => ys.map (f x)) =
      LA.mat (m := xs.length) (n := ys.length) (fun k i => f (xs.get k) (ys.get i)) := by
  unfold LA.mat LA.vec
  rw [← List.ofFn_getElem_eq_map xs]
  apply congrArg List.ofFn
  funext k
  exact (List.ofFn_getElem_eq_map ys (f (xs.get k))).symm

end CoreAssembly

section Spec

variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (T : PublicTable (Fin n) d)
    (sE : SuppEnum T) (q : Par) (h : ℕ) (cu : Array (CutD (Fin n) d))

/-- The rows and columns are actual lists, so nested maps can compute all
entries from their paired centres without a separate indexing convention. -/
def gammaMat (t : ℕ) (κ : TKey (Fin n) d) : LA.Mat :=
  let last := decide (t + 1 = h)
  let ca := cutAt P cu (t+1)
  let cb := cutAt P cu t
  let wa := if last then 1 else wNorm ca
  let MA := q.MA3 ((citKs P sE t).length : ℚ) wa (wNorm cb)
  let rows := if last then [rootRec P] else ca.cs
  rows.map fun x => cb.cs.map fun y => gamT P T q.θ q.B q.J MA t last κ x y

theorem assemble_eq (r t : ℕ) (κ : TKey (Fin n) d) :
    assemble (decide (t + 1 = h)) r (q.Nr ((citKs P sE t).length : ℚ) r)
      (LA.mat (cutAt P cu (t+1)).W) (LA.mat (cutAt P cu t).W) (gammaMat P T sE q h cu t κ) =
      LA.mat (coreOf P T sE q h cu r t κ) := by
  by_cases ht : t + 1 = h
  · simp only [gammaMat,ht,decide_true,if_true,List.map_cons,List.map_nil]
    rw [CoreAssembly.one_map,CoreAssembly.last_eq]
    apply congrArg (LA.mat (m := r) (n := r))
    funext k i
    exact (CITN.N.cuts_core_coreOf_last P T sE q h cu r t κ ht k i).symm
  · simp only [gammaMat,ht,decide_false,Bool.false_eq_true,if_false]
    rw [CoreAssembly.two_map]
    let ca := cutAt P cu (t+1)
    let cb := cutAt P cu t
    let nK := ((citKs P sE t).length : ℚ)
    let G : Matrix (Fin ca.cs.length) (Fin cb.cs.length) ℚ := fun k i =>
      gamT P T q.θ q.B q.J (q.MA3 nK (wNorm ca) (wNorm cb)) t false κ
        (ca.cs.get k) (cb.cs.get i)
    refine (CoreAssembly.mid_eq r (q.Nr nK r) ca.W cb.W G).trans ?_
    apply congrArg (LA.mat (m := r) (n := r))
    funext k i
    unfold coreOf arrMat coreArr
    simp only [ht,decide_false,Bool.false_eq_true,if_false]
    rw [CITN.N.cuts_core_aget_mkArr _ _ _ k.isLt i.isLt]
    simp only [CITN.N.cuts_core_aget_mkArr',G,ca,cb,nK]

end Spec

#print axioms wNorm_eq
#print axioms wNormPoly
#print axioms assemble_eq
#print axioms assemble_poly
end FPTASBoth.HardInput.CIT
