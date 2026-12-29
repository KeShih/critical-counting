import FPTASBoth.HardTabLawReq
import FPTASBoth.LA.Poly
import CritFPTAS.MSATabN_tabLawM_val

/-! Materialize both ragged families with their true depth labels.
The reverse rows start at one. The request rows include zero. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL_val)
namespace FPTASBoth.HardInput.TabLaw
open Problem
open private simplePathsCM_val reqAddrM_val
  strLM_val addN_val from CritFPTAS.MSATabN_tabLawM_val
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Group := ℕ × Rows
abbrev encGroup := encProd encUnary encRows
abbrev Groups := List Group
abbrev encGroups := encList encGroup

section
variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n)

def revGroups (H : ℕ) : Groups :=
  List.ofFn fun i : Fin H =>
    (i.val+1,(simplePathsC P x.1 x.2 (i.val+1)).map report)

def reqGroups (Q : ℕ) : Groups :=
  List.ofFn fun i : Fin (Q+1) => (i.val,(reqRows P x i.val).map report)

theorem revGroups_flat (H : ℕ) :
    [] :: (revGroups P x H).flatMap Prod.snd = (revRowM P H x.1 x.2).val.map report := by
  simp only [revGroups,List.ofFn_eq_map,List.flatMap_map,revRowM,lensM,val_bind,mapL_val,
    addN_val,flatMapL_val,simplePathsCM_val,val_pure,List.map_cons,List.map_flatMap] <;> rfl

theorem reqGroups_flat (Q : ℕ) :
    (reqGroups P x Q).flatMap Prod.snd = (reqRowM P Q x.1 x.2).val.map report := by
  simp only [reqGroups,List.ofFn_eq_map,List.flatMap_map,reqRowM,val_bind,mapL_val,val_pure,
    List.map_id_fun',id_eq,addN_val,flatMapL_val,strLM_val,reqAddrM_val,List.map_flatMap,
    reqRows,words] <;> rfl

end

section
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {N k B : E → ℕ} {d : ℕ}
  {P : ∀ a, DirectedProblem (Fin (N a)) d} {x : ∀ a, Context (N a)}

theorem readRevGroups (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k)
    (hb : Realize e ρ encUnary B) (hbk : ∀ a, (d+2)^k a ≤ B a) :
    Realize e ρ encGroups (fun a => revGroups (P a) (x a) (k a)) := by
  let D := Σ a, Fin (k a)
  let π : D → E := fun z => z.1
  let j : D → ℕ := fun z => z.2.val
  have hj : Realize (encProd e encUnary) (fun z => (ρ (π z), j z)) encUnary
      (fun z => j z + 1) :=
    ⟨_,unary_add' (ComputableInPolyTime.snd e encUnary) (const 1),fun _ => rfl⟩
  have hl := readPaths (P := fun z : D => P (π z)) (x := fun z => x (π z))
    (hg.extend π j) (hx.extend π j) hj (hb.extend π j)
    (fun z => (Nat.pow_le_pow_right (by omega : 0 < d + 2) (Nat.succ_le_of_lt z.2.isLt)).trans (hbk (π z)))
  exact Store.tabulate
    (f := fun a i => (i.val+1,(simplePathsC (P a) (x a).1 (x a).2 (i.val+1)).map report))
    hk (hj.pair hl)

theorem readReqGroups (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k)
    (hb : Realize e ρ encUnary B) (hbk : ∀ a, (d+2)^k a ≤ B a) :
    Realize e ρ encGroups (fun a => reqGroups (P a) (x a) (k a)) := by
  let D := Σ a, Fin (k a+1)
  let π : D → E := fun z => z.1
  let j : D → ℕ := fun z => z.2.val
  have hj : Realize (encProd e encUnary) (fun z => (ρ (π z), j z)) encUnary j :=
    ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
  have hl := readReqRows (P := fun z : D => P (π z)) (x := fun z => x (π z))
    (hg.extend π j) (hx.extend π j) hj (hb.extend π j)
    (fun z => (Nat.pow_le_pow_right (by omega : 0 < d + 2) (Nat.le_of_lt_succ z.2.isLt)).trans (hbk (π z)))
  have hk' : Realize e ρ encUnary (fun a => k a + 1) :=
    hk.post (unary_add' ComputableInPolyTime.id' (const 1))
  exact Store.tabulate
    (f := fun a i => (i.val,(reqRows (P a) (x a) i.val).map report))
    hk' (hj.pair hl)

end

theorem join_poly {A : Type} {e : A ↪ List Bool} {l : A → Groups}
    (h : ComputableInPolyTime l e encGroups) :
    ComputableInPolyTime (fun a => (l a).flatMap Prod.snd) e encRows :=
  flatMapWithInput (f := fun _ y => y.2) h (ComputableInPolyTime.snd e encGroup).snd'

#print axioms revGroups_flat
#print axioms reqGroups_flat
#print axioms readRevGroups
#print axioms readReqGroups
end FPTASBoth.HardInput.TabLaw
