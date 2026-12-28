import CritFPTAS.CA1V2I_Selected

-- Frozen prerequisites of CA1V2JN_prices.lean, from frozen-snapshots/ca1v2J/.
-- CA1V2JTests.lean:928-950,1013-1014,1231-1266
-- A/Small.lean
noncomputable section
namespace CritFPTAS.CA2.Test
open Finset AH SC.Phi
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
def edgeSlots (v : Fin 2) (p : Option (Fin 2)) (j : Fin 2) : Option (Fin 2) :=
  if j = 0 ∧ p ≠ some (1-v) then some (1-v) else none

def edge : DirectedProblem (Fin 2) 2 where
  G := ⊤
  decAdj := inferInstance
  S := univ
  root := 0
  root_mem := mem_univ _
  slots := edgeSlots
  slot_adj := by decide
  slot_inj := by decide
  slot_cover := by decide

def first : Word 2 1 := fun _ => (1, 0)

theorem live : edge.live first := by unfold DirectedProblem.live; decide
end CritFPTAS.CA2.Test
end

-- A/Guard.lean
noncomputable section
namespace CritFPTAS.CA2.Test
open AH ReadoutAsm Finset
theorem acyclic (v : Fin 2) : cycleSum edge.GS 2 v = 0 := by
  have h : ∀ u : Fin 2, Walks.greenTail edge.GS 2 2 u v = 0 := by
    intro u
    unfold Walks.greenTail
    rw [Finset.filter_false_of_mem fun p _ => by
      have := p.2.length_lt
      rw [Fintype.card_fin] at this
      omega]
    simp
  simp [cycleSum,h]
def edgeInst : Instc 2 := ⟨Fin 2, edge, fun _ => 0, 2, 1, 1/4, 0⟩
def exPar (K : RDConst) (ε : ℝ) (R : ℕ) : Par :=
  ⟨R,97,196,ε,1/2,1/2,1/4,8,1,max 1 K.Creq,(K.Caux:ℝ)+1,97+2+K.Cball⟩
theorem guard (K : RDConst) (ε : ℝ) {R : ℕ} (hr : 1 ≤ R) :
    OK K ε (exPar K ε R) edgeInst := by
  refine ⟨hr,le_rfl,le_rfl,rfl,?_,le_rfl,le_max_left _ _,?_,?_,?_,?_,?_,le_rfl,le_rfl⟩
  · norm_num [ReadoutAdm,exPar]
  · exact show (0:ℝ) < 1/4 by norm_num
  · exact show (1:ℝ)/4 < 1/2 by norm_num
  · change (univ : Finset (Fin 2)).card ≤ 2
    simp
  · change Fintype.card (Fin 2) ≤ 2
    simp
  · intro v
    change cycleSum edge.GS 2 v ≤ ((0:ℚ):ℝ) ∧ ((0:ℚ):ℝ) ≤ min 1 (cycleSum edge.GS 2 v + 1/(((2:ℕ):ℝ) + 1))
    have hz := acyclic v
    refine ⟨hz.le.trans (by norm_num), le_min (by norm_num) ?_⟩
    exact le_trans (show ((0:ℚ):ℝ) ≤ cycleSum edge.GS 2 v from (by
      exact le_trans (by norm_num : ((0:ℚ):ℝ) ≤ 0) hz.ge)) (le_add_of_nonneg_right (by positivity))
#print axioms guard
end CritFPTAS.CA2.Test
end

-- CA1V2JTests.lean:1330-1367,1377,1401-1402
-- A/Regression.lean
noncomputable section
namespace CritFPTAS.CA2
open AH ReadoutAsm
set_option maxHeartbeats 1200000

-- The root admissibility inequalities really pay for the private code grades.
theorem fits {d : ℕ} {K : RDConst} {ε : ℝ} {p : Par} {x : Instc d} {A : ℕ}
    (ok : OK K ε p x) (h : 2*A ≤ K.Creq) :
    A * cutL p.CH x.n x.s ≤ cutL p.CQ x.n x.s ∧
    cutL p.CH x.n x.s ≤ cutL p.Ccap x.n x.s := by
  obtain ⟨_,_,_,_,adm,hc,_,hs,hs',_⟩ := ok
  obtain ⟨_,_,_,_,_,_,hr,ha,_⟩ := adm
  have hl := AH.one_le_scaleL (n := x.n) hs hs'
  have hcl := one_le_mul_of_one_le_of_one_le hc hl
  have hp := le_trans zero_le_one hc
  have hlp := le_trans zero_le_one hl
  constructor
  · have b := Nat.ceil_lt_add_one (le_trans zero_le_one hcl)
    have c : (2:ℝ)*A ≤ K.Creq := by exact_mod_cast h
    have e : (↑(cutL p.CH x.n x.s) : ℝ) ≤ 2*(p.CH * scaleL x.n x.s) := by
      unfold cutL; linarith
    have i : (A:ℝ) * cutL p.CH x.n x.s ≤ (cutL p.CQ x.n x.s : ℝ) := calc
      _ ≤ A * (2*(p.CH * scaleL x.n x.s)) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = (2*(A:ℝ))*p.CH * scaleL x.n x.s := by ring
      _ ≤ p.CQ * scaleL x.n x.s :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right c hp).trans hr) hlp
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast i
  · have i : p.CH ≤ p.Ccap := le_trans
      (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K.Caux) hp] :
        p.CH ≤ (K.Caux+1 : ℝ)*p.CH) ha
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right i hlp)

namespace Test
def toyK (a : ℕ) : RDConst :=
  ⟨1,1,1,1,1,1,2*a,1,1,1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,
    1,fun _ => 1,fun _ => 1,1,1,fun _ => 8,fun _ _ => 1⟩
end Test
end CritFPTAS.CA2
end

-- CA1V2JTests.lean:1404-1407,1423-1435,1439-1440
-- A/Threshold.lean
noncomputable section
namespace CritFPTAS.CA2
open ConcreteCA1 ConcreteCA1.L
def loss (d : ℕ) (e : ℝ) := min (min (e/64) (1/64)) (Real.log d/64)
theorem internal {d : ℕ} (hd : 2 ≤ d) {e : ℝ} (he : 0 < e) :
    0 < loss d e ∧ loss d e ≤ e/64 ∧
    13*(1-alphaK5T d (loss d e)*(1-omegaT d (loss d e))) < 1 := by
  have hl : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hp : 0 < loss d e := by unfold loss; positivity
  refine ⟨hp,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  have hb : loss d e ≤ Real.log d/64 := min_le_right _ _
  have hu : loss d e / (4*Real.log d) ≤ 1/256 := by
    rw [div_le_iff₀ (by positivity : 0 < 4*Real.log (d:ℝ))]; linarith
  unfold alphaK5T omegaT
  rw [min_eq_right (by linarith : loss d e / (4*Real.log d) ≤ 1/8)]
  nlinarith [sq_nonneg (loss d e / (4*Real.log d))]
end CritFPTAS.CA2
end

-- CA1V2JAdversary.lean:2-12,27,135
noncomputable section
namespace CritFPTAS.CA2.Test
open Finset AH SC.Phi ReadoutAsm
set_option maxHeartbeats 2200000
def maskOn : ℝ := (maskSum edge (vertexCost edge) 2 1 first : ℝ) / (((2:ℕ):ℝ)+1)
theorem exterior : maskV edge 2 maskOn 1 first = 1 := if_pos le_rfl
def bright : Instc 2 := {edgeInst with T := maskOn}
theorem guardOn (K : RDConst) (ε : ℝ) {R : ℕ} (hr : 1 ≤ R) :
    OK K ε (exPar K ε R) bright := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,_,n⟩ := guard K ε hr
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,show 0 ≤ maskOn by unfold maskOn; positivity,n⟩
end CritFPTAS.CA2.Test
end
