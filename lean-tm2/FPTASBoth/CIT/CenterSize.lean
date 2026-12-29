import FPTASBoth.CIT.CenterData
import FPTASBoth.CIT.TraceSize
import CritFPTAS.CITNM_centre_grid
import CritFPTAS.citnN_citN_size

open Turing.MultiTapeTM CritFPTAS CritFPTAS.CITN
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost

namespace FPTASBoth.HardInput.CIT.Centers

variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (θ B : ℚ) (J s MA Mc : ℕ)

def centerPrefix (j : ℕ) := hRun P θ B J s MA Mc 0 j [rootRec P]

theorem snoc (r j : ℕ) (l : List (HRec (Fin n) d)) :
    hRun P θ B J s MA Mc j (r+1) l =
      hStep P θ B J s MA Mc (j+r) (hRun P θ B J s MA Mc j r l) := by
  induction r generalizing j l with
  | zero => simp only [hRun,Nat.add_zero]
  | succ r ih =>
    rw [hRun,ih,show j + 1 + r = j + (r+1) by omega]
    conv_rhs => rw [hRun]

theorem prefix_succ (j : ℕ) :
    centerPrefix P θ B J s MA Mc (j+1) = hStep P θ B J s MA Mc j (centerPrefix P θ B J s MA Mc j) := by
  simpa only [centerPrefix,zero_add] using snoc P θ B J s MA Mc j 0 [rootRec P]

theorem grid (hc : 0 < Mc) (j : ℕ) :
    ∀ a ∈ centerPrefix P θ B J s MA Mc j,
      OnGrid ((CritFPTAS.CITN.nL d * Mc)^j) 1 a.m ∧ 0 < a.m ∧
      a.E.length ≤ j*(d+1) ∧ a.D.length ≤ j := by
  have hi := CITNM.CG.hRun_grid P θ B J s MA Mc hc j 0 [rootRec P]
  rw [CITNM.NV.hRunM_val] at hi
  simp only [zero_add] at hi
  refine hi ?_ (by simp [rootRec])
  intro a ha
  rw [List.mem_singleton] at ha
  subst a
  exact ⟨CITNM.CS.grid01 _ 1 (Or.inr rfl),zero_lt_one,Nat.zero_le _,Nat.zero_le _⟩

def count (n Mc : ℕ) := ((n+1)*n+1)*Mc+1
theorem count_le (j : ℕ) : (centerPrefix P θ B J s MA Mc j).length ≤ count n Mc := by
  have hc := Fintype.card_congr (WSt.equivOpt (Fin n))
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin] at hc
  exact N.citN_size_hRun_le P θ B J s MA Mc _ (by rw [hc]; exact Nat.le_add_right _ _)
    j 0 [rootRec P] (by simp [count])

def stepCap (n d : ℕ) := 4*n + CritFPTAS.CITN.nL d + 4
theorem visit_length (x : Fin n × MoveType (Fin n) d) :
    (encProd encUnary Keys.encMove (x.1.val,Keys.packMove x.2)).length ≤ stepCap n d := by
  have hi := x.1.isLt
  have hl : Keys.packLetter x.2.2 < CritFPTAS.CITN.nL d :=
    List.idxOf_lt_length_of_mem (KEnum.mem_lettersQ d x.2.2)
  have hp : (encOpt (x.2.1.map Fin.val)).length ≤ n+1 := by
    cases x.2.1 with
    | none => exact Nat.zero_le _
    | some v =>
      simp only [Option.map_some,encOpt,encSilentOption_some,List.length_cons,encUnary_apply,
        List.length_replicate]
      exact Nat.add_le_add_right v.isLt.le _
  unfold stepCap
  simp only [Keys.encMove,Keys.packMove,length_encProd,encUnary_apply,List.length_replicate]
  unfold encOpt at hp
  omega

def centerCap (n d s Mc : ℕ) :=
  6*n + 2*(s*(d+1)*(2*n+1)) + 2*(s*(2*stepCap n d+1)) + 4*(s*(CritFPTAS.CITN.nL d+Mc)+1)+14
def cap (n d s Mc : ℕ) := count n Mc * (2*centerCap n d s Mc+1)

theorem length_bound (hd : 1 ≤ d) (hc : 0 < Mc) (j : ℕ) (hj : j ≤ s) :
    (encList encCenter ((centerPrefix P θ B J s MA Mc j).map center)).length ≤ cap n d s Mc := by
  apply BitLength.framed encCenter
  · rw [List.length_map]; exact count_le P θ B J s MA Mc j
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hm,_,he,hv⟩ := grid P θ B J s MA Mc hc j a ha
  have he' : (encList encUnary (a.E.map Fin.val)).length ≤ s*(d+1)*(2*n+1) := by
    apply BitLength.framed encUnary
    · rw [List.length_map]; exact he.trans (Nat.mul_le_mul_right _ hj)
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    simpa only [encUnary_apply,List.length_replicate] using v.isLt.le
  have hv' : (encVisits (visits a.D)).length ≤ s*(2*stepCap n d+1) := by
    apply BitLength.framed (encProd encUnary Keys.encMove)
    · rw [visits,List.length_map]; exact hv.trans hj
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact visit_length v
  have hL : 0 < CritFPTAS.CITN.nL d := by
    show 0 < (KEnum.lettersQ d).length
    rw [KEnum.length_lettersQ]
    exact Nat.mul_pos (Nat.factorial_pos _) hd
  have hbits := (size_pow_le (CritFPTAS.CITN.nL d*Mc) j).trans (Nat.add_le_add_right
    (Nat.mul_le_mul hj ((size_mul_le _ _).trans
      (Nat.add_le_add (size_le_self _) (size_le_self _)))) 1)
  have hmass := hm.sizeQ_le (pow_pos (Nat.mul_pos hL hc) j)
  simp only [gsz,one_mul] at hmass
  have hq := (BitLength.bounds a.m).2
  have hu := dart_size a.u
  unfold centerCap
  simp only [encCenter,center,length_encProd]
  omega

theorem cap_poly (d : ℕ) {X : Type} {L n s Mc : X → ℕ}
    (hn : PolyBounded L n) (hs : PolyBounded L s) (hc : PolyBounded L Mc) :
    PolyBounded L (fun x => cap (n x) d (s x) (Mc x)) := by
  have hw : PolyBounded L (fun x => stepCap (n x) d) :=
    (((PolyBounded.const 4).mul hn).add (.const (CritFPTAS.CITN.nL d))).add (.const 4)
  have hcnt := (((((hn.add (.const 1)).mul hn).add (.const 1)).mul hc).add (.const 1))
  have he := (PolyBounded.const 2).mul
    ((hs.mul (.const (d+1))).mul (((PolyBounded.const 2).mul hn).add (.const 1)))
  have hv := (PolyBounded.const 2).mul (hs.mul (((PolyBounded.const 2).mul hw).add (.const 1)))
  have hb := (PolyBounded.const 4).mul ((hs.mul ((PolyBounded.const (CritFPTAS.CITN.nL d)).add hc)).add (.const 1))
  have hu := (((((PolyBounded.const 6).mul hn).add he).add hv).add hb).add (.const 14)
  exact hcnt.mul (((PolyBounded.const 2).mul hu).add (.const 1))

end FPTASBoth.HardInput.CIT.Centers
