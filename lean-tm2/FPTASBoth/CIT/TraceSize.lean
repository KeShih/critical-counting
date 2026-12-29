import FPTASBoth.BitLength
import FPTASBoth.CIT.Data
import CritFPTAS.CITNM_engCM_time

/-! At each prefix the masses are multiples of (L M)^(-j), the unary
weights lie on the integer grid and erasure lists grow by at most d+1.
The final weight function is not read by the trace. -/
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost
open Turing.MultiTapeTM
namespace FPTASBoth.HardInput.CIT

variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (M : ℕ)

def history : ℕ → List (EngA.Rec (CSt (Fin n) c.J k) (Fin n))
  | 0 => [cStart P c.J k]
  | j+1 => EngA.step (cInst P c k h fin) M j (h-(j+1)) (history j)

theorem history_eq (j i : ℕ) (hji : j + i = h) :
    EngA.runFrom (cInst P c k h fin) M j i (history P c k h fin M j) =
      history P c k h fin M h := by
  induction i generalizing j with
  | zero => rw [EngA.runFrom,show j = h by omega]
  | succ i ih =>
    rw [EngA.runFrom]
    have ha := ih (j+1) (by omega)
    rw [history,show h - (j + 1) = i by omega] at ha
    exact ha

def countBound (n j k : ℕ) := ((n+1)*n+1) * ((j+2) * ((j+2)*(k+2)))
theorem count_eq (n j k : ℕ) :
    Fintype.card (CSt (Fin n) j k) = countBound n j k := by
  have hd := Fintype.card_congr (WSt.equivOpt (Fin n))
  simp only [CSt,Fintype.card_prod,hd,Fintype.card_option,Fintype.card_fin,countBound]

theorem history_inv (j : ℕ) :
    (∀ u ∈ history P c k h fin M j, OnGrid ((CritFPTAS.CITN.nL d*M)^j) 1 u.m ∧ 0 ≤ u.m ∧
      OnGrid 1 1 u.w ∧ u.E.length ≤ j*(d+1)) ∧
    EngA.mass (history P c k h fin M j) ≤ 1 ∧
    (history P c k h fin M j).length ≤ countBound n c.J k * M + 1 := by
  induction j with
  | zero =>
    simp only [history,List.mem_singleton,pow_zero]
    refine ⟨?_,by simp [EngA.mass,cStart],by simp⟩
    intro u hu
    subst u
    exact ⟨CITNM.CS.grid01 1 1 (Or.inr rfl),zero_le_one,
      CITNM.CS.grid01 1 1 (Or.inr rfl),Nat.zero_le _⟩
  | succ j ih =>
    let I := cInst P c k h fin
    have hw : ∀ a u l, OnGrid 1 1 (I.wt a u l) :=
      fun _ u l => CITNM.CS.grid01 1 _ (CITN.N.engA_err_c_wt01 P c k u (letQ l))
    have he := (CITNM.CS.cInst_ersLE P c k h fin).1
    have hl := EngA.step_length_le I M j (h - (j+1)) (history P c k h fin M j)
    rw [count_eq] at hl
    have hs := EngA.step_grid I 1 (d+1) M j (h - (j+1)) _ _ _ hw he _ ih.1 ih.2.1
    rw [history]
    refine ⟨?_,hs.2.1,hl.trans (Nat.le_add_right _ _)⟩
    simpa only [pow_succ,Nat.succ_mul,I,cInst,mul_assoc,one_mul] using hs.1

def recCap (n d J k h M : ℕ) :=
  20 * (n + J + k + 4) + 2 * (h * (d+1) * (2*n+1)) + 4 * (h*(CritFPTAS.CITN.nL d + M) + 1) + 12
def historyCap (n d J k h M : ℕ) :=
  (countBound n J k * M + 1) * (2 * recCap n d J k h M + 1)

theorem dart_size (v : WSt (Fin n)) : (encDart (dart v)).length ≤ 3*n+4 := by
  cases v with
  | dead => exact Nat.zero_le _
  | dart p x =>
    have hx := x.isLt
    cases p with
    | none =>
      simp only [dart,WSt.toDart,Option.map_some,Option.map_none,encDart,encOpt,
        encSilentOption_some,List.length_cons,length_encProd,encSilentOption_none,
        List.length_nil,encUnary_apply,List.length_replicate]
      omega
    | some y =>
      have hy := y.isLt
      simp only [dart,WSt.toDart,Option.map_some,encDart,encOpt,
        encSilentOption_some,List.length_cons,length_encProd,encUnary_apply,List.length_replicate]
      omega

theorem state_size {J K : ℕ} (u : CSt (Fin n) J K) :
    (encState (state u)).length ≤ 6*n+4*J+K+16 := by
  have hd := dart_size u.1
  have ha := u.2.1.isLt
  have hb := u.2.2.1.isLt
  have ht := u.2.2.2.isLt
  simp only [encState,state,length_encProd,encUnary_apply,List.length_replicate]
  omega

theorem history_size (hd : 1 ≤ d) (hm : 0 < M) (j : ℕ) (hj : j ≤ h) :
    (encList encRecord ((history P c k h fin M j).map record)).length ≤
      historyCap n d c.J k h M := by
  have hi := history_inv P c k h fin M j
  apply BitLength.framed encRecord (by simpa only [List.length_map] using hi.2.2)
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨ham,_,haw,he⟩ := hi.1 u hu
  have he' : (encList encUnary (u.E.map Fin.val)).length ≤ h*(d+1)*(2*n+1) := by
    apply BitLength.framed encUnary
    · rw [List.length_map]
      exact he.trans (Nat.mul_le_mul_right _ hj)
    · intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      simpa only [encUnary_apply,List.length_replicate] using v.isLt.le
  have hw : sizeQ u.w ≤ 2 := by
    simpa only [gsz,one_mul,CriticalCounting.Ising.Cost.size_one] using
      haw.sizeQ_le (by decide)
  have hL : 0 < CritFPTAS.CITN.nL d := by
    show 0 < (KEnum.lettersQ d).length
    rw [KEnum.length_lettersQ]
    exact Nat.mul_pos (Nat.factorial_pos _) hd
  have hbits := (size_pow_le (CritFPTAS.CITN.nL d*M) j).trans (Nat.add_le_add_right
    (Nat.mul_le_mul hj ((size_mul_le _ _).trans
      (Nat.add_le_add (size_le_self _) (size_le_self _)))) 1)
  have hmass := ham.sizeQ_le (pow_pos (Nat.mul_pos hL hm) j)
  simp only [gsz,one_mul] at hmass
  have hq := BitLength.pair u.w u.m
  have hs := state_size u.u
  unfold recCap
  simp only [encRecord,record,encChoice,encState,length_encProd] at hs hq ⊢
  omega

end FPTASBoth.HardInput.CIT
