import CritFPTAS.CA1V2_P22K_Rows_cx_Transfer

/-! # P22K. Evaluating the sums over source locations in a single cell -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open D11 (windowValues atSite)
open scoped Classical
variable {j : Des L p x} {a : Probe x.V} {b : Trial} {n : ℕ}

def fee (w : Word d x.t) (a : Probe x.V) (n : ℕ) (m : Mode) : ℂ :=
  ∑ i ∈ range (n - a.width) with
      D6.vertex x w i ∈ D11.sources x a (D6.vertex x w n) m,
    auxVal a (D6.vertex x w n) (D6.vertex x w i) (Remote.chain x w i a.width) m

def localMode (j : Des L p x) (q : ReqKind) (v : x.V) (m : Mode) : Loc L p x :=
  ⟨q,v,[D11.auxWrite L p x j m],(opening m).toNat,0⟩

theorem cell_eq (ha : a ∈ D11.probes L p x) (hj : D11.desc L p x a = some j)
    (n : ℕ) (b : Trial) (v : x.V) (g : Loc L p x → RPol) :
    cellSum w n b v j g =
      g ⟨trialKind b,v,[],0,0⟩ +
      ∑ m ∈ (D11.modes (trialKind b)).toFinset,
        MvPolynomial.C (fee w a n m) * g (localMode j (trialKind b) v m) := by
  have ht : ∀ z ∈ atoms w n b j, z.mode ∈ (D11.modes (trialKind b)).toFinset :=
    fun z hz => List.mem_toFinset.mpr (mem_atoms.mp hz).2.1
  rw [cellSum,sum_insertNone,unitWt,one_mul,unitLoc,← sum_fiberwise_of_maps_to ht]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro m hm
  rw [fee,map_sum,sum_mul]
  symm
  refine sum_bij (fun i _ => (⟨j,a,m,i⟩ : Atom L p x)) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    have hil := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_atoms.mpr ⟨rfl,List.mem_toFinset.mp hm,ha,hj,by dsimp; omega,hs⟩,rfl⟩
  · intro i _ i' _ h
    exact congrArg Atom.i h
  · rintro ⟨j',a',m',i⟩ hz
    obtain ⟨hz,hm'⟩ := mem_filter.mp hz
    obtain ⟨hj',_,ha',hd',hi,hs⟩ := mem_atoms.mp hz
    dsimp only at hj' hm' hd' hi hs
    subst j' m'
    have he : a' = a := desc_injective L p x ha' ha hd' hj
    subst a'
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩,rfl⟩
  · intro i _
    rfl

def leading (w : Word d x.t) (a : Probe x.V) (n : ℕ) := windowValues x w a 0 n

theorem leading_succ (w : Word d x.t) (a : Probe x.V) (n : ℕ) :
    leading w a (n+1) = leading w a n ++ [a.u (D6.vertex x w n)] := by
  unfold leading windowValues
  rw [← List.range'_append_1,List.map_append]
  simp

theorem flags_range (w : Word d x.t) (a : Probe x.V) (s n : ℕ) :
    Remote.flags a.width (windowValues x w a s n) =
      ∑ i ∈ range (n-a.width), a.b (D6.vertex x w (s+i)) *
        ((Remote.chain x w (s+i) a.width).tail.map a.u).prod := by
  induction n generalizing s with
  | zero => simp [windowValues,Remote.flags]
  | succ n ih =>
    rw [show windowValues x w a s (n+1) =
         a.u (D6.vertex x w s) :: windowValues x w a (s+1) n by
           simp only [windowValues,List.range'_succ,List.map_cons],Remote.flags,ih]
    simp only [windowValues,List.length_map,List.length_range']
    by_cases hn : a.width ≤ n
    · rw [if_pos hn,Nat.succ_sub hn,sum_range_succ',add_comm _ (a.b _ * _),
        Nat.add_zero,Remote.flag_factor,← List.map_take,List.take_range'_of_length_ge hn]
      simp only [windowValues,Nat.add_assoc,Nat.add_comm 1,Nat.add_zero]
    · rw [if_neg hn,Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a.width),
        Nat.sub_eq_zero_of_le (by omega : n ≤ a.width)]
      simp

def F (w : Word d x.t) (a : Probe x.V) (n : ℕ) := Remote.flags a.width (leading w a n)
def Z (w : Word d x.t) (a : Probe x.V) (n : ℕ) := a.u (D6.vertex x w n)

theorem fee_base (w : Word d x.t) (a : Probe x.V) (n : ℕ) :
    (∑ i ∈ range (n-a.width) with D6.vertex x w i ∈ a.bad,
      a.b (D6.vertex x w i) * ((Remote.chain x w i a.width).tail.map a.u).prod) = F w a n := by
  unfold F leading
  rw [flags_range]
  simp only [zero_add]
  apply sum_subset (filter_subset _ _)
  intro i hi ht
  have h : D6.vertex x w i ∉ a.bad := fun h => ht (mem_filter.mpr ⟨hi,h⟩)
  simp [D11.Probe.b,D11.Probe.u,h]

theorem fee_flag (w : Word d x.t) (a : Probe x.V) (n : ℕ) :
    fee w a n .flag = if D6.vertex x w n = a.center then F w a n else 0 := by
  by_cases h : D6.vertex x w n = a.center
  · simp only [fee,D11.sources,h,if_true,auxVal,fee_base]
  · simp [fee,D11.sources,h]

theorem fee_open (w : Word d x.t) (a : Probe x.V) (n : ℕ) :
    fee w a n .open13 = F w a n * (Z w a n - 1) := by
  by_cases h : D6.vertex x w n ∈ a.bad
  · simp only [fee,D11.sources,h,if_true,auxVal,← sum_mul,fee_base]
    rfl
  · simp [fee,D11.sources,h,Z,D11.Probe.u]

def active (w : Word d x.t) (a : Probe x.V) (n : ℕ) : Prop :=
  a.full = true ∧ atSite x w a.center + a.width < n

theorem fee_late (hw : x.P.live w) (hn : n ≤ x.t) (hc : atSite x w a.center ≤ x.t)
    (hv : D6.vertex x w (atSite x w a.center) = a.center)
    {m : Mode} (hm : m ∈ D11.modes .r14) :
    fee w a n m = if active w a n then Z w a n - 1 else 0 := by
  have he : D11.sources x a (D6.vertex x w n) m =
      if a.full ∧ D6.vertex x w n ∈ a.bad then {a.center} else ∅ := by
    cases m <;> first | rfl | simp [D11.modes] at hm
  have hv' (i : ℕ) : auxVal a (D6.vertex x w n) (D6.vertex x w i)
      (Remote.chain x w i a.width) m = Z w a n - 1 := by
    cases m <;> first | rfl | simp [D11.modes] at hm
  simp only [fee,he,hv']
  by_cases hb : D6.vertex x w n ∈ a.bad
  · by_cases hf : a.full = true
    · simp only [hf,hb,and_self,if_true,mem_singleton,active,true_and]
      rw [show ((range (n-a.width)).filter fun i => D6.vertex x w i = a.center) =
            ((range (n-a.width)).filter fun i => i = atSite x w a.center) by
        apply filter_congr
        intro i hi
        have := mem_range.mp hi
        exact ⟨fun h => Reports.simple x w hw _ _ (by omega) hc (h.trans hv.symm),
          fun h => h.symm ▸ hv⟩]
      rw [sum_filter]
      simp [Nat.lt_sub_iff_add_lt]
    · simp [hf,active]
  · simp [hb,Z,D11.Probe.u]

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
