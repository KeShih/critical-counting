import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P22_Signs

/-!
# CA-1 v2, P22. Descriptor lookup and the two absence windows

The dictionary address recovers the probe even if several probes use
the same centre. On the physical path, separate the windows known to
the designated record from the strict remote intervals in R13 and R14.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset AH ReadoutAsm CA2 SC.Phi
open D11 (Probe)
set_option maxHeartbeats 310000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

section Dictionary

private lemma read_bits (s : D5.Bits) (a : D7.Descriptor L p x)
    (h : D11.label L p x s = some a.2) :
    (List.ofFn a.2.2).map (fun n => n.val == 1) = s := by
  rcases a with ⟨v,t⟩
  simp only [D11.label] at h
  split at h
  · cases h
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get s]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_def,D10.bitPort]
    cases s.get i <;> rfl
  · cases h

private lemma desc_data (u : Probe x.V) (a : D7.Descriptor L p x)
    (h : D11.desc L p x u = some a) :
    u.center = a.1 ∧ D11.spelling L p x u =
      (List.ofFn a.2.2).map (fun n => n.val == 1) := by
  unfold D11.desc at h
  cases hv : D11.label L p x (D11.spelling L p x u) with
  | none => rw [hv] at h; cases h
  | some b =>
    rw [hv] at h
    cases h
    exact ⟨rfl,(read_bits L p x _ _ hv).symm⟩

lemma tally_prefix (n m : ℕ) (s t : D5.Bits)
    (h : D5.tally n ++ s = D5.tally m ++ t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero => cases m <;> simp [D5.tally,List.replicate_succ] at h ⊢; exact h
  | succ n ih =>
    cases m with
    | zero => simp [D5.tally,List.replicate_succ] at h
    | succ m =>
      simp only [D5.tally,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := ih m h
      exact ⟨rfl,rfl⟩

private lemma binary_injective (n m : ℕ) (h : ((Nat.digits 2 n).map fun k => k == 1) =
    ((Nat.digits 2 m).map fun k => k == 1)) : n = m := by
  have hi (k : ℕ) :
      (((Nat.digits 2 k).map fun i => i == 1).map Bool.toNat) = Nat.digits 2 k := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 k)]
    apply List.map_congr_left
    intro j hj
    have hj' := Nat.digits_lt_base (by decide : 1 < 2) hj
    interval_cases j <;> rfl
  have e := congrArg (List.map Bool.toNat) h
  rw [hi,hi] at e
  exact (Nat.ofDigits_digits 2 n).symm.trans ((congrArg (Nat.ofDigits 2) e).trans
    (Nat.ofDigits_digits 2 m))

theorem spelling_injective {u v : Probe x.V}
    (hu : u ∈ D11.probes L p x) (hv : v ∈ D11.probes L p x)
    (hev : u.center = v.center) (hb : D11.spelling L p x u = D11.spelling L p x v) : u = v := by
  simp only [D11.spelling,List.cons.injEq] at hb
  obtain ⟨hfull,ht⟩ := hb
  obtain ⟨hr,ht⟩ := tally_prefix _ _ _ _ ht
  have heq := binary_injective _ _ ht
  have hg : D11.testGroup L p x u = D11.testGroup L p x v := by
    simp only [D11.testGroup,hev,hr,hfull]
  rw [hg] at heq
  have hu' : u ∈ D11.testGroup L p x v := mem_filter.mpr ⟨hu,hev,hr,hfull⟩
  have hv' : v ∈ D11.testGroup L p x v := mem_filter.mpr ⟨hv,rfl,rfl,rfl⟩
  exact D11.testRank_inj L p x hu' hv' heq

theorem desc_injective {u v : Probe x.V} {a : D7.Descriptor L p x}
    (hu : u ∈ D11.probes L p x) (hv : v ∈ D11.probes L p x)
    (he : D11.desc L p x u = some a) (hf : D11.desc L p x v = some a) : u = v := by
  obtain ⟨hc,hs⟩ := desc_data L p x u a he
  obtain ⟨hc',hs'⟩ := desc_data L p x v a hf
  exact spelling_injective L p x hu hv (hc.trans hc'.symm) (hs.trans hs'.symm)

theorem default_factor {u : Probe x.V} {a : D7.Descriptor L p x}
    (hu : u ∈ D11.probes L p x) (he : D11.desc L p x u = some a) (v : x.V) :
    D11.factor L p x a v = u.u v := by
  unfold D11.factor
  cases e : (D11.probes L p x).toList.find? (fun z => D11.desc L p x z == some a) with
  | none =>
    have hh := List.find?_eq_none.mp e u (mem_toList.mpr hu)
    simp [he] at hh
  | some z =>
    have hz := mem_toList.mp (List.mem_of_find?_eq_some e)
    have hf := List.find?_some e
    rw [desc_injective L p x hz hu (eq_of_beq hf) he]
    rfl

theorem demand_probe (hw : x.P.live w) (r : D11.Record L p x)
    (hr : r ∈ D11.records L p x w) {u : Probe x.V} {b : Bool}
    (h : (u,b) ∈ D11.demands L p x w r) :
    u ∈ D11.probes L p x ∧ b = D11.absent x w ⟨D11.atSite x w u.center,u,∅⟩ := by
  classical
  have hmem : w ∈ D11.liveWords x :=
    mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩)
  obtain ⟨q,hq,hb⟩ := List.mem_map.mp h
  cases hb
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_toList.mp hq)
  exact ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨w,hmem,List.mem_flatMap.mpr ⟨r,hr,List.mem_toFinset.mp ha⟩⟩),hb⟩,rfl⟩

end Dictionary

section Windows

variable (a : Probe x.V)

private theorem window_split (i j k : ℕ) :
    D11.windowValues x w a i (j+k) =
      D11.windowValues x w a i j ++ D11.windowValues x w a (i+j) k := by
  unfold D11.windowValues
  rw [← List.map_append, List.range'_append_1]

private theorem window_test (n : ℕ) :
    (D11.windowValues x w a 0 n).prod =
      if Disjoint a.bad (D11.sites x w (range n)) then 1 else 0 := by
  unfold D11.windowValues
  rw [← List.range_eq_range']
  split
  · next he =>
    apply List.prod_eq_one
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact if_neg fun h => disjoint_left.mp he h (mem_image_of_mem _ (mem_range.mpr
      (List.mem_range.mp hi)))
  · next he =>
    obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),if_pos hv⟩

/-- The strict remote contributions before and after the two windows,
using the arbitrary-list telescoping sums in CA1V2JB.lean:1424–1434. -/
def remote13 : ℂ :=
  let i := D11.atSite x w a.center
  CA1B.earlier a.width (D11.windowValues x w a 0 (i-a.width)) * D11.near13 x w a

def remote14 : ℂ :=
  let i := D11.atSite x w a.center
  let j := i + min (x.t+1-i) (a.width+1)
  CA1B.later (D11.windowValues x w a j (x.t+1-j))

theorem earlier_eq :
    D11.near13 x w a + remote13 x w a =
      (D11.windowValues x w a 0 (D11.atSite x w a.center)).prod := by
  let i := D11.atSite x w a.center
  have he := window_split x w a 0 (i-a.width) (min i a.width)
  rw [show i-a.width + min i a.width = i by omega, Nat.zero_add] at he
  unfold remote13
  change D11.near13 x w a + CA1B.earlier a.width (D11.windowValues x w a 0 (i-a.width)) *
    D11.near13 x w a = (D11.windowValues x w a 0 i).prod
  rw [← one_add_mul, CA1B.r13, he, List.prod_append, D11.near13_eq]
  rfl

theorem later_eq (hi : D11.atSite x w a.center ≤ x.t+1) :
    D11.near14 x w a * (1 + remote14 x w a) =
      (D11.windowValues x w a (D11.atSite x w a.center)
        (x.t+1-D11.atSite x w a.center)).prod := by
  let i := D11.atSite x w a.center
  let m := min (x.t+1-i) (a.width+1)
  have he := window_split x w a i m (x.t+1-(i+m))
  rw [show m + (x.t+1-(i+m)) = x.t+1-i by unfold m; omega] at he
  simp only [remote14,CA1B.r14,D11.near14_eq]
  rw [he,List.prod_append]
  rfl

theorem absence_eq (hi : D11.atSite x w a.center ≤ x.t+1) :
    (D11.near13 x w a + remote13 x w a) *
      (if a.full then D11.near14 x w a * (1 + remote14 x w a) else 1) =
      if D11.absent x w ⟨D11.atSite x w a.center,a,∅⟩ then 1 else 0 := by
  rw [earlier_eq,later_eq x w a hi]
  cases h : a.full
  · simp only [h,D11.absent,Bool.false_eq_true,if_false,mul_one,decide_eq_true_eq,window_test]
  · let i := D11.atSite x w a.center
    have he := window_split x w a 0 i (x.t+1-i)
    rw [Nat.add_sub_of_le hi,Nat.zero_add] at he
    simp only [h,D11.absent,if_true,decide_eq_true_eq]
    rw [← List.prod_append, ← he, window_test]
    rfl

end Windows
end CritFPTAS.CA1V2J.P22
end
