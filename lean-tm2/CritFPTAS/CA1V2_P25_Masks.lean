import CritFPTAS.CA1V2_P25_Hidden
import CritFPTAS.SCShortN_z7_second
import CritFPTAS.SCProjN_k1_mean_zero

/-!
# CA-1 v2, P25. Counting low-order tests by their actual code

The negative field of a D5 trie recovers a subset even with an
unspecified suffix. Padding to the price bound therefore counts the
surviving tests without charging for the depth of absent subtrees.
The decoder and depth proofs adapt CA1V2_P7_Decode:19–65 and
CA1V2_P7_Reduction:670–709.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25
attribute [local irreducible] D0.disc D0.variation D0.tube
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj D8
set_option maxHeartbeats 500000
variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)
namespace Masks
section
open D5
variable {n : ℕ}
private theorem read_children {α : Type} {f g : α → Bits} {P : α → Prop}
    (h : ∀ i u v, f i ++ u = g i ++ v → u = v ∧ P i)
    (l : List α) (u v : Bits) (he : l.flatMap f ++ u = l.flatMap g ++ v) :
    u = v ∧ ∀ i ∈ l, P i := by
  induction l with
  | nil => simpa using he
  | cons i l ih =>
    simp only [List.flatMap_cons,List.append_assoc] at he
    obtain ⟨ht,hi⟩ := h i _ _ he
    obtain ⟨hu,hl⟩ := ih ht
    exact ⟨hu,by simpa using And.intro hi hl⟩

private def SameSub (T U : Finset (Pos n)) (h : ℕ) (v : Pos n) :=
  ∀ z, v <+: z → z.length < v.length+h → (z ∈ T ↔ z ∈ U)

private theorem read_trie {A B T U : Finset (Pos n)}
    (ht : T ⊆ A) (hu : U ⊆ B) (h : ℕ) (v : Pos n) (s t : Bits)
    (he : trie ∅ A T h v ++ s = trie ∅ B U h v ++ t) :
    s = t ∧ SameSub T U h v := by
  induction h generalizing v s t with
  | zero =>
    exact ⟨he,fun z hv hl => False.elim ((not_lt_of_ge hv.length_le) hl)⟩
  | succ h ih =>
    rw [trie,trie,empty_union,empty_union] at he
    split at he <;> split at he
    · simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and,
        decide_eq_decide] at he
      obtain ⟨_,hv,he⟩ := he
      obtain ⟨hs,hh⟩ := read_children (P := fun i => SameSub T U h (v ++ [i]))
        (fun i => ih (v ++ [i])) _ _ _ he
      refine ⟨hs,?_⟩
      intro z hz hl
      obtain ⟨w,rfl⟩ := hz
      cases w with
      | nil => simpa using hv
      | cons i w =>
        apply hh i (by simp)
        · exact ⟨w,by simp⟩
        · simp at hl ⊢; omega
    · simp at he
    · simp at he
    · rename_i ha hb
      refine ⟨(List.cons.inj he).2,fun z hz _ => ⟨fun h => False.elim ?_,fun h => False.elim ?_⟩⟩
      · exact ha ⟨z,mem_filter.mpr ⟨ht h,hz⟩⟩
      · exact hb ⟨z,mem_filter.mpr ⟨hu h,hz⟩⟩

private theorem count_trie (s : Finset (Finset (Pos n))) (A : Finset (Pos n) → Finset (Pos n))
    (height k : ℕ)
    (hsub : ∀ T ∈ s, T ⊆ A T)
    (hdep : ∀ T ∈ s, ∀ z ∈ T, z.length < height)
    (hlen : ∀ T ∈ s, (trie ∅ (A T) T height []).length ≤ k) :
    s.card ≤ 2 ^ k := by
  let f := fun T => trie ∅ (A T) T height []
  let g : ↥s → List.Vector Bool k := fun T =>
    ⟨f T.val ++ List.replicate (k-(f T.val).length) false, by
      rw [List.length_append,List.length_replicate,Nat.add_sub_of_le (hlen _ T.property)]⟩
  have hi : Function.Injective g := by
    intro T U he
    have h := (read_trie (hsub _ T.property) (hsub _ U.property) height []
      (List.replicate (k-(f T.val).length) false)
      (List.replicate (k-(f U.val).length) false) (congrArg Subtype.val he)).2
    apply Subtype.ext
    ext z
    by_cases hz : z.length < height
    · exact h z (by simp) (by simpa using hz)
    · exact iff_of_false (fun ht => hz (hdep _ T.property _ ht))
        (fun hu => hz (hdep _ U.property _ hu))
  simpa using Fintype.card_le_of_injective g hi
end

open SCShort D8 SC.Proj Probe2Layout.PTree
open private regRootsT0_sub from CritFPTAS.SCShortN_z7_second
open private SC.Proj.N.mem_blockPos from CritFPTAS.SCProjN_k1_mean_zero

private theorem depth_tree {V : Type} {n : ℕ} (T : SCCutsPre.Cut V (n+1)) (k : ℕ)
    (γ : List (Fin (n+1+1))) : (CompT11.treeOf T k γ).mx ≤ k := by
  induction k generalizing γ with
  | zero => simp [CompT11.treeOf]
  | succ k ih =>
    rw [CompT11.treeOf]
    split
    · rw [mx_node,add_comm]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) _
      split
      · exact ih _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

private theorem cut_cast {V : Type} {e : ℕ} (h : d = e) (T : SCCutsPre.Cut V d) :
    (cast (congrArg (SCCutsPre.Cut V) h) T).S.sup List.length = T.S.sup List.length := by
  subst e
  rfl

private theorem roots_in_menu (a : Request x) (hl : 1 ≤ L.block.Lblk) :
    roots L x a ⊆ blockPos (d-1) (1+a.inc.1.rho) := by
  intro v hv
  obtain ⟨s,hs,_⟩ := regRootsT0_sub hl hv
  have hv' := length_add_mx_sub_le _ hs
  apply (SC.Proj.N.mem_blockPos _ _).2
  refine le_trans (Nat.le_add_right _ _) (le_trans hv' ?_)
  unfold T0D CompT11.layT
  refine le_trans (depth_tree _ _ _) ?_
  rw [add_comm 1]
  apply Nat.add_le_add_right
  dsimp only [tree,slot,cutC]
  split
  · rename_i h
    rw [cut_cast h]
    exact Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2.le
  · simp

private theorem depth_root (a : Request x) (hl : 1 ≤ L.block.Lblk) (z)
    (hz : z ∈ roots L x a) : z.length < 1+a.inc.1.rho+1 :=
  Nat.lt_succ_of_le ((SC.Proj.N.mem_blockPos _ _).1 (roots_in_menu L x a hl hz))

open private trie_length from CritFPTAS.CA1V2_P25_Z12

private theorem trie_le (a : Request x) (b : ℕ) (A T : Mask d) :
    (D5.trie ∅ A T (1+a.inc.1.rho+1) []).length ≤ testLength L x a A b := by
  rw [trie_length]
  simp only [testLength,D8.address,D5.rdEnc,D5.address,D6.charge,Nat.unpair_pair,
    List.length_map,List.length_append,D8.lowBits,List.length_cons]
  omega

theorem card_le (a : Request x) (hl : 1 ≤ L.block.Lblk) (b : ℕ)
    {A : Mask d} (hA : A ∈ (roots L x a).powerset) :
    A.card ≤ testLength L x a A b := by
  have h := count_trie A.powerset (fun _ => A) (1+a.inc.1.rho+1) (testLength L x a A b)
    (fun _ hu => mem_powerset.mp hu)
    (fun T ht z hz => depth_root L x a hl z (mem_powerset.mp hA (mem_powerset.mp ht hz)))
    (fun _ _ => trie_le L x a b A _)
  rw [card_powerset] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem count (a : Request x) (hl : 1 ≤ L.block.Lblk) (b k : ℕ)
    (S : Finset (Mask d)) (hs : S ⊆ (roots L x a).powerset)
    (hc : ∀ A ∈ S, testLength L x a A b ≤ k) :
    S.card ≤ 2 ^ k :=
  count_trie S id (1+a.inc.1.rho+1) k (fun _ _ => Subset.rfl)
    (fun _ ht z hz => depth_root L x a hl z (mem_powerset.mp (hs ht) hz))
    (fun A hA => (trie_le L x a b A A).trans (hc A hA))


/-- Price per bit for summing coefficients after taking mixed differences.
Two factors of two cover the number of active masks and the number of
submasks, respectively. -/
def bitPrice : ℝ :=
  2 * (2 * (Real.exp |SC.Z12.z12Ceps L.block.epsZ12 L.block.CZ12| * (1 + fourierBound L)))

theorem bitPrice_pos (hf : 0 ≤ fourierBound L) : 0 < bitPrice L := by
  unfold bitPrice
  positivity

theorem difference_le (η : Ω L p x) (a : Request x) (b : ℕ) (A : Mask d) (W : ℝ)
    (hw : ∀ B ∈ A.powerset, ‖taylorCoef b (change L p x η a B)‖ ≤ W) :
    ‖difference L p x η a A b‖ ≤ (2 : ℝ)^A.card * W := by
  unfold difference
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ A.powerset, W := by
      refine sum_le_sum fun B hb => ?_
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact hw B hb
    _ = _ := by simp [nsmul_eq_mul]

private theorem testPrice_le (a : Request x) (hl : 1 ≤ L.block.Lblk)
    (hf : 0 ≤ fourierBound L) (b k : ℕ) {A : Mask d} (ha : A ∈ (roots L x a).powerset)
    (hk : testLength L x a A b ≤ k) :
    testPrice L x a A b ≤
      (Real.exp |SC.Z12.z12Ceps L.block.epsZ12 L.block.CZ12| * (1 + fourierBound L))^k := by
  unfold testPrice
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (k:ℝ)]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hk)
      (Nat.cast_nonneg _) (abs_nonneg _))
  · exact pow_le_pow_right₀ (le_add_of_nonneg_right hf) ((card_le L x a hl b ha).trans hk)

/-- Only nonzero mixed differences require a length estimate. -/
theorem order_le (η : Ω L p x) (a : Request x) (hl : 1 ≤ L.block.Lblk)
    (hf : 0 ≤ fourierBound L) (b k : ℕ) (W : ℝ) (hw : 0 ≤ W)
    (hk : ∀ A ∈ (roots L x a).powerset, difference L p x η a A b ≠ 0 →
      testLength L x a A b ≤ k)
    (hc : ∀ B ∈ (roots L x a).powerset, ‖taylorCoef b (change L p x η a B)‖ ≤ W) :
    (∑ A ∈ (roots L x a).powerset,
      ‖difference L p x η a A b‖ * testPrice L x a A b) ≤ bitPrice L ^ k * W := by
  classical
  let S := (roots L x a).powerset.filter fun A => difference L p x η a A b ≠ 0
  let C := Real.exp |SC.Z12.z12Ceps L.block.epsZ12 L.block.CZ12| * (1 + fourierBound L)
  have sc : (S.card : ℝ) ≤ 2 ^ k := by
    exact_mod_cast count L x a hl b k S (filter_subset _ _) fun A ha =>
      hk _ (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have cp : 0 < C := by unfold C; positivity
  calc
    _ = ∑ A ∈ S, ‖difference L p x η a A b‖ * testPrice L x a A b := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have hz : difference L p x η a i b = 0 := by
        exact not_ne_iff.mp fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      rw [hz,norm_zero,zero_mul]
    _ ≤ ∑ _ ∈ S, (2^k * W) * C^k := by
      refine sum_le_sum fun A ha => ?_
      obtain ⟨ha,hz⟩ := mem_filter.mp ha
      have he := hk A ha hz
      have hd := difference_le L p x η a b A W fun B hb =>
        hc B (mem_powerset.mpr ((mem_powerset.mp hb).trans (mem_powerset.mp ha)))
      have hs := (card_le L x a hl b ha).trans he
      have ht : 0 ≤ testPrice L x a A b := by unfold testPrice; positivity
      exact mul_le_mul (hd.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs) hw))
        (testPrice_le L x a hl hf b k ha he) ht (by positivity)
    _ ≤ (2:ℝ)^k * ((2^k * W) * C^k) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right sc (by positivity)
    _ = _ := by
      change _ = (2 * (2 * C))^k * W
      simp only [C,mul_pow]
      ring

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "r₀" => (D0.disc hd ε h p.B)

/-- The cutoff contributes no factor to the estimate when the per-order
increase is absorbed at the prescribed radius. -/
theorem changePrice_le (η : Ω L₀ p x) (a : Request x) (n j : ℕ)
    (C T : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ T) (hr : bitPrice L₀ ^ j * T * r₀ ≤ 1/2)
    (hk : ∀ b ≤ H p x, ∀ A ∈ (roots L₀ x a).powerset, difference L₀ p x η a A b ≠ 0 →
      testLength L₀ x a A b ≤ n + j*b)
    (hw : ∀ b ≤ H p x, ∀ B ∈ (roots L₀ x a).powerset,
      ‖taylorCoef b (change L₀ p x η a B)‖ ≤ C * T^b) :
    changePrice hd Q ε h p x η a ≤ bitPrice L₀ ^ n * C * 2 := by
  have hl : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hf := fourier_nonneg hd Q ε h
  have hp := bitPrice_pos L₀ hf
  have hd' := D0.disc_pos hd ε h p.B
  unfold changePrice
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (H p x + 1))
    (by positivity : 0 ≤ bitPrice L₀ ^ n * C))
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  have h' := Nat.lt_succ_iff.mp (mem_range.mp hb)
  refine (mul_le_mul_of_nonneg_right
    (order_le L₀ p x η a hl hf b _ _ (by positivity : 0 ≤ C * T^b) (hk b h') (hw b h'))
    (pow_nonneg hd'.le b)).trans ?_
  rw [pow_add,pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr b) (by positivity : 0 ≤ bitPrice L₀ ^ n * C))
  rw [mul_pow,mul_pow]
  ring


/-! ## Sparsity of mixed differences

A term that does not inspect every coordinate of A vanishes from
the A-difference. In particular one may bound the length of each
individual inspection tree before summing the trees. -/

private theorem trie_mono {n : ℕ} {A T : Finset (Pos n)} (hs : A ⊆ T)
    (k : ℕ) (v : Pos n) :
    (D5.trie ∅ A ∅ k v).length ≤ (D5.trie ∅ T ∅ k v).length := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [D5.trie,D5.trie,empty_union,empty_union]
    split
    · rename_i ha
      have ht : (T.filter fun z => v <+: z).Nonempty :=
        ha.mono (filter_subset_filter _ hs)
      rw [if_pos ht]
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_flatMap]
      exact Nat.add_le_add_left (List.sum_le_sum fun _ _ => ih _) _
    · split <;> simp

theorem testLength_mono (a : Request x) (b : ℕ) {A T : Mask d} (hs : A ⊆ T) :
    testLength L x a A b ≤ testLength L x a T b := by
  simp only [testLength,D8.address,D5.rdEnc,D5.address,D6.charge,Nat.unpair_pair,
    List.length_map,List.length_append,D8.lowBits,List.length_cons]
  have := trie_mono hs (1+a.inc.1.rho+1) []
  omega

private theorem vanish {α : Type} [DecidableEq α] (A T : Finset α) (h : ¬ A ⊆ T)
    (f : Finset α → ℂ) :
    ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card-B.card) * f (B ∩ T) = 0 := by
  obtain ⟨z,hz,hzt⟩ := not_subset.mp h
  have hn := notMem_erase z A
  rw [show A.powerset = (insert z (A.erase z)).powerset by rw [insert_erase hz],
    sum_powerset_insert hn,← sum_add_distrib]
  refine sum_eq_zero fun B hb => ?_
  have hB := mem_powerset.mp hb
  have hzB : z ∉ B := fun h => hn (hB h)
  have hi : insert z B ∩ T = B ∩ T := by
    ext u
    by_cases hu : u = z
    · subst u; simp [hzt]
    · simp [hu]
  have hl := card_le_card hB
  rw [card_erase_of_mem hz] at hl
  have hp := card_pos.mpr ⟨z,hz⟩
  have he : A.card-B.card = A.card-(insert z B).card+1 := by
    rw [card_insert_of_notMem hzB]
    omega
  rw [hi,he,pow_succ]
  ring

/-- A separate set of inspected coordinates per formula term at order b.
The functions include the numerical coefficients and may enforce both
positive and negative tests. -/
def Inspects (η : Ω L p x) (a : Request x) (b k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Mask d) (f : Fin n → Mask d → ℂ),
    (∀ i, testLength L x a (T i) b ≤ k) ∧
    ∀ B ∈ (roots L x a).powerset, taylorCoef b (change L p x η a B) =
      ∑ i, f i (B ∩ T i)

theorem length_of_inspects (η : Ω L p x) (a : Request x) (b k : ℕ)
    (hi : Inspects L p x η a b k)
    (A : Mask d) (ha : A ∈ (roots L x a).powerset) (hn : difference L p x η a A b ≠ 0) :
    testLength L x a A b ≤ k := by
  obtain ⟨n,T,f,ht,hf⟩ := hi
  by_contra h
  apply hn
  unfold difference
  calc
    _ = ∑ B ∈ A.powerset, ∑ i, (-1 : ℂ)^(A.card-B.card) * f i (B ∩ T i) := by
      refine sum_congr rfl fun B hb => ?_
      rw [hf B (mem_powerset.mpr ((mem_powerset.mp hb).trans (mem_powerset.mp ha))),mul_sum]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun i _ =>
        vanish A (T i) (fun hs => h ((testLength_mono L x a b hs).trans (ht i))) (f i)

theorem changePrice_of_inspects (η : Ω L₀ p x) (a : Request x) (n j : ℕ)
    (C T : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ T) (hr : bitPrice L₀ ^ j * T * r₀ ≤ 1/2)
    (hi : ∀ b ≤ H p x, Inspects L₀ p x η a b (n+j*b))
    (hw : ∀ b ≤ H p x, ∀ B ∈ (roots L₀ x a).powerset,
      ‖taylorCoef b (change L₀ p x η a B)‖ ≤ C * T^b) :
    changePrice hd Q ε h p x η a ≤ bitPrice L₀ ^ n * C * 2 :=
  changePrice_le p x hd Q ε h η a n j C T hc ht hr
    (fun b hb => length_of_inspects L₀ p x η a b _ (hi b hb)) hw

end Masks
end CritFPTAS.CA1V2J.P25
end
