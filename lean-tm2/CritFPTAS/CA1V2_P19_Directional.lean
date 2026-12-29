import CritFPTAS.CA1V2_P15

/-!
# CA-1 v2, P19. Reduction to the directional slots

A row which cannot pay for its test out of its N3 weight has no marked
interior through the two tested frontiers. Compare it with the directional
row at the same pivot and slot, keeping all three changes and, for large
slabs, exactly the same proximity graph.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P19
open Finset AH ReadoutAsm CA2 ConcreteD ConcreteD4 SCLevels SCLevelsN1518 SCTransport
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d : ℕ}

open Classical in
def active {x : Instc d} (rp : D6.Rep x) (n o r : ℕ) (σ : x.V → Bool) :=
  (rowsL rp).filter fun i =>
    i.len = n ∧ i.off = o ∧ rp.short i = false ∧ ellC rp i σ ≤ r ∧ r < rp.F.R i

variable (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (w : Word d x.t)

/-- A gate whose booked weight cannot pay for one occurrence at radius r. -/
def deep (r : ℕ) (i : D6.Index d x.t) : Prop :=
  Real.exp (D0.coeff3 hd 1 * r) * (((d : ℝ) + 1) * D6.weight x w i (D6.placed x w i)) < 1

private theorem copies_le : (D0.copies d : ℝ) ≤ D0.coeff3 hd 1 := by
  have h : 1 ≤ ((d : ℝ) + 1) * (D0.comparison hd).choose :=
    one_le_mul_of_one_le_of_one_le (by simp) (D0.comparison hd).choose_spec.1
  unfold D0.coeff3
  dsimp only
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (h.trans (le_max_left _ _))).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

private theorem small_weight {r : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (he : Real.exp (D0.coeff3 hd 1 * r) * (((d : ℝ)+1) * W) < 1) :
    W < ((d : ℝ)⁻¹) ^ (2*r) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₁ : 2 * (d : ℝ) ≤ D0.coeff3 hd 1 := by
    apply le_trans _ (copies_le hd)
    exact_mod_cast (show 2*d ≤ D0.copies d by
      unfold D0.copies D0.roles
      nlinarith)
  have h₂ : (d:ℝ) ^ (2*r) ≤ Real.exp (D0.coeff3 hd 1 * r) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hd0,Real.exp_le_exp]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hd0])
      (Nat.cast_nonneg _)
  rw [inv_pow,← one_div,lt_div_iff₀ (by positivity),mul_comm]
  exact lt_of_le_of_lt (mul_le_mul h₂ (le_mul_of_one_le_left hW (by simp))
    hW (Real.exp_pos _).le) he

include hd in
private theorem depth {W : ℝ} {r : ℕ} (hp : 0 < W) (h : W < ((d : ℝ)⁻¹) ^ (2*r)) :
    2*r < rIdx d W := by
  by_contra! hh
  exact h.not_ge ((pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) hh).trans
      (SCCutsPre.inv_pow_rIdx_le hd hp))

variable (L : Plan d) (s : D6.Status x)

private def dir (i : D6.Index d x.t) : D6.Index d x.t :=
  match D6.physical x w i with
  | none => i
  | some a => if h : a.1 ≤ x.t then .inr (⟨a.1,by omega⟩,a.2) else i

include hd in
private theorem same_cut (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (i : D6.Index d x.t) (a : D6.Label d) (u : x.V)
    (hu : D4.slotRoot x w a.1 a.2 = some u) (hj : a.1 ≤ x.t)
    {r : ℕ} (hr : D6.weight x w i (some a) < ((d : ℝ)⁻¹) ^ (2*r))
    {j : ℕ} (hpos : 0 < j) (hle : j ≤ r+1) :
    truncCut (D6.cut x w i (some a)) j = truncCut (D6.tree x w a) j := by
  have he := (P15.chosen_adj x ht w hw a u hu hj).1
  have hT := P15.forward hd x _ _ he
  have ht' : D6.tree x w a = D6.forward x (D6.vertex x w a.1) u := by simp [D6.tree,hu]
  rw [← ht'] at hT
  have hi : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have hlt := lt_of_lt_of_le hr (pow_le_one₀ (by positivity) hi)
  cases i with
  | inr => simp only [D6.cut,if_neg hlt.ne]
  | inl p =>
    have hval : 0 < D6.weight x w (.inl p) (some a) := by
      simp only [D6.weight,hu]
      exact lt_min zero_lt_one (add_pos_of_pos_of_nonneg
        (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u) (D6.markSum_nonneg _ _ _ _))
    have hR := depth hd hval hr
    simp only [D6.cut,if_neg hlt.ne]
    refine P15.early_cut (by omega) hT.cut hT.bal hpos (by omega) ?_
    intro γ hγ hγj hm
    obtain ⟨δ,hδ,heq⟩ := mem_image.mp hm
    obtain ⟨hδ,hcnt⟩ := mem_filter.mp hδ
    cases hT.cut.inj hδ hγ heq
    apply hr.not_ge
    simp only [D6.weight,hu]
    refine le_min (pow_le_one₀ (by positivity) hi) ?_
    apply le_add_of_nonneg_of_le (V0c_nonneg x.P.GS hd x.P.GS_degree_le u)
    unfold D6.markSum
    exact (pow_le_pow_of_le_one (by positivity) hi (by omega : 2*γ.length ≤ 2*r)).trans
      ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hcnt)).trans
        (single_le_sum (f := fun b => (D6.comparisons x w (.inl p) a b : ℝ) *
          ((d:ℝ)⁻¹)^(2*b.length)) (fun _ _ => by positivity) hγ))

private theorem same_test (i i' : D6.Index d x.t) (a : D6.Label d)
    (ha : D6.physical x w i = some a) (ha' : D6.physical x w i' = some a)
    (σ : x.V → Bool) (l : ℕ)
    (h₁ : truncCut (D6.cut x w i (some a)) l = truncCut (D6.cut x w i' (some a)) l)
    (h₂ : truncCut (D6.cut x w i (some a)) (l+1) = truncCut (D6.cut x w i' (some a)) (l+1)) :
    D6.testAt x w hd (D6.physical x w) s i σ l ↔
      D6.testAt x w hd (D6.physical x w) s i' σ l := by
  simp only [D6.testAt,ha,ha']
  split <;> [skip; rfl]
  apply exists_congr
  intro k
  fin_cases k <;> simp [rowS,chg3,treeP,treeU,LvRows.apre,D6.frame,ha,ha',h₁,h₂]

local notation "rp" => D6.actual x w L s

private theorem direction (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {i : D6.Index d x.t} {n o r : ℕ} {σ : x.V → Bool}
    (hi : i ∈ active (x := x) (rp) n o r σ) (hdeep : deep hd x w r i) :
    dir x w i ∈ (active (x := x) (rp) 0 0 r σ).filter (deep hd x w r) ∧
      (dir x w i).st = i.st + i.off := by
  obtain ⟨hi,_,_,_,hell,hR⟩ := mem_filter.mp hi
  obtain ⟨hv,hs⟩ := mem_filter.mp hi
  have hn : D6.weight x w i (D6.physical x w i) ≠ 1 := of_decide_eq_false hs
  have heq : D6.physical x w i = D6.book x w i := by
    cases he : D6.physical x w i with
    | none => exact (hn (by rw [he]; rfl)).elim
    | some a => exact he.symm.trans (D6.book_eq x w i a he hn)
  rw [heq] at hn
  obtain ⟨a,u,ha,hu,hj⟩ := P15.chosen_slot x w i hn
  let j : D6.Index d x.t := .inr (⟨a.1,Nat.lt_succ_of_le hj⟩,a.2)
  have hj' : D6.physical x w j = some a := rfl
  rw [show dir x w i = j by simp [dir,heq,ha,dif_pos hj,j]]
  have hpos := P15.book_pos x w s L i (mem_filter.mpr ⟨hv,decide_eq_false hn⟩)
  change ((D6.book x w i).map Prod.fst).getD i.st = _ at hpos
  rw [ha] at hpos
  refine ⟨?_,hpos⟩
  have hwj : D6.weight x w j (D6.physical x w j) = D6.originalWeight x u := by
    rw [hj']
    simp only [D6.weight,hu,j]
  have hle : D6.originalWeight x u ≤ D6.weight x w i (some a) := by
    cases i with
    | inr => simp only [D6.weight,hu]; exact le_rfl
    | inl p =>
      simp only [D6.weight,hu]
      exact le_min (min_le_left _ _) (le_add_of_nonneg_right (D6.markSum_nonneg _ _ _ _))
  have hnni := P15.weight_nn hd x w i (some a)
  unfold deep at hdeep
  rw [← D6.book_weight,ha] at hdeep
  have hwi := small_weight hd hnni hdeep
  have hwj' := hle.trans_lt hwi
  have hjne : D6.weight x w j (D6.physical x w j) ≠ 1 := by
    rw [hwj]
    exact (lt_of_lt_of_le hwj' (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))))).ne
  have hr : r < (D6.frame x w (D6.physical x w) s).R j := by
    change r < rIdx d (D6.weight x w j (D6.physical x w j))
    rw [hwj]
    have := depth hd (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u) hwj'
    exact lt_of_le_of_lt (by omega : r ≤ 2*r) this
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,trivial⟩,
    decide_eq_false hjne⟩,rfl,rfl,rfl,?_,hr⟩,?_⟩
  · obtain ⟨l,hN,hl,htest⟩ := (D6.gate_iff x w hd L (D6.physical x w) s i σ hR).mp hell
    have hmin : 1 ≤ D0.firstTest hd := (D0.depthBound hd).choose_spec.1.trans (le_max_left _ _)
    have hcut {b : ℕ} (hb : 0 < b) (hb' : b ≤ r+1) :
        truncCut (D6.cut x w i (some a)) b = truncCut (D6.cut x w j (some a)) b := by
      refine (same_cut hd x w ht hw i a u hu hj hwi hb hb').trans ?_
      rw [hj'] at hjne
      simp only [D6.cut,if_neg hjne,j]
    exact (D6.gate_iff x w hd L (D6.physical x w) s j σ hr).mpr
      ⟨l,hN,hl,(same_test hd x w s i j a (heq.trans ha) hj' σ l
        (hcut (by omega) (by omega)) (hcut (by omega) (by omega))).mp htest⟩
  · unfold deep
    have he : D6.placed x w j = D6.physical x w j := rfl
    rw [he,hwj]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle (by positivity)) (Real.exp_pos _).le) hdeep

theorem cardinal (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (n o r : ℕ) (σ : x.V → Bool) :
    ((active (x := x) (rp) n o r σ).filter (deep hd x w r)).card ≤
      ((active (x := x) (rp) 0 0 r σ).filter (deep hd x w r)).card * (D0.roles d + d) := by
  let S := (active (x := x) (rp) 0 0 r σ).filter (deep hd x w r)
  let U := (univ : Finset (Fin (D0.roles d) ⊕ Fin d))
  have hU : U.card = D0.roles d + d := by simp [U]
  rw [← hU,← card_product]
  apply card_le_card_of_injOn (fun i => (dir x w i,P15.role i))
  · intro i hi
    obtain ⟨hi,hdp⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨(direction hd x w L s ht hw hi hdp).1,mem_univ _⟩
  · intro i hi j hj he
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    obtain ⟨hj,hdj⟩ := mem_filter.mp hj
    have h₁ := (direction hd x w L s ht hw hi hdi).2
    have h₂ := (direction hd x w L s ht hw hj hdj).2
    rw [(Prod.mk.inj he).1,h₂] at h₁
    obtain ⟨_,hi₁,hi₂,_⟩ := mem_filter.mp hi
    obtain ⟨_,hj₁,hj₂,_⟩ := mem_filter.mp hj
    exact P15.role_inj i j (by omega) (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm) (Prod.mk.inj he).2

/-- The only stochastic estimate needed after charging N3 is the one
for the original, unmarked slots in the layer of length and offset zero. -/
def DirectionalBound (q : D6.Rep x) : Prop :=
  ∀ ν : (x.V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC x.P.GS d σ = 0 → ν σ = 0) → ∀ r, D0.firstTest hd ≤ r →
    ∑ σ, ν σ * (((active (x := x) q 0 0 r σ).filter (deep hd x w r)).card : ℝ) ≤
      D0.perLevel hd * Real.exp (D0.perLevel hd * r) *
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (SCCutsPre.muC x.P.GS d))

def DeepBound (q : D6.Rep x) : Prop :=
  ∀ ν : (x.V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC x.P.GS d σ = 0 → ν σ = 0) → ∀ (n o r : ℕ), D0.firstTest hd ≤ r →
    ∑ σ, ν σ * (((active (x := x) q n o r σ).filter (deep hd x w r)).card : ℝ) ≤
      D0.perLevel hd * Real.exp ((D0.perLevel hd + D0.coeff3 hd 1) * r) *
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (SCCutsPre.muC x.P.GS d))

/-- The factor for roles is paid by the part of the exponential
already reserved for the deterministic estimate. -/
theorem deep_of_directional (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hdir : DirectionalBound hd x w (rp)) : DeepBound hd x w (rp) := by
  intro ν hn hv ha n o r hN
  have h1 : 1 ≤ r := ((D0.depthBound hd).choose_spec.1.trans (le_max_left _ _)).trans hN
  have hC : ((D0.roles d + d : ℕ) : ℝ) ≤ Real.exp (D0.coeff3 hd 1 * r) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply le_trans _ (le_mul_of_one_le_right (D0.coeff3_nonneg hd 1) (Nat.one_le_cast.mpr h1))
    apply le_trans _ (copies_le hd)
    exact Nat.cast_le.mpr (by unfold D0.copies; nlinarith)
  have hsum := mul_le_mul_of_nonneg_right (hdir ν hn hv ha r hN)
    (Real.exp_pos (D0.coeff3 hd 1 * r)).le
  rw [sum_mul] at hsum
  refine le_trans ?_ (hsum.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro σ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hn σ)
    apply (Nat.cast_le.mpr (cardinal hd x w L s ht hw n o r σ)).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
  · rw [add_mul, Real.exp_add]
    ring

namespace Slots
local notation "A" => D6.auxiliary x w L s

/-- At every window keep the pivot but use its directional cut.
Only the directional rows themselves are tested. -/
private def slot : D6.Index d x.t → D6.Index d x.t
  | .inr z => .inr z
  | .inl z =>
    match D6.book x w (.inl z) with
    | none => .inl z
    | some a => if h : a.1 ≤ x.t then .inr (⟨a.1,by omega⟩,a.2) else .inl z

private def padded : D6.Rep x where
  F := { pos := fun i => (A).F.pos (slot x w i)
         T := fun i => (A).F.T (slot x w i)
         W := fun i => (A).F.W (slot x w i)
         y := fun i => (A).F.y (slot x w i)
         pm := fun i => (A).F.pm (slot x w i) }
  ell := (A).ell
  short := fun i => match i with | .inl _ => true | .inr _ => false
  stat := fun i => decide (1 ≤ ((d : ℝ) + 1) * (A).F.W i)

local notation "B" => padded x w L s

private theorem live {i : D6.Index d x.t} (hi : i ∈ rowsL (B)) :
    i ∈ rowsL (A) ∧ (slot x w i).len = 0 ∧
    (slot x w i) ∈ rowsL (A) ∧ (A).F.pos (slot x w i) = (A).F.pos i ∧
    (A).F.W (slot x w i) ≤ (A).F.W i ∧ ((d : ℝ)+1) * (A).F.W (slot x w i) < 1 := by
  obtain ⟨hv,hf⟩ := mem_filter.mp hi
  have hlt : ((d : ℝ)+1) * (A).F.W i < 1 := lt_of_not_ge (of_decide_eq_false hf)
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := by
    change (A).F.W i ≠ 1
    exact fun he => hlt.not_ge (by rw [he]; simp)
  have hi' := show i ∈ rowsL (A) from mem_filter.mpr ⟨hv,decide_eq_false hn⟩
  refine ⟨hi',?_⟩
  cases i with
  | inr z => exact ⟨rfl,hi',rfl,le_rfl,hlt⟩
  | inl z =>
    obtain ⟨a,u,ha,hu,hj⟩ := P15.chosen_slot x w _ hn
    let j : D6.Index d x.t := .inr (⟨a.1,Nat.lt_succ_of_le hj⟩,a.2)
    rw [show slot x w (.inl z) = j by simp [slot,ha,hj,j]]
    have hle : (A).F.W j ≤ (A).F.W (.inl z) := by
      change D6.weight x w j (some a) ≤ D6.weight x w (.inl z) (D6.book x w (.inl z))
      rw [ha]
      simp only [j,D6.weight,hu]
      exact le_min (min_le_left _ _) (le_add_of_nonneg_right (D6.markSum_nonneg _ _ _ _))
    have hj' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (d:ℝ)+1)) hlt
    have hne : (A).F.W j ≠ 1 := fun he => hj'.not_ge (by rw [he]; simp)
    refine ⟨rfl,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,trivial⟩,decide_eq_false hne⟩,
      ?_,hle,hj'⟩
    change a.1 = ((D6.book x w (.inl z)).map Prod.fst).getD _
    rw [ha]
    rfl

private theorem records (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) (B) := by
  have hr := P15.record hd x ht w hw L s
  dsimp only [RowRecAt,D0.rawRows] at hr ⊢
  intro n o
  let J := winLongRows (B) n o
  let J₀ := winLongRows (A) n o
  have hJ (i : D6.Index d x.t) (hi : i ∈ J) :
      i ∈ J₀ ∧ (B).F.R i = (A).F.R i ∧
        ∀ l k σ, rowS x.P.GS (bbOf x.P w) (B).F l (i,k) σ =
          rowS x.P.GS (bbOf x.P w) (A).F l (i,k) σ := by
    obtain ⟨hi,hn,ho,hs⟩ := mem_filter.mp hi
    cases i with
    | inl => cases (show true = false from hs)
    | inr => exact ⟨mem_filter.mpr ⟨(live x w L s hi).1,hn,ho,rfl⟩,rfl,fun _ _ _ => rfl⟩
  let f (i : {i // i ∈ J}) : {i // i ∈ J₀} := ⟨i.1,(hJ i i.2).1⟩
  have cap (i : {i // i ∈ J}) : (B).F.R i = (A).F.R (f i) := (hJ i i.2).2.1
  have ell (i : {i // i ∈ J}) (σ) : ellC (B) i σ = ellC (A) (f i) σ := by
    unfold ellC
    rw [cap i]
    rfl
  let g (l : ℕ) (y : {y : {i // i ∈ J} × Fin 3 // l < (B).F.R y.1.1}) :
      {z : {i // i ∈ J₀} × Fin 3 // l < (A).F.R z.1.1} :=
    ⟨(f y.1.1,y.1.2),y.2.trans_eq (cap _)⟩
  obtain ⟨Λ,ft,de,Ls,lab,hok,hlo,heq,hr,hu,hm⟩ := hr n o
  let _ := de
  refine ⟨Λ,ft,de,Ls,fun l y => lab l (g l y),hok,?_,?_,?_,?_,?_⟩
  · intro i hi σ r hmin hR
    exact (hlo i (hJ i hi).1 σ r hmin (hR.trans_eq (hJ i hi).2.1)).trans_eq
      (ell ⟨i,hi⟩ σ).symm
  · intro l hl y hR σ
    exact ((hJ y.1 y.1.2).2.2 _ _ _).trans (heq l hl (f y.1,y.2) (hR.trans_eq (cap _)) σ)
  · intro r hN σ i hR he
    exact hr r hN σ (f i) (hR.trans_eq (cap _)) ((ell i σ).symm.trans_le he)
  · intro r hN σ y hR he
    exact hu r hN σ (f y.1,y.2) (hR.trans_eq (cap _)) (he.trans_eq (ell y.1 σ))
  · intro l hl α
    apply le_trans _ (hm l hl α)
    apply card_le_card_of_injOn (g l)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro y _ z _ h
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun a => a.val.1.val) h))
        (congrArg (fun a => a.val.2) h))

/-- Use the directional rows for the whole comparison. The weight
of the replacement can only decrease, and the pivot stays fixed. -/
private theorem rep (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hf : ∀ i ∈ rowsL (A), i.len = 0 → ((d : ℝ) + 1) * (A).F.W i < 1 →
      P15.Fits hd x w (A) D0.initialCap i) :
    RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w (B) := by
  have hc := P15.certified_rows hd x ht w hw L s D0.initialCap
  have hfit (i : D6.Index d x.t) (hi : i ∈ rowsL (B)) :
      P15.Fits hd x w (A) D0.initialCap (slot x w i) := by
    obtain ⟨_,hn,hj,_,_,hlt⟩ := live x w L s hi
    exact hf _ hj hn hlt
  have hsub : rowsL (B) ⊆ rowsL (A) := fun _ hi => (live x w L s hi).1
  refine ⟨?_,fun _ _ => rfl,?_,?_,?_,fun i hi => (hfit i hi).2⟩
  · intro i hi
    have ho := (hfit i hi).1
    exact ⟨ho.pos_le,ho.adj,ho.fwd,ho.wlo,ho.whi,ho.adm,ho.ymem,ho.ylen⟩
  · intro n o j
    refine le_trans ?_ (hc.2.2.1 n o j)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) ?_)
    · apply sum_le_sum
      intro i hi
      have he : (B).F.pos i = (A).F.pos i := (live x w L s (mem_filter.mp hi).1).2.2.2.1
      rw [he]
    · intro i _ _
      unfold Probe3LEVELS.ind
      split <;> norm_num
  · intro η hη n o
    refine le_trans ?_ (hc.2.2.2.1 η hη n o)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) ?_)
    · exact sum_le_sum fun i hi => (live x w L s (mem_filter.mp hi).1).2.2.2.2.1
    · exact fun i _ _ => P15.weight_nn hd x w i (D6.book x w i)
  · intro η hη n o
    let S := (rowsV d x.t 1 (D0.roles d)).filter
      (fun i => (B).stat i = true ∧ i.len = n ∧ i.off = o)
    have hsub' : S ⊆ P15.layer d x.t n o := by
      intro i hi
      obtain ⟨hv,_,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hv,hh⟩
    apply le_trans _ (P15.scaled_layer_price hd x ht w hw η hη n o)
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub'
      (fun i _ _ => mul_nonneg (by positivity) (P15.weight_nn hd x w i _)))
    change (S.card : ℝ) ≤ _
    rw [← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [← D6.book_weight]
    exact of_decide_eq_true (mem_filter.mp hi).2.1

/-- The initial cut is unmarked and therefore uses the original P1
constant. Only the completion at the cap uses the enlarged prices. -/
theorem fits_of_prices (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hc : P15.Certs.finishC hd (P15.Certs.promC hd) ≤ (D0.rawRows hd D0.initialCap).C₂)
    (hk : P15.Certs.finishK hd (P15.Certs.promC hd) ≤ (D0.rawRows hd D0.initialCap).K₂)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (A)) (hl : i.len = 0) :
    P15.Fits hd x w (A) D0.initialCap i := by
  have ha : (SCCutsPre.p1 hd).choose ≤ (D0.rawRows hd D0.initialCap).Cadm := by
    simp only [D0.rawRows]
    omega
  have hr := (P15.row_of_mass hd x ht w hw L s i hi (fun hp => by omega)).1
  have hnn := (V0c_nonneg x.P.GS hd x.P.GS_degree_le _).trans hr.wlo
  have he := P15.rows_at_prices hd x le_rfl hc hk ht w hw L s D0.initialCap
  refine ⟨⟨hr.pos_le,hr.adj,hr.fwd,hr.wlo,hr.whi,?_,hr.ymem,hr.ylen⟩,he.2.2.2.2.2 i hi⟩
  exact ⟨hr.adm.cut,hr.adm.geod,hr.adm.bal,
    SCCutsPre.depthLe_mono hr.adm.depth (Nat.add_le_add_left ha _),
    hr.adm.mass.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hnn)⟩

theorem directional_of_fits (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hf : ∀ i ∈ rowsL (A), i.len = 0 → ((d : ℝ) + 1) * (A).F.W i < 1 →
      P15.Fits hd x w (A) D0.initialCap i) :
    DirectionalBound hd x w (rp) := by
  have hrep := rep hd x w L s ht hw hf
  have hrec := records hd x w L s ht hw
  have hbound : PerLevelN18 x.P (D0.perLevel hd) w (B) :=
    ((D0.joint hd).choose_spec.choose_spec.2.2 x.P w hw _ hrep hrec).2
  intro ν hn hv ha r _
  apply le_trans _ (hbound ν hn hv ha 0 0 r)
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (hn σ)
  intro i hi
  obtain ⟨hi,hdeep⟩ := mem_filter.mp hi
  obtain ⟨hi,hl,ho,hs,he,hr⟩ := mem_filter.mp hi
  have hv' := (mem_filter.mp hi).1
  cases i with
  | inl z =>
    have h1 := (mem_filter.mp hv').2
    simp only [Idx13.valid,Idx13.len] at hl h1
    omega
  | inr z =>
    have hle : ((d : ℝ) + 1) * (A).F.W (.inr z) < 1 := by
      apply lt_of_le_of_lt _ hdeep
      exact le_mul_of_one_le_left
        (mul_nonneg (by positivity) (P15.weight_nn hd x w (.inr z) (D6.book x w (.inr z))))
        (Real.one_le_exp_iff.mpr (mul_nonneg (D0.coeff3_nonneg hd 1) (Nat.cast_nonneg _)))
    rw [mem_filter]
    exact ⟨mem_filter.mpr ⟨hv',decide_eq_false hle.not_ge⟩,hl,ho,rfl,he,hr⟩

end Slots
end CritFPTAS.CA1V2J.P19
end
