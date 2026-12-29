import CritFPTAS.CA1V2_P16K3_ArrowSpineG5
import CritFPTAS.GeomG37Defs

/-!
# Two orientations at the repeated vertex of an ordered spine

Remove one arrow at the marked vertex, either summing the whole remaining
chain or retaining the other incident arrow. The direction of the retained
arrow can be chosen to keep the longer leg in the matrix case.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom CritFPTAS.GeomG37
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096
variable {k n : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

def interval (r : Fin (k+1)) (h : k = r.val+n+1) : Fin (n+2) ↪ Fin (k+1) where
  toFun i := ⟨r.val+i.val,by omega⟩
  inj' := by
    intro i j hej
    have : r.val+i.val = r.val+j.val := congrArg Fin.val hej
    exact Fin.ext (by omega)

theorem interval_spec (r : Fin (k+1)) (h : k = r.val+n+1) :
    interval r h 0 = r ∧ interval r h (Fin.last (n+1)) = Fin.last k ∧
    univ.map (interval r h) = cycle r ∧
    ∀ i, step r (interval r h i) = interval r h (finRotate (n+2) i) := by
  have h0 : interval r h 0 = r := Fin.ext rfl
  have hl : interval r h (Fin.last (n+1)) = Fin.last k := by
    ext
    change r.val + (n+1) = k
    omega
  refine ⟨h0,hl,?_,?_⟩
  · ext i
    simp only [mem_map,cycle,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact Nat.le_add_right _ _
    · intro hi
      refine ⟨⟨i.val - r.val,by omega⟩,Fin.ext ?_⟩
      change r.val + (i.val - r.val) = i.val
      omega
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last,h0,hl]
      simp [step]
    · rw [finRotate_apply,Fin.coeSucc_eq_succ,step,dif_pos
        (show (interval r h j.castSucc).val < k by change r.val + j.val < k; omega)]
      exact Fin.ext (by change r.val+j.val+1 = r.val+(j.val+1); omega)

theorem interval_products (r : Fin (k+1)) (h : k = r.val+n+1) (f : Fin (k+1) → ℝ) :
    (∏ i ∈ univ.filter (fun i : Fin (n+2) => 1 ≤ i.val), f (interval r h i)) =
        (∏ j ∈ (cycle r).erase r, f j) ∧
    (∏ i ∈ univ.filter (fun i : Fin (n+2) => i.val ≤ n),
        f (interval r h (finRotate (n+2) i))) = ∏ j ∈ (cycle r).erase r, f j := by
  have hz : (0 : Fin (n+2)).val = 0 := rfl
  have hl : (Fin.last (n+1)).val = n+1 := rfl
  let S := univ.filter (fun i : Fin (n+2) => 1 ≤ i.val)
  have he : S.map (interval r h) = (cycle r).erase r := by
    obtain ⟨h0,-,hm,-⟩ := interval_spec r h
    rw [← hm]
    ext j
    simp only [S,mem_filter,mem_map,mem_erase,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨fun hh => (show i ≠ 0 by omega) ((interval r h).injective (hh.trans h0.symm)),i,rfl⟩
    · rintro ⟨hne,i,rfl⟩
      have : i ≠ 0 := fun e => hne ((congrArg (interval r h) e).trans h0)
      exact ⟨i,by omega,rfl⟩
  have hf := prod_map S (interval r h) f
  rw [he] at hf
  refine ⟨hf.symm,?_⟩
  rw [hf]
  apply prod_bij (fun i _ => finRotate (n+2) i)
  · intro i hi
    have hii := (mem_filter.mp hi).2
    have hk : i ≠ Fin.last (n+1) := by omega
    have hne : finRotate (n+2) i ≠ 0 := fun e =>
      hk ((finRotate (n+2)).injective (e.trans finRotate_last.symm))
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · exact fun i _ j _ he => (finRotate _).injective he
  · intro j hj
    have hj0 := (mem_filter.mp hj).2
    obtain ⟨i,rfl⟩ := (finRotate (n+2)).surjective j
    have hne : i ≠ Fin.last (n+1) := by
      intro hh
      rw [hh,finRotate_last] at hj0
      omega
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  · exact fun _ _ => rfl

def outTest (D : Diagram (Fin (k+1)) Λ) (r : Fin (k+1)) (x : Λ) :=
  ∑ y, D.A r x y * D.μ (D.π r) y

def inTest (D : Diagram (Fin (k+1)) Λ) (x : Λ) :=
  ∑ y, D.μ (Fin.last k) y * D.A (Fin.last k) y x

theorem cuts
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r) (hr : r ≠ Fin.last k)
    (a b : Fin (k+1) → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (haC : ∀ i ∈ cycle r, a i ≤ C) (hbC : ∀ i ∈ cycle r, b i ≤ C)
    (ha : ∀ i ∈ cycle r, D.FwdBd i (a i))
    (hb : ∀ i ∈ cycle r, ∀ x, outTest D i x ≤ b (D.π i))
    (hs : ∀ i ∈ cycle r, ∀ x y, D.A i x y ≤ C)
    (x : Λ) :
    (D.pin r x).massOn ℓ₀ (cycle r) ≤ C * (∏ i ∈ (cycle r).erase r, a i) ∧
    (D.pin r x).massOn ℓ₀ (cycle r) ≤ C * (∏ i ∈ (cycle r).erase r, b i) ∧
    (D.pin r x).massOn ℓ₀ (cycle r) ≤ C^(k+2) * outTest D r x ∧
    (D.pin r x).massOn ℓ₀ (cycle r) ≤ C^(k+2) * inTest D x := by
  let n := k - r.val - 1
  have hn : k = r.val + n + 1 := by
    have hlast : (Fin.last k).val = k := rfl
    unfold n; omega
  let c := interval r hn
  obtain ⟨h0,hl,hm,hc⟩ := interval_spec r hn
  have hc' (i) : D.π (c i) = c (finRotate (n+2) i) := by rw [hπ]; exact hc i
  have hm' (i) : c i ∈ cycle r := by
    rw [← hm]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let μ := fun i => D.μ (c i)
  let A := fun i => D.A (c i)
  have hμ (i y) : 0 ≤ μ i y := hD.1 (c i) y
  have hA (i y z) : 0 ≤ A i y z := hD.2 (c i) y z
  have hf (i y) : ∑ z, μ i z * A i z y ≤ a (c i) := ha _ (hm' i) y
  have hg (i y) : ∑ z, A i y z * μ (finRotate (n+2) i) z ≤ b (c (finRotate (n+2) i)) := by
    have hh := hb _ (hm' i) y
    unfold outTest at hh
    rw [hc'] at hh
    exact hh
  have hp := pin_massOn_cycle_eq D ℓ₀ c hc' x
  change c 0 = r at h0
  change c (Fin.last (n+1)) = Fin.last k at hl
  change univ.map c = cycle r at hm
  rw [h0,hm] at hp
  rw [hp]
  refine ⟨?_,?_,?_⟩
  · have hh := cycFix_bwd μ A hμ hA x (fun i => a (c i)) (fun i _ => hf i)
      (fun i _ => hs _ (hm' i) x)
    rw [← (interval_products r hn a).1]
    exact hh
  · have hh := cycFix_fwd μ A hμ hA x (fun i => b (c (finRotate (n+2) i)))
      (fun i _ => hg i) (fun i _ y => hs _ (hm' i) y x)
    rw [← (interval_products r hn b).2,mul_comm C]
    exact hh
  let T := univ.filter (fun i : Fin (n+2) => 1 ≤ i.val ∧ i.val ≤ n)
  have hcC : C * (∏ _ ∈ T, C) ≤ C^(k+2) := by
    rw [prod_const,mul_comm,← pow_succ]
    have ht : T.card ≤ n+2 := by simpa only [Fintype.card_fin] using card_le_univ T
    exact pow_le_pow_right₀ hC (by omega)
  constructor
  · have hh := cyc_pin_le_out μ A hμ hA x (zero_le_one.trans hC) (fun _ => C)
      (fun i _ _ y => (hg i y).trans (hbC _ (hm' _)))
      (fun y => hs _ (hm' _) y x)
    have he : outTest D r x = ∑ y, A 0 x y * μ (finRotate (n+2) 0) y := by
      have hh' := hc' 0
      rw [h0] at hh'
      unfold outTest μ A
      rw [hh',h0]
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hcC (sum_nonneg fun y _ =>
      mul_nonneg (hA _ _ _) (hμ _ _)))
  · have hh := cyc_pin_le_in μ A hμ hA x (zero_le_one.trans hC) (fun _ => C)
      (fun i _ _ y => (hf i y).trans (haC _ (hm' i))) (hs _ (hm' _) x)
    have he : inTest D x = ∑ y, μ (Fin.last (n+1)) y * A (Fin.last (n+1)) y x := by
      unfold inTest μ A
      rw [hl]
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hcC (sum_nonneg fun y _ =>
      mul_nonneg (hμ _ _) (hA _ _ _)))

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
