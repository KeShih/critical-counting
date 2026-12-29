import CritFPTAS.CA1V2_P16K3_ArrowSpineG5

/-! The virtual forecast loop needs only a square integral of the root
observable. Keep it in the loop kernel, so its square integral is taken
with respect to the same measure used for the incoming arrow. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

theorem along_chain (F : Fin (k+1) → ℝ) (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hF : ∀ i : Fin k, F i.castSucc ≤ a i * F i.succ) :
    F 0 ≤ (∏ i, a i) * F (Fin.last k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have tail := ih (fun j => F j.succ) (fun i => a i.succ) (fun i => ha i.succ)
      (fun i => by simpa only [Fin.succ_castSucc] using hF i.succ)
    rw [Fin.prod_univ_succ,mul_assoc]
    rw [Fin.succ_last] at tail
    exact (hF 0).trans (mul_le_mul_of_nonneg_left tail (ha 0))

theorem g5_fore {γ L Cf Cb Cpiv Z : ℝ} (hCf : 0 ≤ Cf) (hCb : 0 ≤ Cb)
    (hCpiv : 0 ≤ Cpiv)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (hπ : D.π = step (Fin.last k)) (piv : Λ → J) (m : Fin k → ℝ)
    (hfwd : ∀ i : Fin k, D.FwdBd i.castSucc (Cf * dneg L (γ * m i)))
    (hbwd : ∀ i : Fin k, ∀ y, ∑ ℓ, D.A i.castSucc y ℓ * D.μ i.succ ℓ ≤ Cb)
    (hfore : ∑ ℓ, D.μ (Fin.last k) ℓ * (D.A (Fin.last k) ℓ ℓ) ^ 2 ≤ Z)
    (hpiv : ∀ j, ∑ x ∈ univ.filter (fun x => piv x = j), D.μ 0 x ≤ Cpiv) :
    ∑ j, (∑ ℓ ∈ univ.filter (fun ℓ => piv ℓ = j),
        D.μ 0 ℓ * (D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      Cpiv * ((Cf * Cb) ^ k * dneg L (γ * ∑ i, m i) * Z) := by
  let T := fun i : Fin (k+1) => univ.filter (fun j => i ≤ j)
  let F := fun i : Fin (k+1) => ∑ x, D.μ i x * ((D.pin i x).massOn ℓ₀ (T i)) ^ 2
  have hT (i) : D.Closed (T i) := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hπ]
    unfold step
    split <;> simp only [Fin.le_def,Fin.val_last] <;> omega
  have h0 : T 0 = univ := by ext i; simp [T]
  have hlast : T (Fin.last k) = {Fin.last k} := by
    ext i
    simp only [T,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => le_antisymm (Fin.le_last _) h,fun h => h.ge⟩
  have hπlast : D.π (Fin.last k) = Fin.last k := by simp [hπ,step]
  have hend : F (Fin.last k) ≤ Z := by
    simpa only [F,hlast,pin_massOn_loop D ℓ₀ hπlast] using hfore
  let a := fun i => (Cf * Cb) * dneg L (γ * m i)
  have ha (i) : 0 ≤ a i := mul_nonneg (mul_nonneg hCf hCb) (dneg_pos _ _).le
  have hh (i : Fin k) : F i.castSucc ≤ a i * F i.succ := by
    have hs : D.π i.castSucc = i.succ := by rw [hπ,step,dif_pos (show i.castSucc.val < k from i.isLt)]; rfl
    have he : insert i.castSucc (T i.succ) = T i.castSucc := by
      ext j
      simp only [T,mem_insert,mem_filter,mem_univ,true_and,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have ha' : i.castSucc ∉ T i.succ := by
      intro hi
      have h : i.val+1 ≤ i.val := (mem_filter.mp hi).2
      omega
    have hb : D.π i.castSucc ∈ T i.succ := by rw [hs]; exact mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have h := g5_step D hD ℓ₀ (hT i.succ) ha' hb (hfwd i)
      (b := Cb) (by rw [hs]; exact hbwd i)
    rw [he,hs,mul_right_comm Cf] at h
    exact h
  have hbound := (along_chain F a ha hh).trans
    (mul_le_mul_of_nonneg_left hend (prod_nonneg fun i _ => ha i))
  have hprod : (∏ i, a i) = (Cf * Cb) ^ k * dneg L (γ * ∑ i, m i) := by
    unfold a
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_dneg,← mul_sum]
  rw [hprod] at hbound
  refine (g5_pivot (D.μ 0) (fun x => (D.pin 0 x).massOn ℓ₀ univ) (hD.1 0)
    piv hCpiv hpiv).trans (mul_le_mul_of_nonneg_left ?_ hCpiv)
  simpa only [F,h0] using hbound

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
