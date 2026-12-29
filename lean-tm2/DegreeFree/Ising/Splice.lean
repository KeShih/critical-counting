import DegreeFree.Ising.Cut

/-!
The two list updates in one scan. They only see the static slot and
earlier marks. A query is passed to both children with one more label.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
variable {E : Type}

def network (E : Type) : TurnNet E (Slot E) ℚ :=
  ⟨Prod.fst,Prod.fst,fun _ _ => 0, fun _ => 0⟩

def Bounded (t : E → ℚ) (d : ℕ) : Prop := ∀ e, |t e| ≤ 1 / (d:ℚ)

def coupling (t : E → ℚ) (e : E) : ℝ := t e

variable {t : E → ℚ} {d : ℕ}

theorem Bounded.real (ht : Bounded t d) (e : E) : |coupling t e| ≤ crit d e := by
  unfold crit coupling
  have h := (Rat.cast_le (K := ℝ)).mpr (ht e)
  push_cast at h
  exact h

theorem Bounded.mul (ht : Bounded t d) (hd : 0 < d) {u : ℚ} (hu : 0 ≤ u)
    (hu' : u ≤ d) (e : E) : |u * t e| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hu]
  refine (mul_le_mul hu' (ht e) (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℚ) ≠ 0)]

theorem Bounded.pass (ht : Bounded t d) (j : Fin d) (e : E) :
    |((d:ℚ)-j.val-1)*t e| ≤ 1 := by
  have hj : (j.val:ℚ)+1 ≤ d := by exact_mod_cast j.isLt
  exact ht.mul (Nat.zero_lt_of_lt j.isLt) (by linarith) (by linarith [Nat.cast_nonneg (α := ℚ) j.val]) e

theorem Bounded.take (ht : Bounded t d) (hd : 0 < d) (e : E) : |(d:ℚ)*t e| ≤ 1 :=
  ht.mul hd (Nat.cast_nonneg _) le_rfl e

variable [DecidableEq E]

def freeze (slot : Option (Slot E)) (S : Finset E) : Finset E :=
  match slot with
  | none => S
  | some b => insert b.1 S

def passUpdate (t : E → ℚ) (j : Fin d) (slot : Option (Slot E)) (x m : Mix (Slot E)) :
    Mix (Slot E) :=
  trim (network E) (match slot with
  | none => x
  | some b => cut (both b) true (opp b) (((d:ℚ)-j.val-1)*t b.1) x m)

def takeUpdate (t : E → ℚ) (d : ℕ) (a : Slot E) (P : Finset (Slot E))
    (slot : Option (Slot E)) (x m : Mix (Slot E)) : Mix (Slot E) :=
  trim (network E) (match slot with
  | none => blank
  | some b => put b true (mulR ((d:ℚ)*t b.1) (cut (P ∪ both b) false a 1 x m)))

variable {x m : Mix (Slot E)} {a : Slot E} {P : Finset (Slot E)}

theorem pass_prob (ht : Bounded t d) (j : Fin d) (slot : Option (Slot E)) (hx : IsProb x)
    (hm : IsProb m) : IsProb (passUpdate t j slot x m) := by
  apply trim_prob
  cases slot with
  | none => exact hx
  | some b => exact cut_prob _ _ _ (ht.pass j _) hx hm

theorem take_prob (ht : Bounded t d) (hd : 0 < d) (a : Slot E) (P : Finset (Slot E))
    (slot : Option (Slot E)) (hx : IsProb x) (hm : IsProb m) :
    IsProb (takeUpdate t d a P slot x m) := by
  apply trim_prob
  cases slot with
  | none => exact blank_prob
  | some b =>
    exact put_prob _ _ (isProb_mulR (ht.take hd _) (cut_prob _ _ _ (by norm_num) hx hm))

variable [Fintype E] {A : Finset E}

theorem pass_eval (ht : Bounded t d) (a : Slot E) (j : Fin d) (slot : Option (Slot E))
    (x : Mix (Slot E)) (hm : IsProb m) (A : Finset E) :
    mans (network E) (passUpdate t j slot x m) Aᶜ =
      (passRule A a slot (coupling t) ((d:ℝ)-j.val)).step
        (mans (network E) x (freeze slot Aᶜ)) (mans (network E) m Aᶜ) := by
  unfold passUpdate
  rw [trim_ans]
  cases slot with
  | none => exact (Rule.copy_step _ _ _).symm
  | some b =>
    have h (c : Slot E) (hc : c ∈ both b) : (network E).head c = b.1 :=
      mem_both.mp hc
    simp only [passRule,freeze]
    by_cases hb : b.1 ∈ A
    · rw [ite_eq_left hb,cut_active (network E) (T := insert b.1 Aᶜ) (by simp [both])
        (fun c hc => by rw [h c hc]; exact mem_insert_self _ _)
        (fun _ c hc => by rw [h c hc]; simp [hb])
        (fun c hc => by simp [network,mem_both.not.mp hc]) (ht.pass j _) hm]
      funext c
      simp [Mixture.project,Rule.step,Rule.price,Rule.base,coupling]
    · have hc : b.1 ∈ Aᶜ := mem_compl.mpr hb
      rw [ite_eq_right hb,insert_eq_of_mem hc,Rule.copy_step]
      exact cut_passive _ (fun c h' => by rw [h c h']; exact hc) (ht.pass j _) hm _ _

theorem take_eval (ht : Bounded t d) (hd : 0 < d) (ha : a ∈ P)
    (hf : ∀ c ∈ P, c.1 ∉ A) (slot : Option (Slot E)) (hx : IsProb x) (hm : IsProb m) :
    mans (network E) (takeUpdate t d a P slot x m) Aᶜ =
      (takeRule A a P slot (coupling t) d).step
        (mans (network E) x (freeze slot Aᶜ)) (mans (network E) m Aᶜ) := by
  unfold takeUpdate
  rw [trim_ans]
  cases slot with
  | none => rw [takeRule,Rule.empty_step]; exact blank_ans _ _
  | some b =>
    simp only [takeRule,freeze]
    by_cases hb : b.1 ∈ A
    · have hn : (network E).head b ∉ Aᶜ := by simpa [network] using hb
      have hi (c : Slot E) (hc : c ∈ P ∪ both b) : (network E).head c ∈ insert b.1 Aᶜ := by
        rcases mem_union.mp hc with h|h
        · exact mem_insert_of_mem (mem_compl.mpr (hf c h))
        · exact mem_insert.mpr (.inl (mem_both.mp h))
      have he (c : Slot E) (hc : c ∉ P ∪ both b) :
          (network E).head c ∈ insert b.1 Aᶜ ↔ (network E).head c ∈ Aᶜ := by
        have h : c.1 ≠ b.1 := fun hh => hc (mem_union_right _ (mem_both.mpr hh))
        simp [network,h]
      rw [ite_eq_left hb,put_miss _ hn,mans_mulR,
        cut_active (network E) (mem_union_left _ ha) hi (by simp) he (by norm_num) hm]
      funext c
      simp [Mixture.project,Rule.step,Rule.price,Rule.base,coupling]
      ring
    · have h : (network E).head b ∈ Aᶜ := mem_compl.mpr hb
      rw [ite_eq_right hb,Rule.stop_step,put_hit _ h _
        (isProb_mulR (ht.take hd _) (cut_prob _ _ _ (by norm_num) hx hm))]
      funext c
      simp [Pi.single_apply]

#print axioms pass_eval
#print axioms take_eval
end CriticalCounting.Threshold.Spin
