import DegreeFree.Ising.Mixture
import DegreeFree.Ising.Rule

/-!
Splice a list by cutting at the first *coordinate* to be projected away.
Every removed coordinate is forced by the child query. For a pass, retain
the cut item itself as a test for a previously frozen edge. For a take
an initial item handles that test separately.
-/

namespace CriticalCounting.Threshold.Spin.Mixture
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {V D : Type} [DecidableEq D]

def signedRate (σ : Bool) (s : ℚ) := if σ then -s else s

theorem cast_rate (σ : Bool) (s : ℚ) :
    (signedRate σ s : ℝ) = -((s:ℝ) * sgn σ) := by
  cases σ <;> simp [signedRate]

theorem abs_rate (σ : Bool) (s : ℚ) : |signedRate σ s| = |s| := by
  cases σ <;> simp [signedRate]

def retryMix (a b : D) (σ : Bool) (s : ℚ) (m : Mix D) : Mix D :=
  if b = a then mulR (signedRate σ s) m else blank

def cutOne (C : Finset D) (keep : Bool) (a : D) (s : ℚ) (m : Mix D) : SList D → Mix D
  | [] => blank
  | (b,σ) :: l =>
    if b ∈ C then
      let t := retryMix a b σ s m
      if keep then put b σ t else t
    else put b σ (cutOne C keep a s m l)

def cut (C : Finset D) (keep : Bool) (a : D) (s : ℚ) (x m : Mix D) : Mix D :=
  bind x (cutOne C keep a s m)

variable {C : Finset D} {keep : Bool} {a : D} {s : ℚ} {x m : Mix D}

theorem retry_prob (a b : D) (σ : Bool) (hs : |s| ≤ 1) (hm : IsProb m) :
    IsProb (retryMix a b σ s m) := by
  unfold retryMix
  split
  · exact isProb_mulR (by rw [abs_rate]; exact hs) hm
  · exact blank_prob

theorem cutOne_prob (C : Finset D) (keep : Bool) (a : D) (hs : |s| ≤ 1) (hm : IsProb m)
    (l : SList D) : IsProb (cutOne C keep a s m l) := by
  induction l with
  | nil => exact blank_prob
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    rw [cutOne]
    split
    · dsimp only
      split
      · exact put_prob _ _ (retry_prob _ _ _ hs hm)
      · exact retry_prob _ _ _ hs hm
    · exact put_prob _ _ ih

theorem cut_prob (C : Finset D) (keep : Bool) (a : D) (hs : |s| ≤ 1) (hx : IsProb x)
    (hm : IsProb m) : IsProb (cut C keep a s x m) :=
  bind_prob hx (cutOne_prob _ _ _ hs hm)

noncomputable section

def project (C : Finset D) (a : D) (s : ℚ) (z : D → ℝ) :
    (D → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun x := fun c => mask C x c - (s:ℝ) * x a * z c
  map_add' x y := by
    funext c
    simp only [Pi.add_apply,mask]
    split <;> ring
  map_smul' k x := by
    funext c
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mask]
    split <;> ring

theorem project_cut {b : D} (hb : b ∈ C) (a : D) (s : ℚ) (σ : Bool) (z : D → ℝ) :
    project C a s z (sgn σ • Pi.single b 1) =
    if b = a then (signedRate σ s : ℝ) • z else 0 := by
  funext c
  change mask C (sgn σ • Pi.single b (1:ℝ)) c -
    (s:ℝ) * (sgn σ • Pi.single b (1:ℝ)) a * z c = _
  have hm : mask C (sgn σ • Pi.single b (1:ℝ)) c = 0 := by
    by_cases he : c = b
    · subst c
      simp [mask,hb]
    · simp [mask,he]
  rw [hm]
  by_cases ha : b = a
  · subst a
    simp [cast_rate]
  · simp [ha,Ne.symm ha]

theorem project_kept {b : D} (hb : b ∉ C) (ha : a ∈ C) (s : ℚ) (σ : Bool)
    (z : D → ℝ) : project C a s z (sgn σ • Pi.single b 1) = sgn σ • Pi.single b 1 := by
  have hn : a ≠ b := fun h => hb (h ▸ ha)
  funext c
  change mask C (sgn σ • Pi.single b (1:ℝ)) c -
    (s:ℝ) * (sgn σ • Pi.single b (1:ℝ)) a * z c = _
  by_cases h : c = b
  · subst c
    simp [mask,hb,hn]
  · simp [mask,h,hn]

variable [DecidableEq V] (N : TurnNet V D ℚ) {S T : Finset V}

theorem cutOne_active (ha : a ∈ C) (hc : ∀ b ∈ C, N.head b ∈ T)
    (hk : keep = true → ∀ b ∈ C, N.head b ∉ S)
    (hn : ∀ b ∉ C, N.head b ∈ T ↔ N.head b ∈ S)
    (hs : |s| ≤ 1) (hm : IsProb m) (l : SList D) :
    mans N (cutOne C keep a s m l) S = project C a s (mans N m S) (ans N l T) := by
  induction l with
  | nil => rw [cutOne,blank_ans,ans_nil,map_zero]
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    by_cases hb : b ∈ C
    · rw [ans_cons,ite_eq_left (hc _ hb),project_cut hb,cutOne,ite_eq_left hb]
      have hr : mans N (retryMix a b σ s m) S =
          if b = a then (signedRate σ s : ℝ) • mans N m S else 0 := by
        unfold retryMix
        split
        · exact mans_mulR _ _ _ _
        · exact blank_ans _ _
      dsimp only
      split
      · rw [put_miss N (hk ‹_› _ hb),hr]
      · exact hr
    · rw [cutOne,ite_eq_right hb,ans_cons]
      simp only [hn b hb]
      by_cases h : N.head b ∈ S
      · rw [ite_eq_left h, project_kept hb ha]
        exact put_hit N h _ (cutOne_prob _ _ _ hs hm _)
      · rw [ite_eq_right h,put_miss N h,ih]

theorem cut_active (ha : a ∈ C) (hc : ∀ b ∈ C, N.head b ∈ T)
    (hk : keep = true → ∀ b ∈ C, N.head b ∉ S)
    (hn : ∀ b ∉ C, N.head b ∈ T ↔ N.head b ∈ S)
    (hs : |s| ≤ 1) (hm : IsProb m) (x : Mix D) :
    mans N (cut C keep a s x m) S = project C a s (mans N m S) (mans N x T) :=
  bind_linear N x _ (cutOne_active N ha hc hk hn hs hm)

theorem cutOne_passive (hc : ∀ b ∈ C, N.head b ∈ S)
    (hs : |s| ≤ 1) (hm : IsProb m) (a : D) (l : SList D) :
    mans N (cutOne C true a s m l) S = ans N l S := by
  induction l with
  | nil => exact blank_ans _ _
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    rw [cutOne,ans_cons]
    by_cases hb : b ∈ C
    · rw [ite_eq_left hb,ite_eq_left (hc _ hb)]
      exact put_hit N (hc _ hb) _ (retry_prob _ _ _ hs hm)
    · rw [ite_eq_right hb]
      by_cases h : N.head b ∈ S
      · rw [ite_eq_left h]
        exact put_hit N h _ (cutOne_prob _ _ _ hs hm _)
      · rw [ite_eq_right h,put_miss N h,ih]

theorem cut_passive (hc : ∀ b ∈ C, N.head b ∈ S)
    (hs : |s| ≤ 1) (hm : IsProb m) (a : D) (x : Mix D) :
    mans N (cut C true a s x m) S = mans N x S :=
  bind_linear N x (LinearMap.id (R := ℝ) (M := D → ℝ)) (cutOne_passive N hc hs hm a)


end
end CriticalCounting.Threshold.Spin.Mixture
