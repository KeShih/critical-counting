import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Cuts

/-! # P3. Reindexing the owners of an initial free component -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3
variable {d t g a b i j n R : ℕ} {C : Cut}

def site (C : Cut) (g a n : ℕ) : Prop :=
  n+g < C.i ∨ C.j+1+g < n ∨ C.i+a ≤ n ∧ n ≤ C.j+a

def band (C : Cut) (g a i j : ℕ) : Prop :=
  j+g < C.i ∨ C.j+1+g < i ∨ C.i+a ≤ i ∧ j ≤ C.j+a

def proper (C : Cut) (g t : ℕ) := C.i ≤ C.j ∧ g < C.i ∧ C.j+1+g < t

/-- A cyclic permutation on the two positions of the component. Only
vacant rows cross the wrap point. -/
structure Motion (C : Cut) (g t a b : ℕ) where
  ok : C.proper g t
  gap : 2 ≤ g
  src : a ≤ 1
  dst : b ≤ 1
  pos : Equiv.Perm ℕ
  outside : ∀ i, i < C.i ∨ C.j+1 < i → pos i = i
  inside : ∀ i, C.i+a ≤ i → i ≤ C.j+a → pos i+a = i+b

namespace Motion

def up (h : C.proper g t) (hg : 2 ≤ g) : Motion C g t 0 1 where
  ok := h
  gap := hg
  src := by decide
  dst := le_rfl
  pos :=
    { toFun := fun i => if C.i ≤ i ∧ i ≤ C.j then i+1 else if i = C.j+1 then C.i else i
      invFun := fun i => if C.i < i ∧ i ≤ C.j+1 then i-1 else if i = C.i then C.j+1 else i
      left_inv := by intro i; have := h.1; dsimp; split_ifs <;> omega
      right_inv := by intro i; have := h.1; dsimp; split_ifs <;> omega }
  outside := by intro i hi; have := h.1; dsimp; split_ifs <;> omega
  inside := by intro i hi hj; dsimp; split_ifs <;> omega

variable (M : Motion C g t a b)

def rev : Motion C g t b a where
  ok := M.ok
  gap := M.gap
  src := M.dst
  dst := M.src
  pos := M.pos.symm
  outside := by
    intro i hi
    exact M.pos.symm_apply_eq.mpr (M.outside i hi).symm
  inside := by
    intro i hi hj
    have hh := M.inside (i-b+a) (by omega) (by omega)
    have : M.pos.symm i = i-b+a := M.pos.symm_apply_eq.mpr (by omega)
    omega

@[simp] theorem zero : M.pos 0 = 0 := M.outside 0 (Or.inl (by have := M.ok.2.1; omega))

@[simp] theorem last : M.pos t = t := M.outside t (Or.inr (by have := M.ok.2.2; omega))

theorem lt (h : i < t) : M.pos i < t := by
  by_contra! hn
  have h' : M.pos.symm (M.pos i) = M.pos i :=
    M.rev.outside _ (Or.inr (by have := M.ok.2.2; omega))
  rw [Equiv.symm_apply_apply] at h'
  omega

def owner : Equiv.Perm (Fin t) where
  toFun := fun i => ⟨M.pos i.val,M.lt i.isLt⟩
  invFun := fun i => ⟨M.pos.symm i.val,M.rev.lt i.isLt⟩
  left_inv := by intro; ext; exact M.pos.symm_apply_apply _
  right_inv := by intro; ext; exact M.pos.apply_symm_apply _

@[simp] theorem owner_val (i : Fin t) : (M.owner i).val = M.pos i.val := rfl
@[simp] theorem rev_owner : M.rev.owner = M.owner.symm := rfl
@[simp] theorem rev_pos : M.rev.pos = M.pos.symm := rfl

theorem fixed (h : C.away g i i) : M.pos i = i :=
  M.outside i (by unfold away at h; omega)

theorem maps (h : C.site g a i) : C.site g b (M.pos i) := by
  rcases h with h|h|⟨h,h'⟩
  · rw [M.fixed (Or.inl h)]; exact Or.inl h
  · rw [M.fixed (Or.inr h)]; exact Or.inr (Or.inl h)
  · have := M.inside i h h'
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem shape (h : C.site g a i) :
    (i+g < C.i ∧ M.pos i = i) ∨ (C.j+1+g < i ∧ M.pos i = i) ∨
      (C.i+a ≤ i ∧ i ≤ C.j+a ∧ M.pos i+a = i+b) := by
  rcases h with h|h|⟨h,h'⟩
  · exact Or.inl ⟨h,M.fixed (Or.inl h)⟩
  · exact Or.inr (Or.inl ⟨h,M.fixed (Or.inr h)⟩)
  · exact Or.inr (Or.inr ⟨h,h',M.inside i h h'⟩)

theorem order (hi : C.site g a i) (hj : C.site g a j) :
    (M.pos i ≤ M.pos j ↔ i ≤ j) ∧ (M.pos i ≤ M.pos j + g ↔ i ≤ j+g) := by
  have ha := M.src
  have hb := M.dst
  have hc := M.ok.1
  have hi' := M.shape hi
  have hj' := M.shape hj
  omega

theorem close (hi : C.site g a i) (hj : C.site g a j) (h₁ : i ≤ j+g) (h₂ : j ≤ i+g) :
    M.pos i + j = i + M.pos j := by
  have ha := M.src
  have hb := M.dst
  have hc := M.ok.1
  have hi' := M.shape hi
  have hj' := M.shape hj
  omega

include M in
theorem connected (h : i ≤ j) (h₁ : ∀ n ∈ Icc i j, C.site g a n) : C.band g a i j := by
  have hh := M.gap
  have ha := M.src
  have hf := M.ok.1
  have hi := h₁ i (by simp [h])
  have hj := h₁ j (by simp [h])
  by_contra hn
  have hx (m : ℕ) (h : i ≤ m) (h' : m ≤ j) := h₁ m (mem_Icc.mpr ⟨h,h'⟩)
  unfold site at *
  unfold band at hn
  by_cases hi' : i+g < C.i
  · have := hx (C.i-1) (by omega) (by omega)
    omega
  · have := hx (C.j+1+g) (by omega) (by omega)
    omega

theorem segment (h : C.band g a i j) (hl : i ≤ n) (hr : n ≤ j) :
    C.site g a n ∧ M.pos n+i = n+M.pos i := by
  rcases h with h|h|⟨h,h'⟩
  · rw [M.fixed (i := n) (Or.inl (by omega)),M.fixed (i := i) (Or.inl (by omega))]
    exact ⟨Or.inl (by omega),rfl⟩
  · rw [M.fixed (i := n) (Or.inr (by omega)),M.fixed (i := i) (Or.inr h)]
    exact ⟨Or.inr (Or.inl (by omega)),rfl⟩
  · have := M.inside n (by omega) (by omega)
    have := M.inside i (by omega) (by omega)
    exact ⟨Or.inr (Or.inr ⟨by omega,by omega⟩),by omega⟩

theorem band_image (h : C.band g a i j) (ho : i ≤ j) : C.band g b (M.pos i) (M.pos j) := by
  rcases h with h|h|⟨h,h'⟩
  · rw [M.fixed (Or.inl h)]; exact Or.inl h
  · rw [M.fixed (Or.inr h)]; exact Or.inr (Or.inl h)
  · have := M.inside i h (by omega)
    have := M.inside j (by omega) h'
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem interval (h : C.band g a i j) (ho : i ≤ j) (n : ℕ) :
    M.pos n ∈ Icc (M.pos i) (M.pos j) ↔ n ∈ Icc i j := by
  have hl := (M.segment h ho le_rfl).2
  constructor
  · intro hn
    have hs := (M.rev.segment (M.band_image h ho) (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).2
    rw [rev_pos,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hs
    rw [mem_Icc] at hn ⊢
    omega
  · intro hn
    have := (M.segment h (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).2
    rw [mem_Icc] at hn ⊢
    omega

end Motion
end CritFPTAS.CA1V2J.P3.Cut
end
