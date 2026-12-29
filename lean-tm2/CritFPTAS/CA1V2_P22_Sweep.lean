import CritFPTAS.CA1V2_P22_Remote

/-!
# CA-1 v2, P22. Single-descriptor sweeps

R13 is a forward recurrence on the open state followed by the
permutation at the centre and a separate flag write. R14 is a reverse
recurrence with one creation allowed by the phase test. The multipliers
are the actual endpoint and intermediate multipliers of D11.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Remote
open AH ReadoutAsm CA2 Finset D11
set_option maxHeartbeats 380000
set_option maxRecDepth 4096

/-- Weight of all guesses whose first witness and the following
complete segment have already been read. -/
def flags (B : ℕ) : List ℂ → ℂ
  | [] => 0
  | z::l => (if B ≤ l.length then (z-1) * (l.take B).prod else 0) + flags B l

def openWeight (B : ℕ) (l : List ℂ) := early B l - flags B l

theorem open_cons (B : ℕ) (z : ℂ) (l : List ℂ) :
    openWeight B (z::l) =
      (if B ≤ l.length then (z-1) * (l.take B).prod * ((l.drop B).prod - 1) else 0)
        + openWeight B l := by
  rw [openWeight,openWeight,early,flags]
  dsimp only
  rw [CA1B.first_eq]
  split <;> ring

/-- At each site before the centre, carry the opened state with the
default multiplier and add all openings available in the strict past. -/
theorem open_snoc (B : ℕ) (z : ℂ) (l : List ℂ) :
    openWeight B (l ++ [z]) = openWeight B l * z + flags B l * (z-1) := by
  induction l with
  | nil => simp [openWeight,flags,early,CA1B.first]
  | cons y ys ih =>
    rw [List.cons_append,open_cons,open_cons,flags,ih]
    by_cases h : B ≤ ys.length
    · have h' : B ≤ (ys ++ [z]).length := by simp; omega
      rw [if_pos h',if_pos h,if_pos h,List.take_append_of_le_length h,
        List.drop_append_of_le_length h,List.prod_append,List.prod_singleton]
      ring
    · have he : (ys ++ [z]).drop B = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [if_neg h,if_neg h,he]
      simp

def openStep (B : ℕ) (s : List ℂ × ℂ) (z : ℂ) : List ℂ × ℂ :=
  (s.1 ++ [z], s.2 * z + flags B s.1 * (z-1))

theorem open_fold (B : ℕ) (l : List ℂ) :
    l.foldl (openStep B) ([],0) = (l,openWeight B l) := by
  induction l using List.reverseRecOn with
  | nil => simp [openWeight,early,flags]
  | append_singleton l z ih =>
    rw [List.foldl_append,ih,open_snoc]
    rfl

/-- Arrival at the centre exchanges open and frozen before writing
the separate flag. Defaults at all subsequent sites leave these three
states unchanged. -/
def atCenter (B : ℕ) (l : List ℂ) (e : Early) : ℂ :=
  let prev := l.foldl (openStep B) ([],0)
  let value : Early → ℂ
    | .empty => 1
    | .opened => prev.2
    | _ => 0
  value (freeze e) + if e = .flag then flags B prev.1 else 0

theorem center_empty (B : ℕ) (l : List ℂ) : atCenter B l .empty = 1 := by
  simp [atCenter,freeze]

theorem center_opened (B : ℕ) (l : List ℂ) : atCenter B l .opened = 0 := by
  simp [atCenter,freeze]

theorem center_remote (B : ℕ) (l : List ℂ) :
    atCenter B l .frozen + atCenter B l .flag = early B l := by
  simp [atCenter,freeze,open_fold,openWeight]

/-- Backward contraction of the late bit. In the first coordinate
the bit is off and one creation is required. In the second the bit
is on and a close is required, with no further creation. -/
def lateStep (z : ℂ) (f : ℂ × ℂ) : ℂ × ℂ :=
  (f.1 + (z - 1) + (z - 1) * f.2, z * f.2 + (z - 1))

theorem late_fold (l : List ℂ) :
    l.foldr lateStep (0,0) = (late l,CA1B.last l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.foldr_cons,ih,lateStep,late,CA1B.last]
    apply Prod.ext <;> dsimp only <;> ring

variable {d : ℕ} (x : Instc d) (w : Word d x.t) (a : Probe x.V)

/-- Combining the three legal early sources with the projected late
sweep gives the actual Boolean response. -/
def discharge (want : Bool) : ℂ :=
  let y := (beyond x w a).foldr lateStep (0,0)
  let post := if a.full then near14 x w a * (1 + y.1) else 1
  let u := near13 x w a * post
  let other := if want then post else -post
  let f := atCenter a.width (before x w a)
  f .empty * (if want then u else 1-u) + f .frozen * other + f .flag * other

theorem discharge_eq (want : Bool) : discharge x w a want = resolve x w a want := by
  simp only [discharge,late_fold,center_empty,one_mul,add_assoc,← add_mul,center_remote]
  rfl

theorem discharge_iff (want : Bool) :
    discharge x w a want =
      if want = absent x w ⟨atSite x w a.center,a,∅⟩ then 1 else 0 := by
  rw [discharge_eq,resolve_iff]

end CritFPTAS.CA1V2J.P22.Remote
end
