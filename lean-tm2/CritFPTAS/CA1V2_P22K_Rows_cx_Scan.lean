import CritFPTAS.CA1V2_P22K_Rows_cx_Actions

/-! # P22K. Single-cell transfer through an ordered sequence of trials -/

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
variable {a : Probe x.V} {n t N : ℕ} {e : Early}

/-- Running product of the factors strictly beyond the near window. -/
def paid (w : Word d x.t) (a : Probe x.V) (n : ℕ) : ℂ :=
  let s := atSite x w a.center + (a.width + 1)
  if a.full then (windowValues x w a s (n-s)).prod else 1

theorem paid_off (h : ¬ active w a n) : paid w a n = 1 := by
  unfold active at h
  by_cases hf : a.full = true
  · have h₀ : ¬ atSite x w a.center + a.width < n := fun hi => h ⟨hf,hi⟩
    have he : n - (atSite x w a.center + (a.width+1)) = 0 := by omega
    simp [paid,he,windowValues]
  · simp [paid,hf]

theorem paid_next (w : Word d x.t) (a : Probe x.V) (n : ℕ) :
    paid w a (n+1) = if active w a n then paid w a n * Z w a n else paid w a n := by
  by_cases h : active w a n
  · let s := atSite x w a.center + (a.width + 1)
    have hs : s ≤ n := by have := h.2; unfold s; omega
    rw [if_pos h]
    simp only [paid,h.1,if_true,windowValues,Z]
    rw [Nat.succ_sub hs,Nat.succ_eq_add_one,← List.range'_append_1,List.map_append,List.prod_append,Nat.add_sub_of_le hs]
    simp [s]
  · rw [if_neg h,paid_off h]
    by_cases hf : a.full = true
    · have he : n+1 - (atSite x w a.center + (a.width+1)) = 0 := by
        have h₀ : ¬ atSite x w a.center + a.width < n := fun hi => h ⟨hf,hi⟩
        omega
      simp [paid,he,windowValues]
    · simp [paid,hf]

theorem paid_end (hc : atSite x w a.center ≤ x.t) (hf : a.full = true) :
    paid w a (x.t+1) = Dictionary.postValue x w a := by
  simp only [paid,hf,if_true,Dictionary.postValue,Remote.late_fold,Remote.late_eq,CA1B.r14,
    Remote.beyond]
  by_cases h : a.width+1 ≤ x.t+1 - atSite x w a.center
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : x.t+1 - atSite x w a.center ≤ a.width+1),
      Nat.add_sub_of_le (by omega : atSite x w a.center ≤ x.t+1),
      Nat.sub_self,Nat.sub_eq_zero_of_le (by omega :
        x.t+1 ≤ atSite x w a.center + (a.width+1))]
    simp [windowValues]

def tailValue (w : Word d x.t) (a : Probe x.V) (N : ℕ) : RPol :=
  MvPolynomial.C (Dictionary.postValue x w a ^ N)

def result (w : Word d x.t) (a : Probe x.V) (e : Early) (N : ℕ) : RPol :=
  MvPolynomial.C (Dictionary.centerValue x w a e) * tailValue w a N

/-- At time `t` there is exactly one record write consuming the early state `e`. -/
def issue (t : ℕ) (e : Early) (n : ℕ) (G : State) := if n = t then consume e G else G

def roundStep (w : Word d x.t) (a : Probe x.V) (t : ℕ) (e : Early) (n : ℕ) (G : State) : State :=
  freezeStep (D6.vertex x w n = a.center) (Z w a n) (F w a n)
    (openStep (Z w a n) (F w a n) (lateStep (active w a n) (Z w a n) (issue t e n G)))

def remainder (w : Word d x.t) (a : Probe x.V) (t : ℕ) (e : Early) (N n k : ℕ) :=
  (List.range' n k).foldr (roundStep w a t e) (fin N)

def need (t : ℕ) (e : Early) (n : ℕ) : Early := if n ≤ t then e else .empty

def GoodAt (w : Word d x.t) (a : Probe x.V) (t : ℕ) (e : Early) (N n : ℕ) (G : State) : Prop :=
  Clean G ∧
  (atSite x w a.center < n → ∀ i, view (paid w a n) G i =
    if i = need t e n then tailValue w a N else 0) ∧
  (n ≤ atSite x w a.center →
    view 1 G .empty + MvPolynomial.C (Remote.openWeight a.width (leading w a n)) *
      view 1 G .opened = result w a e N)

theorem good_end (hc : atSite x w a.center ≤ x.t) (ht : t ≤ x.t)
    (hN : N ≤ 1) (hf : N = 1 → a.full = true) :
    GoodAt w a t e N (x.t+1) (fin N) := by
  refine ⟨?_,?_,fun h => by omega⟩
  · intro c o ho
    simp [fin,show ¬ o ≤ 1 by omega]
  intro _ i
  have ht' : ¬ x.t+1 ≤ t := by omega
  rcases show N = 0 ∨ N = 1 by omega with rfl|rfl
  · simp [need,ht',view,fin,tailValue]
  · rw [paid_end hc (hf rfl)]
    by_cases hi : i = .empty <;> simp [need,ht',view,fin,tailValue,hi]

theorem clean_issue {G : State} (h : Clean G) (t : ℕ) (e : Early) (n : ℕ) :
    Clean (issue t e n G) := by
  unfold issue
  split
  · exact clean_consume h _
  · exact h

theorem good_late {G : State} (h : GoodAt w a t e N (n+1) G)
    (hn : atSite x w a.center ≤ n) (i : Early) :
    view (paid w a n) (lateStep (active w a n) (Z w a n) (issue t e n G)) i =
      if i = need t e n then tailValue w a N else 0 := by
  have hh := h.2.1 (by omega)
  rw [view_late _ _ _ _ (clean_issue h.1 _ _ _) paid_off,← paid_next]
  by_cases he : n = t
  · rw [issue,if_pos he,view_consume,hh]
    simp [need,he]
  rw [issue,if_neg he,hh]
  by_cases hn' : n ≤ t
  · rw [need,need,if_pos hn',if_pos (by omega : n+1 ≤ t)]
  · rw [need,need,if_neg hn',if_neg (by omega : ¬ n+1 ≤ t)]

theorem good_open {G : State} (h : GoodAt w a t e N (n+1) G)
    (hn : atSite x w a.center ≤ n) (he : e ≠ .opened) (i : Early) :
    view (paid w a n) (openStep (Z w a n) (F w a n)
      (lateStep (active w a n) (Z w a n) (issue t e n G))) i =
      if i = need t e n then tailValue w a N else 0 := by
  have hne : Early.opened ≠ need t e n := by unfold need; split <;> simp [Ne.symm he]
  rw [view_open,good_late h hn,good_late h hn,if_neg hne]
  simp

theorem good_before {G : State} (h : GoodAt w a t e N (n+1) G)
    (hn : n < atSite x w a.center) (ht : atSite x w a.center ≤ t)
    (hv : D6.vertex x w n ≠ a.center) :
    view 1 (roundStep w a t e n G) .empty +
        MvPolynomial.C (Remote.openWeight a.width (leading w a n)) *
          view 1 (roundStep w a t e n G) .opened = result w a e N := by
  have h' := h.2.2 hn
  have hoff : ¬ active w a n := by unfold active; omega
  have ht' : n ≠ t := by omega
  rw [← h',leading_succ,Remote.open_snoc]
  simp only [roundStep,issue,if_neg ht',view_freeze,if_neg hv,view_open,
    view_late 1 _ _ _ h.1 (fun _ => rfl),if_neg hoff]
  simp [F,Z]
  ring

theorem good_center {G : State} (h : GoodAt w a t e N (n+1) G)
    (hn : n = atSite x w a.center) (ht : atSite x w a.center ≤ t)
    (hv : D6.vertex x w n = a.center) (he : e ≠ .opened) :
    view 1 (roundStep w a t e n G) .empty +
        MvPolynomial.C (Remote.openWeight a.width (leading w a n)) *
          view 1 (roundStep w a t e n G) .opened = result w a e N := by
  have hoff : ¬ active w a n := by unfold active; omega
  have h' := good_open h hn.ge he
  rw [paid_off hoff] at h'
  simp only [roundStep,view_freeze,if_pos hv,h',need,if_pos (hn.le.trans ht)]
  subst n
  cases e <;> simp [result,Dictionary.centerValue,Remote.atCenter,Remote.open_fold,
    Remote.before,leading,F,D11.freeze] at he ⊢


theorem good_all (hw : x.P.live w)
    (hc : atSite x w a.center ≤ t) (ht : t ≤ x.t)
    (hv : D6.vertex x w (atSite x w a.center) = a.center) (he : e ≠ .opened)
    (hN : N ≤ 1) (hf : N = 1 → a.full = true)
    (k n : ℕ) (hk : n+k = x.t+1) :
    GoodAt w a t e N n (remainder w a t e N n k) := by
  induction k generalizing n with
  | zero =>
    rw [add_zero] at hk
    subst n
    exact good_end (hc.trans ht) ht hN hf
  | succ k ih =>
    have h := ih (n+1) (by omega)
    let G := remainder w a t e N (n+1) k
    rw [remainder,List.range'_succ,List.foldr_cons]
    change GoodAt _ _ _ _ _ _ (roundStep w a t e n G)
    have hne (hd : n ≠ atSite x w a.center) : D6.vertex x w n ≠ a.center :=
      fun h => hd (Reports.simple x w hw _ _ (by omega) (hc.trans ht) (h.trans hv.symm))
    refine ⟨clean_freeze (clean_open (clean_late (clean_issue h.1 _ _ _) _ _) _ _) _ _ _,?_,?_⟩
    · intro hn i
      have hno : Early.opened ≠ need t e n := by unfold need; split <;> simp [Ne.symm he]
      rw [roundStep,view_freeze,if_neg (hne hn.ne'),good_open h hn.le he]
      by_cases hi : i = .opened
      · rw [hi,if_pos rfl,if_neg hno,mul_zero]
      · rw [if_neg hi]
    · intro hn
      rcases hn.eq_or_lt with heq | hlt
      · exact good_center h heq hc (heq.symm ▸ hv) he
      · exact good_before h hlt hc (hne hlt.ne)

theorem scan (hw : x.P.live w)
    (hc : atSite x w a.center ≤ t) (ht : t ≤ x.t)
    (hv : D6.vertex x w (atSite x w a.center) = a.center) (he : e ≠ .opened)
    (hN : N ≤ 1) (hf : N = 1 → a.full = true) :
    remainder w a t e N 0 (x.t+1) (.empty,false) 0 = result w a e N := by
  have h := (good_all hw hc ht hv he hN hf (x.t+1) 0 (zero_add _)).2.2 (Nat.zero_le _)
  simpa [leading,windowValues,Remote.openWeight,Remote.flags,Remote.early,view_one] using h

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
