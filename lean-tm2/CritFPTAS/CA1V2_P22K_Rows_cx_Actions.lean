import CritFPTAS.CA1V2_P22K_Rows_cx_Weights

/-! # P22K. Four local transfers at one trial site -/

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
variable {j : Des L p x} {a : Probe x.V} {b : Trial} {n : ℕ}

def freezeStep (center : Prop) (z f : ℂ) (G : State) : State :=
  fun c o => if center then
    G (D11.freeze c.1,c.2) o +
      (if c.1 = .empty then MvPolynomial.C f * G (.flag,c.2) o else 0)
    else if c.1 = .opened then MvPolynomial.C z * G c o else G c o

def openStep (z f : ℂ) (G : State) : State :=
  fun c o => G c o + (if c.1 = .empty then MvPolynomial.C (f * (z-1)) *
    G (.opened,c.2) o else 0)

def lateStep (on : Prop) (z : ℂ) (G : State) : State :=
  let y : RPol := MvPolynomial.C (if on then z-1 else 0)
  fun c o => if c.2 then MvPolynomial.C z * G c o + y * G (c.1,false) o
    else G c o + y * G (c.1,false) (o+1) + y * G (c.1,true) (o+1)

def consume (e : Early) (G : State) : State :=
  fun c o => if c.1 = e then G (.empty,c.2) o else 0

def auxStep (w : Word d x.t) (j : Des L p x) (n : ℕ) (b : Trial) (G : State) : State :=
  fun c o => cellSum w n b (D6.vertex x w n) j (action j G c o)

theorem center_eq (hj : D11.desc L p x a = some j) : j.1 = a.center := by
  obtain ⟨t,_,he⟩ := Option.map_eq_some_iff.mp hj
  rw [← he]

theorem freeze_step (ha : a ∈ D11.probes L p x) (hj : D11.desc L p x a = some j)
    (hb : trialKind b = .f13) (w : Word d x.t) (n : ℕ) :
    auxStep w j n b = freezeStep (D6.vertex x w n = a.center) (Z w a n) (F w a n) := by
  funext G c o
  rcases c with ⟨e,l⟩
  rw [auxStep,cell_eq ha hj,hb]
  by_cases h : D6.vertex x w n = a.center
  · simp [D11.modes,localMode,opening,fee_flag,h,action,Loc.factor,Loc.effect,Loc.before,
      D11.auxWrite,Run.change,center_eq hj,freezeStep]
    cases e <;> simp [D11.freeze]
  · simp [D11.modes,localMode,fee_flag,h,action,Loc.factor,Loc.effect,Loc.before,
      center_eq hj,Ne.symm h,freezeStep,default_factor L p x ha hj,Z]
    split <;> simp_all

theorem open_step (ha : a ∈ D11.probes L p x) (hj : D11.desc L p x a = some j)
    (hb : trialKind b = .o13) (w : Word d x.t) (n : ℕ) :
    auxStep w j n b = openStep (Z w a n) (F w a n) := by
  funext G c o
  rcases c with ⟨e,l⟩
  rw [auxStep,cell_eq ha hj,hb]
  cases e <;> simp [D11.modes,localMode,fee_open,action,Loc.factor,Loc.effect,Loc.before,
    D11.auxWrite,Run.change,opening,openStep]

theorem late_step (ha : a ∈ D11.probes L p x) (hj : D11.desc L p x a = some j)
    (hb : trialKind b = .r14) (hw : x.P.live w) (hn : n ≤ x.t)
    (hc : atSite x w a.center ≤ x.t) (hv : D6.vertex x w (atSite x w a.center) = a.center) :
    auxStep w j n b = lateStep (active w a n) (Z w a n) := by
  funext G c o
  rcases c with ⟨e,l⟩
  rw [auxStep,cell_eq ha hj,hb]
  have h₁ := fee_late hw hn hc hv (m := .single) (by simp [D11.modes])
  have h₂ := fee_late hw hn hc hv (m := .open14) (by simp [D11.modes])
  have h₃ := fee_late hw hn hc hv (m := .close14) (by simp [D11.modes])
  cases l <;> simp [D11.modes,localMode,h₁,h₂,h₃,action,Loc.factor,Loc.effect,Loc.before,
    D11.auxWrite,Run.change,opening,lateStep,default_factor L p x ha hj,Z,add_assoc]


def Clean (G : State) := ∀ c o, 2 ≤ o → G c o = 0

/-- The coefficient of phase zero and the two ways to carry phase one. -/
def view (k : ℂ) (G : State) (e : Early) : RPol :=
  G (e,false) 0 + MvPolynomial.C (k-1) * (G (e,false) 1 + G (e,true) 1)

theorem view_one (G : State) (e : Early) : view 1 G e = G (e,false) 0 := by
  simp [view]

theorem view_late (k z : ℂ) (on : Prop) (G : State) (hG : Clean G)
    (hk : ¬on → k = 1) (e : Early) :
    view k (lateStep on z G) e = view (if on then k*z else k) G e := by
  by_cases h : on
  · simp [view,lateStep,h,hG _ 2 le_rfl]
    ring
  · simp [view,lateStep,h,hk h]

theorem view_freeze (k z f : ℂ) (center : Prop) (G : State) (e : Early) :
    view k (freezeStep center z f G) e =
      if center then view k G (D11.freeze e) +
        (if e = .empty then MvPolynomial.C f * view k G .flag else 0)
      else if e = .opened then MvPolynomial.C z * view k G e else view k G e := by
  by_cases h : center <;> cases e <;> simp [view,freezeStep,h] <;> ring

theorem view_open (k z f : ℂ) (G : State) (e : Early) :
    view k (openStep z f G) e =
      view k G e + (if e = .empty then MvPolynomial.C (f * (z-1)) * view k G .opened else 0) := by
  cases e <;> simp [view,openStep]
  ring

theorem view_consume (k : ℂ) (G : State) (e e' : Early) :
    view k (consume e' G) e = if e = e' then view k G .empty else 0 := by
  by_cases h : e = e' <;> simp [view,consume,h]

theorem clean_freeze {G : State} (hG : Clean G) (c : Prop) (z f : ℂ) :
    Clean (freezeStep c z f G) := by
  intro i o ho
  simp [freezeStep,hG _ o ho]

theorem clean_open {G : State} (hG : Clean G) (z f : ℂ) :
    Clean (openStep z f G) := by
  intro i o ho
  simp [openStep,hG _ o ho]

theorem clean_late {G : State} (hG : Clean G) (on : Prop) (z : ℂ) :
    Clean (lateStep on z G) := by
  intro i o ho
  simp [lateStep,hG _ o ho,hG _ (o+1) (by omega)]

theorem clean_consume {G : State} (hG : Clean G) (e : Early) : Clean (consume e G) := by
  intro i o ho
  simp [consume,hG _ o ho]

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
