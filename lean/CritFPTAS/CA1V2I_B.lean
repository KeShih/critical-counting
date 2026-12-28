import CritFPTAS.CA1V2I_B_base

-- B/Admit.lean

noncomputable section
open CritFPTAS CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4 CritFPTAS.SC.KID
open CritFPTAS.AH Finset MvPolynomial
namespace CritFPTAS.ConcreteCA1.S2Expand.Probe

def edgeSlots (v : Fin 2) (p : Option (Fin 2)) (j : Fin 2) : Option (Fin 2) :=
  if j = 0 ∧ p ≠ some (1-v) then some (1-v) else none

def edge : DirectedProblem (Fin 2) 2 where
  G := ⊤
  decAdj := inferInstance
  S := univ
  root := 0
  root_mem := mem_univ _
  slots := edgeSlots
  slot_adj := by decide
  slot_inj := by decide
  slot_cover := by decide

def first : Word 2 1 := fun _ => (1, 0)

theorem live : edge.live first := by unfold DirectedProblem.live; decide

theorem bare : (edge.bareRun first).isSome := (bare_path_simple edge first).1 live

variable {m : ℕ} (Q : Quadrature 2 m) {R : ℕ}

theorem side (hR : 1 ≤ R) (ρ : Fin 1 → Fin m) (σ : Finset (Fin 2)) (a b : ℂ) :
    cPolAt edge Q R first ρ ![0,a,b] σ =
      1 + (3/2) * (((Q.node (ρ 0) : ℂ) - 1/3) * a - (Q.node (ρ 0) : ℂ) * b) *
        (1 - (spinV σ 0 : ℂ)) := by
  have hs : sideSlots (letterAt first 0) = {1} := by decide
  have hp : pivAt edge first 0 = 0 := by decide
  have hd : slotAt edge first 0 1 = none := by decide
  have hm : markOf (letterAt first 0) 1 = 0 := if_neg (by decide)
  have hr : Fin.rev (0 : Fin 1) = 0 := rfl
  unfold cPolAt evalC3
  rw [sum_eq_single (fun _ => false)]
  · have hB : winB R (boolSeq (fun _ : Fin (1 + R) => false)) = fun _ => 0 :=
      funext (winB_false hR)
    simp only [cIntegrand, Fintype.prod_unique, Fin.default_eq_zero, hs, prod_singleton,
      hp, hd, hm, hr, hB, chainDensity_zero, bitW, Bool.false_eq_true, if_false, sideFac,
      map_prod, map_mul, map_sub, map_add, map_one, aeval_X, aeval_C]
    norm_num [p0, pd, qd, spinO]
    exact Or.inl (by rw [show ![(0 : ℂ),a,![0,a,b] 2] 2 = b by rfl, sub_eq_add_neg]; ring)
  · intro b' _ hb'
    obtain ⟨q, hq⟩ : ∃ q, b' q = true := by
      by_contra h
      exact hb' (funext fun q => by simpa using (not_exists.1 h) q)
    rw [map_mul, map_prod, prod_eq_zero (mem_univ q) (by simp [bitW,hq]), zero_mul]
  · exact fun h => (h (mem_univ _)).elim

theorem atEdge (hR : 1 ≤ R) (ρ : Fin 1 → Fin m) (a b : ℂ) :
    evalC3 0 a b (Cpoly edge Q R 1 first ρ) =
      ∑ σ ∈ indepSets edge.G edge.S, (gibbsW edge σ : ℂ) *
        (1 + (3/2) * (((Q.node (ρ 0) : ℂ) - 1/3) * a - (Q.node (ρ 0) : ℂ) * b) *
          (1 - (spinV σ 0 : ℂ))) := by
  simp_rw [← side Q hR ρ]
  simp [evalC3, Cpoly, bare, cPolAt, map_sum, map_mul, Finset.mul_sum]

theorem nonconstant (hR : 1 ≤ R) (ρ : Fin 1 → Fin m) :
    evalC3 0 0 1 (Cpoly edge Q R 1 first ρ) ≠ evalC3 0 0 0 (Cpoly edge Q R 1 first ρ) := by
  let c := ∑ σ ∈ indepSets edge.G edge.S, gibbsW edge σ * (1 - spinV σ 0)
  have hc : 0 < c := by
    refine sum_pos' (fun σ _ => mul_nonneg (SC.Phi.N2.gibbsW_pos edge le_rfl σ).le ?_)
      ⟨∅, ?_, ?_⟩
    · unfold spinV; split <;> simp
    · exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h => (notMem_empty _ h).elim⟩
    · simpa [spinV] using SC.Phi.N2.gibbsW_pos edge le_rfl ∅
  rw [atEdge Q hR, atEdge Q hR, ← sub_ne_zero, ← sum_sub_distrib]
  have hn : (Q.node (ρ 0) : ℂ) ≠ 0 := by exact_mod_cast (Q.node_mem (ρ 0)).1.ne'
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  convert mul_ne_zero (show -(3/2 : ℂ) * (Q.node (ρ 0) : ℂ) ≠ 0 by exact mul_ne_zero (by norm_num) hn) hcn using 1
  unfold c
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => by ring

include Q in
theorem rhoExists : Nonempty (Fin 1 → Fin m) := by
  by_cases h : m = 0
  · subst m
    simpa using Q.exact 0 (Nat.zero_le _)
  · exact ⟨fun _ => ⟨0,Nat.pos_of_ne_zero h⟩⟩

#print axioms nonconstant
end CritFPTAS.ConcreteCA1.S2Expand.Probe
namespace CritFPTAS.CA1B
open CritFPTAS.ConcreteCA1.S2Expand.Probe
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
theorem admitted {d m : ℕ} (hd : 2 ≤ d) (b : More d m) (ε : ℝ) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t R : ℕ) (ht : 1 ≤ t) (hR : 1 ≤ R) :
    ∃ (p : Par) (D : V → ℚ), p.R = R ∧
      allowed ε b p ⟨V,P,D,Fintype.card V,t,1/4,0⟩ := by
  let p : Par := ⟨R,97,196,ε,1/2,1/2,1/2,2*(d+2),1,(b.K.Creq : ℝ)+1,
    (b.K.Caux : ℝ)+1,97+2+b.K.Cball⟩
  obtain ⟨D,_,hD⟩ := exists_dampSpecT hd
  have hs := card_le_univ P.S
  have hp := legal hd b.K 97
  exact ⟨p,D V P (Fintype.card V),rfl,hR,le_rfl,le_rfl,rfl,hp.1,hp.2.1,hp.2.2,
    by norm_num,by norm_num,hs,le_rfl,(hD V P _ hs).1,le_rfl,ht⟩
def forkG : SimpleGraph (Fin 3) :=
  ⟨fun a b => (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0),⟨fun _ _ => Or.symm⟩,⟨by simp⟩⟩
local instance : DecidableRel forkG.Adj := fun a b =>
  (inferInstance : Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))
def forkP : DirectedProblem (Fin 3) 2 where
  G := forkG
  decAdj := by unfold forkG; change DecidableRel (fun a b : Fin 3 => (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)); infer_instance
  S := univ
  root := 0
  root_mem := mem_univ _
  slots v p j :=
    let u : Fin 3 := if v = 0 then (if j = 0 then 1 else 2) else 0
    if (v = 0 ∨ j = 0) ∧ p ≠ some u then some u else none
  slot_adj := by decide +kernel
  slot_inj := by decide +kernel
  slot_cover := by simp only [Finset.mem_univ,forall_true_left]; decide +kernel
abbrev U2 := Bool × Fin 2
def other (v : U2) : U2 := (!v.1,v.2)
def matching : DirectedProblem U2 2 where
  G := ⟨fun x y => other x = y,⟨by intro x y h; rw [← h]; simp [other]⟩,⟨by decide⟩⟩
  decAdj := fun x y => (inferInstance : Decidable (other x = y))
  S := univ
  root := (false,0)
  root_mem := mem_univ _
  slots v p j := if j = 0 ∧ p ≠ some (other v) then some (other v) else none
  slot_adj := by decide +kernel
  slot_inj := by decide +kernel
  slot_cover := by
    intro x p y _ h hne _ _
    change other x = y at h
    exact ⟨0, by simp [h,hne]⟩
theorem graphs : edge.live first ∧ matching.live first ∧ forkP.live first ∧
    (SC.Phi.Path4.pathP 2 2 (by decide)).live (fun _ : Fin 2 => (1,0)) := by
  unfold DirectedProblem.live
  decide +kernel
theorem matching_factor (v : ℚ) : (45*1 + 36*(1-v))/81 = (5*1 + 4*(1-v))/9 := by ring
#print axioms graphs
#print axioms admitted
end CritFPTAS.CA1B
end

-- B/NatCap.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset AH SC.Phi ConcreteCA1 ReadoutAsm ReadoutAsm4 MSATab
open MSA (TabParams UADATBodyVQ)
set_option maxHeartbeats 2000000
def NatBridge : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Q : Quadrature d m) (R : ℕ),
    ReadP d hd Q R admCard → CoefReadNat d hd Q R
def LiveP (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (m : ℕ) (Q : Quadrature d m), I2Hypq d Q ∧ V9Hypq d hd ∧
    SCV6.ChainR4R5Hyp d Q ∧ HReadP d hd Q
theorem atQ {d : ℕ} (hd : 2 ≤ d) (h : LiveP d hd) (br : NatBridge) :
    ApproxReadNat d hd := by
  obtain ⟨m,Q,hI,hV,hch,R',hrd⟩ := h
  obtain ⟨cZ,CZ,hcZ,hV6⟩ := SCV6.scv6_strong hd Q (SCSparse.sparse_Fw_cond hd) (SCInterp.N.exc_count hd)
    (Comp2.s17 hd) hch
  obtain ⟨δ,hδ,hasm⟩ := AH.v_asm_atq d hd Q hI hV cZ CZ hcZ
  obtain ⟨R,_,hr⟩ := hV6 δ hδ
  exact approxReadNat_of_v8Atq d hd Q (max R R') (hasm _ (hr _ (le_max_left _ _)))
    (br d hd Q _ (hrd _ (le_max_right _ _)))
theorem tableP {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Q : Quadrature d m)
    (hr : SCClkSib.SibRestNodeStmt d) (br : NatBridge) (h : Produce hd Q) :
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ (tabQ (d := d)) tp := by
  have hL : LiveP d hd :=
    ⟨m,Q,Comp2.i2Hypq_of_c3 hd Q (Comp2.c3_of_sibRest hd hr),
      Comp2.v9Hypq_of_c40 hd (Comp2.c40cost_of_sibRest hd hr),
      Comp2.chainR4R5_of_c3 hd Q (Comp2.c3_of_sibRest hd hr),exportP hd Q h⟩
  obtain ⟨r, tab, Km, C, a, tp, hP, hG⟩ := uadat_ref hd (hypm hd) (atQ hd hL br)
  obtain ⟨hKm, hC, hMB, hU⟩ := gauge_transfer hd hG
  obtain ⟨C₂, CJ, hCJ, hR⟩ := tableRes_tabQ tp a hP
  refine ⟨r, tab, Km, max C C₂, a, CJ, tp, hKm, le_trans hC (le_max_left _ _), hP.2.2.1, hCJ,
    hMB, fun V _ _ P Dp q hq hq2 hD => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  have hL0 : 0 ≤ scaleL (Fintype.card V) (q : ℝ) := (AH.scaleL_pos' hq' hq2').le
  obtain ⟨av, vv, h0, ha, hv, hLA⟩ := hU V P Dp q hq hq2 hD
  have hg : gaugeExp C (Fintype.card V) (q : ℝ) ≤ gaugeExp (max C C₂) (Fintype.card V) (q : ℝ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  exact ⟨fun t => tableRes_mono (hR V P Dp q hq hq2 t) (le_max_right _ _) hL0, av, vv, h0,
    ha.mono hg, hv.mono hg, hLA⟩
#print axioms tableP
end CritFPTAS.CA1B
end

-- B/Plan.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset MeasureTheory AH SC.Phi ConcreteCA1 ReadoutAsm ReadoutAsm4 ConcreteD
set_option maxHeartbeats 3000000
variable {d m : ℕ}
def solve4 (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : SC.Words.Cat.CatΩ d m D → ℝ) (v : ℕ × ℕ) :
    SC.Words.Cat.CatΩ d m D → ℝ :=
  SC.Words.Cat.w4dec d m D (ConcreteCA1.L.w4L d) W v
structure Layout (d : ℕ) where
  small : ℝ
  Lblk : ℕ
  bblk : ℕ
  Dc : ℕ
  Bbuf : ℕ
  gap : ℕ

  upper : ℕ
  β : ℝ
  εatom : ℝ
  C : ℕ → ConcreteA.RawConst
  D : ConcreteA.RestConst
  K : RDConst
  CD : CstD
  c : ℕ
structure Grammar (d : ℕ) (x : Instc d) where
  src : Finset (Source d x.t)
  initial : Finset ℕ → Source d x.t → List (Item d)
  step : Finset ℕ → List (History d x.t) → Finset (List (History d x.t))
  collect : Finset ℕ → Finset (List (History d x.t))
  decorate : List (Item d) → Finset (History d x.t)
  keys : Finset (History d x.t)
  encode : History d x.t → IRec2 d
  decode : IRec2 d → Option (History d x.t)
  tagCount : History d x.t → ℕ
  spelling : Finset (Code d)
  geo : Word d x.t → Finset (ℕ × ℕ)
  short : Word d x.t → Finset (ℕ × ℕ)
def depth (x : Instc d) (g : Grammar d x) : ℕ := ∑ h ∈ g.keys, g.tagCount h
structure Data (hd : 2 ≤ d) (Q : Quadrature d m) where
  layout : ℝ → Layout d
  gram : ℝ → Par → (x : Instc d) → Grammar d x
  raw : (ε : ℝ) → (N : ℕ) → ConcreteA.RawFam ((layout ε).C N) d m
def config {hd : 2 ≤ d} {Q : Quadrature d m} (u : Data hd Q) (ε : ℝ) : More d m where
  K := (u.layout ε).K
  CD := (u.layout ε).CD
  c := (u.layout ε).c
  slots N := ⟨(u.layout ε).C N, (u.layout ε).D, u.raw ε N⟩
  order p x := depth x (u.gram ε p x)
structure Plan (hd : 2 ≤ d) (Q : Quadrature d m) extends Data hd Q where
  build : (ε : ℝ) → Producer hd Q (config toData ε)
variable (hd : 2 ≤ d) (Q : Quadrature d m)
structure LocalHelpers (b : More d m) (p : Par) (x : Instc d)
    (j : Books hd Q b p x) where
  pin : let A := (family hd Q b p x).instA p x
        Pt d m x.t → SC.KID.KIDPin A.K A.X A.Tag
  rep12 : RD12L.ImplRep j.out.base.Name (NameKey d) (IRec2 d) ℕ ℕ
  carrier : SCB25.PhiB25Data x.P Q x.Dr p.rb p.bexp x.n x.t x.T
  reads : Pt d m x.t → History d x.t → List (x.V × Code d)
  pivot : Pt d m x.t → j.out.base.Name → Option (x.V × Code d)
  test : j.out.base.ΦHid → j.out.base.Hd → List (Letter d × Fin m) →
    Fin 8 → Code d → Prop
  recipient : Pt d m x.t → j.out.base.ΦHid → j.out.base.Hd →
    Fin x.t → Fin 8 → Code d → ℕ × ℕ
  issueAt : Pt d m x.t → j.out.base.ΦHid → j.out.base.Hd →
    Fin x.t → Fin 8 → Code d → List (Issue x.V d x.t)
def Wired (U : Plan hd Q) (ε : ℝ) : Prop :=
  let b := config U.toData ε
  let l := U.layout ε
  0 < l.small ∧ l.small ≤ ε ∧ l.small ≤ Real.log d / 100 ∧
  1 ≤ l.gap ∧ 0 < l.εatom ∧
  (∀ N, (l.C N).K2.Ok ∧ (l.C N).K2.g = l.gap ∧ (l.C N).K2.ε0 = l.εatom ∧
    max N (ConcreteCA1.L.M20At l.εatom) ≤ (l.C N).K2.M20) ∧
  ∀ p x, allowed ε b p x →
    let j := U.build ε p x
    let g := U.gram ε p x
    j.src = g.src ∧ j.initial = g.initial ∧ j.replay = g.collect ∧
    j.keys = g.keys ∧ j.encode = g.encode ∧ j.decode = g.decode ∧
    (∀ w σ τ, ∀ a ∈ g.geo w ∪ g.short w, (2*a.1+1,a.2) ∈ j.ES w σ τ) ∧
    ∀ w ρ η h i k (s : Code d), 1 ≤ s.length → s.length ≤ cutL p.CQ x.n x.s →
      Fin.last (d+1) ∉ s →
      (j.out.base.succ w ρ η h i k s ↔
        ∃ r ∈ j.issues (w,ρ) η h, r.atStep = i ∧ r.trial = k ∧ j.codec r = s)
def Complete (U : Plan hd Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → Wired hd Q U ε ∧ Spec hd Q (config U.toData ε) ε (U.build ε)
theorem produce_of_plan (U : Plan hd Q) (h : Complete hd Q U) : Produce hd Q :=
  fun ε hε => ⟨config U.toData ε,U.build ε,(h ε hε).2⟩
#print axioms produce_of_plan
end CritFPTAS.CA1B
end

-- B/Registers.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset
variable {N U : Type}
def transposeSign (f : N → Option U) (g : U → Option N) (a : (N → Fin 2) × (U → Fin 2)) :
    (N → Fin 2) × (U → Fin 2) :=
  (fun n => ((f n).map a.2).getD (a.1 n), fun u => ((g u).map a.1).getD (a.2 u))
theorem twice (f : N → Option U) (g : U → Option N)
    (h : ∀ n u, f n = some u ↔ g u = some n) : Function.Involutive (transposeSign f g) := by
  rintro ⟨a,b⟩
  apply Prod.ext
  · funext i
    cases he : f i with
    | none => simp [transposeSign,he]
    | some u => simp [transposeSign,he,(h i u).mp he]
  · funext u
    cases he : g u with
    | none => simp [transposeSign,he]
    | some i => simp [transposeSign,he,(h i u).mpr he]
variable {R : Type} [CommRing R]
def first : List R → R
  | [] => 0
  | x::l => (x-1)*l.prod + first l
def last : List R → R
  | [] => 0
  | x::l => (x-1)+x * last l
theorem first_eq (l : List R) : first l = l.prod-1 := by
  induction l with
  | nil => simp [first]
  | cons x l ih => rw [first,ih,List.prod_cons]; ring
theorem last_eq (l : List R) : last l = l.prod-1 := by
  induction l with
  | nil => simp [last]
  | cons x l ih => rw [last,ih,List.prod_cons]; ring
def earlier (B : ℕ) : List R → R
  | [] => 0
  | x::l => (x-1)*(l.take B).prod + (x-1)*(l.take B).prod*first (l.drop B) + earlier B l
def later : List R → R
  | [] => 0
  | x::l => (x-1)+(x-1)*last l + later l
theorem r13 (B : ℕ) (l : List R) : 1 + earlier B l = l.prod := by
  induction l with
  | nil => simp [earlier]
  | cons x l ih =>
    have hj : (l.take B).prod * (l.drop B).prod = l.prod := by
      rw [← List.prod_append,List.take_append_drop]
    rw [earlier,first_eq,List.prod_cons]
    calc
      _ = (x-1)*((l.take B).prod*(l.drop B).prod)+(1+earlier B l) := by ring
      _ = _ := by rw [hj,ih]; ring
theorem r14 (l : List R) : 1 + later l = l.prod := by
  induction l with
  | nil => simp [later]
  | cons x l ih => rw [later,last_eq,List.prod_cons]; linear_combination ih
theorem remote (a b c : R) :
    1 + later [a,b,c] = a*b*c ∧ 1 + earlier 1 [a,b,c] = a*b*c := by
  simp [r13,r14,mul_assoc]
#print axioms twice
#print axioms r13
#print axioms r14
end CritFPTAS.CA1B
end

-- B/Supplement.lean

noncomputable section
namespace CritFPTAS.SlotD7Diag

open Finset MeasureTheory AH RD14L ConcreteD ConcreteD4 ConcreteD4.D7 SC.Phi
variable {V : Type} [Fintype V] [DecidableEq V] {d m t Q : ℕ}
  {P : DirectedProblem V d} {K2 : PhiConst2} {Sp St Ω : Type}

def tag (b : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (2 * e.1 + b, e.2)

theorem tag_inj (b : ℕ) : Function.Injective (tag b) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  simp [tag] at h
  simp [h]

def plusD (ES : Word d t → Sp → St → Finset (ℕ × ℕ))
    (D : Word d t → Finset (ℕ × ℕ)) (w : Word d t) (σ : Sp) (τ : St) :=
  (ES w σ τ).image (tag 0) ∪ (D w).image (tag 1)

variable (ES : Word d t → Sp → St → Finset (ℕ × ℕ))
    (D : Word d t → Finset (ℕ × ℕ))

theorem ev_plus (w : Word d t) (σ : Sp) (τ : St) (r : ℕ) :
    evCnt (plusD ES D w σ τ) r = evCnt (ES w σ τ) r + evCnt (D w) r := by
  have hdis : Disjoint ((ES w σ τ).image (tag 0)) ((D w).image (tag 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨⟨i,k⟩, _, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,l⟩, _, he⟩ := mem_image.mp hy
    simp [tag] at he
    omega
  unfold evCnt plusD
  rw [filter_union, card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _)),
    filter_image, filter_image, card_image_of_injective _ (tag_inj 0),
    card_image_of_injective _ (tag_inj 1)]
  rfl

theorem stat_meas [MeasurableSpace Ω] (sf : Ω → Sp) (tf : Ω → St)
    (h : StatMeas sf tf ES) : StatMeas sf tf (plusD ES D) := by
  intro w r
  simp only [ev_plus, Nat.cast_add]
  exact (h w r).add measurable_const

theorem stat_count [Fintype Sp] (Z : Word d t → ℝ) (μ : St → Sp → ℝ) {C J : ℝ}
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hZ : ∀ w, 0 ≤ Z w) (hμ : SpinLawProb μ)
    (h : StatN18 P Z C μ ES) (hD : GeoCount P Z J D) :
    StatN18 P Z (C + J) μ (plusD ES D) := by
  intro w hw τ ν hν r
  have hkl := SCProb.kl_nonneg_of_le ν (μ τ) hν.1 (hμ.1 τ) hν.2.2 (by rw [hμ.2 τ, hν.2.1])
  let A := SCProb.kl ν (μ τ) + (Z w + Probe2A5.biasBare P w)
  have hZA : Z w ≤ A := by unfold A; linarith [Probe2A5.biasBare_nonneg P w]
  have hA := (hZ w).trans hZA
  simp only [ev_plus, Nat.cast_add, mul_add, sum_add_distrib]
  rw [← sum_mul, hν.2.1, one_mul]
  calc
    _ ≤ C * Real.exp (C * r) * A + J * Real.exp (J * r) * Z w :=
      add_le_add (h w hw τ ν hν r) (hD w hw r)
    _ ≤ C * Real.exp ((C + J) * r) * A + J * Real.exp ((C + J) * r) * A := by
      have h1 : Real.exp (C * r) ≤ Real.exp ((C + J) * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h2 : Real.exp (J * r) ≤ Real.exp ((C + J) * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) hA)
        (mul_le_mul (mul_le_mul_of_nonneg_left h2 hJ) hZA (hZ w) (by positivity))
    _ = _ := by unfold A; ring

theorem charge_one (A : InstA m K2 P 1)
    (rq : Word d 1 → (Fin 1 → Fin m) → HdA A →
      RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) 1 Q d)
    (E : Word d 1 → Finset V → St13 A → Finset (ℕ × ℕ))
    (hE : ∀ w σ τ, (1,1) ∈ E w σ τ) :
    RqCert A rq (d + 2) 1 3 (EGD P 1 Q) E := by
  classical
  intro w hw ρ η q hq
  refine ⟨fun _ => (1,1), fun y _ => ⟨Or.inr (hE _ _ _), by simpa using hq⟩, ?_⟩
  intro e
  by_cases hQ : q < Q + 1
  · let f : Fin 1 × Fin (4+4) × (Fin q → Fin (d+2)) → ReqIdx 1 Q d :=
      fun a => (a.1, a.2.1, ⟨⟨q,hQ⟩,a.2.2⟩)
    apply le_trans (b := (univ.image f).card)
    · apply card_le_card
      rintro ⟨j,i,⟨n,hn⟩,s⟩ hy
      have heq : n = q := (mem_filter.mp (mem_filter.mp hy).1).2.1
      subst n
      exact mem_image.mpr ⟨(j,i,s),mem_univ _,rfl⟩
    · refine le_trans card_image_le ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, one_mul]
      exact Nat.mul_le_mul_right _ (show 4 + 4 ≤ (1 + q)^3 from
        le_trans (by decide : 4 + 4 ≤ (2:ℕ)^3) (Nat.pow_le_pow_left (by omega) _))
  · have hem : encSet A rq w ρ η q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have heq : (y.2.2.1 : ℕ) = q := (mem_filter.mp hy).2.1
      exact hQ (heq ▸ y.2.2.1.isLt)
    simp [hem]

#print axioms ev_plus
#print axioms stat_meas
#print axioms stat_count
#print axioms charge_one
end CritFPTAS.SlotD7Diag

namespace CritFPTAS.SlotD7Diag

open Finset MeasureTheory AH RD14L ConcreteD ConcreteD4 ConcreteD4.D7 SC.Phi
variable {V : Type} [Fintype V] [DecidableEq V] {d m t Q : ℕ}
  {P : DirectedProblem V d} {K2 : PhiConst2} {Sp St Ω : Type}

def ends (_w : Word d t) : Finset (ℕ × ℕ) := {(0,1), (t,1)}

omit [Fintype V] in
theorem ends_geo (Z : Word d t → ℝ) (hZ : ∀ w, 1 ≤ Z w) :
    GeoCount P Z 2 ends := by
  intro w _ r
  have hcard : evCnt (ends w) r ≤ 2 := by
    refine (card_filter_le _ _).trans ?_
    unfold ends
    exact (card_insert_le _ _).trans (by simp)
  calc
    _ ≤ (2 : ℝ) := by exact_mod_cast hcard
    _ = 2 * (1:ℝ) * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity)) (by norm_num)) (hZ w) (by norm_num) (by positivity)

theorem ends_charge (A : InstA m K2 P 1)
    (rq : Word d 1 → (Fin 1 → Fin m) → HdA A →
      RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) 1 Q d)
    (E : Word d 1 → Finset V → St13 A → Finset (ℕ × ℕ)) :
    RqCert A rq (d + 2) 1 3 (EGD P 1 Q) (plusD E ends) := by
  apply charge_one
  intro w σ τ
  exact mem_union_right _ (mem_image.mpr ⟨(0,1), by simp [ends], rfl⟩)

theorem windows_card (rows : List RowD) :
    ((rows.map RowD.suppWin).foldr (· ∪ ·) (∅ : Finset ℕ)).card ≤ (rows.map RowD.kappa).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ih)
    unfold RowD.suppWin RowD.kappa
    cases h : r.alt with
    | none => simp
    | some a =>
      rcases a with ⟨n,b⟩
      simp only [Nat.card_Icc]
      omega

theorem site_bound (I : IRec d) (K : PhiConst) (t C : ℕ)
    (h : I.tkind = .wall → (I.pad K).card ≤ (C + 1) * I.cost K) :
    (siteSet t (I.supp K)).card ≤ (C + 2) * I.cost K := by
  have hp : (I.pad K).card ≤ (C + 1) * I.cost K := by
    by_cases hw : I.tkind = .wall
    · exact h hw
    · rw [Nat.add_mul,one_mul]
      simp only [IRec.cost, if_neg hw]
      omega
  have ht : I.tgts.card ≤ I.rows.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  have hw : I.wins.card ≤ (I.rows.map RowD.kappa).sum := windows_card _
  have hc : (I.rows.map RowD.kappa).sum + I.rows.length ≤ I.cost K := by
    unfold IRec.cost
    omega
  refine card_image_le.trans ?_
  unfold IRec.supp
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) ht).trans ?_)
  rw [show C + 2 = (C+1)+1 from rfl, Nat.add_mul _ 1, one_mul]
  omega

#print axioms ends_geo
#print axioms ends_charge
#print axioms site_bound
end CritFPTAS.SlotD7Diag

namespace CritFPTAS.SlotD7Diag
open Finset SC.Phi

theorem cluster_bound {d : ℕ} {Pc Nm : Type} (R : Finset Pc) (F : Finset Nm)
    (i : Pc → IRec d) (pad : Nm → Finset ℕ) (K : PhiConst) (t C : ℕ)
    (h : ∀ x ∈ R, (i x).tkind = .wall → ((i x).pad K).card ≤ (C + 1) * (i x).cost K) :
    (R.biUnion (fun x => siteSet t ((i x).supp K)) ∪ F.biUnion (fun n => siteSet t (pad n))).card ≤
      (C+2) * ((∑ x ∈ R, (i x).cost K) + ((∑ x ∈ R, (i x).aux) +
        (∑ n ∈ F, (siteSet t (pad n)).card))) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_biUnion_le card_biUnion_le).trans ?_)
  have hh := Finset.sum_le_sum (s := R) (fun x hx => site_bound (i x) K t C (h x hx))
  rw [← Finset.mul_sum] at hh
  rw [Nat.mul_add, Nat.mul_add]
  refine Nat.add_le_add hh (le_add_left ?_)
  exact Nat.le_mul_of_pos_left _ (by omega)
#print axioms cluster_bound
end CritFPTAS.SlotD7Diag
/-! V2 checks in Q. Endpoints 0,t. pivots.md:12–32,127–144. -/
namespace CritFPTAS.CA1B
set_option maxHeartbeats 1600000
def init (a b : ℚ) := 1+b*(1/3-a)/(1-1/3)
def side (a s b v : ℚ) := 1+(1-a-2*s)*(b*(1/3+v)+(1-b)*v/(1-1/3))
def raw1 (a s b v : ℚ) := init a b * side a s b v
def sw1 (f : ℚ → ℚ) (z : ℚ) := f 0 + z*(f 1-f 0)
def edge (b v : ℚ) := (5*raw1 0 0 b v + 4*raw1 1 0 b v)/9
def fork (b v : ℚ) := (5*raw1 0 0 b v + 20*raw1 0 1 b v + 4*raw1 1 0 b v)/29
theorem oneEdge (z v : ℚ) : sw1 (fun b => edge b v) z = 1 + (5/6)*v + z/9 := by
  unfold sw1 edge raw1 init side
  ring
theorem twoEdges (z v : ℚ) : sw1 (fun b => fork b v) z = 1 - (45/58)*v + z/29 := by
  unfold sw1 fork raw1 init side
  ring
theorem liveOrders : ((5:ℚ)/6 * (0 - 1/3) = -5/18) ∧
    ((5:ℚ)/6 * (1 - 2/3) = 5/18) ∧ ((5:ℚ)/6 * (2/3 - 1/3) = 5/18) ∧
    (5:ℚ)/6 * (1/3-1/3) = 5/6 * (1/2-1/3) + 5/6 * (1/3-1/2) := by norm_num
def raw2 (a c b e v w : ℚ) :=
  raw1 a 0 b v * (1+(e+(1-e)*b/3)*(1-a-2*c)) * side c 0 e w
def chain (v w b e : ℚ) :=
  (5*raw2 0 0 b e v w + 4*raw2 0 1 b e v w + 20*raw2 1 0 b e v w)/29
def sw2 (f : ℚ → ℚ → ℚ) (p q : ℚ) :=
  f 0 0 + p*(f 1 0 + f 0 1 - 2*f 0 0) + q*(f 1 1 - f 1 0 - f 0 1 + f 0 0)
/-- Middle R-1 raw bits all one with mass h. Outside bits independent. -/
theorem twoWindows (f : ℚ → ℚ → ℚ) (h z : ℚ) :
    (1-h)*f 0 0 + h*((1-z)^2*f 0 0 + z*(1-z)*(f 1 0+f 0 1) + z^2*f 1 1)
      = sw2 f (h*z) (h*z*z) := by unfold sw2; ring
theorem p3 (z : ℚ) (R : ℕ) :
    sw2 (chain 0 0) (z^R) (z^(R+1)) = 1+(2*z^R - 9*z^(R+1))/87 := by
  norm_num [sw2,chain,raw2,raw1,init,side]
  <;> ring
theorem p3order (v w r : ℚ) :
    chain v (w+r) 0 0 - chain v w 0 0 = 75/58*r + 45/116*v*r := by
  unfold chain raw2 raw1 init side
  ring
theorem proposal (B a : ℚ) (hB : B ≠ 0) :
    (1+B*a)/B + (1-1/B) = 1+a := by field_simp; ring
theorem receivers : (2:ℚ) * (1/2) = 1 ∧ (1:ℚ)*(1/2) ≠ 1 := by norm_num
theorem budget {A H L Q : ℕ} (h : H ≤ 2 * L) (q : 2*A*L ≤ Q) : A*H ≤ Q :=
  calc A*H ≤ A*(2*L) := Nat.mul_le_mul_left A h
       _ = 2*A*L := by ring
       _ ≤ Q := q
#print axioms oneEdge
#print axioms twoEdges
#print axioms liveOrders
#print axioms twoWindows
#print axioms p3
#print axioms p3order
#print axioms proposal
#print axioms receivers
#print axioms budget
end CritFPTAS.CA1B
end

-- B/Covers.lean
noncomputable section
open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
namespace CritFPTAS.ConcreteD.Adv

/-- The square of a maximum of absolute values is at most the sum of squares. -/
theorem sup_sq_le_sum {ι : Type} (F : Finset ι) (f : ι → ℝ) :
    ((F.sup fun i => Real.toNNReal |f i| : NNReal) : ℝ) ^ 2 ≤ ∑ i ∈ F, f i ^ 2 := by
  rcases F.eq_empty_or_nonempty with h | h
  · subst h; simp
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup F h (fun i => Real.toNNReal |f i|)
    rw [heq, Real.coe_toNNReal _ (abs_nonneg _), sq_abs]
    exact Finset.single_le_sum (f := fun i => f i ^ 2) (fun j _ => sq_nonneg _) hi

/-- The maximum-type envelope is covered by the subinterval forecasts with `C_W = 1` (`max² ≤ Σ`). -/
theorem wcover_rows_proof {d : ℕ} : WCoverRowsStmt d := by
  refine ⟨1, one_pos, ?_⟩
  intro V _ _ m K2 P t A Cm Cp co nR rep w hw σ τ s hs m' hm'
  simp only [ofStatic, wStat, one_mul]
  convert sup_sq_le_sum _ (fun i => bvR P Cm Cp w (repAt A rep w τ) σ i) using 2
  congr

end CritFPTAS.ConcreteD.Adv


/-! # ConcreteD node proof: `bcover_rows` (`readout.md:72`) -/

namespace CritFPTAS.ConcreteD.Adv

open CritFPTAS.ConcreteD CritFPTAS.AH

/-- The slot values are covered by the directional rows with `C = 1`, `B = 0` (`readout.md:72`). -/
theorem bcover_rows_proof {d : ℕ} : BCoverRowsStmt d := by
  refine ⟨1, 0, one_pos, le_rfl, ?_⟩
  intro V _ _ m K2 P t A Cm Cp co nR rep Zw w _ σ τ
  have hfilt :
      ((ofStatic A Cm Cp rep).rows w τ).filter (fun i => (ofStatic A Cm Cp rep).len w τ i = 0) =
        (Finset.univ : Finset (Fin (t + 1) × Fin d)).image Sum.inr := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    cases i with
    | inl p =>
      simp only [ofStatic, rowsV, Finset.mem_filter, Finset.mem_univ, true_and, Idx13.valid,
        Idx13.len, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨⟨h1, _⟩, h0⟩
      omega
    | inr q =>
      simp [ofStatic, rowsV, Idx13.valid, Idx13.len]
  simp only [AH.bslSumW, one_mul, zero_mul, add_zero]
  refine le_of_eq ?_
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h), Fintype.sum_prod_type,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [ofStatic, bsStat, j.isLt, ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end CritFPTAS.ConcreteD.Adv



/-! # ConcreteD node proof: `meas_rows` (D29; `stops.md:3`, root `SC.Phi.N2.act_measurable`) -/

namespace CritFPTAS.ConcreteD.Adv

open MeasureTheory CritFPTAS.SC.Phi

/-- Measurability of the row forecast data at `(σ′, datOf, atom)` (`stops.md:3`). -/
theorem meas_rows_proof {d : ℕ} : MeasRowsStmt d := by
  intro V _ _ m K2 P t A hK Cm Cp co nR rep
  have hhm : Measurable A.K.hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
  have hΦ : Measurable fun η : HdA A =>
      (sp13 A η, datOf P A.K A.X.toV2 (SCB26.phiEnv A.K A.X.toV2 η.1), η.2) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd)
    · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
    · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      · exact measurable_fst.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      · exact (N2.act_measurable P hhm).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  refine ⟨fun w s' m' => ?_, fun w j x' => ?_⟩
  · change Measurable ((fun p : Finset V × StopsDat A.K A.X.toV2 × AtomA A =>
        wStat P Cm Cp w (rep w p.2.1 p.2.2) p.1 s' m') ∘
      fun η : HdA A => (sp13 A η, datOf P A.K A.X.toV2 (SCB26.phiEnv A.K A.X.toV2 η.1), η.2))
    exact (measurable_of_finite _).comp hΦ
  · change Measurable ((fun p : Finset V × StopsDat A.K A.X.toV2 × AtomA A =>
        bsStat P Cm Cp w (rep w p.2.1 p.2.2) p.1 j x') ∘
      fun η : HdA A => (sp13 A η, datOf P A.K A.X.toV2 (SCB26.phiEnv A.K A.X.toV2 η.1), η.2))
    exact (measurable_of_finite _).comp hΦ

end CritFPTAS.ConcreteD.Adv
end

-- B/Targets.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset AH SC.Phi ConcreteCA1 ReadoutAsm ReadoutAsm4 ConcreteD RD14L
set_option maxHeartbeats 2400000
variable {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m}
def Each (U : Plan hd Q) (target : (ε : ℝ) → (b : More d m) → (p : Par) →
    (x : Instc d) → Books hd Q b p x → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ p x, allowed ε (config U.toData ε) p x →
    target ε (config U.toData ε) p x (U.build ε p x)
structure Stage2 (U : Plan hd Q) : Prop where
  wire : ∀ ε : ℝ, 0 < ε → Wired hd Q U ε
  price : ∀ ε : ℝ, 0 < ε → Price hd Q ε (config U.toData ε)
  syntaxOK : Each U (fun _ => Syntax hd Q)
  bundle : Each U (fun _ b p x _ => Bundle hd Q b p x)
  rows : Each U (fun _ => Rows hd Q)
  representation : Each U (fun _ => Rep hd Q)
  grouped : Each U (fun _ => Grouped hd Q)
  expand : Each U (fun _ b p x _ => Expand hd Q b p x)
  charges : Each U (fun _ => Charges hd Q)
  fields : Each U (fun ε b p x j => EndFields hd Q b p x j ε)
theorem assemble (U : Plan hd Q) (s : Stage2 U) : Complete hd Q U := by
  intro ε h
  refine ⟨s.wire ε h,s.price ε h,?_⟩
  intro p x hx
  exact ⟨s.syntaxOK ε h p x hx,s.bundle ε h p x hx,s.rows ε h p x hx,
    s.representation ε h p x hx,s.grouped ε h p x hx,s.expand ε h p x hx,
    s.charges ε h p x hx,s.fields ε h p x hx⟩
def DesignGoal : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Q : Quadrature d m), ∃ U : Plan hd Q, Stage2 U
theorem route (h : DesignGoal) (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Q : Quadrature d m) :
    Produce hd Q := by
  obtain ⟨U,hU⟩ := h d hd m Q
  exact produce_of_plan hd Q U (assemble U hU)
variable {V Sp St : Type} [Fintype V] [DecidableEq V] {t L : ℕ}
theorem directSmall (S : ReqSys d t m L) (P : DirectedProblem V d) (ht : t ≤ 2)
    (sf : S.Ω → Sp) (tf : S.Ω → St) (EG : Word d t → Finset (ℕ × ℕ))
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) (hE : ∀ w σ τ, (1,1) ∈ ES w σ τ) :
    SuccCharge S P (d + 2) 1 4 sf tf EG ES := by
  classical
  intro w hw ρ η h q hq
  refine ⟨fun _ => (1,1), fun y _ => ⟨Or.inr (hE _ _ _), by simpa using hq⟩, ?_⟩
  intro e
  by_cases hQ : q < L + 1
  · let f : Fin t × Fin (4+4) × (Fin q → Fin (d+2)) → ReqIdx t L d :=
      fun a => (a.1, a.2.1, ⟨⟨q,hQ⟩,a.2.2⟩)
    apply le_trans (b := (univ.image f).card)
    · apply card_le_card
      rintro ⟨j,i,⟨n,hn⟩,s⟩ hy
      have heq : n = q := (mem_filter.mp (mem_filter.mp hy).1).2.1
      subst n
      exact mem_image.mpr ⟨(j,i,s),mem_univ _,rfl⟩
    · refine le_trans card_image_le ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (show t * (4 + 4) ≤ (1 + q)^4 from
        le_trans (by omega : t * (4 + 4) ≤ (2:ℕ)^4) (Nat.pow_le_pow_left (by omega) _))
  · have hem : S.succSet w ρ η h q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have heq : (y.2.2.1 : ℕ) = q := (mem_filter.mp hy).2.1
      exact hQ (heq ▸ y.2.2.1.isLt)
    simp [hem]
#print axioms route
#print axioms directSmall
end CritFPTAS.CA1B
end

-- B/Audit.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset AH SC.Phi ConcreteCA1 ReadoutAsm ReadoutAsm4 ConcreteD
set_option maxHeartbeats 2200000
theorem stress_admitted {m : ℕ} (Q : Quadrature 2 m) (U : Plan (by decide : 2 ≤ 2) Q)
    (B t : ℕ) (ht : 1 ≤ t) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V 2) :
    ∃ (ε : ℝ) (p : Par) (D : V → ℚ), 0 < ε ∧ B < ConcreteCA1.L.RThrT 2 ε ∧ p.R = 1 ∧
      let b := config U.toData ε
      let x : Instc 2 := ⟨V,P,D,Fintype.card V,t,1/4,0⟩
      allowed ε b p x ∧ (selected b p x).D.R₀ = 1 := by
  obtain ⟨ε,he,hr⟩ := CritFPTAS.Adv.unbounded B
  obtain ⟨p,D,hp,ha⟩ := admitted (by decide : 2 ≤ 2) (config U.toData ε) ε P t 1 ht le_rfl
  exact ⟨ε,p,D,he,hr,hp,ha,rfl⟩
theorem edge_pressure {m : ℕ} (Q : Quadrature 2 m) (U : Plan (by decide : 2 ≤ 2) Q)
    (s : Stage2 U) (ε : ℝ) (hε : 0 < ε) (R : ℕ) (hR : 1 ≤ R) :
    let b := config U.toData ε
    ∃ (p : Par) (D : Fin 2 → ℚ) (ρ : Fin 1 → Fin m),
      let x : Instc 2 := ⟨Fin 2,ConcreteCA1.S2Expand.Probe.edge,D,2,1,1/4,0⟩
      let A := (family (by decide) Q b p x).instA p x
      let F := (mkIn4Pi A.K x.P A.X A.Gn A.Vl (SCB25.piBare x.P)).phi A.K 1 1
        (ConcreteCA1.S2Expand.Probe.first,ρ)
      p.R = R ∧ (∀ τ, (1,1) ∈ (U.build ε p x).ES ConcreteCA1.S2Expand.Probe.first ∅ τ ∧
        (3,1) ∈ (U.build ε p x).ES ConcreteCA1.S2Expand.Probe.first ∅ τ) ∧ F ![0,0,1] 1 1 ≠ F ![0,0,0] 1 1 := by
  intro b
  obtain ⟨p,D,hp,ha⟩ := admitted (by decide : 2 ≤ 2) b ε ConcreteCA1.S2Expand.Probe.edge 1 R le_rfl hR
  let x : Instc 2 := ⟨Fin 2,ConcreteCA1.S2Expand.Probe.edge,D,2,1,1/4,0⟩
  have hx : allowed ε b p x := by simpa [x] using ha
  obtain ⟨ρ⟩ := ConcreteCA1.S2Expand.Probe.rhoExists Q
  have hc := s.charges ε hε p x hx
  have h := (s.expand ε hε p x hx ConcreteCA1.S2Expand.Probe.first ρ
    ConcreteCA1.S2Expand.Probe.live).2
  refine ⟨p,D,ρ,hp,?_,?_⟩
  · intro τ
    exact hc.2.2.1 _ _ τ
  · have h1 := h ![0,0,1]
    have h0 := h ![0,0,0]
    exact fun heq => ConcreteCA1.S2Expand.Probe.nonconstant Q (hp.symm ▸ hR : 1 ≤ p.R) ρ
      (h1.symm.trans (heq.trans h0))
#print axioms stress_admitted
#print axioms edge_pressure
#print axioms ConcreteD.Adv.wcover_rows_proof
#print axioms ConcreteD.Adv.bcover_rows_proof
#print axioms ConcreteD.Adv.meas_rows_proof
#print axioms ConcreteD.Adv.n16_stat
#print axioms ConcreteD.Adv.n17_transfer
#print axioms assemble
#print axioms external_ok
#print axioms union_cost
#print axioms packed
#print axioms paired
#print axioms atQ
#print axioms remote
end CritFPTAS.CA1B
end

-- B/Closure.lean
noncomputable section
namespace CritFPTAS.CA1B
open AH MSATab MSA
set_option maxHeartbeats 2200000
theorem accuracy (producer : DesignGoal) (br : PosBridge) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  by
    obtain ⟨m,⟨Q⟩⟩ := exists_quadrature d
    exact liveP hd Q (SCClkSib.sibRest_uncond hd) br (route producer d hd m Q)
theorem explicitTable (producer : DesignGoal) (br : NatBridge) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ (tabQ (d := d)) tp := by
  obtain ⟨m,⟨Q⟩⟩ := exists_quadrature d
  exact tableP hd Q (SCClkSib.sibRest_uncond hd) br (route producer d hd m Q)
#print axioms accuracy
#print axioms explicitTable
end CritFPTAS.CA1B
end

-- B/Gate.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset AH SC.Phi ConcreteCA1 ReadoutAsm ReadoutAsm4 ConcreteD
set_option maxHeartbeats 2300000
def funded {d m : ℕ} (b : More d m) (p : Par) (x : Instc d) : Prop :=
  (b.K.Caux + 1) * cutL p.CH x.n x.s ≤ cutL p.Ccap x.n x.s ∧
  (b.K.Creq + 1) * cutL p.CH x.n x.s ≤ cutL p.CQ x.n x.s
theorem enlarge {d m : ℕ} (b : More d m) (ε : ℝ) (p : Par) (x : Instc d)
    (h : allowed ε b p x) :
    ∃ p' : Par, p'.R = p.R ∧ allowed ε b p' x ∧ funded b p' x := by
  rcases h with ⟨hr,hrb,hbe,he,ha,hCH,hCQ,hs,hs',hx⟩
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let q := max p.CQ ((2*((b.K.Creq+1:ℕ):ℝ))*p.CH)
  let c := max p.Ccap ((2*((b.K.Caux+1:ℕ):ℝ))*p.CH)
  let p' := {p with CQ := q, Ccap := c}
  refine ⟨p',rfl,⟨hr,hrb,hbe,he,⟨h1,h2,h3,h4,h5,h6,?_,?_,h9⟩,hCH,?_,hs,hs',hx⟩,?_,?_⟩
  · exact h7.trans (le_max_left _ _)
  · exact h8.trans (le_max_left _ _)
  · exact hCQ.trans (le_max_left _ _)
  · exact ceil_budget hs hs' hCH (le_max_right _ _)
  · exact ceil_budget hs hs' hCH (le_max_right _ _)
theorem funded_stress {m : ℕ} (Q : Quadrature 2 m) (U : Plan (by decide : 2 ≤ 2) Q)
    (B t : ℕ) (ht : 1 ≤ t) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V 2) :
    ∃ (ε : ℝ) (p : Par) (D : V → ℚ), 0 < ε ∧ B < ConcreteCA1.L.RThrT 2 ε ∧ p.R = 1 ∧
      let b := config U.toData ε
      let x : Instc 2 := ⟨V,P,D,Fintype.card V,t,1/4,0⟩
      allowed ε b p x ∧ funded b p x ∧ (selected b p x).D.R₀ = 1 := by
  obtain ⟨ε,he,hr⟩ := CritFPTAS.Adv.unbounded B
  obtain ⟨p,D,hp,ha⟩ := admitted (by decide : 2 ≤ 2) (config U.toData ε) ε P t 1 ht le_rfl
  obtain ⟨p2,hp2,h2,hf⟩ := enlarge _ _ _ _ ha
  exact ⟨ε,p2,D,he,hr,hp2.trans hp,h2,hf,rfl⟩
theorem funded_edge {m : ℕ} (Q : Quadrature 2 m) (U : Plan (by decide : 2 ≤ 2) Q)
    (s : Stage2 U) (ε : ℝ) (hε : 0 < ε) (R : ℕ) (hR : 1 ≤ R) :
    let b := config U.toData ε
    ∃ (p : Par) (D : Fin 2 → ℚ) (ρ : Fin 1 → Fin m),
      let x : Instc 2 := ⟨Fin 2,ConcreteCA1.S2Expand.Probe.edge,D,2,1,1/4,0⟩
      let A := (family (by decide) Q b p x).instA p x
      let F := (mkIn4Pi A.K x.P A.X A.Gn A.Vl (SCB25.piBare x.P)).phi A.K 1 1
        (ConcreteCA1.S2Expand.Probe.first,ρ)
      p.R = R ∧ allowed ε b p x ∧ funded b p x ∧ (∀ τ, (1,1) ∈ (U.build ε p x).ES ConcreteCA1.S2Expand.Probe.first ∅ τ ∧
        (3,1) ∈ (U.build ε p x).ES ConcreteCA1.S2Expand.Probe.first ∅ τ) ∧ F ![0,0,1] 1 1 ≠ F ![0,0,0] 1 1 := by
  intro b
  obtain ⟨p0,D,hp0,ha0⟩ := admitted (by decide : 2 ≤ 2) b ε ConcreteCA1.S2Expand.Probe.edge 1 R le_rfl hR
  obtain ⟨p,hp1,ha,hf⟩ := enlarge _ _ _ _ ha0
  have hp := hp1.trans hp0
  let x : Instc 2 := ⟨Fin 2,ConcreteCA1.S2Expand.Probe.edge,D,2,1,1/4,0⟩
  have hx : allowed ε b p x := by simpa [x] using ha
  obtain ⟨ρ⟩ := ConcreteCA1.S2Expand.Probe.rhoExists Q
  have hc := s.charges ε hε p x hx
  have h := (s.expand ε hε p x hx ConcreteCA1.S2Expand.Probe.first ρ
    ConcreteCA1.S2Expand.Probe.live).2
  refine ⟨p,D,ρ,hp,hx,by simpa [x] using hf,?_,?_⟩
  · intro τ
    exact hc.2.2.1 _ _ τ
  · have h1 := h ![0,0,1]
    have h0 := h ![0,0,0]
    exact fun heq => ConcreteCA1.S2Expand.Probe.nonconstant Q (hp.symm ▸ hR : 1 ≤ p.R) ρ
      (h1.symm.trans (heq.trans h0))
#print axioms enlarge
#print axioms funded_stress
#print axioms funded_edge
end CritFPTAS.CA1B
end

-- B/Keys.lean
noncomputable section
namespace CritFPTAS.CA1B
open SC.Phi SC.KID AH
variable {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
structure Relative (V : Type) (d : ℕ) where
  atVertex : V
  site : ℤ
  start : ℤ
  len : ℕ
  off : ℕ
  marks : List ℤ
  kind : NK d
  shape : ℕ × ℕ × ℕ
  deriving DecidableEq
def relative (v : V) (i : ℕ) (n : NameKey d) : Relative V d :=
  ⟨v, (n.site:ℤ) - i, (n.st:ℤ) - i, n.len, n.off,
    n.marks.map (fun m => (m:ℤ) - i), n.kind, n.shape⟩
def absolute (i : ℕ) (x : Relative V d) : NameKey d :=
  ⟨(x.site + i).toNat, (x.start + i).toNat, x.len, x.off,
    x.marks.map (fun m : ℤ => (m + (i:ℤ)).toNat), x.kind, x.shape.1, x.shape.2.1, x.shape.2.2⟩
theorem recover (v : V) (i : ℕ) (n : NameKey d) :
    absolute i (relative v i n) = n := by
  have hm (xs : List ℕ) :
      (xs.map (fun m => (m:ℤ) - i)).map (fun m : ℤ => (m + (i:ℤ)).toNat) = xs := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have hy : ((y:ℤ) - (i:ℤ) + (i:ℤ)).toNat = y := by omega
      exact congrArg₂ List.cons hy ih
  cases n
  simp only [relative, absolute, NameKey.shape, hm, sub_add_cancel, Int.toNat_natCast]
def byPivot (P : DirectedProblem V d) (w : Word d t) (i : Fin (t+1)) (n : NameKey d) :=
  relative (bareVtx P w i) i n
theorem separated (P : DirectedProblem V d) (w : Word d t) (h : (P.bareRun w).isSome)
    (i j : Fin (t+1)) (a b : NameKey d) (he : byPivot P w i a = byPivot P w j b) :
    i = j ∧ a = b := by
  have hv : bareVtx P w i = bareVtx P w j := congrArg Relative.atVertex he
  have hij : i = j := Fin.ext ((bare_path_simple P w).2 h i j
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hv)
  subst j
  exact ⟨rfl, (recover _ i a).symm.trans ((congrArg (absolute i) he).trans (recover _ i b))⟩
theorem scheduled {H : ℕ} (P : DirectedProblem V d) (w : Word d t) (hw : P.live w)
    {i j : SchedInterval (t+1) H} {a b : NameKey d}
    (he : byPivot P w (procTime i) a = byPivot P w (procTime j) b) : a = b :=
  (separated P w ((bare_path_simple P w).1 hw) _ _ _ _ he).2
theorem signMatching {N U : Type} (f : N → U) (hf : Function.Injective f) :
    ∃ g : U → Option N, (∀ n u, some (f n) = some u ↔ g u = some n) ∧
      Function.Involutive (transposeSign (fun n => some (f n)) g) := by
  classical
  let g : U → Option N := fun u => if h : ∃ n, f n = u then some h.choose else none
  have hg (n : N) (u : U) : some (f n) = some u ↔ g u = some n := by
    by_cases h : ∃ m, f m = u
    · rw [show g u = some h.choose from dif_pos h, Option.some.injEq, Option.some.injEq]
      exact ⟨fun e => hf (h.choose_spec.trans e.symm), fun e => (congrArg f e.symm).trans h.choose_spec⟩
    · simp [g,h,show f n ≠ u from fun e => h ⟨n,e⟩]
  exact ⟨g,hg,twice _ _ hg⟩
#print axioms recover
#print axioms separated
#print axioms scheduled
#print axioms signMatching
end CritFPTAS.CA1B
end

namespace CritFPTAS.MilestoneAAsm
open MSA MSATab MSA.FPTASInputQ
set_option maxHeartbeats 3000000
theorem viaB (producer : CA1B.DesignGoal) (br : CA1B.NatBridge) :
    MilestoneAHeadline κA pureFixed mirrorFixed := by
  intro Δ hΔ
  have hd : 2 ≤ Δ - 1 := by omega
  have he : Δ - 1 + 1 = Δ := by omega
  obtain ⟨r,tab,Km,C,a,CJ,tp,hVQ⟩ := CA1B.explicitTable producer br hd
  have hB := MSA.N.hyb_body hd tab MSATab.tabQ tp hVQ
  obtain ⟨K, -, hAcc', hBd⟩ := MSA.N.acc_kit hd MSATab.tabQ tab tp hB
  have hAcc := coreOf_accuracy MSATab.tabQ K hBd.1 hBd.2.1 hAcc'
  obtain ⟨Ct, hT⟩ := MSA.N.coreM_time_proof _ (kitQ_ok (Δ - 1)) K hBd
  refine ⟨K, (Polynomial.X + Polynomial.C 2) ^ Ct, ?_⟩
  rw [mirrorFixed_eq]
  refine ⟨MSA.N.coreM_val _ (kitQ_ok (Δ - 1)) K, ?_, ?_⟩
  · intro x hx hm
    exact hAcc x (by rw [he]; exact hx) hm
  · intro x
    rw [polyPow_eval]
    exact hT x
#print axioms viaB
end CritFPTAS.MilestoneAAsm
