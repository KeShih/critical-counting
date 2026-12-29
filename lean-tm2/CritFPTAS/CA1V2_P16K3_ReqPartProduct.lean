import CritFPTAS.CA1V2_P16K3_ReqEdges
import CritFPTAS.CA1V2_P16K_P1_Peel

/-! Regroup the shares of the active Z4 entries on a single placement.
Keep the replay and cover factors on their original parts. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 altAgyR2 P16K.P3acx ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 4096

variable {d m : ℕ}

theorem flat_prod (x : Instc d) (c : List (Part d x.t)) (F : P7.Entry d → ℝ) :
    (∏ i : Fin c.length, ∏ q : Fin (D4.rows (c.get i).recd).length,
      F ((c.get i).recd,(D4.rows (c.get i).recd).get q)) =
    ∏ o : P7.Occ x c, F ((P7.ordered x c).get o) := by
  have hconv {X : Type} (l : List X) (f : X → ℝ) :
      (∏ i : Fin l.length, f (l.get i)) = (l.map f).prod := by
    rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
    rfl
  let A := fun I : Part d x.t => ((D4.rows I.recd).map fun q => F (I.recd,q)).prod
  rw [hconv (P7.ordered x c) F]
  refine Eq.trans (b := (c.map A).prod) ?_ ?_
  · rw [← hconv]
    exact prod_congr rfl fun i _ => hconv _ (fun q => F ((c.get i).recd,q))
  · unfold P7.ordered
    induction c with
    | nil => rfl
    | cons I c ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
      rw [List.map_map]
      rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "β₀" => (D0.tube hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "f₀" => (canonPart L₀ p)
local notation "T₀" => (CanonPart d x.t)

def localQuote (I : Part d x.t) :=
  β₀ ^ degTotal I.intrinsic * Real.exp β₀ ^ I.cost *
    ‖D9.replay L₀ p x w y₀ false I * D8.coverFactor L₀ p x w y₀ I‖

local notation "U₀" => (localQuote hd Q ε h p x w η a)

theorem quote_prod (c : List (Part d x.t)) :
    (∏ i : Fin c.length, U₀ (c.get i)) =
      β₀ ^ degTotal (D8.uGrade c) * Real.exp β₀ ^ D8.zGrade c *
        ‖Readers.outer L₀ p x w c η a‖ := by
  have Hc : (∏ i : Fin c.length, U₀ (c.get i)) = (c.map U₀).prod := by
    rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
    rfl
  rw [Hc]
  clear Hc
  have hsplit (I : Part d x.t) (l : List (Part d x.t)) :
      degTotal (D8.uGrade (I::l)) = degTotal I.intrinsic + degTotal (D8.uGrade l) := by
    rw [D8.uGrade,List.map_cons,List.sum_cons]
    change (I.intrinsic.1 + (D8.uGrade l).1) +
      (I.intrinsic.2.1 + (D8.uGrade l).2.1) + (I.intrinsic.2.2 + (D8.uGrade l).2.2) = _
    unfold degTotal
    omega
  have hassociate (m n r s z b : ℝ) :
      m * n * r * (s * z * b) = m * s * (n * z) * (r * b) := by ac_rfl
  induction c with
  | nil => simp [D8.uGrade,D8.zGrade,degTotal,Readers.outer]
  | cons I c ih =>
    rw [List.map_cons,List.prod_cons,ih,hsplit,pow_add]
    rw [show D8.zGrade (I::c) = I.cost + D8.zGrade c by simp [D8.zGrade],pow_add]
    unfold Readers.outer
    dsimp only
    rw [List.map_cons,List.prod_cons,norm_mul]
    exact hassociate _ _ _ _ _ _

def edgeRow (c : List (Part d x.t)) (e : P7.Entry d) : ℝ :=
  if A₀ e then ∑ j : Fin c.length,
    edgePrice hd Q ε h p x w (targets hd Q ε h p x c) e (f₀ (c.get j)) else 1

local notation "E₀" => (edgeRow hd Q ε h p x w η)

theorem edgeRow_nn (c : List (Part d x.t)) (e : P7.Entry d) : 0 ≤ E₀ c e :=
  ite_nonneg (sum_nonneg fun _ _ => edgePrice_nn ..) zero_le_one

def componentRows (W : T₀ → ℝ) (c : List (Part d x.t)) : ℝ :=
  ∏ i : Fin c.length, W (f₀ (c.get i)) *
    ∏ q : Fin (D4.rows (c.get i).recd).length, E₀ c ((c.get i).recd,(D4.rows (c.get i).recd).get q)

def componentCost (W : T₀ → ℝ) (γ : Ω₀) : ℝ :=
  componentRows hd Q ε h p x w η W (c₀ γ) *
    Real.exp (δ₀ * (fp hd Q ε h p x w γ.1).card) *
    2 ^ (dts hd Q ε h p x w γ.1).card *
    altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card

local notation "B₀" => (componentCost hd Q ε h p x w η)

theorem component_nn (W : T₀ → ℝ) (hW : ∀ u, 0 ≤ W u) (γ : Ω₀) : 0 ≤ B₀ W γ :=
  mul_nonneg (mul_nonneg (mul_nonneg
    (prod_nonneg fun i _ => mul_nonneg (hW _) (prod_nonneg fun q _ => edgeRow_nn ..))
    (Real.exp_pos _).le) (by positivity)) (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem part_ne {W : T₀ → ℝ} {γ : Ω₀} (hγ : B₀ W γ ≠ 0) {I : Part d x.t} (hI : I ∈ c₀ γ) :
    W (f₀ I) ≠ 0 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  intro he
  have hz : componentRows hd Q ε h p x w η W (c₀ γ) = 0 := by
    unfold componentRows
    exact prod_eq_zero (mem_univ i) (by rw [he,zero_mul])
  apply hγ
  rw [componentCost,hz,zero_mul,zero_mul,zero_mul]

variable (hx : OK (plan hd Q ε h).K ε p x)

include hx in
theorem canon_inj (γ : Ω₀) :
    Function.Injective (fun i : Fin (c₀ γ).length => f₀ ((c₀ γ).get i)) := by
  have hi := placed_canon_get_injective hd Q ε h p x w hx (P1.ePl hd Q ε h p x w hx γ.1)
  rw [P1.ePl_spec] at hi
  exact hi

theorem rows_of_split {c : List (Part d x.t)} (W : T₀ → ℝ) (P : P7.Entry d → ℝ)
    (hW : ∀ I ∈ c, W (f₀ I) = U₀ I *
      ∏ q : Fin (D4.rows I.recd).length, P (I.recd,(D4.rows I.recd).get q))
    (hP : ∀ o : P7.Occ x c, P ((P7.ordered x c).get o) * E₀ c ((P7.ordered x c).get o) =
        capped hd Q ε h p x w η H c o) :
    componentRows hd Q ε h p x w η W c =
      β₀ ^ degTotal (D8.uGrade c) * Real.exp β₀ ^ D8.zGrade c *
        ‖Readers.outer L₀ p x w c η a‖ * ∏ o : P7.Occ x c, capped hd Q ε h p x w η H c o := by
  have hpart : (∏ i : Fin c.length, W (f₀ (c.get i))) =
      ∏ i : Fin c.length, U₀ (c.get i) *
      ∏ q : Fin (D4.rows (c.get i).recd).length, P ((c.get i).recd,(D4.rows (c.get i).recd).get q) :=
    prod_congr rfl (fun i _ => hW (c.get i) (List.get_mem c i))
  unfold componentRows
  rw [prod_mul_distrib, hpart, prod_mul_distrib, quote_prod, mul_assoc (_ * _ * ‖_‖)]
  rw [flat_prod x c P, flat_prod x c (E₀ c), ← prod_mul_distrib]
  exact congrArg (fun z : ℝ => β₀ ^ degTotal (D8.uGrade c) * Real.exp β₀ ^ D8.zGrade c *
    ‖Readers.outer L₀ p x w c η a‖ * z) (prod_congr rfl fun o _ => hP o)

theorem cost_of_rows (γ : Ω₀) (W : T₀ → ℝ)
    (hnd : (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup)
    (hR : componentRows hd Q ε h p x w η W (c₀ γ) =
      β₀ ^ degTotal (D8.uGrade (c₀ γ)) * Real.exp β₀ ^ D8.zGrade (c₀ γ) *
        ‖Readers.outer L₀ p x w (c₀ γ) η a‖ *
          ∏ o : P7.Occ x (c₀ γ), capped hd Q ε h p x w η H (c₀ γ) o) :
    B₀ W γ = price hd Q ε h p x w η a H γ := by
  have hassoc (x y z r u t a : ℝ) :
      x * y * z * r * u * t * a = x * (y * z * u * t * r) * a := by ac_rfl
  unfold componentCost price P4cx.outside P4cx.degree
  dsimp only
  rw [hR,if_pos hnd,norm_one,mul_one]
  exact hassoc _ _ _ _ _ _ _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
