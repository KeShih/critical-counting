import CritFPTAS.CA1V2_P16_Fibre
import CritFPTAS.CA1V2_P16_Sparse

/-!
# P16. The directional background has no sent labels

The trial average on this fibre needs no consistency assumption
between two different issuers. In both characters the index set
is empty. This also works for a directional record with nonstatic
changes on the preceding stretch.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi Witness D8 P7
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (p : Par) (x : Instc d) (w : Word d x.t)
    (c : List (Part d x.t))

lemma silent (hc : quiet x c) : sent x w c = ∅ := by
  refine eq_empty_of_forall_notMem fun n hn => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
  have h := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hc) _ (List.get_mem c i))
  have he : emissions x (c.get i) = [] := List.isEmpty_iff.mp h.2
  simp only [emitsAt,he,List.map_nil,List.toFinset_nil,notMem_empty] at hi

lemma consistent (L : Plan d) (hd : 2 ≤ d) (hc : quiet x c) (y : Ω L p x) :
    Coherent L p x w c hd y := by
  intro r j _ n φ _
  simp [character,silent x w c hc]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (placements L₀ p x w)
local notation "P₀" => (permBare x.P w)
local notation "S₀" => (Copies.signature hd Q ε h p x w)
local notation "W₀" => (wt P₀ (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)))

/-- The signed integrand in the optional activity, after the
Fourier and trial integrals. -/
theorem quiet_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w) (η : D6.Sample L₀ p x)
    (a : D7.Cover L₀ p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (i : Fin (C₀).length) (hc : quiet x ((C₀).get i)) :
    let l := (C₀).get i
    raw hd Q ε h p x w η a u z v θ i =
      mon (uGrade l) u * z ^ zGrade l *
      (Readers.outer L₀ p x w l η a * Readers.averagedRows p x w l hd Q ε h η a v) *
      Copies.scalar Q L₀ p x.P w θ l := by
  dsimp only
  exact congrArg (· * Copies.scalar Q L₀ p x.P w θ ((C₀).get i))
    (Readers.core_eq p x w hd Q ε h hx hw η a u z v i
      (fun _ => consistent p x w _ L₀ hd hc _))

theorem quiet_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w) (η : D6.Sample L₀ p x)
    (a : D7.Cover L₀ p x) {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) (i : Fin (C₀).length) (hc : quiet x ((C₀).get i)) :
    let l := (C₀).get i
    ∃ t B, (∀ j, Readers.Concrete x w l hd Q ε h j (B j)) ∧
      ‖raw hd Q ε h p x w η a u z v θ i / (W₀ (S₀ i) : ℂ)‖ ≤
        Readers.reserve hd Q ε h p x w i * ((l.map (Outer.price L₀ p x w η.1)).prod *
          ‖Readers.product p x w l hd Q ε h (Readers.atTail L₀ p x η a t) v B‖) :=
  Readers.pinned_of_coherent hd Q ε h p x w hx hw η a hu hz v θ i
    (fun _ => consistent p x w _ L₀ hd hc _)

end CritFPTAS.CA1V2J.P16.Fibre
end
