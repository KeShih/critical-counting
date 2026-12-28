import CritFPTAS.CA1V2_P16K_P1
import CritFPTAS.CA1V2_P16K2_I

/-!
# P16K2-P1b. The second-freeze piece `P1b2` from the wall split (p16-v2)

`P16K2.P1b2` (CA1V2_P16K2_I.lean) is `P16K.P1b` with the dart clause replaced by the inclusion
`dts i ⊆ ⋃_{γ ∈ dec i} dts γ`. The decomposition `P1.dec` of the round-5 prover (p16k-P1,
CA1V2_P16K_P1.lean) already satisfies it: every peel splits the dart set exactly
(`P1.matDarts_split`), and the pieces of `P1.decIdx` that are not components are empty
placements (`P1.decIdx_cases`), which have no darts.

## Proved here (no `sorry`, standard axioms)

* `P1.peelList_dts`: dart inclusion along the iterated peeling;
* `P1.dec_dts`: `matDarts (C₀[i]) ⊆ ⋃_{γ ∈ dec i} matDarts (C₀[γ])`;
* **`P1.p1b2_of_wallSplit : P1.WallSplit → P16K2.P1b2`**;
* **`P16K2.kbdGoal_of_v2_ws : (∀ T2) → (∀ T3) → P1.WallSplit → P3D → P4c2 → P16.KbdGoal`**
  (with `altAgy.p1a_proof` for `P16K.P1a`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P1
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open CritFPTAS.CA1V2J.P16.altAgy
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

section DtsSpec
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

variable (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
  {F : Finset (Fin (x.t + 1)) → Fin (D8.placements (plan hd Q ε h) p x w).length →
    Fin (D8.placements (plan hd Q ε h) p x w).length ×
      Fin (D8.placements (plan hd Q ε h) p x w).length}

/-- **Dart inclusion along the iterated peeling.** -/
theorem peelList_dts (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T) (c₀ : List (Part d x.t)) :
    ∀ (R Ts : List (Finset (Fin (x.t + 1)))) (i : Fin (C₀).length),
      Inv hd Q ε h p x w c₀ R Ts i →
      ∀ q ∈ matDarts x ((C₀).get i),
        q ∈ matDarts x ((C₀).get (peelList hd Q ε h p x w hx hw θ F Ts i).2) ∨
          ∃ y ∈ (peelList hd Q ε h p x w hx hw θ F Ts i).1, q ∈ matDarts x ((C₀).get y)
  | R, [], i, _ => fun q hq => Or.inl (by simpa [peelList] using hq)
  | R, T :: Ts, i, hI => by
    obtain ⟨_, hI', hcomp, hres⟩ := peel_step hd Q ε h p x w hx hw θ hF hI
    have hT : T ∈ comps hd Q ε h x w c₀ := hI.comps T (by simp)
    have hR : ∀ T' ∈ R, T' ∈ comps hd Q ε h x w c₀ := fun T' h' => hI.comps T' (by simp [h'])
    have hTR : T ∉ R := by
      have := hI.nodup
      rw [List.nodup_append] at this
      exact fun hm => this.2.2 T hm T (by simp) rfl
    have hperm : (cRest hd Q ε h x c₀ R).Perm (c₀.filter (selT hd Q ε h x T) ++
        cRest hd Q ε h x c₀ (R ++ [T])) := by
      rw [← cRest_sel hd Q ε h x w hR hT hTR, ← cRest_not_sel hd Q ε h x c₀ R T]
      exact W2.perm_filter_append_not _ _
    have ih := peelList_dts hF c₀ (R ++ [T]) Ts _ hI'
    have hdt : matDarts x ((C₀).get i) =
        matDarts x ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).2) ∪
          matDarts x ((C₀).get (peel hd Q ε h p x w hx hw θ F T i).1) := by
      rw [← W2.matDarts_of_forall2_sites hI.rel]
      exact matDarts_split hd Q ε h p x w _ _ _ _ _ hperm hcomp hres
    intro q hq
    rw [hdt] at hq
    simp only [peelList]
    rcases mem_union.mp hq with hq1 | hq2
    · exact Or.inr ⟨_, List.mem_cons_self .., hq1⟩
    · rcases ih q hq2 with h1 | ⟨y, hy, hq'⟩
      · exact Or.inl h1
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hq'⟩

/-- **Dart inclusion of the decomposition.** -/
theorem dec_dts (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    matDarts x ((C₀).get i) ⊆
      (dec hd Q ε h p x w hx hw θ F i).biUnion fun γ => matDarts x ((C₀).get γ.1) := by
  intro q hq
  have hmem : ∃ y ∈ decIdx hd Q ε h p x w hx hw θ F i, q ∈ matDarts x ((C₀).get y) := by
    rcases peelList_dts hd Q ε h p x w hx hw θ hF ((C₀).get i) [] _ i
        (inv_start hd Q ε h p x w i) q hq with h1 | ⟨y, hy, hq'⟩
    · refine ⟨_, ?_, h1⟩
      unfold decIdx pl
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine ⟨y, ?_, hq'⟩
      unfold decIdx pl
      exact List.mem_append_left _ hy
  obtain ⟨y, hy, hqy⟩ := hmem
  rcases decIdx_cases hd Q ε h p x w hx hw θ hF i hpure y hy with ⟨_, _, hc⟩ | hnil
  · refine mem_biUnion.mpr ⟨⟨y, hc⟩, ?_, hqy⟩
    rw [mem_dec_iff]
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hc⟩
  · rw [hnil, matDarts_nil] at hqy
    exact absurd hqy (Finset.notMem_empty q)

end DtsSpec

/-- **(P1b2) from the wall split.** -/
theorem p1b2_of_wallSplit (hWS : WallSplit) : P16K2.P1b2 := by
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  choose F hF using hWS hd Q ε h p x hx ht hn w hw hm
  refine ⟨dec hd Q ε h p x w hx hw θ F, ?_, fun i hi => ?_⟩
  · intro i hi i' hi' he
    have hp := (mem_filter.mp (Finset.mem_coe.mp hi)).2.2.2
    have hp' := (mem_filter.mp (Finset.mem_coe.mp hi')).2.2.2
    exact dec_inj hd Q ε h p x w hx hw θ hF hp hp' he
  · obtain ⟨_, hk, hs, hpure⟩ := mem_filter.mp hi
    obtain ⟨hc1, -⟩ := dec_cards hd Q ε h p x w hx hw θ hF i hpure
    exact ⟨dec_mem_clsC hd Q ε h p x w hx hw θ hF i hpure D k hk hs,
      dec_weight hd Q ε h p x w hx hw θ hF i hpure η a u z v, hc1,
      dec_dts hd Q ε h p x w hx hw θ hF i hpure⟩

end CritFPTAS.CA1V2J.P16.P16K.P1

namespace CritFPTAS.CA1V2J.P16.P16K2

/-- **`P16.KbdGoal` from the second freeze with `P1a` proved and `P1b2` reduced to the wall
split**: open inputs (T2), (T3), `P1.WallSplit`, `P3D`, `P4c2`. -/
theorem kbdGoal_of_v2_ws
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (hWS : P16K.P1.WallSplit) (h3 : P3D) (h4 : P4c2) : P16.KbdGoal :=
  kbdGoal_of_v2 hT2 hT3 altAgy.p1a_proof (P16K.P1.p1b2_of_wallSplit hWS) h3 h4

end CritFPTAS.CA1V2J.P16.P16K2
end
