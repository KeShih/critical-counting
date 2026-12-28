import CritFPTAS.CA1V2_P22K_I

/-!
# CA-1 v2, P22K. One transplant statement for both row pieces

`reports/P22K-plan.md` §4, A1.1–A1.3. A transplant of the occurrences of a
realizing row onto the actual word preserves the list of specialized jets up
to permutation. This single statement gives `FibreJets` and `Forward`, hence
pieces A1a and A1b of `CA1V2_P22K_I.lean`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (u : Trace.Base L p x)

/-- A1′ at one instance. Every live row realizing a selected single-piece
report with a passing occurrence has the same multiset of specialized jets
as the actual word, at every fixed base and every priority table. -/
def Transplant : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ v : Word d x.t, x.P.live v →
    ∀ q ∈ D11.matching L p x v (Reports.snap x w n hn s) s,
      Dictionary.verdict L p x w v q ≠ 0 →
    ∀ f : D11.Priorities x m,
      ((D11.matching L p x v (Reports.snap x w n hn s) s).map fun q =>
          AH.setE1 (piece Q L p x v (fun i => f (depKey x.P v i)) q.parts u.fixed)).Perm
        ((D11.matching L p x w (Reports.snap x w n hn s) s).map fun r =>
          AH.setE1 (piece Q L p x w (fun i => f (depKey x.P w i)) r.parts u.fixed))

/-- A1′ at the selected design, with the binders of `PieceA1a`. -/
def PieceA1' : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
      Transplant Q (plan hd Q ε h) p x w u

variable {Q L p x w u}

private theorem m_pos (Q : Quadrature d m) : 0 < m := by
  by_contra h
  have hm : m = 0 := by omega
  subst hm
  have h0 := Q.exact 0 (Nat.zero_le _)
  simp at h0

theorem fibreJets_of_transplant (hw : x.P.live w) (hT : Transplant Q L p x w u) :
    FibreJets Q L p x w u := by
  intro n hn s b hb hl hh hc hp v hv hvm hwm f
  obtain ⟨q₀,hq₀⟩ := List.exists_mem_of_ne_nil _ hvm
  obtain ⟨r₀,hr₀⟩ := List.exists_mem_of_ne_nil _ hwm
  have e := Dictionary.same_of_matching L p x w v hw hv _ s r₀ q₀ hr₀ hq₀
  have h1 : Dictionary.verdict L p x w v q₀ = 1 := Dictionary.Same.resolve L p x w v e
  have hP := hT n hn s b hb hl hh hc hp v hv q₀ hq₀ (by rw [h1]; exact one_ne_zero) f
  rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
  exact hP.sum_eq

theorem forward_of_transplant (hT : Transplant Q L p x w u) : Forward L p x w u := by
  intro n hn s b hb hl hh hc hp v hv q hq hne
  have hP := hT n hn s b hb hl hh hc hp v hv q hq hne (fun _ => ⟨0,m_pos Q⟩)
  intro hnil
  rw [hnil,List.map_nil,List.perm_nil,List.map_eq_nil_iff] at hP
  rw [hP] at hq
  exact List.not_mem_nil hq

/-- The three pieces A1′, A2 and B give the exact `h_registers` hypothesis. -/
theorem registers_of_transplant (hA : PieceA1') (hS : PieceA2) (hB : PieceB) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D) :=
  registers_of_pieces
    (fun hd Q ε h p x hx w hw u => fibreJets_of_transplant hw (hA hd Q ε h p x hx w hw u))
    (fun hd Q ε h p x hx w hw u => forward_of_transplant (hA hd Q ε h p x hx w hw u))
    hS hB

#print axioms fibreJets_of_transplant
#print axioms forward_of_transplant
#print axioms registers_of_transplant

end CritFPTAS.CA1V2J.P22.K
end
