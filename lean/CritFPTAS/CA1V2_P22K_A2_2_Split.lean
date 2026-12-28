import CritFPTAS.CA1V2_P22K_A2_2

/-!
# CA-1 v2, P22K-A2_2. Fourth level: `MultiRecovery` from two injections

`P22.K.A22.MultiRecovery` compares the occurrences with at least two components against the
families of at least two records. Here it is reduced to two maps of finite index types.

* `Occ T`: positions `k` in `recorded w` with `T` affordable and at least two components.
* `Fam T`: index sets of at least two records of `records w` that pass `keep T` and whose
  total grade fits the remaining budget.
* `MultiFwd` (open): a value-preserving injection `Occ T → Fam T`. It sends an occurrence to
  the standalone records of its components (`P22K-A2-plan.md` §4, item 1, A2.2a/b).
* `MultiBwd` (open): an injection `Fam T → Occ T`. It assembles a joint occurrence from a
  family (words.md:142; `P22K-A2-plan.md` §4, item 2, A2.2c).
* `multiRecovery_of` (proved): by cardinality the forward map is a bijection. Families that
  pass `keep` but exceed the budget lie in the retained ideal (`piece_mem` on the joined list).
* `a2_2_of_three : A2_2a → A2_2b1 → A2_2b2 → P22.K.A2.A2_2` (proved; `A2_2a` is proved in
  `CA1V2_P22K_A2_2_Reads.lean`, which also gives `a2_2_of_split : A2_2b1 → A2_2b2 → A2_2`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- Occurrences of `recorded w` with at least two components. -/
abbrev Occ (T : D11.Signs L p x) :=
  {k : Fin (recorded L p x w).length //
    T ∈ affordable L p x w ((recorded L p x w).get k) ∧ Multi L p x w ((recorded L p x w).get k) T}

/-- A family passes `keep T`: distinct identifiers and negatives forming `T`. -/
def famKeep (T : D11.Signs L p x) (S : Finset (Fin (D11.records L p x w).length)) : Prop :=
  (∑ i ∈ S, Dictionary.identifiers L p x w ((D11.records L p x w).get i)).Nodup ∧
    (S.biUnion fun i => ((D11.records L p x w).get i).neg) = T

/-- A family fits the remaining budget. -/
def famFit (T : D11.Signs L p x) (S : Finset (Fin (D11.records L p x w).length)) : Prop :=
  (∑ i ∈ S, D8.zGrade ((D11.records L p x w).get i).parts) + D11.signCost L p x T ≤ H p x

/-- Families of at least two records of `records w` passing `keep T` within the budget. -/
abbrev Fam (T : D11.Signs L p x) :=
  {S : Finset (Fin (D11.records L p x w).length) // 2 ≤ S.card ∧ famKeep L p x w T S ∧
    famFit L p x w T S}

noncomputable instance (T : D11.Signs L p x) : Fintype (Occ L p x w T) := by
  classical
  exact Subtype.fintype _

noncomputable instance (T : D11.Signs L p x) : Fintype (Fam L p x w T) := by
  classical
  exact Subtype.fintype _

/-- The jet of a family. -/
def famJet (S : Finset (Fin (D11.records L p x w).length)) : RPol :=
  ∏ i ∈ S, AH.setE1 (piece Q L p x w ρ ((D11.records L p x w).get i).parts u.fixed)

/-- A2_2b1 at one instance: standalone records of the components, injectively and with the
same jet. -/
def MultiFwd (T : D11.Signs L p x) : Prop :=
  ∃ φ : Occ L p x w T → Fam L p x w T, Function.Injective φ ∧
    ∀ k, famJet Q L p x w ρ u (φ k).1 =
      AH.setE1 (piece Q L p x w ρ ((recorded L p x w).get k.1) u.fixed)

/-- A2_2b2 at one instance: every family comes from a joint occurrence, injectively. -/
def MultiBwd (T : D11.Signs L p x) : Prop :=
  ∃ ψ : Fam L p x w T → Occ L p x w T, Function.Injective ψ

/-- A2_2b1 at the selected design. -/
def A2_2b1 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      MultiFwd Q (plan hd Q ε h) p x w ρ u T

/-- A2_2b2 at the selected design. -/
def A2_2b2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      MultiBwd (plan hd Q ε h) p x w T

section Proofs
variable {Q L p x w ρ u}

private theorem sum_get' {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.map_map,← Fin.sum_univ_def]
  rfl

theorem famValue_eq (T : D11.Signs L p x) (S : Finset (Fin (D11.records L p x w).length)) :
    famValue Q L p x w ρ u T S = famJet Q L p x w ρ u S *
      keepSet T (∑ i ∈ S, Dictionary.identifiers L p x w ((D11.records L p x w).get i))
        (S.biUnion fun i => ((D11.records L p x w).get i).neg) := by
  unfold famValue famJet RecordSum.observe RecordSum.merge
  simp only [List.map_map]
  rw [keep_eq]
  congr 1
  · exact prod_map_toList S _
  · congr 1
    · exact sum_map_toList S _
    · ext a
      simp [freeWeight]

/-- The jet of a family is the jet of the joined part list. -/
theorem famJet_join (S : Finset (Fin (D11.records L p x w).length)) :
    famJet Q L p x w ρ u S = AH.setE1 (piece Q L p x w ρ
      (S.toList.flatMap fun i => ((D11.records L p x w).get i).parts) u.fixed) := by
  unfold famJet piece
  rw [← prod_map_toList,List.map_flatMap,List.flatMap_def,List.prod_flatten,List.map_map,
    map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => by simp only [Function.comp_apply])

theorem zGrade_join (S : Finset (Fin (D11.records L p x w).length)) :
    D8.zGrade (S.toList.flatMap fun i => ((D11.records L p x w).get i).parts) =
      ∑ i ∈ S, D8.zGrade ((D11.records L p x w).get i).parts := by
  unfold D8.zGrade
  rw [← sum_map_toList,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => by simp only [Function.comp_apply])

/-- The expected side as a sum over `Occ`. -/
theorem multiExpected_eq (T : D11.Signs L p x) :
    AH.setE1 (multiExpected Q L p x w ρ u T) =
      ∑ k : Occ L p x w T, AH.setE1 (piece Q L p x w ρ ((recorded L p x w).get k.1) u.fixed) := by
  classical
  unfold multiExpected
  rw [← sum_get' (recorded L p x w) fun c =>
    if T ∈ affordable L p x w c ∧ Multi L p x w c T then piece Q L p x w ρ c u.fixed else 0]
  rw [map_sum]
  have h : ∀ k : Fin (recorded L p x w).length,
      AH.setE1 (if T ∈ affordable L p x w ((recorded L p x w).get k) ∧
          Multi L p x w ((recorded L p x w).get k) T then
        piece Q L p x w ρ ((recorded L p x w).get k) u.fixed else 0) =
      if T ∈ affordable L p x w ((recorded L p x w).get k) ∧
          Multi L p x w ((recorded L p x w).get k) T then
        AH.setE1 (piece Q L p x w ρ ((recorded L p x w).get k) u.fixed) else 0 := by
    intro k
    split <;> simp
  rw [sum_congr rfl fun k _ => h k,← sum_filter]
  exact sum_subtype _ (fun k => by simp) _

/-- The free side as a sum over `Fam`, modulo the ideal. -/
theorem multiFree_sub (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x) :
    multiFree Q L p x w ρ u T - ∑ S : Fam L p x w T, famJet Q L p x w ρ u S.1 ∈
      rd5i_I (H p x - D11.signCost L p x T) := by
  classical
  unfold multiFree
  have h1 : ∀ S : Finset (Fin (D11.records L p x w).length),
      famValue Q L p x w ρ u T S = if famKeep L p x w T S then famJet Q L p x w ρ u S else 0 := by
    intro S
    rw [famValue_eq]
    unfold keepSet famKeep
    split_ifs <;> simp
  simp only [h1]
  rw [← sum_filter,← sum_filter_add_sum_filter_not _ (famFit L p x w T),filter_filter]
  have h2 : ∑ S ∈ ((univ : Finset (Finset (Fin (D11.records L p x w).length))).filter
      (fun S => 2 ≤ S.card)).filter (fun S => famKeep L p x w T S ∧ famFit L p x w T S),
      famJet Q L p x w ρ u S = ∑ S : Fam L p x w T, famJet Q L p x w ρ u S.1 := by
    apply sum_subtype
    intro S
    simp only [mem_filter,mem_univ,true_and]
  rw [h2,add_sub_cancel_left]
  refine sum_mem fun S hS => ?_
  have hG : ¬ famFit L p x w T S := (mem_filter.mp hS).2
  rw [famJet_join]
  apply piece_mem _ T hc
  rw [zGrade_join]
  exact hG

/-- **MultiRecovery from the two injections.** -/
theorem multiRecovery_of (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hf : MultiFwd Q L p x w ρ u T) (hb : MultiBwd L p x w T) :
    MultiRecovery Q L p x w ρ u T := by
  classical
  obtain ⟨φ,hφ,hv⟩ := hf
  obtain ⟨ψ,hψ⟩ := hb
  have hcard : Fintype.card (Occ L p x w T) = Fintype.card (Fam L p x w T) :=
    le_antisymm (Fintype.card_le_of_injective φ hφ) (Fintype.card_le_of_injective ψ hψ)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ,hcard⟩
  have he : ∑ k : Occ L p x w T,
      AH.setE1 (piece Q L p x w ρ ((recorded L p x w).get k.1) u.fixed) =
      ∑ S : Fam L p x w T, famJet Q L p x w ρ u S.1 := by
    rw [← (Equiv.ofBijective φ hbij).sum_comp]
    exact sum_congr rfl fun k _ => (hv k).symm
  unfold MultiRecovery
  rw [multiExpected_eq,he]
  exact multiFree_sub T hc

end Proofs

/-- **Assembly.** The three open pieces give the frozen `A2_2`. -/
theorem a2_2_of_three (ha : A2_2a) (hf : A2_2b1) (hb : A2_2b2) : A2.A2_2 :=
  a2_2_of_pieces ha fun hd Q ε h p x hx w hw ρ u T hs hc hdis =>
    multiRecovery_of T hc (hf hd Q ε h p x hx w hw ρ u T hs hc hdis)
      (hb hd Q ε h p x hx w hw T hs hc hdis)

#print axioms famValue_eq
#print axioms multiRecovery_of
#print axioms a2_2_of_three

end CritFPTAS.CA1V2J.P22.K.A22
end
