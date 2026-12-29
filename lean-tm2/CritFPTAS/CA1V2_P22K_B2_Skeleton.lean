import CritFPTAS.CA1V2_P22K_B2_Shape

/-!
# CA-1 v2, P22K B2. Reduction of the contraction to record skeletons

Split every schedule into its *record skeleton* `R` (the choices in the record rows) and the
auxiliary completion (`sum_split`). On a fixed skeleton:

* `skel_lhs`: `Σ untr = Ind T R * setE1 (∏ pol R) * AuxSum R`, where `AuxSum R` is the sum over
  auxiliary completions of the auxiliary weights times the descriptor-wise factors `H j`;
* `skel_rhs`: `Σ demand = Ind T R * setE1 (∏ pol R) * Charge R`, where `Charge R` is the product of
  `Dictionary.charge` over the record events (auxiliary events contribute only their default).

Hence (`contracts_of_skeleton`) the contraction modulo the ideal follows from the exact identity
`AuxSum R = Charge R` on surviving skeletons of retained grade (`SkeletonExact`). On skeletons of
high grade both sides lie in the ideal, so no statement is needed there.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- A row of record trials (all events of a row share the trial of its first, default, event). -/
def isRcd : List (Run.Event L p x) → Bool
  | [] => false
  | a :: _ => decide (trialKind a.trial = .rcd)

open Classical in
/-- The weight kept inside the auxiliary sum: record weights are taken out. -/
def wt (a : Run.Event L p x) : RPol :=
  if trialKind a.trial = .rcd then 1 else AH.setE1 a.term.pol

section Rows
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- The rows of the schedule table. -/
def rows : List (List (Run.Event L p x)) :=
  Run.table Q L p x w ρ u (List.finRange x.t).reverse

theorem mem_rows {r : List (Run.Event L p x)} (hr : r ∈ rows Q L p x w ρ u) :
    ∃ (j : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x),
      P22.frame p x w j b = some (v, G) ∧ r = Run.offers Q L p x w ρ u j b v G := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hj
  unfold Run.rows at hb
  split at hb
  · contradiction
  · rename_i v G hf
    exact ⟨j, b, v, G, hf, List.mem_singleton.mp hb⟩

theorem isRcd_offers (j : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x) :
    isRcd (Run.offers Q L p x w ρ u j b v G) = decide (trialKind b = .rcd) := rfl

/-- Events of a record row are record events. -/
theorem rcd_kind {r : List (Run.Event L p x)} (hr : r ∈ rows Q L p x w ρ u) (hk : isRcd r = true)
    {a : Run.Event L p x} (ha : a ∈ r) : trialKind a.trial = .rcd := by
  obtain ⟨j, b, v, G, _, rfl⟩ := mem_rows Q L p x w ρ u hr
  rw [isRcd_offers] at hk
  rw [(offers_trial Q L p x w ρ u j b v G a ha).1]
  simpa using hk

/-- Events of an auxiliary row are auxiliary events. -/
theorem aux_kind {r : List (Run.Event L p x)} (hr : r ∈ rows Q L p x w ρ u) (hk : isRcd r = false)
    {a : Run.Event L p x} (ha : a ∈ r) : trialKind a.trial ≠ .rcd ∧ AuxEvent L p x a := by
  obtain ⟨j, b, v, G, _, rfl⟩ := mem_rows Q L p x w ρ u hr
  rw [isRcd_offers] at hk
  have hb : trialKind b ≠ .rcd := by simpa using hk
  rw [(offers_trial Q L p x w ρ u j b v G a ha).1]
  exact ⟨hb, offers_aux Q L p x w ρ u j b hb v G a ha⟩

/-- The auxiliary rows contribute only their default to the contracted value. -/
theorem aux_value {r : List (Run.Event L p x)} (hr : r ∈ rows Q L p x w ρ u)
    (hk : isRcd r = false) :
    (r.map fun a => (RecordSum.contracted L p x w a).value).sum = 1 := by
  classical
  obtain ⟨j, b, v, G, _, rfl⟩ := mem_rows Q L p x w ρ u hr
  rw [isRcd_offers] at hk
  have hb : trialKind b ≠ .rcd := by simpa using hk
  rw [Run.offers, List.map_cons, List.sum_cons, RecordSum.default_eq]
  rw [show (RecordSum.zeroChoice : RecordSum.Weight L p x).value = 1 from rfl]
  apply add_eq_left.mpr
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp hl
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
  have hne : l.1.val ≠ 0 := by
    intro h0
    have h : List.ofFn l.2 = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [h, Trace.select, if_neg] at hs
    · contradiction
    · simp [D11.hit, AH.firstPiece]
  simp [RecordSum.contracted, hb, hne]

end Rows

/-! ## Skeleton sums -/

section Skeleton
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- The auxiliary sum over the completions of a record skeleton. -/
def AuxSum (R : List (Run.Event L p x)) : RPol :=
  ((D4.product (fixRows isRcd (rows Q L p x w ρ u) R)).map fun es =>
    (es.map wt).prod * ∏ j, Hj j (es.map (loc j))).sum

/-- The product of the record charges of a skeleton. -/
def Charge (R : List (Run.Event L p x)) : RPol :=
  (R.map fun a => P22.Dictionary.charge L p x w a.writes a.term.ids a.term.opens a.term.full
    a.term.neg).prod

/-- **The per-skeleton contraction**, on surviving skeletons of retained grade. -/
def SkeletonExact (T : D11.Signs L p x) : Prop :=
  ∀ R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd), Ind T R = 1 →
    AH.setE1 (R.map fun a => a.term.pol).prod ∉ rd5i_I (H p x - D11.signCost L p x T) →
    AuxSum Q L p x w ρ u R = Charge L p x w R

variable {Q L p x w ρ u}

/-- A completion of a skeleton: the skeleton events, then auxiliary events, up to order. -/
theorem completion {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    {es : List (Run.Event L p x)} (hes : es ∈ D4.product (fixRows isRcd (rows Q L p x w ρ u) R)) :
    ∃ A, es.Perm (R ++ A) ∧ (∀ a ∈ A, trialKind a.trial ≠ .rcd ∧ AuxEvent L p x a) ∧
      ∀ r ∈ R, trialKind r.trial = .rcd := by
  obtain ⟨A, hA, hp⟩ := fix_perm isRcd _ R hR es hes
  refine ⟨A, hp, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr, har⟩ := mem_product_mem hA a ha
    obtain ⟨hr', hk⟩ := List.mem_filter.mp hr
    exact aux_kind Q L p x w ρ u hr' (by simpa using hk) har
  · intro a ha
    obtain ⟨r, hr, har⟩ := mem_product_mem hR a ha
    obtain ⟨hr', hk⟩ := List.mem_filter.mp hr
    exact rcd_kind Q L p x w ρ u hr' hk har

theorem ind_perm (T : D11.Signs L p x) {R A es : List (Run.Event L p x)} (hp : es.Perm (R ++ A))
    (hA : ∀ a ∈ A, AuxEvent L p x a) : Ind T es = Ind T R := by
  classical
  have hi : (es.flatMap fun a => a.term.ids).Perm (R.flatMap fun a => a.term.ids) := by
    have h1 := hp.flatMap_right (fun a => a.term.ids)
    have h2 : (A.flatMap fun a => a.term.ids) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨_, _, hi, _⟩ := hA a ha
      exact hi
    rw [List.flatMap_append, h2, List.append_nil] at h1
    exact h1
  have hn : (es.flatMap fun a => a.term.neg).toFinset = (R.flatMap fun a => a.term.neg).toFinset := by
    have h1 := hp.flatMap_right (fun a => a.term.neg)
    have h2 : (A.flatMap fun a => a.term.neg) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨_, _, _, hn, _⟩ := hA a ha
      exact hn
    rw [List.flatMap_append, h2, List.append_nil] at h1
    exact List.toFinset_eq_of_perm _ _ h1
  unfold Ind
  have hh := hi.nodup_iff
  simp only [hh, hn]

theorem pol_perm {R A es : List (Run.Event L p x)} (hp : es.Perm (R ++ A))
    (hR : ∀ r ∈ R, trialKind r.trial = .rcd) (hA : ∀ a ∈ A, trialKind a.trial ≠ .rcd) :
    AH.setE1 (es.map fun a => a.term.pol).prod =
      AH.setE1 (R.map fun a => a.term.pol).prod * (es.map wt).prod := by
  classical
  have e1 : (es.map fun a => a.term.pol).prod = ((R ++ A).map fun a => a.term.pol).prod :=
    (hp.map _).prod_eq
  have e2 : (es.map wt).prod = ((R ++ A).map wt).prod := (hp.map _).prod_eq
  have hRw : (R.map wt).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    simp [wt, hR r hr]
  have hAw : (A.map wt) = A.map fun a => AH.setE1 a.term.pol := by
    apply List.map_congr_left
    intro a ha
    simp [wt, hA a ha]
  rw [e1, e2, List.map_append, List.prod_append, List.map_append, List.prod_append, hRw, one_mul,
    hAw, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

/-- The untruncated sum over the completions of one skeleton. -/
theorem skel_lhs (T : D11.Signs L p x) {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) :
    ((D4.product (fixRows isRcd (rows Q L p x w ρ u) R)).map (untr T)).sum =
      Ind T R * AH.setE1 (R.map fun a => a.term.pol).prod * AuxSum Q L p x w ρ u R := by
  unfold AuxSum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es hes
  obtain ⟨A, hp, hA, hRk⟩ := completion hR hes
  rw [untr_factor, ind_perm T hp (fun a ha => (hA a ha).2),
    pol_perm hp hRk (fun a ha => (hA a ha).1)]
  ring

/-- The demand sum over the completions of one skeleton. -/
theorem skel_rhs (T : D11.Signs L p x) {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) :
    ((D4.product (fixRows isRcd (rows Q L p x w ρ u) R)).map fun es =>
        RecordSum.observe (RecordSum.keep L p x T)
          (RecordSum.merge (es.map (RecordSum.contracted L p x w)))).sum =
      Ind T R * AH.setE1 (R.map fun a => a.term.pol).prod * Charge L p x w R := by
  classical
  -- the test only reads the skeleton
  have hkeep : ∀ es ∈ D4.product (fixRows isRcd (rows Q L p x w ρ u) R),
      RecordSum.observe (RecordSum.keep L p x T)
        (RecordSum.merge (es.map (RecordSum.contracted L p x w))) =
      Ind T R * (es.map fun a => (RecordSum.contracted L p x w a).value).prod := by
    intro es hes
    obtain ⟨A, hp, hA, hRk⟩ := completion hR hes
    have hids : ((es.map (RecordSum.contracted L p x w)).map RecordSum.Weight.ids).sum =
        ((R.flatMap fun a => a.term.ids : List (D7.Identifier L p x)) : Multiset _) := by
      have h1 : ((es.map (RecordSum.contracted L p x w)).map RecordSum.Weight.ids).sum =
          (((R ++ A).map (RecordSum.contracted L p x w)).map RecordSum.Weight.ids).sum :=
        ((hp.map _).map _).sum_eq
      rw [h1, List.map_append, List.map_append, List.sum_append]
      have h2 : ((A.map (RecordSum.contracted L p x w)).map RecordSum.Weight.ids).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        unfold RecordSum.contracted
        rw [if_neg (hA a ha).1]
        split <;> rfl
      rw [h2, add_zero]
      have h3 : ∀ R' : List (Run.Event L p x), (∀ r ∈ R', trialKind r.trial = .rcd) →
          ((R'.map (RecordSum.contracted L p x w)).map RecordSum.Weight.ids).sum =
            ((R'.flatMap fun a => a.term.ids : List (D7.Identifier L p x)) : Multiset _) := by
        intro R' hR'
        induction R' with
        | nil => rfl
        | cons r R' ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
            ih fun z hz => hR' z (List.mem_cons_of_mem _ hz), ← Multiset.coe_add]
          unfold RecordSum.contracted
          rw [if_pos (hR' r List.mem_cons_self)]
      exact h3 R hRk
    have hneg : ((es.map (RecordSum.contracted L p x w)).flatMap RecordSum.Weight.neg).toFinset =
        (R.flatMap fun a => a.term.neg).toFinset := by
      have h1 := ((hp.map (RecordSum.contracted L p x w)).flatMap_right RecordSum.Weight.neg)
      rw [List.map_append, List.flatMap_append] at h1
      have h2 : ((A.map (RecordSum.contracted L p x w)).flatMap RecordSum.Weight.neg) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        unfold RecordSum.contracted
        rw [if_neg (hA a ha).1]
        split <;> rfl
      have h3 : ((R.map (RecordSum.contracted L p x w)).flatMap RecordSum.Weight.neg) =
          R.flatMap fun a => a.term.neg := by
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro r hr
        unfold RecordSum.contracted
        rw [if_pos (hRk r hr)]
      rw [h2, List.append_nil, h3] at h1
      exact List.toFinset_eq_of_perm _ _ h1
    unfold RecordSum.observe RecordSum.keep RecordSum.merge Ind
    dsimp only
    rw [hids, hneg, mul_comm]
    congr 1
    rw [List.map_map]
    rfl
  rw [List.map_congr_left hkeep, List.sum_map_mul_left]
  -- product of row sums
  have hprod := sum_product_prod (fixRows isRcd (rows Q L p x w ρ u) R)
    (fun a => (RecordSum.contracted L p x w a).value)
  rw [hprod, ((fixRows_perm isRcd _ R hR).map _).prod_eq, List.map_append, List.prod_append]
  have haux : (((rows Q L p x w ρ u).filter fun r => !isRcd r).map fun r =>
      (r.map fun a => (RecordSum.contracted L p x w a).value).sum).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hr', hk⟩ := List.mem_filter.mp hr
    exact aux_value Q L p x w ρ u hr' (by simpa using hk)
  rw [haux, mul_one, List.map_map]
  have hRk : ∀ r ∈ R, trialKind r.trial = .rcd := by
    intro a ha
    obtain ⟨r, hr, har⟩ := mem_product_mem hR a ha
    obtain ⟨hr', hk⟩ := List.mem_filter.mp hr
    exact rcd_kind Q L p x w ρ u hr' hk har
  have hval : (R.map ((fun r => (r.map fun a => (RecordSum.contracted L p x w a).value).sum) ∘
      fun a => [a])).prod =
      AH.setE1 (R.map fun a => a.term.pol).prod * Charge L p x w R := by
    unfold Charge
    rw [map_list_prod, List.map_map, ← List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply, List.map_singleton, List.sum_singleton,
      RecordSum.contracted, if_pos (hRk r hr)]
  rw [hval, mul_assoc]

theorem list_sum_map_sub {α M : Type} [AddCommGroup M] (l : List α) (f g : α → M) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    abel

/-- **The contraction modulo the ideal from the per-skeleton identity.** -/
theorem contracts_of_skeleton (T : D11.Signs L p x) (h : SkeletonExact Q L p x w ρ u T) :
    Contracts Q w ρ u T := by
  classical
  unfold Contracts RecordSum.demandSum
  rw [show Run.schedules Q L p x w ρ u = D4.product (rows Q L p x w ρ u) from rfl,
    sum_split isRcd (rows Q L p x w ρ u) (untr T),
    sum_split isRcd (rows Q L p x w ρ u) (fun es => RecordSum.observe (RecordSum.keep L p x T)
      (RecordSum.merge (es.map (RecordSum.contracted L p x w)))), list_sum_map_sub]
  apply list_sum_mem
  intro z hz
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hz
  rw [skel_lhs T hR, skel_rhs T hR, ← mul_sub]
  unfold Ind
  split
  · rename_i hI
    rw [one_mul]
    by_cases hp : AH.setE1 (R.map fun a => a.term.pol).prod ∈
        rd5i_I (H p x - D11.signCost L p x T)
    · exact Ideal.mul_mem_right _ _ hp
    · have he := h R hR (by unfold Ind; rw [if_pos hI]) hp
      rw [he, sub_self, mul_zero]
      exact zero_mem _
  · rw [zero_mul]
    exact zero_mem _

end Skeleton

#print axioms skel_lhs
#print axioms skel_rhs
#print axioms contracts_of_skeleton

end CritFPTAS.CA1V2J.P22.K.B2
end
