import CritFPTAS.CA1V2_P22K_B2_Skeleton

/-!
# CA-1 v2, P22K B2. From row factorization and single-descriptor sweeps to `SkeletonExact`

Fix a record skeleton `R` and let `D = wD R` be the descriptors written by `R`.

* `zero_of_bad`: an auxiliary event that is invalid or writes outside `D` kills the summand
  (no record consumes an early creation outside `D`, and an opening outside `D` fails the phase
  test since only records carry full tests). So the auxiliary rows may be filtered (`frows`).
* `outside_one`: on the filtered completions, every descriptor outside `D` contributes `1`.
* With `RowFactor R` (each filtered auxiliary row factorizes over `D` into its default and its
  single-piece events) the Fubini identity `sum_factor` splits `AuxSum R` into one sum per
  descriptor of `D`; `Sweep R` evaluates each of them as the record source times the late
  value; `charge_regroup` identifies the product with `Charge R`.

`skeleton_of_rows : (∀ R …, Ind T R = 1 → low grade → RowFactor R ∧ Sweep R) → SkeletonExact`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- Descriptors written by a skeleton. -/
def wD (R : List (Run.Event L p x)) : Finset (Des L p x) :=
  ((R.flatMap fun a => a.writes).map Write.addr).toFinset

def isRcdEv (a : Run.Event L p x) : Bool := decide (trialKind a.trial = .rcd)

open Classical in
/-- Kept events: records, and valid auxiliary events writing only inside `D`. -/
def okEv (D : Finset (Des L p x)) (a : Run.Event L p x) : Bool :=
  isRcdEv a || decide (a.Valid ∧ ∀ z ∈ a.writes, z.addr ∈ D)

open Classical in
/-- An event with a single write, at `j`. -/
def singleAt (j : Des L p x) (e : Run.Event L p x) : Bool :=
  decide (∃ z, e.writes = [z] ∧ z.addr = j)

/-- The options of a row at descriptor `j`: the record itself, or the default and the
single-piece events writing `j`. -/
def optsOf (r : List (Run.Event L p x)) (j : Des L p x) : List (Loc L p x × RPol) :=
  match r with
  | [] => []
  | a :: rest => if isRcdEv a = true then [(loc j a, 1)] else
      (loc j a, 1) :: (rest.filter (singleAt j)).map fun e => (loc j e, wt e)

/-- The early-write orphans of `Idle`: creations, and closes of the late bit. -/
def orphanW : Write (Des L p x) → Prop
  | .early _ _ f => f ≠ .empty
  | .late _ e _ => e = true

section Contract
variable {j : Des L p x}

theorem lpassive (ws : List (Write (Des L p x))) (hw : ∀ z ∈ ws, orphanW z ∧ z.addr = j)
    (r : Early) (c : Cell) (h : ws.foldlM (Run.change j) (r, false) = some c) :
    c.2 = false ∧ (c.1 = .empty → r = .empty ∧ ws = []) := by
  induction ws generalizing r with
  | nil =>
    cases h
    simp
  | cons z ws ih =>
    obtain ⟨hz, ha⟩ := hw z List.mem_cons_self
    rw [List.foldlM_cons] at h
    cases z with
    | early k e f =>
      have hk : k = j := ha
      subst hk
      change f ≠ .empty at hz
      by_cases he : r = e
      · subst he
        have h1 : Run.change k (r, false) (Write.early k r f) = some (f, false) := by
          simp [Run.change]
        rw [h1] at h
        have h' := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) f h
        exact ⟨h'.1, fun hc => (hz (h'.2 hc).1).elim⟩
      · have h1 : Run.change k (r, false) (Write.early k e f) = none := by
          simp [Run.change, he]
        rw [h1] at h
        cases h
    | late k e f =>
      have hk : k = j := ha
      subst hk
      change e = true at hz
      subst hz
      have h1 : Run.change k (r, false) (Write.late k true f) = none := by
        simp [Run.change]
      rw [h1] at h
      cases h

theorem lno_consumer (ys : List (Loc L p x)) (hw : ∀ y ∈ ys, ∀ z ∈ y.ws, orphanW z ∧ z.addr = j)
    (r : Early) (hc : lcontract j ys (r, false) ≠ 0) :
    r = .empty ∧ ∀ y ∈ ys, y.ws = [] := by
  induction ys generalizing r with
  | nil => simpa [lcontract] using hc
  | cons y ys ih =>
    rw [lcontract] at hc
    cases he : y.effect j (r, false) with
    | none => rw [he] at hc; exact (hc rfl).elim
    | some c =>
      rw [he] at hc
      let r' := if y.kind = .f13 ∧ j.1 = y.site then D11.freeze r else r
      have hb : y.before j (r, false) = (r', false) := by
        unfold Loc.before r'
        split <;> rfl
      rw [Loc.effect, hb] at he
      obtain ⟨h2, hn⟩ := lpassive y.ws (hw y List.mem_cons_self) r' c he
      obtain ⟨c1, c2⟩ := c
      change c2 = false at h2
      subst h2
      obtain ⟨he', ha⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) c1
        (right_ne_zero_of_mul hc)
      obtain ⟨hy, hj⟩ := hn he'
      refine ⟨?_, List.forall_mem_cons.mpr ⟨hj, ha⟩⟩
      unfold r' at hy
      split at hy
      · rw [← D11.freeze_freeze r, hy]; rfl
      · exact hy

/-- With no write at `j`, the contraction from the blank cell is one. -/
theorem lcontract_idle (ys : List (Loc L p x)) (h : ∀ y ∈ ys, y.ws = []) :
    lcontract j ys (.empty, false) = 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have he : y.effect j (.empty, false) = some (.empty, false) := by
      unfold Loc.effect Loc.before
      rw [hy]
      split <;> rfl
    rw [lcontract, he]
    dsimp only
    rw [ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    unfold Loc.factor
    cases y.kind <;> simp [hy]

end Contract

/-! ## Record events: full tests only at written descriptors -/

/-- Expressions whose full tests are written by the given writes. -/
def FullIn (ws : List (Write (Des L p x))) (e : Trace.Expr L p x) : Prop :=
  ∀ y ∈ e, ∀ j ∈ y.full, ∃ z ∈ ws, z.addr = j

theorem fullIn_mono {ws ws' : List (Write (Des L p x))} (h : ws ⊆ ws') {e : Trace.Expr L p x}
    (he : FullIn ws e) : FullIn ws' e := by
  intro y hy j hj
  obtain ⟨z, hz, hz'⟩ := he y hy j hj
  exact ⟨z, h hz, hz'⟩

theorem fullIn_times {ws : List (Write (Des L p x))} {e f : Trace.Expr L p x}
    (he : FullIn ws e) (hf : FullIn ws f) : FullIn ws (Trace.times e f) := by
  intro y hy j hj
  obtain ⟨y₁, hy₁, hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hy'
  rcases List.mem_append.mp hj with h | h
  · exact he y₁ hy₁ j h
  · exact hf y₂ hy₂ j h

theorem fullIn_nil (ws : List (Write (Des L p x))) {e : Trace.Expr L p x}
    (h : ∀ y ∈ e, y.full = []) : FullIn ws e := by
  intro y hy j hj
  rw [h y hy] at hj
  contradiction

theorem demand_fullIn (v : Word d x.t) (a : D11.Probe x.V) (want : Bool) :
    ∀ s ∈ Trace.demand L p x v a want, FullIn s.writes s.e := by
  intro s hs
  unfold Trace.demand at hs
  obtain ⟨jj, _, hs⟩ := List.mem_flatMap.mp hs
  have key : ∀ (e₀ : Early) (ex : Trace.Expr L p x),
      (∀ y ∈ ex, ∀ k ∈ y.full, k = jj) →
      FullIn [Write.early jj e₀ .empty]
        (Trace.times [{ids := [.inr (.inr (.inr jj))], pol := 1}] ex) := by
    intro e₀ ex hex y hy k hk
    obtain ⟨y₁, hy₁, hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hy'
    obtain rfl := List.mem_singleton.mp hy₁
    simp only [Trace.Term.join, List.nil_append] at hk
    exact ⟨_, List.mem_singleton_self _, (hex y₂ hy₂ k hk).symm⟩
  have hpure : ∀ (c : RPol) (y : Trace.Term L p x), y ∈ (Trace.pureTerm c : Trace.Expr L p x) →
      ∀ k ∈ y.full, k = jj := by
    intro c y hy k hk
    rw [List.mem_singleton.mp hy] at hk
    contradiction
  have htimes : ∀ (e f : Trace.Expr L p x), (∀ y ∈ e, ∀ k ∈ y.full, k = jj) →
      (∀ y ∈ f, ∀ k ∈ y.full, k = jj) → ∀ y ∈ Trace.times e f, ∀ k ∈ y.full, k = jj := by
    intro e f he hf y hy k hk
    obtain ⟨y₁, hy₁, hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hy'
    rcases List.mem_append.mp hk with h | h
    · exact he y₁ hy₁ k h
    · exact hf y₂ hy₂ k h
  have hfull : ∀ y ∈ ([{full := [jj], pol := 1}] : Trace.Expr L p x), ∀ k ∈ y.full, k = jj := by
    intro y hy k hk
    rw [List.mem_singleton.mp hy] at hk
    exact List.mem_singleton.mp hk
  have hafter : ∀ y ∈ (if a.full then Trace.times (Trace.pureTerm (MvPolynomial.C (D11.near14 x v a)))
      [{full := [jj], pol := 1}] else Trace.pureTerm 1 : Trace.Expr L p x), ∀ k ∈ y.full, k = jj := by
    split
    · exact htimes _ _ (hpure _) hfull
    · exact hpure _
  have hval := htimes _ _ (hpure (MvPolynomial.C (D11.near13 x v a))) hafter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · apply key
    split
    · exact hval
    · intro y hy k hk
      rcases List.mem_append.mp hy with h | h
      · exact hpure 1 y h k hk
      · exact htimes _ _ (hpure _) hval y h k hk
  · apply key
    split
    · exact hafter
    · exact htimes _ _ (hpure _) hafter
  · apply key
    split
    · exact hafter
    · exact htimes _ _ (hpure _) hafter

theorem combine_fullIn (zs : List (List (Trace.Step L p x)))
    (h : ∀ z ∈ zs, ∀ s ∈ z, FullIn s.writes s.e)
    (e : List (Trace.Step L p x)) (he : e ∈ D4.product zs) :
    FullIn (Trace.combine e).writes (Trace.combine e).e := by
  induction zs generalizing e with
  | nil =>
    rw [List.mem_singleton.mp he]
    apply fullIn_nil
    intro y hy
    rw [List.mem_singleton.mp hy]
  | cons z zs ih =>
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨e', hm', rfl⟩ := List.mem_map.mp hm
    change FullIn (s.writes ++ (Trace.combine e').writes) (Trace.times s.e (Trace.combine e').e)
    exact fullIn_times (fullIn_mono (List.subset_append_left _ _) (h z List.mem_cons_self s hs))
      (fullIn_mono (List.subset_append_right _ _)
        (ih (fun z' hz' => h z' (List.mem_cons_of_mem _ hz')) e' hm'))

theorem value_full (Q : Quadrature d m) (v : Word d x.t) (u : Trace.Base L p x)
    (f : D11.Priorities x m) (r : D11.Record L p x) :
    ∀ y ∈ Trace.value Q L p x v u f r, y.full = [] := by
  have hp : ∀ (c : RPol) (y : Trace.Term L p x), y ∈ (Trace.pureTerm c : Trace.Expr L p x) →
      y.full = [] := by
    intro c y hy; rw [List.mem_singleton.mp hy]
  have ht : ∀ (e f : Trace.Expr L p x), (∀ y ∈ e, y.full = []) → (∀ y ∈ f, y.full = []) →
      ∀ y ∈ Trace.times e f, y.full = [] := by
    intro e f he hf y hy
    obtain ⟨y₁, hy₁, hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hy'
    simp [Trace.Term.join, he y₁ hy₁, hf y₂ hy₂]
  have hprod : ∀ (ls : List (Trace.Expr L p x)), (∀ l ∈ ls, ∀ y ∈ l, y.full = []) →
      ∀ y ∈ Trace.prodExpr ls, y.full = [] := by
    intro ls
    induction ls with
    | nil => intro _; exact hp 1
    | cons l ls ih =>
      intro hl
      exact ht _ _ (hl l List.mem_cons_self) (ih fun l' hl' => hl l' (List.mem_cons_of_mem _ hl'))
  unfold Trace.value
  refine ht _ _ (ht _ _ ?_ (hprod _ ?_)) (hp _)
  · intro y hy; rw [List.mem_singleton.mp hy]
  · intro l hl
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
    intro y hy
    unfold Trace.readTerm at hy
    split at hy
    · contradiction
    · rw [List.mem_singleton.mp hy]

section Rows
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- Full tests of record events are at written descriptors. -/
theorem offers_rcd_full (hg : 1 ≤ L.block.g) (j : Fin x.t) (b : Trial)
    (hb : trialKind b = .rcd) (v : x.V) (G : Label p x → D11.Context x) :
    ∀ a ∈ Run.offers Q L p x w ρ u j b v G, ∀ k ∈ a.term.full, ∃ z ∈ a.writes, z.addr = k := by
  classical
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · intro k hk; contradiction
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  rw [P22.Dictionary.select_record_eq L p x Q hg _ u _ b hb] at hs
  split at hs
  · simp only [Trace.lookup] at hs
    split at hs
    · contradiction
    · rename_i v' rs _
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hs
      obtain ⟨e, he0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨es, hes, rfl⟩ := List.mem_map.mp he0
      have h1 := combine_fullIn _ (fun z hz s hs => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
        exact demand_fullIn v' q.1 q.2 s hs) es hes
      have h2 := fullIn_times (fullIn_nil (Trace.combine es).writes
        (value_full Q v' u (D11.byKey x w ρ j) r)) h1
      exact h2 t ht
  · contradiction

end Rows

/-! ## The filtered rows -/

section FRows
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- The fixed rows of a skeleton, auxiliary rows filtered to kept events. -/
def frows (R : List (Run.Event L p x)) : List (List (Run.Event L p x)) :=
  (fixRows isRcd (rows Q L p x w ρ u) R).map (List.filter (okEv (wD R)))

end FRows

section Filter
variable {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}

theorem aux_opens_count {a : Run.Event L p x} (ha : AuxEvent L p x a) (j : Des L p x)
    (h0 : a.term.opens.count j = 0) : ∀ z ∈ a.writes, z.addr = j → orphanW z := by
  obtain ⟨ps, hw, _, _, _, ho, _⟩ := ha
  intro z hz hzj
  rw [hw] at hz
  obtain ⟨⟨k, mode, c⟩, hq, rfl⟩ := List.mem_map.mp hz
  have hk : k = j := by cases mode <;> exact hzj
  subst hk
  rw [ho, List.count_eq_zero] at h0
  cases mode <;> simp [D11.auxWrite, orphanW]
  all_goals exact h0 (List.mem_map.mpr ⟨(k, _, c), List.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩)

/-- An event that is invalid, or an auxiliary event writing outside `D`, kills the summand. -/
theorem zero_of_bad (hg : 1 ≤ L.block.g) {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (es : List (Run.Event L p x)) (hes : es ∈ D4.product (fixRows isRcd (rows Q L p x w ρ u) R))
    (hbad : ∃ a ∈ es, okEv (wD R) a = false) :
    (es.map wt).prod * ∏ j, Hj j (es.map (loc j)) = 0 := by
  classical
  obtain ⟨a, ha, hq⟩ := hbad
  obtain ⟨A, hp, hA, hRk⟩ := completion hR hes
  have haR : a ∈ R ++ A := hp.subset ha
  unfold okEv isRcdEv at hq
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
  obtain ⟨hk, hq⟩ := hq
  have haA : a ∈ A := by
    rcases List.mem_append.mp haR with h | h
    · exact (hk (hRk a h)).elim
    · exact h
  apply mul_eq_zero_of_right
  by_cases hv : a.Valid
  · -- a writes outside `D`
    have hz : ∃ z ∈ a.writes, z.addr ∉ wD R := by
      by_contra hn
      push Not at hn
      exact hq ⟨hv, hn⟩
    obtain ⟨z, hz, hzD⟩ := hz
    apply Finset.prod_eq_zero (mem_univ z.addr)
    unfold Hj
    split
    · rename_i hgood
      rw [map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
      by_contra hne
      -- the records carry no full test at `z.addr`
      have hfull : ((es.map (loc z.addr)).map Loc.full).sum = 0 := by
        rw [full_sum]
        apply List.count_eq_zero.mpr
        intro hm
        obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
        rcases List.mem_append.mp (hp.subset he) with heR | heA
        · obtain ⟨r', hr', hrow⟩ := mem_product_mem hR e heR
          obtain ⟨hr'', hk'⟩ := List.mem_filter.mp hr'
          obtain ⟨j₀, b₀, v₀, G₀, _, rfl⟩ := mem_rows Q L p x w ρ u hr''
          have hb₀ : trialKind b₀ = .rcd := by rw [isRcd_offers] at hk'; simpa using hk'
          obtain ⟨y, hy, hy'⟩ := offers_rcd_full Q L p x w ρ u hg j₀ b₀ hb₀ v₀ G₀ e hrow z.addr hm
          exact hzD (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨y, List.mem_flatMap.mpr ⟨e, heR, hy⟩, hy'⟩))
        · obtain ⟨_, _, _, _, hf, _⟩ := (hA e heA).2
          rw [hf] at hm
          contradiction
      have hopen : ((es.map (loc z.addr)).map Loc.opens).sum = 0 := by
        have := hgood.1.2
        rw [hfull] at this
        omega
      rw [opens_sum, List.count_eq_zero] at hopen
      have hall : ∀ y ∈ es.map (loc z.addr), ∀ t ∈ y.ws, orphanW t ∧ t.addr = z.addr := by
        intro y hy t ht
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        have ht' := List.mem_filter.mp ht
        have hta : t.addr = z.addr := by simpa using ht'.2
        refine ⟨?_, hta⟩
        rcases List.mem_append.mp (hp.subset he) with heR | heA
        · -- records do not write outside `D`
          exact (hzD (hta ▸ List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨t, List.mem_flatMap.mpr ⟨e, heR, ht'.1⟩, rfl⟩))).elim
        · have h0 : e.term.opens.count z.addr = 0 := by
            rw [List.count_eq_zero]
            exact fun hm => hopen (List.mem_flatMap.mpr ⟨e, he, hm⟩)
          exact aux_opens_count (hA e heA).2 z.addr h0 t ht'.1 hta
      have hnil := (lno_consumer (es.map (loc z.addr)) hall .empty hne).2 (loc z.addr a)
        (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have hm : z ∈ (loc z.addr a).ws := List.mem_filter.mpr ⟨hz, by simp⟩
      rw [hnil] at hm
      contradiction
    · rfl
  · -- `a` is invalid
    have hv' := (valid_iff [a]).not.mp (by simpa using hv)
    push Not at hv'
    obtain ⟨j, y, hy, hlen⟩ := hv'
    obtain rfl := List.mem_singleton.mp (by simpa using hy)
    apply Finset.prod_eq_zero (mem_univ j)
    unfold Hj
    rw [if_neg]
    intro hgood
    have := hgood.2 (loc j a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    omega

theorem frows_sub {R : List (Run.Event L p x)} {es : List (Run.Event L p x)}
    (hes : es ∈ D4.product (frows Q L p x w ρ u R)) :
    es ∈ D4.product (fixRows isRcd (rows Q L p x w ρ u) R) ∧ ∀ a ∈ es, okEv (wD R) a = true := by
  unfold frows at hes
  generalize fixRows isRcd (rows Q L p x w ρ u) R = rs at hes ⊢
  induction rs generalizing es with
  | nil =>
    rw [List.map_nil] at hes
    rw [List.mem_singleton.mp hes]
    exact ⟨List.mem_singleton_self _, by simp⟩
  | cons r rs ih =>
    rw [List.map_cons] at hes
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hes
    obtain ⟨es', hes', rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1, h2⟩ := ih hes'
    obtain ⟨har, haq⟩ := List.mem_filter.mp ha
    exact ⟨List.mem_flatMap.mpr ⟨a, har, List.mem_map.mpr ⟨es', h1, rfl⟩⟩,
      List.forall_mem_cons.mpr ⟨haq, h2⟩⟩

/-- On the filtered completions, descriptors outside `D` contribute one. -/
theorem outside_one (hg : 1 ≤ L.block.g) {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (es : List (Run.Event L p x)) (hes : es ∈ D4.product (frows Q L p x w ρ u R))
    (j : Des L p x) (hj : j ∉ wD R) : Hj j (es.map (loc j)) = 1 := by
  classical
  obtain ⟨hes', hok⟩ := frows_sub hes
  obtain ⟨A, hp, hA, hRk⟩ := completion hR hes'
  have hws : ∀ y ∈ es.map (loc j), y.ws = [] := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    apply List.filter_eq_nil_iff.mpr
    intro z hz hzj
    have hzj' : z.addr = j := by simpa using hzj
    rcases List.mem_append.mp (hp.subset he) with heR | heA
    · exact hj (hzj' ▸ List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨z, List.mem_flatMap.mpr ⟨e, heR, hz⟩, rfl⟩))
    · have hq := hok e he
      unfold okEv isRcdEv at hq
      simp only [decide_eq_true_eq, (hA e heA).1, false_or, Bool.or_eq_true] at hq
      exact hj (hzj' ▸ hq.2 z hz)
  have hopen : ((es.map (loc j)).map Loc.opens).sum = 0 := by
    rw [opens_sum, List.count_eq_zero]
    intro hm
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
    rcases List.mem_append.mp (hp.subset he) with heR | heA
    · obtain ⟨r', hr', hrow⟩ := mem_product_mem hR e heR
      obtain ⟨hr'', hk'⟩ := List.mem_filter.mp hr'
      obtain ⟨j₀, b₀, v₀, G₀, _, rfl⟩ := mem_rows Q L p x w ρ u hr''
      have hb₀ : trialKind b₀ = .rcd := by rw [isRcd_offers] at hk'; simpa using hk'
      rw [offers_rcd_opens Q L p x w ρ u hg j₀ b₀ hb₀ v₀ G₀ e hrow] at hm
      contradiction
    · obtain ⟨ps, hw, _, _, _, ho, _⟩ := (hA e heA).2
      rw [ho] at hm
      obtain ⟨⟨k, mode, c⟩, hq, rfl⟩ := List.mem_map.mp hm
      have hw' : D11.auxWrite L p x k mode ∈ e.writes := by
        rw [hw]
        exact List.mem_map.mpr ⟨_, (List.mem_filter.mp hq).1, rfl⟩
      have := hws (loc k e) (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hm' : D11.auxWrite L p x k mode ∈ (loc k e).ws :=
        List.mem_filter.mpr ⟨hw', by cases mode <;> simp [D11.auxWrite, Write.addr]⟩
      rw [this] at hm'
      contradiction
  unfold Hj
  rw [if_pos, lcontract_idle _ hws, map_one]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro y hy
  rw [hws y hy]
  simp

end Filter

/-! ## Regrouping the record charges by descriptor -/

theorem prod_by_key {α β M : Type} [CommMonoid M] [DecidableEq β] (l : List α) (k : α → β)
    (f : α → M) (D : Finset β) (h : ∀ a ∈ l, k a ∈ D) :
    (l.map f).prod = ∏ j ∈ D, ((l.filter fun a => decide (k a = j)).map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    have hk := h a List.mem_cons_self
    rw [← Finset.mul_prod_erase D _ hk, ← Finset.mul_prod_erase D _ hk, List.filter_cons_of_pos
      (by simp), List.map_cons, List.prod_cons, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [List.filter_cons_of_neg (by simpa using (Finset.ne_of_mem_erase hj).symm)]

theorem prod_count {α M : Type} [CommMonoid M] [DecidableEq α] (l : List α) (f : α → M)
    (D : Finset α) (h : ∀ a ∈ l, a ∈ D) :
    (l.map f).prod = ∏ j ∈ D, f j ^ (l.filter fun a => decide (a = j)).length := by
  rw [prod_by_key l id f D h]
  apply Finset.prod_congr rfl
  intro j _
  have hc : ((l.filter fun a => decide (id a = j)).map f) =
      ((l.filter fun a => decide (a = j)).map fun _ => f j) := by
    apply List.map_congr_left
    intro a ha
    have : a = j := by simpa using (List.mem_filter.mp ha).2
    rw [this]
  rw [hc, List.map_const', List.prod_replicate]

section Regroup
variable (w : Word d x.t)

/-- Sources of the record writes at `j`. -/
def srcAt (R : List (Run.Event L p x)) (j : Des L p x) : ℂ :=
  (((R.flatMap fun a => a.writes).filter fun z => decide (z.addr = j)).map
    (P22.Dictionary.source L p x w)).prod

/-- Full tests of the records at `j`. -/
def fullAt (R : List (Run.Event L p x)) (j : Des L p x) : ℕ :=
  ((R.flatMap fun a => a.term.full).filter fun k => decide (k = j)).length

/-- The value of a single-descriptor sweep. -/
def target (R : List (Run.Event L p x)) (j : Des L p x) : RPol :=
  MvPolynomial.C (srcAt w R j * P22.Dictionary.lateValue L p x w j ^ fullAt R j)

theorem charge_regroup (R : List (Run.Event L p x))
    (hfull : ∀ r ∈ R, ∀ k ∈ r.term.full, ∃ z ∈ r.writes, z.addr = k) :
    Charge L p x w R = ∏ j ∈ wD R, target w R j := by
  classical
  unfold Charge target
  simp only [P22.Dictionary.charge]
  have hC : ∀ (G : Run.Event L p x → ℂ), (R.map fun a => MvPolynomial.C (G a)).prod =
      (MvPolynomial.C ((R.map G).prod) : RPol) := by
    intro G
    rw [map_list_prod, List.map_map]
    rfl
  rw [hC, ← map_prod]
  congr 1
  rw [Finset.prod_mul_distrib]
  have e1 : (R.map fun a => (a.writes.map (P22.Dictionary.source L p x w)).prod *
      (a.term.full.map (P22.Dictionary.lateValue L p x w)).prod).prod =
      ((R.flatMap fun a => a.writes).map (P22.Dictionary.source L p x w)).prod *
      ((R.flatMap fun a => a.term.full).map (P22.Dictionary.lateValue L p x w)).prod := by
    clear hC hfull
    induction R with
    | nil => simp
    | cons a R ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append]
      rw [ih]
      ring
  rw [e1]
  congr 1
  · exact prod_by_key _ Write.addr _ _ fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
  · simp only [fullAt]
    apply prod_count
    intro k hk
    obtain ⟨r, hr, hk'⟩ := List.mem_flatMap.mp hk
    obtain ⟨z, hz, hzk⟩ := hfull r hr k hk'
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, List.mem_flatMap.mpr ⟨r, hr, hz⟩, hzk⟩)

end Regroup

/-! ## Assembly -/

section Assembly
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- Every filtered auxiliary row factorizes over the written descriptors into its default and
its single-piece events. -/
def RowFactor (R : List (Run.Event L p x)) : Prop :=
  ∀ r ∈ frows Q L p x w ρ u R, isRcd r = false → ∀ g : Des L p x → Loc L p x → RPol,
    (r.map fun e => wt e * ∏ j ∈ wD R, g j (loc j e)).sum =
      ∏ j ∈ wD R, ((optsOf r j).map fun y => y.2 * g j y.1).sum

/-- The single-descriptor sweeps of a skeleton. -/
def Sweep (R : List (Run.Event L p x)) : Prop :=
  ∀ j ∈ wD R,
    ((D4.product ((frows Q L p x w ρ u R).map fun r => optsOf r j)).map fun ys =>
      (ys.map Prod.snd).prod * Hj j (ys.map Prod.fst)).sum = target w R j

variable {Q L p x w ρ u}

theorem frows_mem {R : List (Run.Event L p x)}
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    {r : List (Run.Event L p x)} (hr : r ∈ frows Q L p x w ρ u R) :
    (∃ a ∈ R, r = [a] ∧ isRcdEv a = true) ∨ isRcd r = false := by
  unfold frows at hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ((fixRows_perm isRcd _ R hR).subset hr') with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have hk : isRcdEv a = true := by
      obtain ⟨r₀, hr₀, har⟩ := mem_product_mem hR a ha
      obtain ⟨hr₀', hk⟩ := List.mem_filter.mp hr₀
      unfold isRcdEv
      simpa using rcd_kind Q L p x w ρ u hr₀' hk har
    refine Or.inl ⟨a, ha, ?_, hk⟩
    rw [List.filter_cons_of_pos (by unfold okEv; rw [hk]; rfl), List.filter_nil]
  · obtain ⟨hr₀, hk⟩ := List.mem_filter.mp h
    right
    obtain ⟨j₀, b₀, v₀, G₀, _, rfl⟩ := mem_rows Q L p x w ρ u hr₀
    have hb : trialKind b₀ ≠ .rcd := by rw [isRcd_offers] at hk; simpa using hk
    rw [Run.offers, List.filter_cons_of_pos]
    · simp [isRcd, hb]
    · unfold okEv isRcdEv
      simp [Run.Event.Valid]

/-- **`SkeletonExact` from the row factorization and the single-descriptor sweeps.** -/
theorem skeleton_of_rows (hg : 1 ≤ L.block.g) (T : D11.Signs L p x)
    (h : ∀ R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd), Ind T R = 1 →
      AH.setE1 (R.map fun a => a.term.pol).prod ∉ rd5i_I (H p x - D11.signCost L p x T) →
      RowFactor Q L p x w ρ u R ∧ Sweep Q L p x w ρ u R) :
    SkeletonExact Q L p x w ρ u T := by
  classical
  intro R hR hI hlow
  obtain ⟨hrow, hsw⟩ := h R hR hI hlow
  have hfull : ∀ r ∈ R, ∀ k ∈ r.term.full, ∃ z ∈ r.writes, z.addr = k := by
    intro a ha
    obtain ⟨r, hr, har⟩ := mem_product_mem hR a ha
    obtain ⟨hr', hk⟩ := List.mem_filter.mp hr
    obtain ⟨j₀, b₀, v₀, G₀, _, rfl⟩ := mem_rows Q L p x w ρ u hr'
    have hb₀ : trialKind b₀ = .rcd := by rw [isRcd_offers] at hk; simpa using hk
    exact offers_rcd_full Q L p x w ρ u hg j₀ b₀ hb₀ v₀ G₀ a har
  unfold AuxSum
  rw [sum_product_filter_mem _ (okEv (wD R)) _ (fun es hes hbad => zero_of_bad hg hR es hes hbad)]
  change ((D4.product (frows Q L p x w ρ u R)).map _).sum = _
  have hD : ∀ es ∈ D4.product (frows Q L p x w ρ u R),
      (es.map wt).prod * ∏ j, Hj j (es.map (loc j)) =
        (es.map wt).prod * ∏ j ∈ wD R, Hj j (es.map (loc j)) := by
    intro es hes
    rw [← Finset.prod_subset (Finset.subset_univ (wD R)) (fun j _ hj =>
      outside_one hg hR es hes j hj)]
  rw [List.map_congr_left hD]
  have hf := sum_factor (wD R) loc wt ((frows Q L p x w ρ u R).map fun r => (r, optsOf r))
    (by
      intro ro hro g
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hro
      rcases frows_mem hR hr with ⟨a, _, rfl, hk⟩ | hk
      · simp only [List.map_singleton, List.sum_singleton, optsOf, hk, if_true, wt]
        rw [if_pos (by simpa [isRcdEv] using hk), one_mul]
        apply Finset.prod_congr rfl
        intro j _
        simp
      · exact hrow r hr hk g)
    Hj
  simp only [List.map_map, Function.comp_def, List.map_id'] at hf
  rw [hf, charge_regroup w R hfull]
  apply Finset.prod_congr rfl
  intro j hj
  exact hsw j hj

end Assembly

#print axioms zero_of_bad
#print axioms outside_one
#print axioms charge_regroup
#print axioms skeleton_of_rows

end CritFPTAS.CA1V2J.P22.K.B2
end
