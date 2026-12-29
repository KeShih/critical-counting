import CritFPTAS.CA1V2_P22K_B2_Local

/-!
# CA-1 v2, P22K B2. Shapes of the events in the schedule rows

* Every event of a row `Run.offers j b v G` has trial `b` and site `v`.
* An auxiliary event (trial kind `f13`, `o13`, `r14`) is a list of single writes
  `auxWrite j mode`, one per piece, and a single term with no identifier, sign or full test,
  whose opens are the descriptors of its `single`/`open14` pieces and whose polynomial is the
  constant product of the piece values (`AuxShape`).
* A record event has no opens.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode)
open D10 (Trial Code)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- The two late writes that carry a positive phase. -/
def opening : Mode → Bool
  | .single | .open14 => true
  | _ => false

/-- The constant of an auxiliary piece (`Trace.remote`). -/
def auxVal (a : D11.Probe x.V) (v start : x.V) (seg : List x.V) : Mode → ℂ
  | .flag => a.b start * (seg.tail.map a.u).prod
  | .open13 => a.b start * (seg.tail.map a.u).prod * a.b v
  | .single | .open14 | .close14 => a.b v

/-- A list of single auxiliary writes with their constants, and one term. -/
def AuxShape (s : Trace.Step L p x) : Prop :=
  ∃ (ps : List (Des L p x × Mode × ℂ)) (t : Trace.Term L p x),
    s.writes = ps.map (fun q => D11.auxWrite L p x q.1 q.2.1) ∧ s.e = [t] ∧
    t.ids = [] ∧ t.neg = [] ∧ t.full = [] ∧
    t.opens = (ps.filter fun q => opening q.2.1).map Prod.fst ∧
    t.pol = MvPolynomial.C (ps.map fun q => q.2.2).prod

theorem remote_shape (a : D11.Probe x.V) (j : Des L p x) (v start : x.V) (seg : List x.V)
    (mode : Mode) :
    AuxShape (⟨[D11.auxWrite L p x j mode], [Trace.remote L p x a j v start seg mode]⟩ :
      Trace.Step L p x) := by
  refine ⟨[(j, mode, auxVal a v start seg mode)], Trace.remote L p x a j v start seg mode,
    rfl, rfl, ?_⟩
  cases mode <;> simp [Trace.remote, auxVal, opening]

theorem auxiliaries_shape (g : D11.Context x) (b : Trial) (c : Code d)
    (s : Trace.Step L p x) (hs : s ∈ Trace.auxiliaries L p x g b c) : AuxShape s := by
  obtain ⟨mode, _, hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨pr, _, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
  unfold Trace.auxStep at hi
  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨A, _, hA⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hA
  obtain ⟨_, _, hh'⟩ := Option.bind_eq_some_iff.mp hh
  cases hh'
  exact remote_shape pr j g.site i A mode

theorem combine_shape (ss : List (Trace.Step L p x)) (h : ∀ s ∈ ss, AuxShape s) :
    AuxShape (Trace.combine ss) := by
  induction ss with
  | nil =>
    refine ⟨[], {pol := 1}, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp
  | cons s ss ih =>
    obtain ⟨ps, t, hw, he, hi, hn, hf, ho, hp⟩ := h s List.mem_cons_self
    obtain ⟨qs, t', hw', he', hi', hn', hf', ho', hp'⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨ps ++ qs, t.join t', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.writes ++ (Trace.combine ss).writes = _
      rw [hw, hw', List.map_append]
    · change Trace.times s.e (Trace.combine ss).e = _
      rw [he, he']
      rfl
    · simp [Trace.Term.join, hi, hi']
    · simp [Trace.Term.join, hn, hn']
    · simp [Trace.Term.join, hf, hf']
    · simp [Trace.Term.join, ho, ho', List.filter_append]
    · simp [Trace.Term.join, hp, hp', List.prod_append]

theorem select_shape (Q : Quadrature d m) (u : Trace.Base L p x) (f : D11.Priorities x m)
    (g : D11.Context x) (b : Trial) (hb : trialKind b ≠ .rcd) (c : Code d)
    (s : Trace.Step L p x) (hs : s ∈ Trace.select Q L p x u f g b c) : AuxShape s := by
  classical
  unfold Trace.select at hs
  split at hs
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    apply combine_shape
    have key : ∀ (cs : List (Code d)) (l : List (Trace.Step L p x)),
        l ∈ D4.product (cs.map (Trace.menu Q L p x u f g b)) → ∀ s ∈ l, AuxShape s := by
      intro cs
      induction cs with
      | nil =>
        intro l hl
        rw [List.mem_singleton.mp hl]
        simp
      | cons c cs ih =>
        intro l hl
        rw [List.map_cons, D4.product] at hl
        obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · unfold Trace.menu at ha
          revert ha
          cases hk : trialKind b with
          | rcd => exact absurd hk hb
          | f13 => exact auxiliaries_shape g b c s
          | o13 => exact auxiliaries_shape g b c s
          | r14 => exact auxiliaries_shape g b c s
        · exact ih l' hl' s hs
    exact key _ l hl
  · contradiction

/-- Expressions whose terms carry no positive phase. -/
def NoOpens (e : Trace.Expr L p x) : Prop := ∀ y ∈ e, y.opens = []

theorem noOpens_pure (a : RPol) : NoOpens (Trace.pureTerm a : Trace.Expr L p x) := by
  intro y hy; rw [List.mem_singleton.mp hy]

theorem noOpens_times {e f : Trace.Expr L p x} (he : NoOpens e) (hf : NoOpens f) :
    NoOpens (Trace.times e f) := by
  intro y hy
  obtain ⟨y₁, hy₁, hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hy'
  simp [Trace.Term.join, he y₁ hy₁, hf y₂ hy₂]

theorem noOpens_append {e f : Trace.Expr L p x} (he : NoOpens e) (hf : NoOpens f) :
    NoOpens (e ++ f) := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact he y h
  · exact hf y h

theorem noOpens_prod (ls : List (Trace.Expr L p x)) (h : ∀ l ∈ ls, NoOpens l) :
    NoOpens (Trace.prodExpr ls) := by
  induction ls with
  | nil => exact noOpens_pure 1
  | cons l ls ih =>
    exact noOpens_times (h l List.mem_cons_self) (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

theorem demand_noOpens (v : Word d x.t) (a : D11.Probe x.V) (want : Bool) :
    ∀ s ∈ Trace.demand L p x v a want, NoOpens s.e := by
  intro s hs
  unfold Trace.demand at hs
  obtain ⟨jj, _, hs⟩ := List.mem_flatMap.mp hs
  have hid : NoOpens ([{ids := [.inr (.inr (.inr jj))], pol := 1}] : Trace.Expr L p x) := by
    intro y hy; rw [List.mem_singleton.mp hy]
  have hfull : NoOpens ([{full := [jj], pol := 1}] : Trace.Expr L p x) := by
    intro y hy; rw [List.mem_singleton.mp hy]
  have hafter : NoOpens (if a.full then Trace.times (Trace.pureTerm (MvPolynomial.C (D11.near14 x v a)))
      [{full := [jj], pol := 1}] else Trace.pureTerm 1 : Trace.Expr L p x) := by
    split
    · exact noOpens_times (noOpens_pure _) hfull
    · exact noOpens_pure _
  have hval := noOpens_times (noOpens_pure (MvPolynomial.C (D11.near13 x v a))) hafter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · apply noOpens_times hid
    split
    · exact hval
    · exact noOpens_append (noOpens_pure _) (noOpens_times (noOpens_pure _) hval)
  · apply noOpens_times hid
    split
    · exact hafter
    · exact noOpens_times (noOpens_pure _) hafter
  · apply noOpens_times hid
    split
    · exact hafter
    · exact noOpens_times (noOpens_pure _) hafter

theorem combine_noOpens (zs : List (List (Trace.Step L p x))) (h : ∀ z ∈ zs, ∀ s ∈ z, NoOpens s.e)
    (e : List (Trace.Step L p x)) (he : e ∈ D4.product zs) : NoOpens (Trace.combine e).e := by
  induction zs generalizing e with
  | nil =>
    rw [List.mem_singleton.mp he]
    exact noOpens_pure 1
  | cons z zs ih =>
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨e', hm', rfl⟩ := List.mem_map.mp hm
    exact noOpens_times (h z List.mem_cons_self s hs)
      (ih (fun z' hz' => h z' (List.mem_cons_of_mem _ hz')) e' hm')

theorem value_noOpens (Q : Quadrature d m) (v : Word d x.t) (u : Trace.Base L p x)
    (f : D11.Priorities x m) (r : D11.Record L p x) : NoOpens (Trace.value Q L p x v u f r) := by
  unfold Trace.value
  refine noOpens_times (noOpens_times ?_ (noOpens_prod _ ?_)) (noOpens_pure _)
  · intro y hy; rw [List.mem_singleton.mp hy]
  · intro l hl
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
    intro y hy
    unfold Trace.readTerm at hy
    split at hy
    · contradiction
    · rw [List.mem_singleton.mp hy]


/-! ## Events of a row -/

section Rows
variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

theorem offers_trial (j : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x) :
    ∀ a ∈ Run.offers Q L p x w ρ u j b v G, a.trial = b ∧ a.site = v := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨rfl, rfl⟩
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hl
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, rfl⟩

/-- Data of an auxiliary event: its pieces with their constants. -/
def AuxEvent (a : Run.Event L p x) : Prop :=
  ∃ ps : List (Des L p x × Mode × ℂ),
    a.writes = ps.map (fun q => D11.auxWrite L p x q.1 q.2.1) ∧
    a.term.ids = [] ∧ a.term.neg = [] ∧ a.term.full = [] ∧
    a.term.opens = (ps.filter fun q => opening q.2.1).map Prod.fst ∧
    a.term.pol = MvPolynomial.C (ps.map fun q => q.2.2).prod

theorem offers_aux (j : Fin x.t) (b : Trial) (hb : trialKind b ≠ .rcd) (v : x.V)
    (G : Label p x → D11.Context x) :
    ∀ a ∈ Run.offers Q L p x w ρ u j b v G, AuxEvent L p x a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨[], rfl, rfl, rfl, rfl, rfl, by simp⟩
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  obtain ⟨ps, t', hw, hee, hi, hn, hf, ho, hp⟩ := select_shape Q u _ _ b hb _ s hs
  rw [hee] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨ps, hw, hi, hn, hf, ho, hp⟩

/-- Record events carry no positive phase. -/
theorem offers_rcd_opens (hg : 1 ≤ L.block.g) (j : Fin x.t) (b : Trial)
    (hb : trialKind b = .rcd) (v : x.V) (G : Label p x → D11.Context x) :
    ∀ a ∈ Run.offers Q L p x w ρ u j b v G, a.term.opens = [] := by
  classical
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · rfl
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
      have hn := noOpens_times (value_noOpens Q v' u (D11.byKey x w ρ j) r)
        (combine_noOpens _ (fun z hz s hs => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
          exact demand_noOpens v' q.1 q.2 s hs) es hes)
      exact hn t ht
  · contradiction

end Rows

#print axioms select_shape
#print axioms offers_aux
#print axioms offers_rcd_opens

end CritFPTAS.CA1V2J.P22.K.B2
end
