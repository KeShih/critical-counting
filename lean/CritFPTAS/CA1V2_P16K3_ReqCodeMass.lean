import CritFPTAS.CA1V2_P7K_S2w_Frame

/-!
# Fixed main leg and tag at a demand slot

The row before alternatives is determined by the tag and main leg. Among
corrections only U2 high and Z4 carry a variable depth. Thus two geometric
sums suffice, with three alternative labels and four terminal labels.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open scoped Classical

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d : ℕ}

def depth (r : RowD) : ℕ :=
  match r.term with
  | .u2hi j => j
  | .z4 => r.rho
  | _ => 0

def geom (τ : ℝ) : ℝ := 12 * (1 / (1 - Real.exp (-τ))) ^ 2

theorem geom_nn (τ : ℝ) : 0 ≤ geom τ := by
  unfold geom
  positivity

def decodeBase (x : Instc d) (i : ℕ) (s : Fin d) (A : List x.V) (t : CA2.Key x.V) : RowD :=
  let z := A.getLast?.getD x.P.root
  let b := { D4.vacant i s .phys with
    site := some (vEnc z), legs := [A.map vEnc], tag := some (Nat.pair 0 (vEnc z)) }
  match t.2 with
  | [] => b
  | a :: _ =>
    let n := D4.dart (t.1, vDec x.P a)
    { b with ch := .aux, phase := some n, tag := some (Nat.pair 1 n) }

theorem decodeBase_eq {x : Instc d} {w : Word d x.t} {i : ℕ} {s : Fin d}
    {A : List x.V} {t : CA2.Key x.V} {r : RowD}
    (hr : r ∈ D4.vacant i s .fore :: D4.outputs x w i s)
    (ht : D4.tagOf x r = some t) (hA : r.legs = [A.map vEnc]) :
    r = decodeBase x i s A t ∧ r.term = .static ∧ (r.ch = .phys ∨ r.ch = .aux) := by
  have hinj : Function.Injective (List.map (vEnc : x.V → ℕ)) :=
    List.map_injective_iff.mpr (fun _ _ h => P7K.S2w.vEnc_inj x h)
  rcases List.mem_cons.mp hr with rfl | hr
  · cases ht
  obtain ⟨path, _, hp⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hp with rfl | hp
  · have hpath := hinj (List.cons.inj hA).1
    subst path
    change some (D4.physical (vDec x.P (vEnc (A.getLast?.getD x.P.root)))) = some t at ht
    rw [← Option.some.inj ht]
    exact ⟨rfl, rfl, .inl rfl⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hp
  rcases List.mem_cons.mp hu with rfl | hu
  · have hpath := hinj (List.cons.inj hA).1
    subst path
    change some (D4.phase (D4.undart x (D4.dart u))) = some t at ht
    rw [P7K.S2w.undart_dart] at ht
    rw [← Option.some.inj ht]
    refine ⟨?_, rfl, .inr rfl⟩
    simp only [decodeBase, D4.phase, ConcreteC.vDec_vEnc, Prod.mk.eta]
  obtain ⟨⟨e, test⟩, _, he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  cases ht

def altSign : Option (ℕ × Bool) → Fin 3
  | none => 0
  | some (_,true) => 1
  | some (_,false) => 2

def altDecode (b : Fin 3) (n : ℕ) : Option (ℕ × Bool) :=
  if b = 0 then none else some (n, decide (b = 1))

def demandKind (r : RowD) : Fin 4 :=
  match r.term with
  | .u2lo => 1
  | .u2hi _ => 2
  | .z4 => 3
  | _ => 0

def termDecode (L : Plan d) (u : RowD) (b : Fin 4) (n : ℕ) : RowD :=
  let r := { u with traj := legsEdgeCount u }
  if b = 0 then r
  else if b = 1 then { r with term := .u2lo, qry := D4.lowRange L r }
  else if b = 2 then { r with term := .u2hi n }
  else { r with term := .z4, rho := n }

theorem termDecode_eq {L : Plan d} {x : Instc d} {w : Word d x.t} {s : Fin d}
    {dir : Bool} {u r : RowD} (hu : u.term = .static) (hc : u.ch = .phys ∨ u.ch = .aux)
    (hr : r ∈ D4.terms L x w s dir 0 u) :
    r = termDecode L u (demandKind r) (depth r) := by
  unfold D4.terms at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hk : demandKind { u with traj := legsEdgeCount u } = 0 := by
      simp only [demandKind, hu]
    rw [hk]
    rfl
  rcases List.mem_append.mp hr with hr | hr
  · split at hr
    · rcases hc with h | h <;> simp_all only [reduceCtorEq]
    · rcases hc with h | h <;> simp_all only [reduceCtorEq]
    · rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      rfl
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  rfl

abbrev DemandCode := (Fin 3 × Fin 4) × ℕ × ℕ

def slotCode (q : D4.Inc d) : DemandCode :=
  ((altSign q.1.alt, demandKind q.1), (q.1.alt.map Prod.fst).getD 0, depth q.1)

def slotDecode (x : Instc d) (L : Plan d) (wd i : ℕ) (name : Option (TieName d))
    (s : Fin d) (A : List x.V) (t : CA2.Key x.V) (c : DemandCode) : D4.Inc d :=
  let u := { decodeBase x i s A t with alt := altDecode c.1.1 c.2.1 }
  D4.annotate wd name (termDecode L u c.1.2 c.2.2)

theorem slotDecode_eq {x : Instc d} {w : Word d x.t} {L : Plan d} {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {A : List x.V} {t : CA2.Key x.V} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd i name s) (ht : D4.tagOf x q.1 = some t)
    (hA : q.1.legs = [A.map vEnc]) :
    q = slotDecode x L wd i name s A t (slotCode q) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨u, hu, hru⟩ := List.mem_flatMap.mp hr
  obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
  have hu' : u = { b with alt := u.alt } := by
    rcases P7K.S2w.alternatives_form hub with rfl | ⟨k, y, rfl⟩ <;> rfl
  have hkeep : D4.tagOf x b = some t ∧ b.legs = [A.map vEnc] ∧ r.alt = u.alt := by
    obtain ⟨tm, rh, qr, rfl⟩ := P7K.S2w.terms_form hru
    rcases P7K.S2w.alternatives_form hub with rfl | ⟨k, y, rfl⟩ <;> exact ⟨ht, hA, rfl⟩
  obtain ⟨hb', hbterm, hbch⟩ := decodeBase_eq hb hkeep.1 hkeep.2.1
  have ht' : u.term = .static := by rw [hu']; exact hbterm
  have hc' : u.ch = .phys ∨ u.ch = .aux := by rw [hu']; exact hbch
  change D4.annotate wd name r =
    D4.annotate wd name (termDecode L { decodeBase x i s A t with
      alt := altDecode (altSign r.alt) ((r.alt.map Prod.fst).getD 0) } (demandKind r) (depth r))
  have altDecode_eq (u : Option (ℕ × Bool)) :
      altDecode (altSign u) ((u.map Prod.fst).getD 0) = u := by
    rcases u with _ | ⟨n, b⟩
    · rfl
    cases b <;> rfl
  rw [altDecode_eq, hkeep.2.2, ← hb', ← hu']
  exact congrArg (D4.annotate wd name) (termDecode_eq ht' hc' hru)

theorem geom_factor {τ : ℝ} (hτ : 0 < τ) (P : Finset ℕ) :
    ∑ n ∈ P, Real.exp (-(τ * (n : ℝ))) ≤ 1 / (1 - Real.exp (-τ)) := by
  have hv0 := (Real.exp_pos (-τ)).le
  have hv1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  rw [one_div]
  refine le_trans ?_ (((summable_geometric_of_lt_one hv0 hv1).sum_le_tsum P
    (fun _ _ => pow_nonneg hv0 _)).trans (tsum_geometric_of_lt_one hv0 hv1).le)
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  rw [← Real.exp_nat_mul, mul_neg, mul_comm]

theorem sum_slotCode (T : Finset (D4.Inc d)) {v : D4.Inc d → ℝ} {C τ : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (hinj : Set.InjOn (slotCode (d := d)) (↑T : Set (D4.Inc d)))
    (hval : ∀ q ∈ T, v q ≤ C * Real.exp (-(τ * (((q.1.alt.map Prod.fst).getD 0 : ℕ) : ℝ))) *
      Real.exp (-(τ * ((depth q.1 : ℕ) : ℝ)))) :
    ∑ q ∈ T, v q ≤ C * geom τ := by
  let P := T.image fun q => (slotCode q).2.1
  let B := T.image fun q => (slotCode q).2.2
  let f (n : ℕ) := Real.exp (-(τ * (n : ℝ)))
  let F (c : DemandCode) := C * f c.2.1 * f c.2.2
  have hsub : T.image slotCode ⊆ (univ : Finset (Fin 3 × Fin 4)) ×ˢ (P ×ˢ B) := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_image_of_mem (fun r => (slotCode r).2.1) hq,
        mem_image_of_mem (fun r => (slotCode r).2.2) hq⟩⟩
  calc
    ∑ q ∈ T, v q ≤ ∑ q ∈ T, F (slotCode q) := sum_le_sum hval
    _ = ∑ c ∈ T.image slotCode, F c := (sum_image (f := F) hinj).symm
    _ ≤ ∑ c ∈ (univ : Finset (Fin 3 × Fin 4)) ×ˢ (P ×ˢ B), F c := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro c _ _
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = C * (12 * ((∑ n ∈ P, f n) * ∑ n ∈ B, f n)) := by
      rw [sum_product]
      simp only [sum_product, F, ← mul_sum, ← sum_mul, sum_const,
        card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ C * geom τ := by
      unfold geom
      rw [sq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (geom_factor hτ P) (geom_factor hτ B) ?_ ?_) (by norm_num)) hC
      · exact sum_nonneg fun _ _ => (Real.exp_pos _).le
      · exact div_nonneg zero_le_one (sub_nonneg.mpr
          (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)).le)

/-- Fixed-tag, fixed-leg contribution of all alternatives and term choices at one slot. -/
theorem code_mass (x : Instc d) (w : Word d x.t) (L : Plan d) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) (A : List x.V) (t : CA2.Key x.V)
    {v : D4.Inc d → ℝ} {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hval : ∀ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter
        (fun q => D4.tagOf x q.1 = some t ∧ q.1.legs = [A.map vEnc]),
      v q ≤ C * Real.exp (-(τ * (((q.1.alt.map Prod.fst).getD 0 : ℕ) : ℝ))) *
        Real.exp (-(τ * ((depth q.1 : ℕ) : ℝ)))) :
    ∑ q ∈ (D4.atSlot L x w wd i name s).toFinset.filter
        (fun q => D4.tagOf x q.1 = some t ∧ q.1.legs = [A.map vEnc]), v q ≤ C * geom τ := by
  refine sum_slotCode _ hC hτ ?_ hval
  intro q hq r hr he
  obtain ⟨hq, ht, ha⟩ := mem_filter.mp hq
  obtain ⟨hr, ht', ha'⟩ := mem_filter.mp hr
  refine (slotDecode_eq (List.mem_toFinset.mp hq) ht ha).trans ?_
  rw [he]
  exact (slotDecode_eq (List.mem_toFinset.mp hr) ht' ha').symm

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
