import CritFPTAS.CA1V2_D8
import CritFPTAS.GeomG37Defs
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P12. Physical read support and Z12 cost

Both ends of the Z12 counting argument use the same graph as the
shortening witnesses (shortening.md:145–159).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH ReadoutAsm CA2 SC.Phi ConcreteC ConcreteCA1.L SC.Proj SCShort
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)

def labelCode (j : D8.Label x) := Nat.pair (vEnc j.1) j.2.val

theorem decoded (j : D8.Label x) : D8.decodeLabel x (labelCode x j) = j := by
  ext <;> simp [D8.decodeLabel, labelCode, vDec_vEnc, Nat.mod_eq_of_lt j.2.isLt]

theorem mem_emitters (a : ℕ) (j : D8.Label x) :
    labelCode x j ∈ D6.emitters x a ↔
      x.P.GS.edist (D6.issuer x a) j.1 ≤ ((2 * D6.charge a : ℕ) : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨⟨z,c⟩,hz,he⟩ := mem_image.mp h
    have hv := congrArg (vDec x.P) (Nat.pair_eq_pair.mp he).1
    simp only [vDec_vEnc] at hv
    subst z
    exact (mem_filter.mp (mem_product.mp hz).1).2
  · exact fun h => mem_image.mpr ⟨(j.1,j.2.val),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h⟩, mem_range.mpr j.2.isLt⟩,rfl⟩

/-- Adapted from ConcreteCA1L_HID.lean:158–194 for GS and the actual D6 addresses. -/
theorem code_ok :
    RD4L.ReadCodeOK (D6.hidden x L p) x.P.GS (codeAT d) (codeR0T d) (codeRho0T d) := by
  classical
  refine ⟨fun _ _ => le_max_left _ _, ?_, ?_, ?_⟩
  · intro a _ j hj
    change j ∈ D6.emitters x a at hj
    obtain ⟨⟨z,c⟩,hz,rfl⟩ := mem_image.mp hj
    simp only [D6.hidden,D6.issuer,Nat.unpair_pair,vDec_vEnc]
    exact (mem_filter.mp (mem_product.mp hz).1).2
  · intro a _ z
    have hs : ((D6.emitters x a).filter fun j => D6.issuer x j = z) ⊆
        (range (codeRho0T d)).image (Nat.pair (vEnc z)) := by
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      obtain ⟨⟨u,c⟩,hu,rfl⟩ := mem_image.mp hj
      simp only [D6.issuer,Nat.unpair_pair,vDec_vEnc] at he
      subst u
      exact mem_image.mpr ⟨c,(mem_product.mp hu).2,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
  · intro z l
    have hs : ((D6.addresses x (horizon L p x)).filter fun a =>
        D6.issuer x a = z ∧ D6.charge a = l) ⊆
        (range (codeAT d ^ l)).image (fun b => Nat.pair (vEnc z) (Nat.pair l b)) := by
      intro a ha
      obtain ⟨ha,hz,hl⟩ := mem_filter.mp ha
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp ha
      obtain ⟨r,hr,hb⟩ := mem_biUnion.mp hu
      obtain ⟨b,hbr,rfl⟩ := mem_image.mp hb
      simp only [D6.issuer,D6.charge,Nat.unpair_pair,vDec_vEnc,
        max_eq_right (mem_Icc.mp hr).1] at hz hl
      subst z l
      exact mem_image.mpr ⟨b,hbr,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem counts :
    Vals2.HJ2 (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 ∧
    Vals2.HCount2 (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 := by
  have hdeg : ∀ u, x.P.GS.degree u ≤ d + 2 :=
    fun u => (x.P.GS_degree_le u).trans (Nat.le_succ _)
  exact ⟨RD4L.z12_hj d _ _ _ (graph_ball_card d) x.P.GS hdeg _ _
      (code_ok L₀ p x) le_rfl,
    RD4L.z12_hcount d _ _ _ (graph_ball_card d) x.P.GS hdeg _ _
      (code_ok L₀ p x) le_rfl⟩

private theorem entry_norm (η : Ω L p x) (a : D8.Request x) (e : ℕ × (ℕ → ℂ))
    (he : e ∈ D8.entries L p x η a) (j : ℕ) : ‖e.2 j‖ ≤ 1 := by
  rcases List.mem_append.mp he with hlo|hhi
  · obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hlo
    obtain ⟨A,_,ha⟩ := List.mem_flatMap.mp hb
    obtain ⟨neg,_,rfl⟩ := List.mem_map.mp ha
    simp [D8.lowPhase,norm_prod,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  · obtain ⟨A,_,rfl⟩ := List.mem_map.mp hhi
    simp only [D8.highPhase]
    split <;> simp

theorem phase_norm (η : Ω L p x) (a : D7.ReadAddr L p x) (j : ℕ) :
    ‖D8.phaseAt L p x η a j‖ ≤ 1 := by
  unfold D8.phaseAt
  cases he : (D8.dictionary L p x η).find? (fun e => e.1 == a.val) with
  | none => simp
  | some e =>
    have hm := List.mem_of_find?_eq_some he
    unfold D8.dictionary at hm
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨I,_,hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hi
    split at hq
    · obtain ⟨i,_,he'⟩ := List.mem_flatMap.mp hq
      exact entry_norm L p x η _ e he' j
    · contradiction

/-- Bound all trials, including those absent from the actual read list. -/
theorem emit_norm (w : Word d x.t) (η : Ω L₀ p x) (I : Part d x.t) :
    ‖D8.emit L₀ p x w η I‖ ≤ Real.exp (D0.small hd ε *
      ((emissions x I).map (D5.emEnc x w)).toFinset.card) :=
  SC.Z12.emitProd_norm_le (D0.small_pos hd h)
    (Ccode_nonneg d (codeAT d) (codeR0T d) (codeRho0T d))
    _ _ (fun a => (counts p x hd Q ε h).1 a |>.1) (counts p x hd Q ε h).2
    _ (phase_norm L₀ p x η) _ _


/-! ## Actual supports of the two D8 reads -/

/-- An exterior issuer is isolated even if its ambient neighbours meet many spines. -/
theorem exterior (a : ℕ) (j : D8.Label x) (ha : D6.issuer x a ∉ x.P.S) :
    labelCode x j ∈ D6.emitters x a ↔ D6.issuer x a = j.1 := by
  rw [mem_emitters]
  refine ⟨fun hl => ?_,fun he => by rw [he]; simp⟩
  by_contra hn
  have hr := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hl)
  obtain ⟨v,hv⟩ := hr.nonempty_neighborSet_left hn
  exact ha (show x.P.GS.Adj (D6.issuer x a) v from hv).2.1

-- The arm lemma is private in SCShortN_z2_col.lean:20–62.
private lemma mapM_id_eq_some {α : Type*} :
    ∀ (L : List (Option α)) (vs : List α), L.mapM id = some vs → L = vs.map some
  | [], vs, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
  | none :: xs, vs, h => by
      simp [List.mapM_cons] at h
  | some x :: xs, vs, h => by
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      cases hxs : xs.mapM id with
      | none => simp [hxs] at h
      | some ys =>
          simp only [hxs, Option.bind_some, Option.some.injEq] at h
          subst h
          rw [List.map_cons, mapM_id_eq_some xs ys hxs]

private lemma armOf_spec {V : Type*} {n : ℕ} {u : V} {lab : Pos n → Option V}
    {p : Pos n} {A : List V} (h : armOf u lab p = some A) :
    A.length = p.length + 2 ∧ ∀ k ≤ p.length, lab (p.take k) = A[k + 1]? := by
  unfold armOf at h
  dsimp only at h
  cases hmap : ((List.range (p.length + 1)).map (fun k => lab (p.take k))).mapM id with
  | none => simp [hmap] at h
  | some vs =>
      simp only [hmap, Option.some.injEq] at h
      subst h
      have hL := mapM_id_eq_some _ vs hmap
      have hlen : vs.length = p.length + 1 := by
        have := congrArg List.length hL
        simp only [List.length_map, List.length_range] at this
        omega
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      have hk1 : k < p.length + 1 := by omega
      have hget := congrArg (fun l => l[k]?) hL
      rw [List.getElem?_map, List.getElem?_range hk1, Option.map_some] at hget
      rw [List.getElem?_map] at hget
      have hkvs : k < vs.length := by omega
      rw [List.getElem?_eq_getElem hkvs, Option.map_some] at hget
      have : (u :: vs)[k + 1]? = some vs[k] := by
        simp [List.getElem?_eq_getElem hkvs]
      rw [this]
      exact Option.some.inj hget

private theorem depth_of_label {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 2 ≤ d) (P : DirectedProblem V d) (T : SCCutsPre.Cut V d)
    (r : ℕ) (z : Pos (d-1))
    (hz : (CompT11.layLab (D8.cutC P (SCLevels.truncCut T r)) z).isSome) :
    z.length ≤ r := by
  cases d with
  | zero => omega
  | succ n =>
    simp only [D8.cutC, Nat.succ_sub_one, cast_eq] at hz
    by_cases he : z = []
    · simp [he]
    unfold CompT11.layLab at hz
    cases hw : CompT11.wordOf (SCLevels.truncCut T r) [] z with
    | none => simp [hw] at hz
    | some γ =>
      obtain ⟨hlen,_,hm⟩ := CompT11.wordOf_spec_t11 (SCLevels.truncCut T r) [] z γ hw
      have hf := hm he
      simp only [SCLevels.truncCut,mem_union,mem_filter] at hf
      simp only [List.length_nil,zero_add] at hlen
      omega

variable (a : D8.Request x)

theorem address_data (bits : D5.Bits) :
    D6.issuer x (D8.address L x a bits) = D6.vertex x a.path a.inc.1.pos ∧
    a.inc.1.rho + 1 ≤ D6.charge (D8.address L x a bits) := by
  simp only [D8.address,D5.rdEnc,D5.address,D6.issuer,D6.vertex,D6.charge,
    Nat.unpair_pair,vDec_vEnc,true_and,List.length_map,List.length_append]
  apply le_trans _ (le_max_right _ _)
  simp [D5.header,D5.fields,D5.tally]
  omega

theorem witness_dist (z : Pos (d-1)) (v : x.V) (hw : D8.witness L₀ x a z v) :
    x.P.GS.edist (D6.vertex x a.path a.inc.1.pos) v ≤
      ((2 * (a.inc.1.rho + 1) : ℕ) : ℕ∞) := by
  obtain ⟨A,harm,_,hchain,_,hhead,hlen,_,⟨l,hl,hl'⟩,_⟩ := hw
  obtain ⟨ha,hlast⟩ := armOf_spec harm
  have hz := hlast z.length le_rfl
  rw [List.take_length,List.getElem?_eq_getElem (by omega)] at hz
  have hdepth : z.length ≤ a.inc.1.rho :=
    depth_of_label hd x.P (D6.cut x a.path a.idx (D6.physical x a.path a.idx))
      _ z (by change (CompT11.layLab (D8.tree x a).c z).isSome; rw [hz]; rfl)
  have hc := paramOK_T hd (D0.early_pos hd h)
  have hδ : (L₀).block.deltaZ1 ≤ 1 := by
    change deltaT d (D0.early hd ε) ≤ 1
    linarith [hc.two_le,hc.lt_quarter]
  have hl₀ : l ≤ A.length - 1 := by
    exact_mod_cast hl'.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)
  have hne : A ≠ [] := by intro he; simp [he] at hlen
  have ht := List.getLast?_eq_getLast_of_ne_nil hne
  have hto := GeomG37.edist_le_of_isChain hchain hhead ht
  simp only [ht,Option.getD_some] at hl
  apply (SimpleGraph.edist_triangle (v := A.getLast hne)).trans
  rw [hl]
  apply (add_le_add_left hto _).trans
  exact_mod_cast (show A.length - 1 + l ≤ 2 * (a.inc.1.rho + 1) by omega)

/-- Covers every branch spelling, including low tests and the Walsh remainder. -/
theorem mass_support (bits : D5.Bits) (j : D8.Label x)
    (hj : labelCode x j ∉ D6.emitters x (D8.address L₀ x a bits)) (z : Pos (d-1)) :
    D8.massAt L₀ x a z j = 0 := by
  have hn (y : Pos (d-1)) : ¬ D8.witness L₀ x a y j.1 := by
    intro hw
    apply hj
    rw [mem_emitters,(address_data L₀ x a bits).1]
    exact (witness_dist x hd Q ε h a y _ hw).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (address_data L₀ x a bits).2))
  simp [D8.massAt,z1W,hn]

theorem low_outside (η : Ω L₀ p x) (b : ℕ) (A neg : D8.Mask d) (j : D8.Label x)
    (hj : labelCode x j ∉ D6.emitters x (D8.address L₀ x a (D8.lowBits x a b A neg))) :
    D8.lowPhase L₀ p x η a (D8.address L₀ x a (D8.lowBits x a b A neg)) neg (labelCode x j) = 1 := by
  simp [D8.lowPhase,decoded,mass_support x hd Q ε h a _ j hj]

/-- The character index changes bits but preserves the receptive set. -/
theorem walsh_ball (A : D8.Labels x) :
    D6.emitters x (D8.address L x a (D5.walsh x A)) =
      D6.emitters x (D8.address L x a (D5.walsh x ∅)) := by
  simp only [D6.emitters, D6.issuer, D6.charge, D8.address,
    D5.rdEnc,D5.address,Nat.unpair_pair,List.length_map,List.length_append,
    D5.walsh,List.length_cons]

/-- Walsh inversion may use the same restricted label set for every character. -/
theorem high_response (η : Ω L₀ p x) (D : D8.Labels x) (v : ℂ) :
    D8.response L₀ p x η a D v =
      D8.response L₀ p x η a (D.filter fun j =>
        labelCode x j ∈ D6.emitters x (D8.address L₀ x a (D5.walsh x ∅))) v := by
  have he (z : Pos (d-1)) : ∑ j ∈ D, D8.massAt L₀ x a z j =
      ∑ j ∈ D.filter (fun j => labelCode x j ∈
        D6.emitters x (D8.address L₀ x a (D5.walsh x ∅))), D8.massAt L₀ x a z j := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj hj' => ?_
    exact mass_support x hd Q ε h a _ j (fun hu => hj' (mem_filter.mpr ⟨hj,hu⟩)) z
  simp only [D8.response,D8.stoppedProb,he]


/-- Pair the two subsets that differ at one missing label. Thus every
nonzero high coefficient uses only labels present at its own address. -/
theorem high_support (η : Ω L₀ p x) (A : D8.Labels x) (v : ℂ)
    (hc : (∑ D ∈ (univ : D8.Labels x).powerset, (-1 : ℂ) ^ (A ∩ D).card *
      D8.response L₀ p x η a D v) / (2 : ℂ) ^ (univ : D8.Labels x).card ≠ 0)
    (j : D8.Label x) (hj : j ∈ A) :
    labelCode x j ∈ D6.emitters x (D8.address L₀ x a (D5.walsh x A)) := by
  rw [walsh_ball]
  by_contra hn
  apply hc
  apply div_eq_zero_iff.mpr
  left
  rw [← insert_erase (mem_univ j), sum_powerset_insert (notMem_erase j univ),← sum_add_distrib]
  apply sum_eq_zero
  intro D hD
  have hj' : j ∉ D := fun hu => notMem_erase j univ (mem_powerset.mp hD hu)
  have eq : D8.response L₀ p x η a (insert j D) v = D8.response L₀ p x η a D v := by
    rw [high_response p x hd Q ε h a η (insert j D),high_response p x hd Q ε h a η D,
      filter_insert,if_neg hn]
  rw [inter_insert_of_mem hj,card_insert_of_notMem (fun h => hj' (mem_inter.mp h).2),
    pow_succ,eq]
  ring
end CritFPTAS.CA1V2J.P12
end
