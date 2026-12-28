import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D10
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P1
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5

/-!
# CA-1 v2, P17. Individual requests and wall certificates

The intersection in D10 tests every bare continuation of the positive
reports. At an identification the later site issues a walk to the earlier
one. In a two-step walk the intermediate vertex is queried too. This rules
out a new natural middle on a compatible path (packets.md:44,94).

P4 supplies the permanent witness. P5 identifies the positive
cost of a retained part with the root grade. The resulting budget pays
for the short walks even at a terminal trial.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open AH CA2 ReadoutAsm SC.Phi Finset

variable {d m : ℕ}

namespace P17
open D10
set_option maxHeartbeats 1000000

/-- The time check in D10 is exactly the real or dummy trial of CA1V2JA.lean:829. -/
theorem issuance (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Issuance (make hd Q ε h p x) := by
  intro w _ ρ η
  refine ⟨?_, fun _ _ _ => Iff.rfl⟩
  intro i hi
  change i ∈ requests (plan hd Q ε h) p x w ρ η at hi
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hi
  simp only [issue, attempt, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hy
  obtain ⟨⟨hb, ht⟩, ⟨_, hs, _, _⟩, r, _, rfl⟩ := hy
  refine ⟨rfl, ?_, hs, y.1, ?_⟩
  · change (List.ofFn y.2.2.2).length ≤ cutL p.CQ x.n x.s
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ y.2.2.1.isLt
  · change if y.2.1.val < 4 then trace x w (Fin.rev y.1).val = _
      else y.1.val = 0 ∧ trace x w x.t = _
    by_cases hreal : y.2.1.val < 4
    · rw [if_pos hreal]
      rw [time, if_pos hreal] at ht
      exact ht
    · rw [if_neg hreal]
      rw [time, if_neg hreal] at ht
      exact ⟨hb.resolve_left hreal, ht⟩

variable (x : Instc d)

/-! ## Short positive reports -/

private theorem takeLength_lt (u : x.V) (n : ℕ) (s : Code d) (k : ℕ) (r : Code d)
    (h : takeLength x u n s = some (k,r)) : k < n := by
  induction n generalizing s k r with
  | zero => simp [takeLength] at h
  | succ n ih =>
    rw [takeLength] at h
    obtain ⟨⟨b,t⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
    cases b
    · change some (0,t) = some (k,r) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact Nat.succ_pos _
    · obtain ⟨⟨a,l⟩, ha, he'⟩ := Option.bind_eq_some_iff.mp he
      change some (a+1,l) = some (k,r) at he'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
      exact Nat.succ_lt_succ (ih t a l ha)

private theorem asks_short (u : x.V) (s : Code d) (hs : s.length ≤ 2) :
    asks x u s = (AH.decode x.P u s).toFinset := by
  have hu : unframe x u s = none := by
    cases hl : takeLength x u s.length s with
    | none => simp [unframe, hl]
    | some z =>
      obtain ⟨k,r⟩ := z
      have hk := takeLength_lt x u _ _ k r hl
      simp [unframe, hl, guard, show ¬ 3 ≤ k by omega]
  simp [asks, header, hu]

/-- The nonseparator step in AH.decode_walk (AHReqTable.lean:534–545). -/
private theorem port {u v : x.V} (huv : x.P.GS.Adj u v) :
    ∃ k : Fin (d+2), k.val ≠ d+1 ∧ AH.portNbr x.P u k.val = some v := by
  have hv : v ∈ (x.P.GS.neighborFinset u).toList := by
    rwa [mem_toList, SimpleGraph.mem_neighborFinset]
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hv
  have hl := (List.getElem?_eq_some_iff.mp hn).1
  rw [length_toList, SimpleGraph.card_neighborFinset_eq_degree] at hl
  have := x.P.GS_degree_le u
  exact ⟨⟨n, by omega⟩, show n ≠ d+1 by omega, hn⟩

private theorem trial (ht : 1 ≤ x.t) (n : ℕ) (hn : n ≤ x.t) :
    ∃ (j : Fin x.t) (b : Trial), (b.val < 4 ∨ j.val = 0) ∧
      trialKind b = .rcd ∧ time j b = n := by
  rcases hn.eq_or_lt with rfl | h
  · exact ⟨⟨0,ht⟩, 7, Or.inr rfl, rfl, rfl⟩
  · refine ⟨Fin.rev ⟨n,h⟩, 3, Or.inl (by decide), rfl, ?_⟩
    rw [time, if_pos (by decide), Fin.rev_rev]

/-- A positive report has no time field. A compatible word supplies some
occurrence by the current clock, with the same physical label. -/
private def Agrees (w w' : Word d x.t) (n : ℕ) (s : Code d) : Prop :=
  ∀ i ≤ n, D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) s →
    ∃ k ≤ n, fact x w' k = fact x w i

private theorem seen_iff (w : Word d x.t) (j : Fin x.t) (b : Trial)
    (s : Code d) (hs : s.length ≤ 2) (f : Fact x.V d) :
    f ∈ (view x w j b s).seen ↔
      f ∈ facts x w (time j b) ∧ f.1 ∈ AH.decode x.P (D6.vertex x w (time j b)) s := by
  simp only [view, mem_filter, asks_short x _ s hs, List.mem_toFinset]

private theorem seen_of_decode (w : Word d x.t) (j : Fin x.t) (b : Trial)
    (s : Code d) (hs : s.length ≤ 2) (i : ℕ) (hi : i ≤ time j b)
    (hu : D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w (time j b)) s) :
    fact x w i ∈ (view x w j b s).seen :=
  (seen_iff x w j b s hs _).mpr
    ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)), hu⟩

private theorem agrees_of_extends (w w' : Word d x.t) (j : Fin x.t) (b : Trial)
    (s : Code d) (hs : s.length ≤ 2) (hv : extendsView x (view x w j b s) w') :
    Agrees x w w' (time j b) s := by
  intro i hi hu
  obtain ⟨k,hk,he⟩ := mem_image.mp (hv.2.2 (seen_of_decode x w j b s hs i hi hu))
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),he⟩

private theorem previous_eq (w w' : Word d x.t) (n : ℕ) (hn : n ≤ x.t) (s : Code d)
    (hw' : (x.P.bareRun w').isSome) (ha : Agrees x w w' n s)
    (i : ℕ) (hi : i ≤ n) (h0 : i ≠ 0)
    (hu : D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) s)
    (he : D6.vertex x w' i = D6.vertex x w i) :
    D6.vertex x w' (i-1) = D6.vertex x w (i-1) := by
  obtain ⟨k,hk,hf⟩ := ha i hi hu
  have hki := (SCB25.bare_path_props x.P w' hw').2.2.1 k i (hk.trans hn) (hi.trans hn)
    ((congrArg Prod.fst hf).trans he.symm)
  subst k
  have hprev : D6.previous x w' i = D6.previous x w i := congrArg (fun a => a.2.1) hf
  simpa only [D6.previous, if_neg h0, Option.some.injEq] using hprev

/-! ## From a common test to an issued request -/

variable (L : Plan d) (p : Par) (w : Word d x.t)

/-- A ticket with the same physical data on all extensions puts its
stamp in the intersection. The actual word witnesses nonemptiness. -/
private theorem common_test (a : D6.Draw x) (v : View x.V d) (c : Ticket x.V)
    (hw : extendsView x v w) (hp : payable L x v.site v.trial v.code (required x v) c)
    (hc : ∀ w', extendsView x v w' → c ∈ tickets L p x w' a) :
    stamp x v.site v.code c ∈ tests L p x v a := by
  classical
  have hall (w') (he : extendsView x v w') :
      stamp x v.site v.code c ∈ reports L p x v a w' := by
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨(stamp x v.site v.code c, c.event), ?_, rfl⟩
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc w' he, decide_eq_true hp⟩, rfl⟩
  exact mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, hall w hw⟩,
    fun w' hw' => hall w' (mem_filter.mp hw').2⟩

private theorem issued (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (j : Fin x.t) (b : Trial) (s : Code d)
    (hq : s.length ≤ cutL p.CQ x.n x.s) (hj : b.val < 4 ∨ j.val = 0)
    (ht : trace x w (time j b) = some (D6.vertex x w (time j b)))
    (hn : s ≠ []) (hs : Fin.last (d+1) ∉ s)
    (hu : (view x w j b s).site ∈ required x (view x w j b s))
    (hsub : required x (view x w j b s) ⊆ supports x (view x w j b s))
    (htest : (tests L p x (view x w j b s) (observe L p x η)).Nonempty) :
    ∃ i ∈ requests L p x w ρ η, i.required = required x (view x w j b s) := by
  classical
  let v := view x w j b s
  let a := observe L p x η
  have hnill : (tests L p x v a).toList ≠ [] := by
    obtain ⟨r,hr⟩ := htest
    exact List.ne_nil_of_mem (mem_toList.mpr hr)
  let r := (tests L p x v a).toList.head hnill
  have hh : (tests L p x v a).toList.head? = some r :=
    List.head?_eq_some_head hnill
  refine ⟨piece L p x v r, List.mem_filterMap.mpr ?_, rfl⟩
  let y : Idx p x := (j, b, ⟨⟨s.length, Nat.lt_succ_of_le hq⟩, s.get⟩)
  refine ⟨y, mem_toList.mpr (mem_univ _), ?_⟩
  change (if (b.val < 4 ∨ j.val = 0) ∧ trace x w (time j b) =
      some (view x w j b (List.ofFn s.get)).site then
    attempt L p x (view x w j b (List.ofFn s.get)) a else none) = _
  rw [List.ofFn_get, if_pos ⟨hj, ht⟩]
  unfold attempt
  rw [if_pos ⟨hn, hs, hu, hsub⟩, hh]
  rfl

/-- The pivot and its optional partner are both read by the successful
piece, even when the head of the test list selects a different reason. -/
private theorem force_request
    (hw : (x.P.bareRun w).isSome) (ht : 1 ≤ x.t)
    (hQ : 2 ≤ cutL p.CQ x.n x.s) (hR : 2 ≤ L.stepRadius)
    (har : ∀ n ≤ x.t, trace x w n = some (D6.vertex x w n))
    (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (n : ℕ) (hn : n ≤ x.t) (s : Code d) (hs : s.length ≤ 2)
    (hne : s ≠ []) (hsep : Fin.last (d+1) ∉ s)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2) (z : Option x.V) (reason : Reason)
    (hz : ∀ u ∈ z, ∃ i ≤ n, D6.vertex x w i = u ∧
      u ∈ AH.decode x.P (D6.vertex x w n) s)
    (hcert : ∀ w', (x.P.bareRun w').isSome → D6.vertex x w' n = D6.vertex x w n →
      Agrees x w w' n s → n ∈ permanents x.P w' ∧
      (⟨deterministic (n,r),D6.vertex x w n,z,reason⟩ : Ticket x.V) ∈
        fixedTickets L x w' (n,r)) :
    ∃ i ∈ requests L p x w ρ η, D6.vertex x w n ∈ i.required ∧ ∀ u ∈ z, u ∈ i.required := by
  classical
  obtain ⟨j,b,hjb,hb,rfl⟩ := trial x ht n hn
  let v := view x w j b s
  let c : Ticket x.V := ⟨deterministic (time j b,r),v.site,z,reason⟩
  have hu : v.site ∈ required x v :=
    mem_image.mpr ⟨_, seen_of_decode x w j b s hs _ le_rfl List.mem_cons_self, rfl⟩
  have hp : ∀ u ∈ z, u ∈ required x v := by
    intro u h
    obtain ⟨i,hi,rfl,hu'⟩ := hz u h
    exact mem_image.mpr ⟨_, seen_of_decode x w j b s hs i hi hu', rfl⟩
  have hsub : required x v ⊆ supports x v := by
    intro u h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr ((seen_iff x w j b s hs f).mp hf).2
  have hpays : payable L x v.site v.trial v.code (required x v) c := by
    refine ⟨?_,hu,hp,?_⟩
    · change serves x b c v.site
      simp only [serves, hb]
    · exact (hr'.trans hR).trans (Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hne))
  have hpool (w') (he : extendsView x v w') :
      c ∈ tickets L p x w' (observe L p x η) := by
    obtain ⟨hperm,hfix⟩ := hcert w' he.1 he.2.1 (agrees_of_extends x w w' j b s hs he)
    have hmem : (time j b,r) ∈ supplement L p x w' := by
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
        mem_Icc.mpr ⟨hr,?_⟩⟩, Or.inl ⟨_,hperm,Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩
      exact (hr'.trans hR).trans (Nat.le_mul_of_pos_right _ (show 0 < cutL p.CQ x.n x.s by omega))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_,mem_toList.mpr hmem,hfix⟩)))
  have htest := common_test x L p w (observe L p x η) v c (extends_view x w hw j b s)
    hpays hpool
  obtain ⟨i,hi,he⟩ := issued x L p w ρ η j b s (hs.trans hQ) hjb (har _ hn) hne hsep hu hsub
    ⟨_,htest⟩
  exact ⟨i, hi, he.symm ▸ hu, fun u h => he.symm ▸ hp u h⟩

/-! ## Identification certificates -/

private theorem reverse_ident {i j : ℕ} (h : identP x.P.GS (D6.vertex x w) i j) :
    identP x.P.GS (D6.vertex x w) j i := by
  obtain ⟨hne, h | ⟨z,h1,h2,h3⟩⟩ := h
  · exact ⟨hne.symm, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
  · exact ⟨hne.symm, Or.inr ⟨z,h2,h1,fun h => h3 h.symm⟩⟩

/-- The earlier endpoint has a positive report. Simplicity separates
its occurrence from the issuer in every compatible word. -/
private theorem partner_before (hw : (x.P.bareRun w).isSome)
    {i n : ℕ} (hi : i < n) (hn : n ≤ x.t) {s : Code d}
    (hu : D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) s)
    (w' : Word d x.t) (he : D6.vertex x w' n = D6.vertex x w n)
    (ha : Agrees x w w' n s) :
    ∃ k < n, D6.vertex x w' k = D6.vertex x w i := by
  obtain ⟨k,hk,hf⟩ := ha i hi.le hu
  have hv : D6.vertex x w' k = D6.vertex x w i := congrArg Prod.fst hf
  refine ⟨k,lt_of_le_of_ne hk ?_,hv⟩
  rintro rfl
  exact hi.ne ((SCB25.bare_path_props x.P w hw).2.2.1 i k (hi.le.trans hn) hn
    (hv.symm.trans he))

/-- Walk along the identifying edge, or through the specified shared
neighbor. A putative natural middle in the second walk must be a
queried predecessor, so its own incoming edge is fixed as well. -/
private theorem identify (hw : (x.P.bareRun w).isSome)
    {i n : ℕ} (hi : i < n) (hn : n ≤ x.t)
    (h : identP x.P.GS (D6.vertex x w) n i) :
    ∃ s : Code d, s.length ≤ 2 ∧ s ≠ [] ∧ Fin.last (d+1) ∉ s ∧
      D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) s ∧
      ∀ w', (x.P.bareRun w').isSome → D6.vertex x w' n = D6.vertex x w n →
        Agrees x w w' n s → ∃ k < n, D6.vertex x w' k = D6.vertex x w i ∧
          identP x.P.GS (D6.vertex x w') n k := by
  have inj := (SCB25.bare_path_props x.P w hw).2.2.1
  rcases h.2 with ⟨hlag,hedge⟩ | ⟨z,hz,hzi,hnot⟩
  · obtain ⟨a,ha,hea⟩ := port x hedge
    have hu : D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) [a] := by
      simp [AH.decode, AH.decodeFrom, ha, hea]
    have hsep : Fin.last (d+1) ≠ a := fun e => ha (congrArg Fin.val e.symm)
    refine ⟨[a], by simp, by simp, by simp [hsep], hu, ?_⟩
    intro w' hw' he hag
    obtain ⟨k,hk,hek⟩ := partner_before x w hw hi hn hu w' he hag
    have hprev := previous_eq x w w' n hn [a] hw' hag n le_rfl (by omega)
      List.mem_cons_self he
    have hlag' : k+2 ≤ n := by
      by_contra hbad
      have hkn : k = n-1 := by omega
      rw [hkn] at hek
      have := inj (n-1) i (by omega) (by omega) (hprev.symm.trans hek)
      omega
    exact ⟨k,hk,hek,hk.ne',Or.inl ⟨Or.inr hlag', by rw [he,hek]; exact hedge⟩⟩
  · obtain ⟨a,ha,hea⟩ := port x hz
    obtain ⟨b,hb,heb⟩ := port x hzi.symm
    have hwalk : AH.decode x.P (D6.vertex x w n) [a,b] =
        [D6.vertex x w n, z, D6.vertex x w i] := by
      simp [AH.decode, AH.decodeFrom, ha, hea, hb, heb]
    have hu : D6.vertex x w i ∈ AH.decode x.P (D6.vertex x w n) [a,b] := by
      simp [hwalk]
    have hsa : Fin.last (d+1) ≠ a := fun e => ha (congrArg Fin.val e.symm)
    have hsb : Fin.last (d+1) ≠ b := fun e => hb (congrArg Fin.val e.symm)
    refine ⟨[a,b], le_rfl, by simp, by simp [hsa,hsb], hu, ?_⟩
    intro w' hw' he hag
    obtain ⟨k,hk,hek⟩ := partner_before x w hw hi hn hu w' he hag
    refine ⟨k,hk,hek,hk.ne',Or.inr ⟨z,by rw [he]; exact hz,by rw [hek]; exact hzi,?_⟩⟩
    rintro (⟨hbad,_⟩ | ⟨hkn,hmid⟩)
    · omega
    have hprev := previous_eq x w w' n hn [a,b] hw' hag n le_rfl (by omega)
      List.mem_cons_self he
    rw [show n-1 = k+1 by omega] at hprev
    have hz' := hmid.trans hprev
    have hprior := previous_eq x w w' n hn [a,b] hw' hag (k+1) (by omega) (by omega)
      (by rw [hwalk, ← hz']; simp) hprev
    rw [Nat.add_sub_cancel] at hprior
    have hki := inj k i (by omega) (by omega) (hprior.symm.trans hek)
    subst k
    exact hnot (Or.inr ⟨hkn,hz'⟩)

/-! ## Actual deterministic tickets -/

variable (hw : (x.P.bareRun w).isSome) (ht : 1 ≤ x.t)
    (hQ : 2 ≤ cutL p.CQ x.n x.s) (hR : 2 ≤ L.stepRadius)
    (har : ∀ n ≤ x.t, trace x w n = some (D6.vertex x w n))
    (ρ : Fin x.t → Fin m) (η : Ω L p x)

include hw ht hQ hR har

/-- Both participants use the same request. The numerical position of
the partner can vary without changing its physical name. -/
private theorem pair_request {i n : ℕ} (hi : i < n) (hn : n ≤ x.t)
    (h : identP x.P.GS (D6.vertex x w) n i) :
    ∃ a ∈ requests L p x w ρ η, D6.vertex x w n ∈ a.required ∧
      D6.vertex x w i ∈ a.required := by
  classical
  obtain ⟨s,hs,hne,hsep,hu,hall⟩ := identify x w hw hi hn h
  have hz : ∀ u ∈ some (D6.vertex x w i), ∃ l ≤ n, D6.vertex x w l = u ∧
      u ∈ AH.decode x.P (D6.vertex x w n) s := by
    intro u hu'
    obtain rfl := Option.some.inj hu'
    exact ⟨i,hi.le,rfl,hu⟩
  have hcert (w' : Word d x.t) (hw' : (x.P.bareRun w').isSome)
      (he : D6.vertex x w' n = D6.vertex x w n) (ha : Agrees x w w' n s) :
      n ∈ permanents x.P w' ∧
      (⟨deterministic (n,2),D6.vertex x w n,some (D6.vertex x w i),.identification⟩ :
        Ticket x.V) ∈ fixedTickets L x w' (n,2) := by
    obtain ⟨k,hk,hek,hid⟩ := hall w' hw' he ha
    refine ⟨SCB25.mem_permBare_of_ident x.P w' hn (hk.le.trans hn) hid, ?_⟩
    unfold fixedTickets D10.attach
    refine List.mem_map.mpr ⟨(some (D6.vertex x w i), Reason.identification), ?_, ?_⟩
    · apply List.mem_append_left
      apply List.mem_append_right
      rw [if_pos (show ((n,2) : Token).2 = 2 from rfl)]
      refine List.mem_filterMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
      rw [if_pos hid, hek]
    · change (⟨deterministic (n,2),D6.vertex x w' n,_,_⟩ : Ticket x.V) = _
      rw [he]
  obtain ⟨a,ha,hp,hz'⟩ := force_request x L p w hw ht hQ hR har ρ η n hn s hs hne hsep
    2 (by decide) le_rfl _ .identification hz hcert
  exact ⟨a,ha,hp,hz' _ rfl⟩

/-- Endpoints use the clock. Interior missing or out-of-set slots
are detected by the degree of the very same vertex on a bare path. -/
private theorem single_request {n : ℕ} (hn : n ≤ x.t)
    (h : (n = 0 ∨ n = x.t) ∨ n ∈ SCB25.missBare x.P w) :
    ∃ a ∈ requests L p x w ρ η, D6.vertex x w n ∈ a.required := by
  classical
  have hsep : Fin.last (d+1) ∉ ([0] : Code d) := by
    simp only [List.mem_singleton]
    intro e
    have : d+1 = 0 := congrArg Fin.val e
    omega
  have issue_one := force_request x L p w hw ht hQ hR har ρ η n hn [0]
    (by simp) (by simp) hsep 1 le_rfl (by decide) none
  rcases h with hend | hmiss
  · suffices ∃ a ∈ requests L p x w ρ η, D6.vertex x w n ∈ a.required ∧
        ∀ u ∈ (none : Option x.V), u ∈ a.required by
      obtain ⟨a,ha,hu,_⟩ := this
      exact ⟨a,ha,hu⟩
    apply issue_one .endpoint (by simp)
    intro w' _ he _
    constructor
    · rcases hend with rfl | rfl
      · exact (SCB25.mem_permBare_ends x.P w').1
      · exact (SCB25.mem_permBare_ends x.P w').2
    · unfold fixedTickets D10.attach
      refine List.mem_map.mpr ⟨(none, Reason.endpoint), ?_, ?_⟩
      · apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_left
        rw [if_pos ⟨rfl,hend⟩]
        exact List.mem_cons_self
      · change (⟨deterministic (n,1),D6.vertex x w' n,_,_⟩ : Ticket x.V) = _
        rw [he]
  · obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hmiss).1
    have hnt : n+1 ≤ x.t := by omega
    have hdeg := ((SCB25.bare_path_props x.P w hw).2.2.2 n hl hnt).mp hmiss
    suffices ∃ a ∈ requests L p x w ρ η, D6.vertex x w n ∈ a.required ∧
        ∀ u ∈ (none : Option x.V), u ∈ a.required by
      obtain ⟨a,ha,hu',_⟩ := this
      exact ⟨a,ha,hu'⟩
    apply issue_one .missing (by simp)
    intro w' hw' he _
    have hm : n ∈ SCB25.missBare x.P w' := by
      apply ((SCB25.bare_path_props x.P w' hw').2.2.2 n hl hnt).mpr
      change x.P.GS.degree (D6.vertex x w' n) ≠ d+1
      rw [he]
      exact hdeg
    refine ⟨SCB25.mem_permBare_of_miss x.P w' hm, ?_⟩
    unfold fixedTickets D10.attach
    refine List.mem_map.mpr ⟨(none, Reason.missing), ?_, ?_⟩
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      rw [if_pos ⟨rfl,hm⟩]
      exact List.mem_cons_self
    · change (⟨deterministic (n,1),D6.vertex x w' n,_,_⟩ : Ticket x.V) = _
      rw [he]

/-- Every permanent site is requested, independent of the retained
coefficient, the list of records, and the choice of hidden data. -/
theorem permanent_request (o : ℕ) (ho : o ∈ permanents x.P w) :
    ∃ a ∈ requests L p x w ρ η, D6.vertex x w o ∈ a.required := by
  classical
  unfold permanents SCB25.piBare SCB25.permBare PermOf at ho
  rcases mem_union.mp ho with ho | ho
  · simp only [mem_union, mem_insert, mem_singleton] at ho
    have hle : o ≤ x.t := by
      rcases ho with (rfl | rfl) | hm
      · exact Nat.zero_le _
      · exact le_rfl
      · exact (mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.sub_le _ _)
    exact single_request x L p w hw ht hQ hR har ρ η hle ho
  · obtain ⟨ho',i,hi⟩ := mem_filter.mp ho
    obtain ⟨hi',hid⟩ := mem_filter.mp hi
    have hto := Nat.le_of_lt_succ (mem_range.mp ho')
    have hti := Nat.le_of_lt_succ (mem_range.mp hi')
    rcases lt_or_gt_of_ne hid.1 with hlt | hlt
    · obtain ⟨a,ha,_,hu⟩ := pair_request x L p w hw ht hQ hR har ρ η hlt hti
        (reverse_ident x w hid)
      exact ⟨a,ha,hu⟩
    · obtain ⟨a,ha,hu,_⟩ := pair_request x L p w hw ht hQ hR har ρ η hlt hto hid
      exact ⟨a,ha,hu⟩

end P17

set_option maxHeartbeats 1200000

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)

/-- The retained grade pays for two port steps (CA1V2JTests.lean:1337). -/
private theorem P17.short_budget (hx : OK (L₀).K ε p x)
    (k : ℕ) (hk : 0 < k ∧ k ≤ cutL p.CH x.n x.s) :
    1 ≤ x.t ∧ 2 ≤ cutL p.CQ x.n x.s ∧ 2 ≤ (L₀).stepRadius := by
  have hprice : 2 ≤ D0.contour hd ε := by
    unfold D0.contour
    exact Nat.succ_le_succ (Nat.mul_pos
      (Nat.mul_pos (by decide : 0 < 8) (Nat.succ_pos _)) (Nat.succ_pos _))
  have hfit := (CA2.fits (A := D0.contour hd ε) hx le_rfl).1
  have hq := (Nat.le_mul_of_pos_right (D0.contour hd ε) hk.1).trans
    ((Nat.mul_le_mul_left _ hk.2).trans hfit)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  refine ⟨ht,hprice.trans hq,?_⟩
  change 2 ≤ D0.radius hd ε
  unfold D0.radius
  exact (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- Individual successful pieces (CA1V2JSelected.lean:193). -/
theorem issue_proof (_hx : OK (L₀).K ε p x) : Issuance D₀ := by
  exact P17.issuance hd Q ε h p x

/-- Each retained wall has a request reading its permanent witness (CA1V2JSelected.lean:194). -/
theorem wall_proof (hx : OK (L₀).K ε p x) : CoveredWall D₀ := by
  have h_missing := missing_proof hd Q ε h p x hx
  have h_origin := origin_proof hd Q ε h p x hx
  have h_walls := walls_proof hd Q ε h p x hx
  intro w hw ρ η c hc hcost _ I hI hwall
  obtain ⟨o,ho,hs,he⟩ := (h_walls w hw c hc I hI hwall).2.1
  have hrun := (SC.KID.bare_path_simple x.P w).1 hw
  have hpart := (h_missing w hrun).2 c hc I hI
  have hpos := (paid_proof hd Q ε h p x hx h_missing h_origin h_walls I hpart).1
  have hgrade := (graded_proof hd Q ε h p x hx h_missing h_origin h_walls I hpart).1
  have hret : I.cost ≤ cutL p.CH x.n x.s :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := Part.cost) hI)).trans hcost
  rw [hgrade] at hpos hret
  obtain ⟨ht,hQ,hR⟩ := P17.short_budget hd Q ε h p x hx _ ⟨hpos,hret⟩
  have har := arrival_proof hd Q ε h p x hx w hrun
  obtain ⟨i,hi,hu⟩ := P17.permanent_request x L₀ p w hrun ht hQ hR har ρ η o ho
  exact ⟨i,hi,o,ho,hs,he,hu⟩

end CritFPTAS.CA1V2J
end
