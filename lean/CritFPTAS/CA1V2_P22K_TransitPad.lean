import CritFPTAS.CA1V2_P22K_TransitFilter
import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_A1_3t_Lists
import CritFPTAS.CA1V2_P22K_TransitWins
import CritFPTAS.CA1V2_P21_Ranges
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.RD4V4N_valid_union
import CritFPTAS.KID4N_valid4_split_rd

/-!
# P22K A1. Retiming preserves validity and the incoming-arrow condition

The occurrence correspondence gives a bijection of the indices used by
`D4.placed`. Every global disjointness or incidence test is transported
along that bijection. The geometric tests use only clocks in the reported
windows and the row bands. A pad extending beyond the path fixes the
terminal clock, and the permutation fixes the overhang pointwise.
-/

/-! ## Transport of the record list and of row identifiers -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
variable {d t : ℕ} {σ : Equiv.Perm ℕ}

private theorem rid_injective (d : ℕ) (σ : Equiv.Perm ℕ) : Function.Injective (rid d σ) := by
  have hd : 0 < d + 5 := by omega
  suffices Function.LeftInverse (rid d σ.symm) (rid d σ) from this.injective
  intro n
  have hn := Nat.mod_lt n hd
  unfold rid
  rw [Nat.mul_add_mod_of_lt hn, Nat.mul_comm (σ (n / (d+5))) (d + 5), Nat.mul_add_div hd,
    Nat.div_eq_of_lt hn, Nat.add_zero, Equiv.symm_apply_apply, Nat.mul_comm, Nat.div_add_mod]

private theorem Matches.get_equiv {c c' : List (Part d t)} (hm : Matches σ c c') :
    ∃ e : Fin c.length ≃ Fin c'.length,
      ∀ i, D4.placed c' (e i) = recd σ (D4.placed c i) := by
  obtain ⟨l, hp, hr⟩ := hm
  obtain ⟨f, hf, h⟩ := (T3.lands_iff_inject (Rel σ) c c').mp ⟨l,hp.subperm,hr⟩
  have he : c.length = c'.length := hr.length_eq.trans hp.length_eq
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [he]⟩
  exact ⟨Equiv.ofBijective f hb,fun i => (h i).recEq⟩

private theorem recd_rows (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    D4.rows (recd σ I) = (D4.rows I).map (inc σ) := by
  change (I.base.rows.map _).zip (I.rx.map _) = _
  rw [List.zip_map]
  rfl

private theorem recd_rids (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    (recd σ I).rids = I.rids.map (rid d σ) := by
  simp only [IRec2.rids, recd, List.map_map]
  rfl

private theorem list_image {l : List ℕ} (f : ℕ → ℕ) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext i
  simp

private theorem recd_words (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    (recd σ I).words = I.words.image σ := by
  unfold IRec2.words
  rw [← list_image]
  simp only [recd, List.map_map]
  rfl

private theorem base_tgts (σ : Equiv.Perm ℕ) (I : IRec d) :
    (base σ I).tgts = I.tgts.image σ := by
  unfold IRec.tgts
  rw [← list_image]
  change ((I.rows.map (row σ)).filterMap RowD.tgt).toFinset = _
  rw [List.filterMap_map, List.map_filterMap]
  rfl

private theorem base_marks (σ : Equiv.Perm ℕ) (I : IRec d) :
    (base σ I).marks = I.marks.image σ := by
  simp only [IRec.marks, base, list_image, image_insert]

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

/-! ## The padded interval follows the observed shift, including wall overhangs -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {i j : ℕ}

private theorem base_first (σ : Equiv.Perm ℕ) (J : IRec d) :
    (base σ J).first = σ J.first := by
  unfold IRec.first
  simp only [base]
  cases J.str <;> rfl

private theorem base_last (σ : Equiv.Perm ℕ) (J : IRec d) :
    (base σ J).last = σ J.last := rfl

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.shift (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hl : I.recd.base.first - (L.block.g+3) ≤ i)
    (hr : i ≤ I.recd.base.last + 2*L.block.g + 1) :
    σ i + I.recd.base.first = σ I.recd.base.first + i := by
  by_cases hi : i ≤ x.t
  · exact (P.window hg hI hl (le_min hi hr)).2.2.1
  have hwf := wf4_of_records L p x hg P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt := hwf.last_le hg
  obtain ⟨ha,he,hb,_⟩ := P.window (i := x.t) hg hI (by omega) (by omega)
  have := Dictionary.right_edge x w v he
  rw [P.outside i (by omega)]
  omega

private theorem Pass.shift_left (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts) :
    I.recd.base.first = σ I.recd.base.first ∨
    L.block.g + 3 < I.recd.base.first ∧ L.block.g + 3 < σ I.recd.base.first := by
  let k := I.recd.base.first - (L.block.g+3)
  have hwf := wf4_of_records L p x hg P.record hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt := hwf.last_le hg
  obtain ⟨_,he,hk,_⟩ := P.window (i := k) hg hI le_rfl (by unfold k; omega)
  have := Dictionary.left_edge x w v he
  unfold k at *
  omega

private theorem Pass.shift_back (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hl : σ I.recd.base.first - (L.block.g+3) ≤ j)
    (hr : j ≤ σ I.recd.base.last + 2*L.block.g + 1) :
    ∃ i, σ i = j ∧ i + σ I.recd.base.first = j + I.recd.base.first := by
  have hfl : I.recd.base.first ≤ I.recd.base.last :=
    (wf4_of_records L p x hg P.record hI).2.2.1
  have he := P.shift (i := I.recd.base.last) hg hI (by omega) (by omega)
  have h0 := P.shift_left hg hI
  let i := j + I.recd.base.first - σ I.recd.base.first
  have hi := P.shift (i := i) hg hI (by unfold i; omega) (by unfold i; omega)
  refine ⟨i,?_⟩
  unfold i at *
  omega

private theorem Pass.pad_eq (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts) :
    (base σ I.recd.base).pad L.block.toV1 = (I.recd.base.pad L.block.toV1).image σ := by
  have hfl : I.recd.base.first ≤ I.recd.base.last :=
    (wf4_of_records L p x hg P.record hI).2.2.1
  have he := P.shift (i := I.recd.base.last) hg hI (by omega) (by omega)
  have h0 := P.shift_left hg hI
  change padIv L.block.g _ _ = (padIv L.block.g _ _).image σ
  rw [base_first, base_last]
  ext j
  simp only [padIv, ell0, mem_Icc, mem_image]
  constructor
  · intro hj
    obtain ⟨i, h, hi⟩ := P.shift_back (j := j) hg hI (by omega) (by omega)
    exact ⟨i,by omega,h⟩
  · rintro ⟨i,hi,rfl⟩
    have := P.shift (i := i) hg hI (by omega) (by omega)
    omega

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

/-! ## Local validity under the observed permutation -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 SC.Phi.N.lemmaB_inj_aux
open private P5.in_product from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {i j : ℕ}

private theorem base_implicit (σ : Equiv.Perm ℕ) (I : IRec d) :
    (base σ I).implicitShape = I.implicitShape := by
  have he : RowD.isStatic ∘ row σ = RowD.isStatic := by
    funext r
    change (decide (r.term = .static) && r.alt.isNone && (r.tgt.map σ).isNone &&
      (decide (r.ch = .fore) || decide (r.ch = .stop))) = r.isStatic
    rw [Option.isNone_map]
    rfl
  change (decide (I.tkind ≠ .wall) && (I.rows.map (row σ)).all RowD.isStatic &&
    decide (I.dec = 0) && decide (I.aux = 0)) = I.implicitShape
  rw [List.all_map,he]
  rfl

private theorem stretch_shape {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x v (c.map Part.hist)) (hi : I ∈ c) :
    I.recd.base.str = (D4.stretch I.hist).map WWord.toRec := by
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,hm⟩ := List.mem_filterMap.mp hw
  dsimp only at hm
  split at hm
  · cases hm
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨slot,_,h⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp h
    rfl
  · contradiction

private theorem find_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    rw [List.find?_cons, List.find?_cons, ha, ih hl]

private theorem couple {J : IRec d} {r : RowD} {u : RowX d}
    (hc : RowCouple J r u)
    (he : (base σ J).rowWord (row σ r) = σ (J.rowWord r)) :
    RowCouple (base σ J) (row σ r) (rx σ u) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hc
  refine ⟨?_,?_,?_,?_,?_,?_,(congrArg σ h7).trans he.symm⟩
  · change outTime σ u.out = .none ↔ r.tgt.map σ = none
    rw [Option.map_eq_none_iff, ← h1]
    cases u.out <;> simp [outTime]
  · change outTime σ u.out = .mat ↔ r.ch = .mat
    rw [← h2]
    cases u.out <;> simp [outTime]
  · change ((∃ s, outTime σ u.out = .dset s) ∨ (∃ s, outTime σ u.out = .dstr s) ∨
        outTime σ u.out = .wall) ↔ (r.ch = .phys ∨ r.ch = .aux)
    rw [← h3]
    cases u.out <;> simp [outTime]
  · change ∀ s, outTime σ u.out = .dset s → (r.decl.map (paired σ)).isSome
    intro s hs
    cases ho : u.out <;> simp [ho, outTime] at hs
    simpa using h4 _ ho
  · change ∀ s, outTime σ u.out = .dstr s → r.tgt.map σ = some s
    intro s hs
    cases ho : u.out <;> simp [ho, outTime] at hs
    rw [h5 _ ho, Option.map_some, hs]
  · change outTime σ u.out ≠ .none → outTime σ u.out ≠ .wall →
      (u.rcv.map (rid d σ)).isSome
    intro h₁ h₂
    simpa using h6 (by intro h; exact h₁ (by rw [h]; rfl)) (by intro h; exact h₂ (by rw [h]; rfl))

private theorem recd_emits (σ : Equiv.Perm ℕ) (J : IRec2 d) :
    (recd σ J).emits = J.emits := by
  simp only [IRec2.emits, recd, List.flatMap_map]
  rfl

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.stretch (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) :
    (∀ z ∈ I.recd.base.str,
      I.recd.base.first ≤ z.s ∧ z.s ≤ z.e ∧ z.e ≤ I.recd.base.last) ∧
      P16.altAgy.W2.InPad L I := by
  have h := placement_of_records L p x P.record
  rw [← Occurrence.placed_map] at h
  obtain ⟨⟨i,c⟩,hpl,he⟩ := List.mem_map.mp h
  change c = q.parts at he
  subst c
  refine ⟨?_,P16.altAgy.W2.inPad_of_placed hr hg hpl hI⟩
  obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (Occurrence.placed_mem L p x v).mp hpl
  obtain ⟨hc,_⟩ := hcomp.resolve_left (List.ne_nil_of_mem hI)
  obtain ⟨bs,hbs,hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hidx hsp
  have hm := List.mem_map_of_mem (f := Part.hist) hI
  change q.parts.map Part.hist = bs.map _ at hlay
  rw [hlay] at hm
  obtain ⟨B,hB,hBI⟩ := List.mem_map.mp hm
  obtain ⟨hf,hl,_⟩ := Extraction.shape hc hI hBI.symm
  let j : Slice.Grouped L p x (permanents x.P v) bs := ⟨i,hidx,hbs⟩
  have hb := Extraction.placed_regular hd hr hg j B hB
  rw [stretch_shape hc hI,← hBI,Extraction.stretch_eq,hf,hl]
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have hu' : Item.wd u ∈ B.work := by simp [D4.Block.work, hu]
  have hb' := hb.bounds _ hu'
  exact ⟨hb'.1,hb.ord _ hu',hb'.2⟩

private theorem Pass.row_word (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) {r : RowD} (hr' : r ∈ I.recd.base.rows) :
    (base σ I.recd.base).rowWord (row σ r) = σ (I.recd.base.rowWord r) := by
  obtain ⟨hst,hin⟩ := P.stretch hd hr hg hI
  have hp := hin.pos_sub _ hr'
  change r.pos ∈ padIv L.block.g _ _ at hp
  simp only [padIv,ell0,mem_Icc] at hp
  have hσ := P.shift (i := r.pos) (by omega) hI (by omega) (by omega)
  let test := fun (m : ℕ) (z : SC.Phi.Rec d × ℕ) => decide (z.1.s ≤ m ∧ m ≤ z.1.e)
  have eq : (I.recd.base.str.zip I.recd.base.strPiv).find?
      (test (row σ r).pos ∘ Prod.map (recTime σ) σ) =
      (I.recd.base.str.zip I.recd.base.strPiv).find? (test r.pos) := by
    apply find_congr
    intro z hz
    obtain ⟨h1,h2,h3⟩ := hst _ (List.of_mem_zip hz).1
    have hs := P.shift (i := z.1.s) (by omega) hI (by omega) (by omega)
    have he := P.shift (i := z.1.e) (by omega) hI (by omega) (by omega)
    change decide (σ z.1.s ≤ σ r.pos ∧ σ r.pos ≤ σ z.1.e) =
      decide (z.1.s ≤ r.pos ∧ r.pos ≤ z.1.e)
    apply decide_eq_decide.mpr
    omega
  simp only [IRec.rowWord, base, List.zip_map, List.find?_map]
  unfold test at eq
  rw [eq]
  cases (I.recd.base.str.zip I.recd.base.strPiv).find?
    (fun z => decide (z.1.s ≤ r.pos ∧ r.pos ≤ z.1.e)) <;> rfl

private theorem Pass.cost_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) :
    (base σ I.recd.base).cost L.block.toV1 = I.recd.base.cost L.block.toV1 := by
  have h1 : (base σ I.recd.base).lCont = I.recd.base.lCont := by
    simp only [IRec.lCont,base,List.map_map]
    rfl
  have h2 : ((base σ I.recd.base).rows.map RowD.kappa).sum =
      (I.recd.base.rows.map RowD.kappa).sum := by
    simp only [base,List.map_map]
    rfl
  have h3 : (base σ I.recd.base).rows.length = I.recd.base.rows.length := by
    simp only [base,List.length_map]
  have hm := (P.stretch hd hr hg hI).2.marks_sub _ (mem_insert_self _ _)
  change I.recd.base.tmark ∈ padIv L.block.g _ _ at hm
  simp only [padIv,ell0,mem_Icc] at hm
  have hσ := P.shift (i := I.recd.base.tmark) (by omega) hI (by omega) (by omega)
  have hc : (base σ I.recd.base).tmark + ell0 - (base σ I.recd.base).first =
      I.recd.base.tmark + ell0 - I.recd.base.first := by
    rw [base_first]
    change σ I.recd.base.tmark + ell0 - σ I.recd.base.first = _
    omega
  unfold IRec.cost
  rw [h1,h2,h3,hc,P.pad_eq (by omega) hI,card_image_of_injective _ σ.injective]
  rfl

private theorem Pass.image_range {s : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hs : s ⊆ range (x.t+n)) :
    s.image σ ⊆ range (x.t+n) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have := mem_range.mp (hs hi)
  apply mem_range.mpr
  by_cases h : i ≤ x.t
  · have := P.le h
    omega
  rw [P.outside _ (by omega)]
  omega

private theorem Pass.supp (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hs : SuppOK4 L.block x.t I.recd) : SuppOK4 L.block x.t (recd σ I.recd) := by
  unfold SuppOK4 at *
  change (if I.recd.base.tkind = .wall then
    (base σ I.recd.base).pad L.block.toV1 ⊆ range (x.t + L.block.g) ∧
    (base σ I.recd.base).wins ∪ (base σ I.recd.base).tgts ⊆ range (x.t+1)
    else (base σ I.recd.base).supp L.block.toV1 ⊆ range (x.t+1))
  unfold IRec.supp
  rw [P.pad_eq hg hI, P.wins_eq hg hI, base_tgts]
  split_ifs at hs ⊢
  · rw [← image_union]
    exact ⟨P.image_range hg hs.1,P.image_range (by decide) hs.2⟩
  · rw [← image_union, ← image_union]
    exact P.image_range (by decide) hs

private theorem Pass.wf (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) : WF4 L.block x.t (recd σ I.recd) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := wf4_of_records L p x (by omega) P.record hI
  have g1 : 1 ≤ L.block.g := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,P.supp g1 hI h8,?_,?_⟩
  · simp only [recd,base,List.length_map,h1]
  · change ell0 ≤ (base σ I.recd.base).first ∨ I.recd.base.tkind = .wall
    rw [base_first]
    rcases h2 with h2|h2
    · have h0 := P.shift_left g1 hI
      left
      unfold ell0 at *
      omega
    exact .inr h2
  · change (base σ I.recd.base).first ≤ (base σ I.recd.base).last
    rw [base_first,base_last]
    have := P.shift (i := I.recd.base.last) g1 hI (by omega) (by omega)
    omega
  · intro r hr'
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr'
    exact h4 s hs
  · change I.recd.base.aux ≤ L.block.Caux * (base σ I.recd.base).cost L.block.toV1
    rw [P.cost_eq hd hr hg hI]
    exact h5
  · intro z hz
    change z ∈ D4.rows (recd σ I.recd) at hz
    rw [recd_rows] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact h6 a ha
  · intro hi
    change (base σ I.recd.base).implicitShape = true at hi
    rw [base_implicit] at hi
    rw [recd_emits]
    exact h7 hi
  · intro z hz
    change z ∈ D4.rows (recd σ I.recd) at hz
    rw [recd_rows] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact couple (h9 _ ha) (P.row_word hd hr hg hI (List.of_mem_zip ha).1)
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact h10 u hu z hz

private theorem Pass.avoid_obs (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    {a b : ℕ} (hf : I.recd.base.first ≤ a) (hab : a ≤ b) (hl : b ≤ I.recd.base.last)
    (hd : Disjoint (padIv L.block.g a b) (obsOf L.block.g (permanents x.P v))) :
    Disjoint (padIv L.block.g (σ a) (σ b)) (obsOf L.block.g (permanents x.P w)) := by
  have sa := P.shift (i := a) hg hI (by omega) (by omega)
  have sb := P.shift (i := b) hg hI (by omega) (by omega)
  have sl := P.shift (i := I.recd.base.last) hg hI (by omega) (by omega)
  refine disjoint_left.mpr fun j hj ho => ?_
  obtain ⟨k,hk,hj'⟩ := mem_biUnion.mp ho
  simp only [padIv,ell0,mem_Icc] at hj hj'
  obtain ⟨i,rfl,he⟩ := P.shift_back (j := k) hg hI (by omega) (by omega)
  have hit : i ≤ x.t := by
    have := P3.perm_bound x w _ hk
    by_contra! h
    rw [P.outside i h] at this
    omega
  have hi := (P.window (i := i) hg hI (by omega) (by omega)).2.2.2.mpr hk
  have h1 : max (a-1) (i-1) ∈ padIv L.block.g a b := by
    simp only [padIv,ell0,mem_Icc]
    omega
  have h2 : max (a-1) (i-1) ∈ padIv L.block.g i i := by
    simp only [padIv,ell0,mem_Icc]
    omega
  exact disjoint_left.mp hd h1 (mem_biUnion.mpr ⟨i,hi,h2⟩)

private theorem Pass.avoid_forb (hg : 1 ≤ L.block.g) (hI : I ∈ q.parts)
    (hd : Disjoint I.recd.base.forb (wallMk (permanents x.P v))) :
    Disjoint (base σ I.recd.base).forb (wallMk (permanents x.P w)) := by
  rw [P.forb_eq hg hI]
  refine disjoint_left.mpr fun j hj hp => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hw := P16.altAgy.W2.forb_subset_wins _ hi
  have ht := P16.altAgy.W2.wins_subset_range (I := I) (L := L)
    (wf4_of_records L p x hg P.record hI) hw
  have hit := Nat.le_of_lt_succ (mem_range.mp ht)
  have hc : i ∈ D11.core L p x v q.parts q.neg :=
    mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw)),ht⟩))⟩))
  have hm : i ∈ D11.margin L p x v q.parts q.neg :=
    mem_biUnion.mpr ⟨i,hc,mem_Icc.mpr (by omega)⟩
  obtain ⟨hb,he⟩ := P.clock _ hit (Contour.core_mem p x L v _ _ i hit hc)
  have e := Dictionary.permanent L p x w v P.liveW P.liveV q P.agree P.verdict i hm _ hb
    (congrArg Prod.fst he)
  exact disjoint_left.mp hd hi (e.mpr hp)

private theorem Pass.obstacles (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts)
    (ho : D4.obstacles L.block (permanents x.P v) I.recd) :
    D4.obstacles L.block (permanents x.P w) (recd σ I.recd) := by
  have g1 : 1 ≤ L.block.g := by omega
  refine ⟨P.avoid_forb g1 hI ho.1,?_⟩
  have hloc := coverLocal_of_placement L p x v hr hg (placement_of_records L p x P.record) hI
  have hf := hloc.term
  have ht := hloc.last
  have hl := (wf4_of_records L p x g1 P.record hI).2.2.1
  have h := ho.2
  by_cases he : I.recd.base.tkind = .wall
  · rw [if_pos he] at h
    rw [if_pos (show (recd σ I.recd).base.tkind = .wall from he)]
    obtain ⟨hle,⟨o,hp,h1,h2⟩,hstr,hn⟩ := h
    change I.recd.base.term.s ≤ I.recd.base.last at hle
    change o ≤ I.recd.base.last at h2
    have es := P.shift (i := I.recd.base.term.s) g1 hI (by omega) (by omega)
    have ee := P.shift (i := I.recd.base.last) g1 hI (by omega) (by omega)
    have eo := P.window (i := o) g1 hI (by omega) (by omega)
    have eo' := eo.2.2.1
    refine ⟨?_,⟨σ o,eo.2.2.2.mp hp,?_⟩,?_,?_⟩
    · change σ I.recd.base.term.s ≤ σ I.recd.base.last
      omega
    · change σ I.recd.base.term.s ≤ σ o ∧ σ o ≤ σ I.recd.base.last
      omega
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      obtain ⟨h1,h2,h3⟩ := (P.stretch hd hr hg hI).1 _ ha
      exact P.avoid_obs g1 hI h1 h2 h3 (hstr _ ha)
    · intro k hk hk'
      change (base σ I.recd.base).first ≤ k ∧ k < σ I.recd.base.term.s at hk'
      rw [base_first] at hk'
      obtain ⟨i,rfl,hi⟩ := P.shift_back (j := k) g1 hI (by omega) (by omega)
      have hp := (P.window (i := i) g1 hI (by omega) (by omega)).2.2.2.mpr hk
      exact hn _ hp (by omega)
  · rw [if_neg he] at h
    rw [if_neg (show (recd σ I.recd).base.tkind ≠ .wall from he)]
    change Disjoint (padIv L.block.g (base σ I.recd.base).first (base σ I.recd.base).last) _
    rw [base_first,base_last]
    exact P.avoid_obs g1 hI le_rfl hl le_rfl h

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

/-!
## Retiming preserves the arrow conventions

Use `ConvAt` to check one sender at a time. The receiving incidence exists by
alignment and the valid-family receiver clause, so its word and copy are read
from that row. Within a word the first row is preserved by the map. Across
blocks use word locality and `arrowView_perm_blocks_kid4`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi
open private RD4V4.ConvAt RD4V4.convRows_iff_forall_convAt RD4V4.view_out_mem
  RD4V4.view_word_mem RD4V4.view_copy_mem from CritFPTAS.RD4V4N_valid_union
open private SC.KID.arrowView_perm_blocks_kid4 from CritFPTAS.KID4N_valid4_split_rd

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d t : ℕ} {σ : Equiv.Perm ℕ}

private theorem carrier_time (σ : Equiv.Perm ℕ) (rs : List (RowX d)) (w : ℕ) :
    (arrowView (rs.map (rx σ))).carrier (σ w) =
      Sum.map (rid d σ) σ ((arrowView rs).carrier w) := by
  have hf : firstOfWord (rs.map (rx σ)) (σ w) = (firstOfWord rs w).map (rx σ) := by
    simp [firstOfWord, rx]
  simp only [arrowView, hf]
  cases firstOfWord rs w <;> rfl

private theorem conv_time {rs : List (RowX d)}
    (hn : (rs.map RowX.rid).Nodup)
    (hn' : ((rs.map (rx σ)).map RowX.rid).Nodup)
    (hrcv : ∀ x ∈ rs, ∀ r, x.rcv = some r → ∃ y ∈ rs, y.rid = r)
    (hc : ConvRows rs) : ConvRows (rs.map (rx σ)) := by
  apply RD4V4.convRows_iff_forall_convAt.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have h := RD4V4.convRows_iff_forall_convAt.mp hc x hx
  have own (us : List (RowX d)) : (arrowView us).ownSet = (arrowView us).word := rfl
  have set (us : List (RowX d)) : (arrowView us).setWord = id := rfl
  have hout : (rx σ x).out = outTime σ x.out := rfl
  have hrc : (rx σ x).rcv = x.rcv.map (rid d σ) := rfl
  have hwd : (rx σ x).wd = σ x.wd := rfl
  have hcp : (rx σ x).cp = x.cp := rfl
  have hx' : rx σ x ∈ rs.map (rx σ) := List.mem_map_of_mem hx
  simp only [RD4V4.ConvAt, Probe2A2.ArrowData.edge, own, set, id_eq,
    RD4V4.view_out_mem hn hx, RD4V4.view_word_mem hn hx, RD4V4.view_copy_mem hn hx] at h
  simp only [RD4V4.ConvAt, Probe2A2.ArrowData.edge, own, set, id_eq,
    RD4V4.view_out_mem hn' hx', RD4V4.view_word_mem hn' hx', RD4V4.view_copy_mem hn' hx',
    hwd, hcp]
  cases hr : x.rcv with
  | none => cases ho : x.out <;> simp [outOf, hout, hrc, outTime, ho, hr]
  | some r =>
    obtain ⟨y,hy,rfl⟩ := hrcv x hx r hr
    have hy' : rx σ y ∈ rs.map (rx σ) := List.mem_map_of_mem hy
    have wy := RD4V4.view_word_mem hn' hy'
    have cy := RD4V4.view_copy_mem hn' hy'
    change (arrowView _).word (.inl (rid d σ y.rid)) = σ y.wd at wy
    change (arrowView _).copy (.inl (rid d σ y.rid)) = y.cp at cy
    cases ho : x.out <;>
      simp [outOf, hout, hrc, outTime, ho, hr, RD4V4.view_word_mem hn hy,
        RD4V4.view_copy_mem hn hy, wy, cy] at h ⊢
    all_goals first | exact h | (refine ⟨?_, h.2⟩; rw [carrier_time, ← h.1]; rfl)

/-- Conventions survive retiming and the subsequent permutation of record blocks.
All premises after the matching are projections of validity of the source list. -/
private theorem Matches.conv_rows {c c' : List (Part d t)} (hm : Matches σ c c')
    (hlen : ∀ i, (D4.placed c i).rx.length = (D4.placed c i).base.rows.length)
    (hids : ∀ i ∈ univ, (D4.placed c i).rids.Nodup)
    (hdisj : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j →
      Disjoint (D4.placed c i).rids.toFinset (D4.placed c j).rids.toFinset)
    (hwords : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j →
      Disjoint (D4.placed c i).words (D4.placed c j).words)
    (hrcv : ∀ i ∈ univ, ∀ q ∈ D4.rows (D4.placed c i), ∀ r' : ℕ, q.2.rcv = some r' →
      ∃ j ∈ univ, r' ∈ (D4.placed c j).rids ∧ q.1.tgt = some (D4.placed c j).base.tmark)
    (hc : ConvRows (rowsOf (D4.placed c) univ)) :
    ConvRows (rowsOf (D4.placed c') univ) := by
  obtain ⟨e,he⟩ := hm.get_equiv
  let rs := rowsOf (D4.placed c) univ
  have hn := rowsOf_nodup hids hdisj
  have hn' : ((rs.map (rx σ)).map RowX.rid).Nodup := by
    have hh := hn.map (rid_injective d σ)
    rw [List.map_map] at hh ⊢
    exact hh
  have hv : ConvRows (rs.map (rx σ)) := by
    refine conv_time hn hn' ?_ hc
    intro x hx a ha
    obtain ⟨i,hi,hx⟩ := mem_rowsOf.mp hx
    obtain ⟨u,_,hu⟩ := SC.Phi.N2.ArrView.exists_row_of_rx (hlen i) hx
    obtain ⟨k,hk,hrk,_⟩ := hrcv i hi (u,x) hu _ ha
    obtain ⟨z,hz,hza⟩ := List.mem_map.mp hrk
    exact ⟨z,mem_rowsOf.mpr ⟨k,hk,hz⟩,hza⟩
  let f := fun i => (D4.placed c i).rx.map (rx σ)
  have hf : univ.toList.flatMap f = rs.map (rx σ) := by
    simp only [rs, f, rowsOf, List.map_flatMap]
  have hg : (univ.toList.map e.symm).flatMap f = rowsOf (D4.placed c') univ := by
    rw [List.flatMap_map, rowsOf]
    congr 1
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [f, he, recd]
  have hp : univ.toList.Perm (univ.toList.map e.symm) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) ((nodup_toList _).map
      e.symm.injective) ?_
    ext i
    simp only [List.mem_toFinset, List.mem_map, mem_toList, mem_univ, true_and]
    exact iff_of_true trivial (e.symm.surjective i)
  have har := SC.KID.arrowView_perm_blocks_kid4 f hp (nodup_toList _)
    (by rw [hf]; exact hn') (by
      intro i hi j hj hij a ha b hb hxy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact disjoint_left.mp (hwords _ (mem_toList.mp hi) _ (mem_toList.mp hj) hij)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,σ.injective hxy⟩))
        (List.mem_toFinset.mpr (List.mem_map_of_mem hy)))
  rw [hf, hg] at har
  unfold ConvRows at hv ⊢
  rwa [← har]

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

/-! ## Transfer of full family validity, including L3 -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}

private theorem target {z : D4.Inc d} {i : ℕ}
    (h : (inc σ z).1.tgt = some (σ i)) : z.1.tgt = some i := by
  change z.1.tgt.map σ = _ at h
  obtain ⟨j,hj,e⟩ := Option.map_eq_some_iff.mp h
  rwa [← σ.injective e]

private theorem Pass.family (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hm : Matches σ q.parts c) (hv : D4.valid L x v q.parts) :
    SelfNarrow (D4.placed c) univ ∧ SC.KID.ValidR2NoL3 L.block (D4.placed c)
      (D4.filterPair L x w) univ := by
  obtain ⟨hw,hn,hp,hf,ht,he,hfil,hrid,hdis,hwd,huniq,hrec,hwll,hcv⟩ := hv
  obtain ⟨e,eq⟩ := hm.get_equiv
  have h₁ : 1 ≤ L.block.g := by omega
  have hrow {i z} (hz : z ∈ D4.rows (D4.placed c (e i))) :
      ∃ a ∈ D4.rows (D4.placed q.parts i), inc σ a = z := by
    rw [eq,recd_rows] at hz
    exact List.mem_map.mp hz
  have htgt (i : Fin q.parts.length) : (D4.placed c (e i)).base.tgts =
      (D4.placed q.parts i).base.tgts.image σ := by
    rw [eq]
    exact base_tgts _ _
  have hmark (i : Fin q.parts.length) : (D4.placed c (e i)).base.tmark =
      σ (D4.placed q.parts i).base.tmark := by rw [eq]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hm.conv_rows (fun i => (hw _ (List.get_mem _ i)).1.1) hrid hdis hwd hrec hcv⟩
  · intro i _ z hz ht
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨a,ha,rfl⟩ := hrow hz
    rw [hmark] at ht
    obtain ⟨hx,hy⟩ := hn _ (mem_univ i) _ ha (target ht)
    rw [hmark,eq]
    change outTime σ a.2.out = _ ∧ ((D4.placed q.parts i).base.str.map (recTime σ)) ≠ []
    rw [hx]
    exact ⟨rfl,by simpa using hy⟩
  · intro i _ j _ hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [eq,eq]
    change Disjoint ((base σ (q.parts.get i).recd.base).pad _) ((base σ (q.parts.get j).recd.base).pad _)
    rw [P.pad_eq h₁ (List.get_mem _ i),P.pad_eq h₁ (List.get_mem _ j),disjoint_image σ.injective]
    exact hp _ (mem_univ i) _ (mem_univ j) (fun h => hij (congrArg e h))
  · intro i _ j _
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [eq,eq]
    change Disjoint (base σ (q.parts.get j).recd.base).marks (base σ (q.parts.get i).recd.base).forb
    rw [base_marks,P.forb_eq h₁ (List.get_mem _ i),disjoint_image σ.injective]
    exact hf _ (mem_univ i) _ (mem_univ j)
  · intro i _ r hr' hc
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [eq] at hr'
    obtain ⟨r,ha,rfl⟩ := List.mem_map.mp hr'
    change (r.tgt.map σ).isSome
    simpa only [Option.isSome_map] using ht _ (mem_univ i) r ha hc
  · intro i _ a ha
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [htgt] at ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := he _ (mem_univ i) _ hb
    exact ⟨e j,mem_univ _,by rw [hmark,hj]⟩
  · intro i _ j _ hj
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [eq,eq]
    apply P.filter_pair hr hg (List.get_mem _ i) (List.get_mem _ j)
    apply hfil _ (mem_univ i) _ (mem_univ j)
    rcases hj with h|h
    · exact .inl (e.injective h)
    rw [htgt,hmark] at h
    obtain ⟨a,ha,h⟩ := mem_image.mp h
    exact .inr (σ.injective h ▸ ha)
  · intro i _
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [eq,recd_rids]
    exact (hrid _ (mem_univ i)).map (rid_injective d σ)
  · intro i _ j _ hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [eq,eq,recd_rids,recd_rids,list_image,list_image,disjoint_image (rid_injective d σ)]
    exact hdis _ (mem_univ i) _ (mem_univ j) (fun h => hij (congrArg e h))
  · intro i _ j _ hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [eq,eq,recd_words,recd_words,disjoint_image σ.injective]
    exact hwd _ (mem_univ i) _ (mem_univ j) (fun h => hij (congrArg e h))
  · intro i _ j _ h
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [hmark,hmark] at h
    exact congrArg e (huniq _ (mem_univ i) _ (mem_univ j) (σ.injective h))
  · intro i _ z hz k hk
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨a,ha,rfl⟩ := hrow hz
    change a.2.rcv.map (rid d σ) = some k at hk
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨s,_,hr',ht'⟩ := hrec _ (mem_univ i) _ ha _ hj
    refine ⟨e s,mem_univ _,?_,?_⟩
    · rw [eq,recd_rids]
      exact List.mem_map_of_mem hr'
    · change a.1.tgt.map σ = _
      rw [hmark,ht',Option.map_some]
  · intro i _ z hz j _ h
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨a,ha,rfl⟩ := hrow hz
    rw [hmark] at h
    rw [eq]
    change outTime σ a.2.out = .wall ↔ (D4.placed q.parts j).base.tkind = .wall
    rw [← hwll _ (mem_univ i) _ ha _ (mem_univ j) (target h)]
    cases a.2.out <;> simp [outTime]

private theorem Matches.recorded {c c' : List (Part d t)} (hm : Matches σ c c')
    (hr : D9.allRecorded c) : D9.allRecorded c' := by
  obtain ⟨e,eq⟩ := hm.get_equiv
  intro I hI
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨i,rfl⟩ := e.surjective i
  change (D4.placed c' (e i)).base.implicitShape = true → ∃ J ∈ c',
    (D4.placed c' (e i)).base.tmark ∈ J.recd.base.tgts
  rw [eq]
  change (base σ (D4.placed c i).base).implicitShape = true → _
  rw [base_implicit]
  intro hi
  obtain ⟨J,hJ,h⟩ := hr _ (List.get_mem c i) hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  refine ⟨_,List.get_mem c' (e j),?_⟩
  change σ (D4.placed c i).base.tmark ∈ (D4.placed c' (e j)).base.tgts
  rw [eq]
  change σ (D4.placed c i).base.tmark ∈ (base σ (D4.placed c j).base).tgts
  rw [base_tgts]
  exact mem_image_of_mem _ h

private theorem Pass.all_valid (P : Pass L p x v w q σ)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hm : Matches σ q.parts c) :
    D4.valid L x w c ∧ D9.allRecorded c := by
  classical
  have h := (Contour.record_data p x L v q P.record).1
  have hv : D4.valid L x v q.parts := by
    by_cases he : q.parts = []
    · rw [he]
      exact Extraction.empty_valid L x v
    exact P7.valid_of_placement L p x v (placement_of_records L p x P.record) he
  refine ⟨⟨?_,P.family hr hg hm hv⟩,hm.recorded (of_decide_eq_true (List.mem_filter.mp h).2).2⟩
  intro I hI
  obtain ⟨e,eq⟩ := hm.get_equiv
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨i,rfl⟩ := e.surjective i
  change WF4 L.block x.t (D4.placed c (e i)) ∧
    D4.obstacles L.block (permanents x.P w) (D4.placed c (e i))
  rw [eq]
  have hi := List.get_mem q.parts i
  exact ⟨P.wf hd hr hg hi,P.obstacles hd hr hg hi (hv.1 _ hi).2⟩

theorem valid_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Valid hd Q ε h p x := by
  intro hx v w σ q P z _ c _ _ hm
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact P.all_valid hd hx.1 hg hm

#print axioms Pass.pad_eq
#print axioms Pass.wf
#print axioms Pass.obstacles
#print axioms Matches.conv_rows
#print axioms Pass.family
#print axioms Matches.recorded
#print axioms valid_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
