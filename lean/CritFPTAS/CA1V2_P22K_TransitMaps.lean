import CritFPTAS.CA1V2_P22K_TransitData
import CritFPTAS.CA1V2_P22K_TransitMatch
import CritFPTAS.CA1V2_P22K_TransitEqual
import CritFPTAS.CA1V2_P22K_TransitClock
import Mathlib.Logic.Equiv.Fintype

/-! # P22K. Shared clock and matching tags (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {g : D11.Context x} {s : D10.Code d}

/-- The measured time map is an injection. Extend on the finite time
interval, keeping the complement fixed. -/
theorem clock_perm {U : Finset x.V} (hv : x.P.live v) (h : Dictionary.Agrees x w v U) :
    ∃ σ : Equiv.Perm ℕ, (∀ i ≤ x.t, D6.vertex x v i ∈ U →
      σ i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w (σ i)) ∧
      ∀ i, x.t < i → σ i = i := by
  classical
  let A := {i : Fin (x.t+1) // D6.vertex x v i.val ∈ U}
  have hx (i : A) : ∃ j : Fin (x.t+1), Reports.raw x v i.val.val = Reports.raw x w j.val := by
    obtain ⟨j,hj,he⟩ := h i.val (Nat.le_of_lt_succ i.val.isLt) i.property
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,he⟩
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i j hij
    have e := hf i
    rw [hij,← hf j] at e
    exact Subtype.ext (Fin.ext (Reports.simple x v hv _ _ (Nat.le_of_lt_succ i.val.isLt)
      (Nat.le_of_lt_succ j.val.isLt) (congrArg Prod.fst e)))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : A => i.val) f Subtype.val_injective hinj
  let e : Fin (x.t+1) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  refine ⟨π.viaFintypeEmbedding e,?_,?_⟩
  · intro i hi hu
    let a : A := ⟨⟨i,Nat.lt_succ_of_le hi⟩,hu⟩
    have he : π.viaFintypeEmbedding e i = (f a).val :=
      (π.viaFintypeEmbedding_apply_image e a.val).trans (congrArg e (hπ a))
    rw [he]
    exact ⟨Nat.le_of_lt_succ (f a).isLt,hf a⟩
  · intro i hi
    apply π.viaFintypeEmbedding_apply_notMem_range e
    rintro ⟨j,rfl⟩
    exact hi.not_ge (Nat.le_of_lt_succ j.isLt)

/-- Every other occurrence matching the same report has precisely these
negative signs and these observations, and passes the same checks. -/
theorem Pass.other (P : Pass L p x v w q σ) (hq : q ∈ D11.matching L p x v g s)
    {r : D11.Record L p x} (hr : r ∈ D11.matching L p x v g s) :
    r.neg = q.neg ∧ Pass L p x v w r σ := by
  have h := Dictionary.same_of_matching L p x v v P.liveV P.liveV g s r q hr hq
  refine ⟨h.neg,P.liveV,P.liveW,records_of_matching L p x hr,?_,?_,?_,?_,P.outside⟩
  · rw [h.required]; exact P.agree
  · unfold Dictionary.verdict
    rw [h.demands]; exact P.verdict
  · rw [h.neg]; exact P.sign
  · rw [h.required]; exact P.clock

theorem Pass.relevant (P : Pass L p x v w q σ) (hq : q ∈ D11.matching L p x v g s)
    {z : Occurrence.Tag d x.t} (hz : z ∈ T3.relevant L p x v g s) :
    z ∈ Occurrence.placed L p x v ∧
    (⟨z.2,q.neg⟩ : D11.Record L p x) ∈ D11.matching L p x v g s ∧
    Pass L p x v w ⟨z.2,q.neg⟩ σ := by
  classical
  obtain ⟨hz,hh⟩ := List.mem_filter.mp hz
  obtain ⟨F,hr⟩ := of_decide_eq_true hh
  obtain ⟨he,Q⟩ := P.other hq hr
  change F = q.neg at he
  subst F
  exact ⟨hz,hr,Q⟩

theorem place (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {z : Deck d x.t} (hz : grouped L p x w z)
    {c : D11.Parts x} (hm : c.map Part.hist = z.2)
    (hc : c ∈ D4.decorate L p x w z.2) (hv : D4.valid L x w c) :
    (z.1,c) ∈ Occurrence.placed L p x w ∧ c ∈ D8.placements L p x w := by
  obtain ⟨hi,bs,hbs,he⟩ := hz
  have hcmp : compatible L p x w c := Or.inr ⟨by rwa [hm],hv⟩
  have hplaced : (z.1,c) ∈ Occurrence.placed L p x w := by
    refine (Occurrence.placed_mem L p x w).mpr ⟨⟨hi,?_⟩,hcmp⟩
    exact Occurrence.split_of_compatible hd hr hg (bs := bs) ⟨z.1,hi,hbs⟩ (hm.trans he) hcmp
  rw [← Occurrence.placed_map]
  exact ⟨hplaced,List.mem_map.mpr ⟨_,hplaced,rfl⟩⟩

theorem Matches.forall₂ {t : ℕ} {c c' : List (Part d t)} (M : Matches σ c c')
    {R : Part d t → Part d t → Prop}
    (h : ∀ I ∈ c, ∀ J ∈ c', Rel σ I J → R I J) :
    ∃ cs, List.Perm cs c' ∧ List.Forall₂ R c cs := by
  obtain ⟨cs,hp,hh⟩ := M
  refine ⟨cs,hp,?_⟩
  have h' : ∀ I ∈ c, ∀ J ∈ cs, Rel σ I J → R I J :=
    fun I hi J hj => h I hi J (hp.mem_iff.mp hj)
  clear h hp
  induction hh with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons (h' _ (by simp) _ (by simp) e)
      (ih fun I hi J hj => h' I (List.mem_cons_of_mem _ hi) J (List.mem_cons_of_mem _ hj))

theorem Matches.grade {t : ℕ} {c c' : List (Part d t)} (M : Matches σ c c')
    (h : ∀ I ∈ c, ∀ J ∈ c', Rel σ I J → I.cost = J.cost) :
    D8.zGrade c' = D8.zGrade c := by
  obtain ⟨cs,hp,hh⟩ := M.forall₂ (R := fun I J => I.cost = J.cost) h
  unfold D8.zGrade
  rw [← (hp.map Part.cost).sum_eq]
  clear hp h M
  induction hh with
  | nil => rfl
  | cons e _ ih => simp only [List.map_cons,List.sum_cons,e,ih]

#print axioms clock_perm
#print axioms Pass.other
#print axioms Pass.relevant
#print axioms place
#print axioms Matches.forall₂
#print axioms Matches.grade
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

/-! # P22K. Inject the decorated positions (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {d m : ℕ} {p : Par} {x : Instc d}
  {v w : Word d x.t} {s : D10.Code d} {n : ℕ} {hn : n ≤ x.t}
  {hd : 2 ≤ d} {Q : Quadrature d m} {ε : ℝ} {h : 0 < ε}
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (Reports.snap x w n hn s)

/-- Suppress all but the tagged history. The inverse of the history
transport will recover the order, while the full retiming is injective
on the individual decorated records. -/
def deck {t : ℕ} (z : Occurrence.Tag d t) : Deck d t := (z.1,z.2.map Part.hist)

/-- Suffices to rebuild every position of a single supported report.
The common permutation and common replay transport keep distinct
positions separate, even when the contours and signs coincide. -/
theorem combine (hx : OK (L₀).K ε p x)
    (hist : Histories hd Q ε h p x) (wire : Wires hd Q ε h p x)
    (valid : Valid hd Q ε h p x)
    (corr : Corrections hd Q ε h p x) (obs : Observations hd Q ε h p x)
    (hv : x.P.live v) (hw : x.P.live w) (hp : D11.pieces s = [s])
    (q : D11.Record L₀ p x) (hq : q ∈ D11.matching L₀ p x v G₀ s)
    (hver : Dictionary.verdict L₀ p x w v q ≠ 0)
    (hsign : q.neg ⊆ chosen L₀ p x w univ)
    (jets : ∀ {σ} {r : D11.Record L₀ p x}, Pass L₀ p x v w r σ →
      ∀ {c}, c ∈ D8.placements L₀ p x w →
        ∀ ⦃I⦄, I ∈ r.parts → ∀ ⦃J⦄, J ∈ c → Rel σ I J →
          TwinPair Q L₀ p x v w I J ∧ I.cost = J.cost) :
    InjectT Q L₀ p x v w G₀ s := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ha := Dictionary.agrees_of_match L₀ p x w v hw hv n hn s s (by simp [hp]) q hq
  obtain ⟨σ,hσ,hout⟩ := clock_perm hv ha
  have P : Pass L₀ p x v w q σ :=
    ⟨hv,hw,records_of_matching _ _ _ hq,ha,hver,hsign,hσ,hout⟩
  obtain ⟨T,U,hTU⟩ := hist hx v w σ
  have lift (z : Occurrence.Tag d x.t) (hz : z ∈ T3.relevant L₀ p x v G₀ s) :
      ∃ y ∈ Occurrence.placed L₀ p x w, T3.TagTwin Q L₀ p x v w G₀ s z y ∧
        U (deck y) = deck z ∧ Matches σ z.2 y.2 := by
    obtain ⟨hz',hm,P'⟩ := P.relevant hq hz
    obtain ⟨hu,ht,he⟩ := hTU _ P' z.1 hz'
    obtain ⟨c,hc,hdc,M⟩ := wire hx v w σ _ P' _ ht he
    obtain ⟨hvc,hrc⟩ := valid hx v w σ _ P' _ ht c hc hdc M
    obtain ⟨hplaced,hpl⟩ := place hd hr hg ht hc hdc hvc
    have grade := M.grade fun I hi J hj e => (jets P' hpl hi hj e).2
    have hc' : c ∈ recorded L₀ p x w := by
      have hrec := (Contour.record_data p x L₀ v _ P'.record).1
      have hb := (of_decide_eq_true (List.mem_filter.mp hrec).2).1
      exact List.mem_filter.mpr ⟨hpl,decide_eq_true ⟨grade.le.trans hb,hrc⟩⟩
    refine ⟨_,hplaced,⟨M.forall₂ (fun I hi J hj e => (jets P' hpl hi hj e).1),?_⟩,?_,M⟩
    · intro F hf
      have eq : F = q.neg := (P.other hq hf).1
      subst F
      have hsub := corr hx v w σ _ P' c hc' M
      obtain ⟨hreq,hfoot,hdem⟩ := obs hx v w σ _ P' c hc' M hsub
      refine matching_record P' hp hm hc' hsub grade hreq hfoot hdem
        (data_proof hr hg P' hc' M ?_)
      intro I hi J hj R
      rcases (jets P' hpl hi hj R).1.1 with ⟨k,_,he⟩ | ⟨k,_,he⟩
      · exact Or.inl ⟨k,he⟩
      · exact Or.inr ⟨k,he⟩
    · dsimp only [deck]
      rw [hc]
      exact hu
  let f (z : Occurrence.Tag d x.t) := if hz : z ∈ T3.relevant L₀ p x v G₀ s
    then (lift z hz).choose else z
  have hf (z : Occurrence.Tag d x.t) (hz : z ∈ T3.relevant L₀ p x v G₀ s) :
      f z ∈ Occurrence.placed L₀ p x w ∧ T3.TagTwin Q L₀ p x v w G₀ s z (f z) ∧
      U (deck (f z)) = deck z ∧ Matches σ z.2 (f z).2 := by
    simp only [f,dif_pos hz]
    exact (lift z hz).choose_spec
  apply (T3.twinSub_iff _ _ _ _ _ _ _ _).mp
  apply T3.twinSub_of_tagMap
  refine T3.tagMap_of_fun hr hg f (fun z hz => ⟨(hf z hz).1,(hf z hz).2.1⟩) ?_
  intro z hz y hy e
  obtain ⟨_,_,hu,hm⟩ := hf z hz
  obtain ⟨_,_,hu',hm'⟩ := hf y hy
  rw [e] at hu hm
  have hh : deck z = deck y := hu.symm.trans hu'
  have hindex := congrArg Prod.fst hh
  have hhist := congrArg Prod.snd hh
  exact Prod.ext hindex (parts_eq (P.relevant hq hz).2.2
    (P.relevant hq hy).2.2 hhist hm hm')

#print axioms combine
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
