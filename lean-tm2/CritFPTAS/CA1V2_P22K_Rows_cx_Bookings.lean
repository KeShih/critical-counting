import CritFPTAS.CA1V2_P22K_Rows_cx_Visits
import CritFPTAS.CA1V2_P22K_Rows_cx_Space
import CritFPTAS.CA1V2_P22K_Rows_cx_Reset

/-! Reserve a single witness for each full descriptor in a sublist.
Earlier sources are read at their own center. Later sources all close
on the same trial as the original violation. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe atSite)
open D10 (Trial Code)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}
  {n : ℕ} {b : Trial} {z : Atom L p x} {zs : List (Atom L p x)}

variable {D P : Finset (Des L p x)}

def lastBad (w : Word d x.t) (a : Probe x.V) :=
  ((range (atSite x w a.center)).filter fun i => D6.vertex x w i ∈ a.bad).sup id

theorem lastBad_spec {a : Probe x.V} (ha : D11.near13 x w a = 1)
    {i : ℕ} (hi : i < atSite x w a.center) (hb : D6.vertex x w i ∈ a.bad) :
    lastBad w a + a.width < atSite x w a.center ∧ D6.vertex x w (lastBad w a) ∈ a.bad ∧
    ((Remote.chain x w (lastBad w a) a.width).tail.map a.u).prod = 1 := by
  let B := (range (atSite x w a.center)).filter fun k => D6.vertex x w k ∈ a.bad
  have hne : B.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hb⟩⟩
  have hm : lastBad w a ∈ B := by
    obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup B hne id
    change B.sup id ∈ B
    rw [he]
    exact hk
  obtain ⟨hc,hh⟩ := mem_filter.mp hm
  have ht := mem_range.mp hc
  have hl : lastBad w a + a.width < atSite x w a.center := by
    by_contra! hn
    rw [D11.near13_eq] at ha
    have hz : (D11.preceding x w a).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨lastBad w a,List.mem_range'_1.mpr (by omega),if_pos hh⟩
    exact zero_ne_one (hz.symm.trans ha)
  refine ⟨hl,hh,?_⟩
  simp only [Remote.chain,List.range'_succ,List.map_cons,List.tail_cons]
  apply List.prod_eq_one
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  obtain ⟨h₁,h₂⟩ := List.mem_range'_1.mp hk
  apply if_neg
  intro h
  have hk' : k ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have : k ≤ lastBad w a := Finset.le_sup (f := id) hk'
  omega

def backup (w : Word d x.t) (n : ℕ) (z : Atom L p x) : Atom L p x :=
  if n ≤ atSite x w z.j.1 then ⟨z.j,z.a,.flag,lastBad w z.a⟩
  else ⟨z.j,z.a,.single,atSite x w z.j.1⟩

@[simp] theorem backup_j (w : Word d x.t) (n : ℕ) (z : Atom L p x) :
    (backup w n z).j = z.j := by unfold backup; split <;> rfl

@[simp] theorem backup_a (w : Word d x.t) (n : ℕ) (z : Atom L p x) :
    (backup w n z).a = z.a := by unfold backup; split <;> rfl

theorem backup_good (hw : x.P.live w) (hn : n ≤ x.t) (hz : z.allowed w n b)
    (hf : z.a.full = true) (hc : atSite x w z.j.1 ≤ x.t)
    (he : D6.vertex x w (atSite x w z.j.1) = z.a.center)
    (ha : D11.near13 x w z.a = 1 ∧ D11.near14 x w z.a = 1) {k : ℕ} {b' : Trial}
    (ht : some (trialKind b',k) = booked w n z.j) :
    (backup w n z).allowed w k b' ∧ (backup w n z).val w k ≠ 0 := by
  have hj : z.j.1 = z.a.center := by
    have := hz.2.2.1
    unfold D11.desc at this
    obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp this
    exact (congrArg Prod.fst h).symm
  have hlag := hz.2.2.2.1
  have hsrc := hz.2.2.2.2
  have hrel :
      (D6.vertex x w n = z.a.center ∧ D6.vertex x w z.i ∈ z.a.bad) ∨
      (D6.vertex x w n ∈ z.a.bad ∧ D6.vertex x w z.i ∈ z.a.bad) ∨
      (D6.vertex x w n ∈ z.a.bad ∧ D6.vertex x w z.i = z.a.center) := by
    cases hm : z.mode <;> rw [hm] at hsrc <;> simp only [D11.sources,hf,true_and] at hsrc <;>
      split at hsrc
    all_goals
      first
      | exact (notMem_empty _ hsrc).elim
      | try simp only [mem_singleton] at hsrc
        tauto
  unfold booked at ht
  unfold backup
  split
  · rename_i h
    rw [if_pos h] at ht
    obtain ⟨hk,hk'⟩ := Prod.mk.inj (Option.some.inj ht)
    subst k
    have hr : D6.vertex x w z.i ∈ z.a.bad := by
      rcases hrel with h'|h'|h'
      · exact h'.2
      · exact h'.2
      · have := Reports.simple x w hw _ _ (by omega : z.i ≤ x.t) hc (h'.2.trans he.symm)
        omega
    obtain ⟨hl,hm,hp⟩ := lastBad_spec ha.1 (by rw [← hj]; omega) hr
    rw [← hj] at hl
    refine ⟨⟨by simp [D11.modes,hk],hz.2.1,hz.2.2.1,hl,?_⟩,?_⟩
    · simp only [D11.sources,he,if_true]; exact hm
    · simp only [Atom.val,auxVal,hp,mul_one,D11.Probe.b]
      simp [D11.Probe.u,hm]
  · rename_i h
    rw [if_neg h] at ht
    obtain ⟨hk,hk'⟩ := Prod.mk.inj (Option.some.inj ht)
    subst k
    have hb : D6.vertex x w n ∈ z.a.bad := by
      rcases hrel with h'|h'|h'
      · have := Reports.simple x w hw _ _ hn hc (h'.1.trans he.symm)
        omega
      · exact h'.1
      · exact h'.1
    have hfar : atSite x w z.j.1 + z.a.width < n := by
      by_contra! hnear
      have ha := ha.2
      rw [D11.near14_eq] at ha
      have hzero : (D11.following x w z.a).prod = 0 := by
        apply List.prod_eq_zero
        refine List.mem_map.mpr ⟨n,List.mem_range'_1.mpr ?_,if_pos hb⟩
        rw [← hj]
        omega
      exact zero_ne_one (hzero.symm.trans ha)
    exact ⟨⟨by simp [D11.modes,hk],hz.2.1,hz.2.2.1,hfar,
      by simp [D11.sources,hf,hb,he]⟩,by simp [Atom.val,auxVal,D11.Probe.b,D11.Probe.u,hb]⟩

def requests (w : Word d x.t) (n : ℕ) (zs : List (Atom L p x)) (s : Slot) :=
  (zs.filter fun z => decide (s = booked w n z.j)).map (backup w n)

def GoodBatch (w : Word d x.t) (n : ℕ) (D : Finset (Des L p x)) (zs : List (Atom L p x)) :=
  (zs.map Atom.j).Nodup ∧ (zs.map tariff).sum ≤ cutL p.CQ x.n x.s ∧
    ∀ z ∈ zs, z.j ∈ D ∧ 112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s ∧
      ∀ k b', some (trialKind b',k) = booked w n z.j →
        (backup w n z).allowed w k b' ∧ (backup w n z).val w k ≠ 0

theorem fits_requests (hw : x.P.live w) (h : GoodBatch w n D zs)
    {k : ℕ} (hk : k ≤ x.t) (b : Trial) :
    let ys := requests w n zs (some (trialKind b,k))
    Fits w k b D ys ∧ Affordable w k b D (pick ys) ∧ ∀ z ∈ ys, z.val w k ≠ 0 := by
  let s := some (trialKind b,k)
  let ls := zs.filter fun z => decide (s = booked w n z.j)
  let ys := ls.map (backup w n)
  have hl : ls.Sublist zs := List.filter_sublist
  have hu (y) (hy : y ∈ ys) : y.j ∈ D ∧ 112 * y.j.2.1.val ≤ cutL p.CQ x.n x.s ∧
      y.allowed w k b ∧ y.val w k ≠ 0 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hz,he⟩ := List.mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃⟩ := h.2.2 _ hz
    rw [backup_j]
    exact ⟨h₁,h₂,h₃ k b (of_decide_eq_true he)⟩
  have hfit : Fits w k b D ys := by
    refine ⟨?_,fun y hy => ⟨(hu _ hy).1,(hu _ hy).2.2.1⟩⟩
    simpa [ys,Function.comp_def] using (hl.map Atom.j).nodup h.1
  refine ⟨hfit,?_,fun _ hy => (hu _ hy).2.2.2⟩
  intro ts ht he
  have hperm := perm_of_pick ht hfit he
  refine (tariff_length hw hk (fun y hy => (ht.2 _ hy).2)
    (fun y hy => (hu _ (hperm.subset hy)).2.1)).trans ?_
  rw [(hperm.map tariff).sum_eq]
  have hh : ys.map tariff = ls.map tariff := by
    simp [ys,Function.comp_def,tariff,eight,margin]
  rw [hh]
  exact ((hl.map tariff).sum_le_sum (fun _ _ => Nat.zero_le _)).trans h.2.1


theorem script_for {ys : List (Atom L p x)} {k : ℕ} {l : ℕ} {v : x.V}
    (hk : atSite x w v = k) (hy : (ys.map Atom.j).Nodup)
    (he : ys.Perm (requests w n zs (some (trialKind b,k)))) :
    Script w n (zs.map Atom.j).toFinset (ev w k b v l ys) := by
  let s := some (trialKind b,k)
  have mem (y) (hm : y ∈ ys) : ∃ z ∈ zs, s = booked w n z.j ∧ backup w n z = y := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (he.subset hm)
    obtain ⟨hz,ht⟩ := List.mem_filter.mp hz
    exact ⟨z,hz,of_decide_eq_true ht,rfl⟩
  constructor
  · intro j
    rw [ev_loc _ _ hy]
    have hs : stamp w (ev w k b v l ys) = s := by simp [stamp,ev,hk,s]
    rw [hs]
    cases hp : pick ys j with
    | none =>
      have hn : ¬(j ∈ (zs.map Atom.j).toFinset ∧ s = booked w n j) := by
        rintro ⟨hj,ht⟩
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
        have hm := he.symm.subset (List.mem_map.mpr ⟨z,List.mem_filter.mpr
          ⟨hz,decide_eq_true ht⟩,rfl⟩)
        rw [(pick_iff hy z.j (backup w n z)).mpr ⟨backup_j _ _ _,hm⟩] at hp
        contradiction
      rw [instruction,if_neg hn]; rfl
    | some y =>
      obtain ⟨hj,hm⟩ := pick_some hp
      obtain ⟨z,hz,ht,rfl⟩ := mem _ hm
      rw [backup_j] at hj
      subst j
      rw [instruction,if_pos ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz),ht⟩]
      unfold backup
      split <;> rfl
  · constructor
    · intro j hm
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hm
      obtain ⟨hy',ho⟩ := List.mem_filter.mp hy'
      obtain ⟨z,hz,ht,rfl⟩ := mem _ hy'
      rw [backup_j]
      refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz),?_⟩
      change opening (backup w n z).mode = true at ho
      unfold backup at ho
      split at ho
      · contradiction
      · rename_i hn
        rw [booked,if_neg hn] at ht
        simpa only [stamp,ev,hk] using ht
    · exact ((List.filter_sublist (p := fun z : Atom L p x => opening z.mode)).map Atom.j).nodup hy

def Backed (w : Word d x.t) (n : ℕ) (P : Finset (Des L p x)) (a : Run.Event L p x) : Prop :=
  Script w n P a ∧ IsUnit (wt a) ∧
    ((a.writes.map Write.addr).map four).sum ≤ a.length

theorem covered_event (hd : 2 ≤ d) (hw : x.P.live w) (h₁ : AV1 w u D)
    (h : GoodBatch w n D zs) {k : Fin x.t} {v : x.V} {G : Label p x → D11.Context x}
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd) :
    ∃ a ∈ Run.offers Q L p x w ρ u k b v G, Backed w n (zs.map Atom.j).toFinset a ∧
      a.trial = b ∧ a.site = v ∧ a.Valid := by
  let i := D10.time k b
  let ys := requests w n zs (some (trialKind b,i))
  obtain ⟨hy,hcap,hval⟩ := fits_requests hw h (Reports.time_le x k b) b
  have he := frame_time hw hf
  by_cases hn : pick ys = fun _ => none
  · have hnil : ys = [] := by
      by_contra hn'
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hn'
      have := (pick_iff hy.1 z.j z).mpr ⟨rfl,hz⟩
      change pick ys z.j = some z at this
      rw [hn] at this
      contradiction
    have hs := script_for (b := b) (l := 0) (zs := zs) (n := n) he
      (ys := []) (by simp) (List.Perm.of_eq hnil.symm)
    refine ⟨idle L p x b v,List.mem_cons_self,⟨?_,?_,le_rfl⟩,rfl,rfl,by simp [Run.Event.Valid,idle]⟩
    · exact hs
    · simp [wt,idle,hb]
  obtain ⟨a,ts,ht,hpick,hc⟩ := encode_available hw h₁ hcap (pick_mem hy) hn
  have heq : ts.Perm ys := perm_of_pick ht hy hpick
  refine ⟨ev w i b v a.1.val ts,?_,⟨script_for he ht.1 heq,?_,?_⟩,rfl,rfl,?_⟩
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,mem_toList.mpr (mem_univ _),?_⟩)
    change _ ∈ choices Q w ρ u k b v G a
    rw [choices_of_encodes hd hw hf hb h₁ hc (fun _ hm => (ht.2 _ hm).1)]
    exact List.mem_singleton_self _
  · simp only [wt,ev,if_neg hb,batch,rd5i_setE1_C]
    apply IsUnit.map
    apply List.prod_isUnit
    intro c hc'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc'
    exact isUnit_iff_ne_zero.mpr (hval _ (heq.subset hz))
  · simp only [ev,List.map_map,Function.comp_def,wr_addr]
    have hl := congrArg List.length hc.1.2.2.2
    rw [List.length_ofFn,length_interleave,← hc.2.1,List.map_map] at hl
    rw [hl]
    apply le_trans _ (Nat.le_add_right _ _)
    apply List.sum_le_sum
    intro z hz
    exact aux_four (ht.2 _ hz).2 (hc.2.2 _ hz).2
  · simpa only [Run.Event.Valid,ev,List.map_map,Function.comp_def,wr_addr] using ht.1


theorem book_rows (hd : 2 ≤ d) (hw : x.P.live w) (h₁ : AV1 w u D)
    (h : GoodBatch w n D zs) {rs : List (List (Run.Event L p x))}
    (hrs : rs ⊆ rows Q L p x w ρ u)
    (hR : R ∈ D4.product (rs.filter isRcd)) :
    ∃ es ∈ D4.product rs, es.map (stamp w) = rs.map (slot w) ∧
      ∃ A, es.Perm (R ++ A) ∧ ∀ a ∈ A, Backed w n (zs.map Atom.j).toFinset a ∧
        trialKind a.trial ≠ .rcd ∧ AuxEvent L p x a ∧ a.Valid := by
  induction rs generalizing R with
  | nil =>
    rw [List.mem_singleton.mp hR]
    exact ⟨[],List.mem_singleton_self _,rfl,[],List.Perm.refl _,by simp⟩
  | cons row rs ih =>
    have hsub : rs ⊆ rows Q L p x w ρ u := fun _ hm => hrs (List.mem_cons_of_mem _ hm)
    obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u (hrs List.mem_cons_self)
    by_cases hb : trialKind b = .rcd
    · rw [List.filter_cons_of_pos (by rw [isRcd_offers]; simp [hb])] at hR
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hR
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      obtain ⟨es,hes,ht,A,hp,hA⟩ := ih hsub hr
      obtain ⟨h₁,h₂⟩ := offers_trial Q L p x w ρ u k b v G a ha
      exact ⟨a::es,List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hes,rfl⟩⟩,
        by rw [List.map_cons,List.map_cons,ht]; simp [stamp,h₁,h₂,slot,Run.offers],
        A,List.Perm.cons a hp,hA⟩
    · rw [List.filter_cons_of_neg (by rw [isRcd_offers]; simp [hb])] at hR
      obtain ⟨es,hes,ht,A,hp,hA⟩ := ih hsub hR
      obtain ⟨a,ha,hs,he,hv,hvalid⟩ := covered_event (Q := Q) (ρ := ρ) hd hw h₁ h hf hb
      have hk : trialKind a.trial ≠ .rcd := he.symm ▸ hb
      exact ⟨a::es,List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hes,rfl⟩⟩,
        by rw [List.map_cons,List.map_cons,ht]; simp [stamp,he,hv,slot,Run.offers],
        a::A,(List.Perm.cons a hp).trans List.perm_middle.symm,
        List.forall_mem_cons.mpr ⟨⟨hs,hk,offers_aux Q L p x w ρ u k b hb v G a ha,hvalid⟩,hA⟩⟩

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
