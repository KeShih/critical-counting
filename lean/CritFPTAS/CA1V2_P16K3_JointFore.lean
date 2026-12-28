import CritFPTAS.CA1V2_P16K3_JointOrdered
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! One forecast row is determined by a correction label or a change radius.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 ReqLayout P7K.S1
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Slots
variable {L : Plan d} {x : Instc d} {w : Word d x.t} {wd i : ℕ}
    {name : Option (TieName d)} {s : Fin d} {q : Inc d}

def foreLabel (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) (T : CTerm) (ρ : ℕ) : Inc d :=
  annotate wd name {(vacant i s .fore) with term := T, rho := ρ}

theorem bucket_channels (hq : q ∈ bucket (atSlot L x w wd i name s)) :
    q.1.ch = .fore ∨ q.1.ch = .mat ∨ demand q.1 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  have he : (offered y).1.ch = y.1.ch := by
    simp only [offered,plain,eraseMatrix,ReqLayout.scal,D4.eraseRow]
    split_ifs <;> rfl
  have hn := (P7K.S2w.atSlot_facts hy).2.2
  rw [show demand (offered y).1 = demand y.1 by simp only [demand,he],he]
  cases hc : y.1.ch <;> simp [demand,hc] at hn ⊢

theorem raw_fore {r : RowD} (hr : r ∈ terms L x w s name.isNone 0 (vacant i s .fore)) :
    annotate wd name r = foreLabel wd i name s r.term r.rho ∧
      (r.term ≠ .z4 → r.rho = 0) := by
  unfold terms at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨rfl,fun _ => rfl⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · contradiction
      · rw [List.mem_singleton.mp hr]
        exact ⟨rfl,fun _ => rfl⟩
    · obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨rfl,fun _ => rfl⟩
      · rw [List.mem_singleton.mp hr]
        exact ⟨rfl,fun _ => rfl⟩
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,fun hn => (hn rfl).elim⟩

theorem bucket_fore (hq : q ∈ bucket (atSlot L x w wd i name s)) (hf : q.1.ch = .fore) :
    q = foreLabel wd i name s q.1.term q.1.rho ∧ (q.1.term ≠ .z4 → q.1.rho = 0) ∧
      q ∈ atSlot L x w wd i name s := by
  have hn {r : RowD} (hr : r ∈ outputs x w i s) : r.ch ≠ .fore := by
    obtain ⟨a,_,hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun h => by cases h
    obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun h => by cases h
    obtain ⟨⟨e,l⟩,_,he⟩ := List.mem_filterMap.mp hr
    dsimp only at he
    split at he
    · contradiction
    · cases he
      exact fun h => by cases h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  have hyc : y.1.ch = .fore := by
    have : (offered y).1.ch = y.1.ch := by
      simp only [offered,plain,eraseMatrix,ReqLayout.scal,D4.eraseRow]
      split_ifs <;> rfl
    exact this.symm.trans hf
  obtain ⟨l,hl,r,hr,rfl⟩ := mem_atSlot hy
  change r.ch = .fore at hyc
  have he : offered (annotate wd name r) = annotate wd name r := by
    simp [offered,plain,eraseMatrix,ReqLayout.scal,D4.eraseRow,D4.eraseOut,annotate,demand,hyc]
  rw [he]
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
  have hca := (ch_of_mem_terms hr).symm.trans hyc
  obtain ⟨alt,rfl,hc⟩ := mem_alternatives ha
  change l.ch = .fore at hca
  rcases List.mem_cons.mp hl with rfl | hl
  · rcases hc with rfl | ⟨_,hh,_⟩
    · have hh := raw_fore (wd := wd) (name := name) hr
      exact ⟨hh.1,hh.2,hy⟩
    · contradiction
  · exact (hn hl hca).elim
end Slots

theorem fore_slot_sum (L : Plan d) (x : Instc d) (w : Word d x.t)
    (wd i : ℕ) (name : Option (TieName d)) (s : Fin d)
    (W : Inc d → ℝ) (f : CTerm → ℝ) (g : ℕ → ℝ) {K Z : ℝ}
    (hf : ∀ T : Finset CTerm, ∑ t ∈ T, f t ≤ K)
    (hg : ∀ N : Finset ℕ, ∑ j ∈ N, g j ≤ Z)
    (hp : ∀ q ∈ bucket (atSlot L x w wd i name s), q.1.ch = .fore →
      W q ≤ if q.1.term = .z4 then g q.1.rho else f q.1.term) :
    (∑ q ∈ (bucket (atSlot L x w wd i name s)).filter (fun q => q.1.ch = .fore), W q)
    ≤ Z + K := by
  let B := (bucket (atSlot L x w wd i name s)).filter (fun q => q.1.ch = .fore)
  let M := fun q : Inc d => q.1.term = .z4
  have spec (q : Inc d) (hq : q ∈ B) :=
    bucket_fore (mem_filter.mp hq).1 (mem_filter.mp hq).2
  rw [← sum_filter_add_sum_filter_not B M]
  refine add_le_add ?_ ?_
  · have hi : Set.InjOn (fun q : Inc d => q.1.rho) ((B.filter M : Finset _) : Set _) := by
      intro a ha b hb he
      obtain ⟨ha,h1⟩ := mem_filter.mp ha
      obtain ⟨hb,h2⟩ := mem_filter.mp hb
      have ht : a.1.term = b.1.term := Eq.trans h1 (Eq.symm h2)
      exact (spec a ha).1.trans ((congrArg₂ (foreLabel wd i name s) ht he).trans (spec b hb).1.symm)
    refine le_trans ?_ (hg ((B.filter M).image (fun q => q.1.rho)))
    rw [sum_image hi]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hz⟩ := mem_filter.mp hq
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    exact (hp q hq hf).trans_eq (if_pos hz)
  · have hi : Set.InjOn (fun q : Inc d => q.1.term) ((B.filter (fun q => ¬M q) : Finset _) : Set _) := by
      intro a ha b hb he
      obtain ⟨ha,h1⟩ := mem_filter.mp ha
      obtain ⟨hb,h2⟩ := mem_filter.mp hb
      exact (spec a ha).1.trans ((congrArg₂ (foreLabel wd i name s) he
        (((spec a ha).2.1 h1).trans ((spec b hb).2.1 h2).symm)).trans (spec b hb).1.symm)
    refine le_trans ?_ (hf ((B.filter (fun q => ¬M q)).image (fun q => q.1.term)))
    rw [sum_image hi]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hz⟩ := mem_filter.mp hq
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    exact (hp q hq hf).trans_eq (if_neg hz)

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
