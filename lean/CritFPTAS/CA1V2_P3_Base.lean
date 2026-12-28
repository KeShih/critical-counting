import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Setup
import CritFPTAS.CA1V2_P3_Pairs

/-! # P3. Pairing the enumerated initial sources with their multiplicities -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3
variable {d m t g a b R : ℕ} {C : Cut} {r : Recipe d t} {Pi : Finset ℕ}

theorem all_outside (hn : ¬ C.proper g t) (hp : ∀ i ∈ Pi, i ≤ t)
    (h : C.accepts g a (seed g R Pi r)) :
    ∀ z ∈ (seed g R Pi r).work, z.lo ≤ z.hi ∧ C.away g z.lo z.hi := by
  have h₀ := blocked h hp 0 (mem_insert_self ..)
  have ht := blocked h hp t (mem_insert_of_mem (mem_insert_self ..))
  intro x hx
  change x ∈ (spans g t (support R r.src ∪ blockers t Pi)).map
    (item R r.src (blockers t Pi)) at hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have ho := (mem_spans.mp hz).ord
  have hh := (mem_spans.mp hz).le
  have ha : C.away g z.1 z.2 := by
    rcases span_fit h hz with he|he
    · exact he
    · unfold proper at hn
      unfold away at h₀ ht
      omega
  unfold item
  split <;> exact ⟨ho,ha⟩

theorem accepts_outside (hn : ¬ C.proper g t) (hp : ∀ i ∈ Pi, i ≤ t)
    (h : C.accepts g a (seed g R Pi r)) : C.accepts g b (seed g R Pi r) :=
  ⟨fun z hz => Or.inl (all_outside hn hp h z hz).2,h.2⟩

theorem unchanged (hn : ¬ C.proper g t) (hp : ∀ i ∈ Pi, i ≤ t)
    (h : C.accepts g a (seed g R Pi r)) (Q : Quadrature d m) (e : Draw d m t) :
    C.Related (initial Q e (seed g R Pi r)) (initial Q e (seed g R Pi r)) := by
  have out := all_outside hn hp h
  refine ⟨?_,rfl,?_⟩
  · symm
    change (seed g R Pi r).work.map C.move = (seed g R Pi r).work
    exact (List.map_congr_left (g := id) (fun z hz => outside_move (out z hz).1 (out z hz).2)).trans
      (List.map_id _)
  · intro v hv σ
    have ho : v.s ≤ v.e ∧ C.away g v.s v.e := out (.wd v) hv
    unfold away at ho
    rw [offset,if_neg (by omega),shW_zero]
    rfl

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

abbrev first (r : Recipe d x.t) := seed L.block.g p.R (permanents x.P w) r

theorem layer_zero : layer L p x w 0 = (Recipe.all d x.t).map (first L p x w) := by
  change (sources d x.t).map (start L p x (permanents x.P w)) = _
  rw [← Recipe.all_map,List.map_map]
  rfl

theorem first_link {r s : Recipe d x.t} (hs : s.src.sign = r.src.sign)
    (hd : s.src.degree p.R = r.src.degree p.R) (hc : s.cen = r.cen)
    (he : C.Related (initial Q (draw w ρ) (first L p x w r))
      (initial Q (draw w ρ) (first L p x w s))) :
    C.Link Q L p x w ρ (first L p x w r) (first L p x w s) := by
  refine ⟨hs,hd,hc,?_⟩
  intro l l' hl hl'
  change some (initial Q (draw w ρ) (first L p x w r)) = some l at hl
  change some (initial Q (draw w ρ) (first L p x w s)) = some l' at hl'
  rw [← Option.some.inj hl,← Option.some.inj hl']
  exact he

theorem base_of_related (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : ∀ (M : C.Motion L.block.g x.t 0 1) (r : Recipe d x.t),
      Recipe.Ready C L.block.g p.R 0 r →
      (∀ i ∈ blockers x.t (permanents x.P w), C.away L.block.g i i) →
      C.Related (initial Q (draw w ρ) (first L p x w r))
        (initial Q (draw w ρ) (first L p x w (M.change r)))) :
    C.Balanced Q L p x w ρ 0 := by
  classical
  intro F G hf hg' he
  rw [layer_zero,List.map_map,List.map_map]
  let f := first L p x w
  let A (k : ℕ) (r : Recipe d x.t) := C.accepts L.block.g k (f r)
  have mem (r) (h : r ∈ Recipe.all d x.t) : f r ∈ layer L p x w 0 := by
    rw [layer_zero]; exact List.mem_map.mpr ⟨r,h,rfl⟩
  by_cases hproper : C.proper L.block.g x.t
  case neg =>
    congr 1
    apply List.map_congr_left
    intro r h
    have hm := mem r h
    change F (f r) = G (f r)
    by_cases hn : A 0 r
    · exact he _ hm _ hm hn (accepts_outside hproper (perm_bound x w) hn)
        (first_link (r := r) (s := r) Q L p x w ρ rfl rfl rfl (unchanged hproper (perm_bound x w) hn Q (draw w ρ)))
    · have h₁ : F (f r) = 0 := Classical.byContradiction fun hc => hn (hf _ hm hc)
      have h₂ : G (f r) = 0 := Classical.byContradiction fun hc =>
        hn (accepts_outside hproper (perm_bound x w) (hg' _ hm hc))
      rw [h₁,h₂]
  let S (k : ℕ) := (Recipe.all d x.t).toFinset.filter (A k)
  have cut (k : ℕ) (H : Replay d x.t → ℂ)
      (hh : ∀ a ∈ layer L p x w 0, H a ≠ 0 → C.accepts L.block.g k a) :
      ((Recipe.all d x.t).map (H ∘ f)).sum = ∑ r ∈ S k, H (f r) := by
    rw [← List.sum_toFinset _ (Recipe.nd d x.t)]
    exact (sum_subset (filter_subset _ _) (fun r hi hn => Classical.byContradiction fun hn' =>
      hn (mem_filter.mpr ⟨hi,hh _ (mem r (List.mem_toFinset.mp hi)) hn'⟩))).symm
  rw [cut 0 F hf,cut 1 G hg']
  have spec (k r) : r ∈ S k ↔ r ∈ Recipe.all d x.t ∧ C.accepts L.block.g k (f r) := by
    simp only [S,A,mem_filter,List.mem_toFinset]
  have send {a b} (M : C.Motion L.block.g x.t a b) (r) (h : r ∈ S a) :
      M.change r ∈ S b := by
    obtain ⟨hm,ha⟩ := (spec _ _).mp h
    have h' := ready_of_accepts ha (Recipe.mem_all.mp hm)
    exact (spec _ _).mpr ⟨Recipe.mem_all.mpr (M.valid h'),
      M.rev.accepts_of_ready (M.ready h' hr) (blocked ha (perm_bound x w))⟩
  let M := Motion.up hproper hg
  refine sum_bij (fun r _ => M.change r) (send M) ?_ ?_ ?_
  · intro i _ j _ hij
    simpa using congrArg M.rev.change hij
  · intro j hj
    exact ⟨_,send M.rev _ hj,M.rev.undo j⟩
  · intro i hi
    obtain ⟨hm,ha⟩ := (spec _ _).mp hi
    obtain ⟨hm',hb⟩ := (spec _ _).mp (send M i hi)
    have h' := ready_of_accepts ha (Recipe.mem_all.mp hm)
    exact he _ (mem i hm) _ (mem _ hm') ha hb (first_link Q L p x w ρ (M.sign i) (M.degree h' hr)
      rfl (hs M i h' (blocked ha (perm_bound x w))))

end CritFPTAS.CA1V2J.P3.Cut
end
