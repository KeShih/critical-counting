import CritFPTAS.CA1V2_P22K_Rows_cx_Transfer

/-! # P22K. A written descriptor has one consuming record and an observed center -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open D11 (atSite)
open scoped Classical

variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {n : ℕ}

def Observed (w : Word d x.t) (n : ℕ) (a : Probe x.V) : Prop :=
  atSite x w a.center ≤ n ∧ D6.vertex x w (atSite x w a.center) = a.center

theorem observed (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    {v : Word d x.t} (hn : n ≤ x.t) {s : Code d} (hs : D11.pieces s = [s])
    {r : D11.Record L p x} (hm : r ∈ D11.matching L p x v (Reports.snap x w n hn s) s)
    {a : Probe x.V} {b : Bool} (ha : (a,b) ∈ D11.demands L p x v r) :
    Observed w n a := by
  obtain ⟨hr',hm'⟩ := List.mem_filter.mp hm
  obtain ⟨i,hi,hc,hsub⟩ := Dictionary.demand_band L p x v hr hg r hr' a b ha
  have hmem : a.center ∈ D11.required L p x v r.parts r.neg :=
    hsub (mem_image.mpr ⟨i,mem_Icc.mpr ⟨Nat.sub_le _ _,le_min hi (Nat.le_add_right _ _)⟩,hc.symm⟩)
  rw [← (of_decide_eq_true hm').2.2.1] at hmem
  obtain ⟨y,hy,he⟩ := mem_image.mp hmem
  have hy' := Reports.seen_sub x w hw n hn s s (by rw [hs]; simp) hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy'
  change D6.vertex x w j = a.center at he
  have hj' := mem_range.mp hj
  unfold Observed
  rw [← he,atSite_vertex x w hw ⟨j,by omega⟩]
  exact ⟨Nat.le_of_lt_succ hj',rfl⟩

/-- Projection conditions that compose by concatenation. -/
structure Valid (w : Word d x.t) (n : ℕ) (ws : List (Write (Des L p x)))
    (t : Trace.Term L p x) : Prop where
  ids : ((ws.map Write.addr).map Trace.fullId).Sublist t.ids
  full : t.full.Sublist (ws.map Write.addr)
  write : ∀ z ∈ ws, ∃ (a : Probe x.V) (e : Early), a ∈ D11.probes L p x ∧
    D11.desc L p x a = some z.addr ∧ Observed w n a ∧ e ≠ .opened ∧
    z = .early z.addr e .empty
  pos : ∀ j ∈ t.full, ∃ a ∈ D11.probes L p x, D11.desc L p x a = some j ∧ a.full = true

theorem valid_nil {t : Trace.Term L p x} (ht : t.full = []) :
    Valid (L := L) (p := p) w n [] t := by
  constructor <;> simp [ht]

theorem Valid.join {ws ys : List (Write (Des L p x))} {s t : Trace.Term L p x}
    (hs : Valid w n ws s) (ht : Valid w n ys t) :
    Valid w n (ws ++ ys) (s.join t) := by
  constructor
  · rw [List.map_append,List.map_append]
    exact hs.ids.append ht.ids
  · rw [List.map_append]
    exact hs.full.append ht.full
  · intro z hz
    exact (List.mem_append.mp hz).elim (hs.write z) (ht.write z)
  · intro j hj
    exact (List.mem_append.mp hj).elim (hs.pos j) (ht.pos j)

theorem valid_demand {v : Word d x.t} {a : Probe x.V} (ha : a ∈ D11.probes L p x)
    (ho : Observed w n a) {b : Bool} {s : Trace.Step L p x}
    (hs : s ∈ Trace.demand L p x v a b) {t : Trace.Term L p x} (ht : t ∈ s.e) :
    Valid w n s.writes t := by
  obtain ⟨j,hj,hs⟩ := List.mem_flatMap.mp hs
  have hd : D11.desc L p x a = some j := by simpa using hj
  have hv (e : Early) (he : e ≠ .opened) {t : Trace.Term L p x}
      (h₁ : t.ids = [Trace.fullId j]) (h₂ : t.full = [] ∨ t.full = [j] ∧ a.full = true) :
      Valid w n [.early j e .empty] t := by
    constructor
    · rw [h₁]; exact List.Sublist.refl _
    · rcases h₂ with h|⟨h,_⟩ <;> simp [h,Write.addr]
    · intro z hz
      rw [List.mem_singleton.mp hz]
      exact ⟨a,e,ha,hd,ho,he,rfl⟩
    · intro k hk
      rcases h₂ with h|⟨h,hf⟩
      · simp [h] at hk
      rw [h] at hk
      exact ⟨a,ha,(List.mem_singleton.mp hk).symm ▸ hd,hf⟩
  rcases List.mem_cons.mp hs with rfl|hs
  · apply hv .empty (by decide) <;> cases hf : a.full <;> cases b <;>
      simp [hf,Trace.times,Trace.pureTerm,Trace.Term.join] at ht <;>
      (first | subst t | rcases ht with rfl|rfl) <;> simp [Trace.fullId]
  rcases List.mem_cons.mp hs with rfl|hs
  · apply hv .frozen (by decide) <;> cases hf : a.full <;> cases b <;>
      simp [hf,Trace.times,Trace.pureTerm,Trace.Term.join] at ht <;>
      subst t <;> simp [Trace.fullId]
  rw [List.mem_singleton.mp hs] at ht ⊢
  apply hv .flag (by decide) <;> cases hf : a.full <;> cases b <;>
    simp [hf,Trace.times,Trace.pureTerm,Trace.Term.join] at ht <;>
    subst t <;> simp [Trace.fullId]

theorem valid_combine {rs : List (List (Trace.Step L p x))} {ss}
    (hs : ss ∈ D4.product rs)
    (h : ∀ r ∈ rs, ∀ s ∈ r, ∀ t ∈ s.e, Valid w n s.writes t)
    {y : Trace.Term L p x} (hy : y ∈ (Trace.combine ss).e) :
    Valid w n (Trace.combine ss).writes y := by
  induction rs generalizing ss y with
  | nil =>
    rw [List.mem_singleton.mp hs] at hy ⊢
    rw [List.mem_singleton.mp hy]
    exact valid_nil rfl
  | cons r rs ih =>
    obtain ⟨s,h₁,hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨ss,h₂,rfl⟩ := List.mem_map.mp hm
    change y ∈ Trace.times s.e (Trace.combine ss).e at hy
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hy
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp hm
    exact (h _ List.mem_cons_self s h₁ _ ht).join (ih h₂
      (fun r' hr' => h _ (List.mem_cons_of_mem _ hr')) ht')

theorem valid_record (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    {y : Run.Event L p x} (hy : y ∈ R) :
    Valid w (atSite x w y.site) y.writes y.term := by
  obtain ⟨r,hr₀,ha⟩ := mem_product_mem hR y hy
  obtain ⟨hrs,hk⟩ := List.mem_filter.mp hr₀
  obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u hrs
  have hb : trialKind b = .rcd := by rw [isRcd_offers] at hk; simpa using hk
  rcases List.mem_cons.mp ha with rfl | ha
  · exact valid_nil rfl
  obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  dsimp only
  rw [frame_time hw hf]
  rw [Dictionary.select_record_eq L p x Q (by omega) _ u _ b hb,
    (Reports.frame_report p x w hw k b hf l).2] at hs
  split at hs
  · rename_i hsel
    simp only [Trace.lookup] at hs
    split at hs
    · contradiction
    · rename_i v' rs he
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨v'',hv'',heq⟩ := List.mem_map.mp hm
      obtain ⟨hv₁,hv₂⟩ := Prod.mk.inj heq
      subst v' rs
      have hv : x.P.live v'' := (mem_filter.mp (mem_toList.mp hv'')).2
      obtain ⟨r,hm,hr'⟩ := List.mem_flatMap.mp hs
      obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp hr'
      obtain ⟨es,hes,rfl⟩ := List.mem_map.mp he₀
      obtain ⟨y,hy₀,hz⟩ := List.mem_flatMap.mp ht
      obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hz
      have hv₀ := value_full Q v'' u (D11.byKey x w ρ k) r y hy₀
      refine (valid_nil hv₀).join (valid_combine hes ?_ hz')
      intro q hq s hs t ht
      obtain ⟨⟨a,b⟩,hmem,rfl⟩ := List.mem_map.mp hq
      exact valid_demand (demand_probe L p x v'' hv r (List.mem_filter.mp hm).1 hmem).1
        (observed hr hg hw _ hsel.2.2 hm hmem) hs ht
  · contradiction
