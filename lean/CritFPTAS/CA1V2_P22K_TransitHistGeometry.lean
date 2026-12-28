import CritFPTAS.CA1V2_P22K_TransitHistI
import CritFPTAS.CA1V2_P22K_TransitClock

/-! Local offsets, separation, and retiming of the valid support. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
    {q : D11.Record L p x} {σ : Equiv.Perm ℕ} {I J : CA2.Part d x.t}

abbrev lo (I : CA2.Part d t) := I.recd.base.first
abbrev hi (I : CA2.Part d t) := I.recd.base.last

section
variable (P : Pass L p x v w q σ) (hg : 2 ≤ L.block.g)
include P hg

private theorem window_geom (hI : I ∈ q.parts) :
    lo I ≤ hi I ∧ hi I ≤ x.t ∧ σ (hi I) ≤ x.t ∧
    σ (hi I) + lo I = σ (lo I) + hi I ∧
    (σ (lo I) = lo I ∨
      L.block.g < lo I ∧ L.block.g < σ (lo I) ∧
      hi I + L.block.g < x.t ∧ σ (hi I) + L.block.g < x.t) := by
  have hg1 : 1 ≤ L.block.g := by omega
  have h := wf4_of_records L p x hg1 P.record hI
  have ho : lo I ≤ hi I := h.2.2.1
  have ht : hi I ≤ x.t := h.last_le hg1
  have hw : ∀ i, lo I - (L.block.g+3) ≤ i → i ≤ min x.t (hi I + 2*L.block.g+1) →
      σ i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w (σ i) ∧ σ i + lo I = σ (lo I) + i :=
    fun i l r => ⟨(P.window hg1 hI l r).1,(P.window hg1 hI l r).2.1,
      (P.window hg1 hI l r).2.2.1⟩
  have ⟨hb,_,he⟩ := hw (hi I) (by omega) (by omega)
  refine ⟨ho,ht,hb,he,?_⟩
  by_cases heq : σ (lo I) = lo I
  · exact .inl heq
  right
  let a := lo I - (L.block.g+3)
  let b := min x.t (hi I + 2*L.block.g+1)
  have ⟨_,ha,he₁⟩ := hw a (le_refl _) (by unfold a; omega)
  have ⟨hb',hc,he₂⟩ := hw b (by unfold b; omega) (le_refl _)
  have hh := Dictionary.left_edge x w v ha
  have hh' := Dictionary.right_edge x w v hc
  have aa : a = lo I - (L.block.g+3) := rfl
  have bb : b = min x.t (hi I + 2*L.block.g+1) := rfl
  omega

private theorem window_chart (hI : I ∈ q.parts) :
    ∃ rev : Bool, ∃ k : ℕ, ∃ z : D2.Span,
      (lo I,hi I) = (if rev then spanShift k z else z) ∧
      (σ (lo I),σ (hi I)) = (if rev then z else spanShift k z) ∧
      turn rev (Chart L.block.g x.t k z) (permanents x.P v) (permanents x.P w) := by
  have hg1 : 1 ≤ L.block.g := by omega
  obtain ⟨ho,ht,hb,he,hroom⟩ := window_geom P hg hI
  have pins : ∀ i, lo I - (L.block.g+3) ≤ i → i ≤ min x.t (hi I + 2*L.block.g+1) →
      σ i + lo I = σ (lo I) + i ∧
      (i ∈ permanents x.P v ↔ σ i ∈ permanents x.P w) :=
    fun i l r => (P.window hg1 hI l r).2.2
  rcases le_total (lo I) (σ (lo I)) with h|h
  · let k := σ (lo I) - lo I
    refine ⟨false,k,(lo I,hi I),rfl,?_,?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, spanShift, Prod.mk.injEq]
      unfold k; omega
    change Chart L.block.g x.t k (lo I,hi I) _ _
    refine ⟨⟨ho,ht,hg,?_⟩,?_⟩
    · dsimp [k]; omega
    intro i l r
    dsimp at l r
    obtain ⟨e,pin⟩ := pins i (by omega) (by omega)
    rw [show i+k = σ i by unfold k; omega]
    exact pin
  · let k := lo I - σ (lo I)
    refine ⟨true,k,(σ (lo I),σ (hi I)),?_,rfl,?_⟩
    · simp only [↓reduceIte, spanShift, Prod.mk.injEq]
      unfold k; omega
    change Chart L.block.g x.t k (σ (lo I),σ (hi I)) _ _
    refine ⟨⟨by dsimp; omega,hb,hg,?_⟩,?_⟩
    · dsimp [k]; omega
    intro i l r
    dsimp at l r
    obtain ⟨e,pin⟩ := pins (i+k) (by unfold k; omega) (by unfold k; omega)
    rw [show σ (i+k) = i by unfold k at *; omega] at pin
    exact pin.symm

private theorem window_preimage (hI : I ∈ q.parts) {j : ℕ} (hj : j ≤ x.t)
    (hl : σ (lo I) ≤ j + L.block.g) (hr : j ≤ σ (hi I) + L.block.g) :
    ∃ i, σ i = j ∧ lo I ≤ i + L.block.g ∧ i ≤ hi I + L.block.g ∧
      i + σ (lo I) = j + lo I ∧
      (i ∈ permanents x.P v ↔ j ∈ permanents x.P w) := by
  have hg1 : 1 ≤ L.block.g := by omega
  obtain ⟨ho,ht,hb,he,hroom⟩ := window_geom P hg hI
  let i := j + lo I - σ (lo I)
  have hw : lo I - (L.block.g+3) ≤ i ∧ i ≤ min x.t (hi I + 2*L.block.g+1) := by
    unfold i; omega
  have hw' : σ i + lo I = σ (lo I) + i ∧
      (i ∈ permanents x.P v ↔ σ i ∈ permanents x.P w) :=
    (P.window hg1 hI hw.1 hw.2).2.2
  have him : i + σ (lo I) = j + lo I := by unfold i; omega
  have hx : σ i = j := by omega
  rw [hx] at hw'
  exact ⟨i,hx,by omega,by omega,him,hw'.2⟩

private theorem window_gap (hI : I ∈ q.parts) (hJ : J ∈ q.parts)
    (hij : hi I + L.block.g < lo J) :
    σ (hi I) + L.block.g < σ (lo J) ∨ σ (hi J) + L.block.g < σ (lo I) := by
  obtain ⟨ho,ht,hb,he,_⟩ := window_geom P hg hI
  obtain ⟨ho',ht',hb',he',_⟩ := window_geom P hg hJ
  by_contra! h
  rcases le_total (σ (lo I)) (σ (lo J)) with h'|h'
  · obtain ⟨i,ei,_,hi,_⟩ := window_preimage P hg hI (j := σ (lo J)) (by omega)
      (by omega) h.1
    have := σ.injective ei
    omega
  · obtain ⟨i,ei,_,hi,hi',_⟩ := window_preimage P hg hJ (j := σ (lo I)) (by omega)
      (by omega) h.2
    have := σ.injective ei
    omega

private theorem window_fin (I) (hI : I ∈ q.parts) (i : Fin x.t) (_l : lo I ≤ i.val)
    (r : i.val ≤ hi I) : σ (lo I) + i.val < x.t + lo I := by
  obtain ⟨_,_,_,_,hroom⟩ := window_geom P hg hI
  omega
end

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end

/-! Transport of a single wall slice. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut D4
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22 A22.Back
open private CX.View CX.View.mk CX.Tile.mk CX.View.tiles CX.View.words CX.View.cover CX.View.unique
  CX.Tile CX.Tile.obs CX.Tile.bounds CX.Tile.loc CX.Tile.sorted CX.Tile.done CX.Tile.link
  CX.Tile.fill CX.Tile.records CX.Tile.order CX.Seed CX.view_of_group CX.grouping
  from CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t k g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {a b : CA2.Replay d t} {P Q : Finset ℕ} {B : Block d}

def liftBlock (k : ℕ) (B : Block d) : Block d :=
  ⟨B.stretch.map (shW k), shI k B.terminal⟩

private theorem lift_work (k : ℕ) (B : Block d) :
    (liftBlock k B).work = B.work.map (shI k) := by
  simp [liftBlock,Block.work,Function.comp_def,shI]

private theorem lift_span (k : ℕ) (B : Block d) :
    (liftBlock k B).span = spanShift k B.span := by
  cases B with | mk ws u =>
    cases ws <;> simp [liftBlock,Block.span,spanShift]

private theorem lift_att (k : ℕ) (B : Block d) :
    attOf (liftBlock k B).terminal = (attOf B.terminal).map (shR k) := by
  rcases B with ⟨ws, u⟩
  cases u <;> rfl

private theorem inj_att (k : ℕ) : Function.Injective (shR (d := d) k) := by
  have hspan : Function.Injective (spanShift k) := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [spanShift]
  have hmap : Function.Injective (List.map (fun u : D2.Span => (u.1+k,u.2+k))) :=
    List.map_injective_iff.mpr hspan
  intro a b
  cases a; cases b
  simp only [shR,SC.Phi.Rec.mk.injEq,Nat.add_right_cancel_iff,hmap.eq_iff]
  exact id

private theorem pay (h : ItemMatch k a b) (n) : Paid b (n+k) ↔ Paid a n := by
  rw [h.2.1]; simp

private theorem seed (h : ItemMatch k a b) (n) :
    CX.Seed b (liftBlock k B) (n+k) ↔ CX.Seed a B n := by
  simp [CX.Seed,pay h,liftBlock]

private theorem term_iff (k : ℕ) (B : Block d) (i : ℕ) :
    i+k ∈ CX.onTerm (liftBlock k B) ↔ i ∈ CX.onTerm B := by
  simp [CX.onTerm,liftBlock]

private theorem term_pre {i : ℕ} (hi : i ∈ CX.onTerm (liftBlock k B)) :
    ∃ j ∈ CX.onTerm B, i = j+k := by
  simp only [CX.onTerm,liftBlock,mem_Icc,shI_lo,shI_hi] at hi
  exact ⟨i-k,mem_Icc.mpr (by omega),by omega⟩

private theorem move_next (h : ItemMatch k a b) (hc : Chart g t k B.span P Q)
    {u : WWord d} (hl : B.span.1 ≤ u.e) (ht : B.span.1 ≤ B.terminal.lo) (hi : B.terminal.lo ≤ B.terminal.hi) :
    CX.NextPin Q b (shW k u) (B.terminal.lo+k) ↔ CX.NextPin P a u B.terminal.lo := by
  have ht' : B.span.2 = B.terminal.hi := rfl
  have pin (i) (hi : B.span.1 ≤ i) (hb : i ≤ B.span.2) : Pin Q b (i+k) ↔ Pin P a i := by
    have := hc.room.bound
    rw [Pin,Pin,pay h,hc.pins i (by omega) (by omega)]
  by_cases h' : B.terminal.lo ≤ B.span.2
  · simp only [CX.NextPin, shW_e, Nat.add_lt_add_iff_right, pin _ ht h']
    refine and_congr_right fun he => and_congr_right fun hp => ⟨?_,?_⟩
    · intro hn i hi hi'
      by_cases hb : i ≤ B.span.2
      · have := hn (i+k) ((pin i (by omega) hb).mpr hi) (by omega)
        omega
      omega
    · intro hn i hi hi'
      by_cases hb : i ≤ B.span.2 + k
      · have e : i-k+k = i := by omega
        have := hn (i-k) ((pin (i-k) (by omega) (by omega)).mp (e.symm ▸ hi)) (by omega)
        omega
      omega
  · exact False.elim (by omega)

private theorem wall_tile (h : ItemMatch k a b) (hc : Chart g t k B.span P Q) :
    CX.Tile g P a B ↔ CX.Tile g Q b (liftBlock k B) := by
  have hobs : isOb (liftBlock k B).terminal = isOb B.terminal := by
    unfold liftBlock; cases B.terminal <;> rfl
  have hbounds : ((liftBlock k B).span.1 ≤ (liftBlock k B).terminal.lo ∧
      (liftBlock k B).terminal.lo ≤ (liftBlock k B).terminal.hi) ↔
      B.span.1 ≤ B.terminal.lo ∧ B.terminal.lo ≤ B.terminal.hi := by
    rw [lift_span]
    simp [liftBlock,spanShift]
  have hloc : (∀ v ∈ (liftBlock k B).stretch,
      (liftBlock k B).span.1 ≤ v.s ∧ v.s ≤ v.e ∧ v.e ≤ (liftBlock k B).span.2) ↔
      (∀ v ∈ B.stretch, B.span.1 ≤ v.s ∧ v.s ≤ v.e ∧ v.e ≤ B.span.2) := by
    simp only [lift_span,spanShift]
    simp [liftBlock]
  have hsort : (liftBlock k B).stretch.Pairwise (fun v u => v.s < u.s) ↔
      B.stretch.Pairwise (fun v u => v.s < u.s) := by
    simp [liftBlock,List.pairwise_map]
  have horder : (attOf (liftBlock k B).terminal).Pairwise (fun u v => u.s < v.s) ↔
      (attOf B.terminal).Pairwise (fun u v => u.s < v.s) := by
    rw [lift_att]; simp [List.pairwise_map]
  have hatt (r : SC.Phi.Rec d) :
      shR k r ∈ attached b.work ↔ r ∈ attached a.work := by
    rw [h.2.2]; simp [(inj_att k).eq_iff]
  have hcd (u : WWord d) :
      (∃ i, (shW k u).st = .CD i) ↔ ∃ i, u.st = .CD i := by
    rw [shW_st]; cases u.st <;> simp [shSt]
  constructor
  · intro t
    obtain ⟨lb,ub⟩ := CX.Tile.bounds t
    refine CX.Tile.mk (hobs.trans (CX.Tile.obs t)) (hbounds.mpr ⟨lb,ub⟩)
      (hloc.mpr (CX.Tile.loc t)) (hsort.mpr (CX.Tile.sorted t)) ?_ ?_ ?_ ?_
      (horder.mpr (CX.Tile.order t))
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact (hcd u).mpr (CX.Tile.done t _ hu)
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hl,he,_⟩ := CX.Tile.loc t _ hu
      change CX.NextPin Q b (shW k u) (shI k B.terminal).lo
      rw [shI_lo]
      exact (move_next h hc (hl.trans he) lb ub).mpr (CX.Tile.link t _ hu)
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := term_pre hm
      obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅⟩ := CX.Tile.fill t _ hn
      exact ⟨_,(term_iff k B i).mpr hi,_,(term_iff k B j).mpr hj,
        (seed h _).mpr h₁,(seed h _).mpr h₂,by omega,by omega,by omega⟩
    · intro r
      rw [lift_att]
      constructor
      · intro hr
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hu,hs,he,hi⟩ := (CX.Tile.records t _).mp hu
        exact ⟨(hatt _).mpr hu,by simp [liftBlock,hs,he,hi]⟩
      · rintro ⟨hr,hh⟩
        obtain ⟨u,hu,rfl⟩ := (h.2.2 _).mp hr
        exact List.mem_map.mpr ⟨u,(CX.Tile.records t _).mpr
          ⟨hu,by simpa [liftBlock] using hh⟩,rfl⟩
  · intro t
    obtain ⟨lb,ub⟩ := hbounds.mp (CX.Tile.bounds t)
    have loc := hloc.mp (CX.Tile.loc t)
    refine CX.Tile.mk (hobs.symm.trans (CX.Tile.obs t)) ⟨lb,ub⟩ loc
      (hsort.mp (CX.Tile.sorted t)) ?_ ?_ ?_ ?_ (horder.mp (CX.Tile.order t))
    · intro v hv
      exact (hcd v).mp (CX.Tile.done t _ (List.mem_map_of_mem hv))
    · intro v hv
      obtain ⟨hl,he,_⟩ := loc _ hv
      apply (move_next h hc (hl.trans he) lb ub).mp
      rw [← shI_lo k B.terminal]
      exact CX.Tile.link t _ (List.mem_map_of_mem hv)
    · intro n hn
      obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅⟩ := CX.Tile.fill t _ ((term_iff k B n).mpr hn)
      obtain ⟨i',hi',rfl⟩ := term_pre hi
      obtain ⟨j',hj',rfl⟩ := term_pre hj
      exact ⟨i',hi',j',hj',(seed h _).mp h₁,(seed h _).mp h₂,by omega,by omega,by omega⟩
    · intro r
      have e := CX.Tile.records t (shR k r)
      rw [lift_att,hatt] at e
      simpa [liftBlock,(inj_att k).eq_iff] using e

private theorem wall_view (h : ItemMatch k a b) (hc : Chart g t k B.span P Q) :
    CX.View g P a [B] ↔ CX.View g Q b [liftBlock k B] := by
  constructor
  · intro s
    have t := (wall_tile h hc).mp (CX.View.tiles s _ List.mem_cons_self)
    refine CX.View.mk (by simpa using t) (by simp) ?_ ?_
    · intro v
      rw [h.1]
      simp [liftBlock,CX.View.words s]
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := (h.2.1 _).mp hn
      obtain ⟨C,hC,hc⟩ := CX.View.cover s _ hi
      rw [List.mem_singleton.mp hC] at hc
      exact ⟨_,List.mem_cons_self,(term_iff k B i).mpr hc⟩
  · intro s
    have t := (wall_tile h hc).mpr (CX.View.tiles s _ List.mem_cons_self)
    refine CX.View.mk (by simpa using t) (by simp) ?_ ?_
    · intro v
      have e := CX.View.words s (shW k v)
      rw [h.1] at e
      simpa [liftBlock,(ReplayCx.shW_injective k).eq_iff] using e
    · intro n hn
      obtain ⟨C,hC,hc⟩ := CX.View.cover s _ ((pay h n).mpr hn)
      rw [List.mem_singleton.mp hC] at hc
      exact ⟨_,List.mem_cons_self,(term_iff k B n).mp hc⟩

private theorem block_preimage {z : D2.Span} (h : ItemMatch k a b)
    (hs : CX.View g Q b [B]) (he : B.span = spanShift k z) :
    ∃ A, liftBlock k A = B ∧ A.span = z := by
  have t := CX.View.tiles hs _ List.mem_cons_self
  have pre {α : Type} (f : α → α) (l : List α)
      (h : ∀ y ∈ l, ∃ x, f x = y) : ∃ l' : List α, l'.map f = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons y l ih =>
      obtain ⟨x,rfl⟩ := h _ List.mem_cons_self
      obtain ⟨l',rfl⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
      exact ⟨x::l',rfl⟩
  obtain ⟨ws,hw⟩ := pre (shW k) B.stretch (by
    intro y hy
    obtain ⟨x,_,e⟩ := (h.1 _).mp ((CX.View.words hs y).mpr ⟨_,List.mem_cons_self,hy⟩)
    exact ⟨x,e⟩)
  obtain ⟨rs,hr⟩ := pre (shR k) (attOf B.terminal) (by
    intro y hy
    obtain ⟨x,_,e⟩ := (h.2.2 _).mp ((CX.Tile.records t _).mp hy).1
    exact ⟨x,e⟩)
  let A : Block d := ⟨ws,.ob (B.terminal.lo-k) (B.terminal.hi-k) rs⟩
  have eq : liftBlock k A = B := by
    have hobs := CX.Tile.obs t
    have ⟨hlo,hhi⟩ := CX.Tile.bounds t
    have hle : k ≤ B.terminal.lo := by rw [he] at hlo; unfold spanShift at hlo; dsimp at hlo; omega
    have hle' : k ≤ B.terminal.hi := by omega
    suffices shI k A.terminal = B.terminal by
      change Block.mk (ws.map (shW k)) (shI k A.terminal) = B
      rw [hw,this]
    change Item.ob (B.terminal.lo-k+k) (B.terminal.hi-k+k) (rs.map (shR k)) = _
    rw [Nat.sub_add_cancel hle,Nat.sub_add_cancel hle',hr]
    cases h : B.terminal with
    | ob => rfl
    | wd => rw [h] at hobs; contradiction
  refine ⟨A,eq,?_⟩
  rw [← eq,lift_span] at he
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst he))
    (Nat.add_right_cancel (congrArg Prod.snd he))

private theorem view_group {b : CA2.Replay d x.t} (hb : Reachable L p x w b)
    (s : CX.View L.block.g (permanents x.P w) b [B]) :
    D4.kind B.terminal = .wall ∧ [B] ∈ D4.group L.block.g b b.work [] := by
  obtain ⟨ds,hd,hw⟩ := CX.grouping (g := L.block.g) (a := b) [] (.inr hb.good.last)
    (fun v hv => by
      obtain ⟨C,hm,hv'⟩ := (CX.View.words s v).mp hv
      exact CX.Tile.done (CX.View.tiles s _ hm) _ hv')
  have e := CX.View.unique (le_trans (by decide) hb.hg) s (CX.view_of_group hb hw hd)
  subst ds
  exact ⟨hw _ List.mem_cons_self,hd⟩

private theorem single_wall_group (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Gp L p x v [B]) (j : Path.Index d x.t) (hj : j ∈ Path.indices L p x (permanents x.P w))
    (rev : Bool) (k : ℕ) (z : D2.Span) (hB : B.span = if rev then spanShift k z else z)
    (hchart : turn rev (Chart L.block.g x.t k z) (permanents x.P v) (permanents x.P w))
    (hitem : turn rev (ItemMatch k) (runAt L p x v i.val) (runAt L p x w j))
    (hk : D4.kind B.terminal = .wall) :
    ∃ C : D4.Block d, C.span = (if rev then z else spanShift k z) ∧
      D4.kind C.terminal = .wall ∧ turn rev (fun xs ys => ys = xs.map (shI k)) B.work C.work ∧
      (let a := runAt L p x w j; [C] ∈ D4.group L.block.g a a.work []) := by
  have hv : Reachable L p x v (runAt L p x v i.val) := ⟨hd,hr,hg,_,Slice.final_mem i.property.1⟩
  have hw : Reachable L p x w (runAt L p x w j) := ⟨hd,hr,hg,_,Slice.final_mem hj⟩
  have s := CX.view_of_group hv (bs := [B]) (by simpa [OnlyWalls] using hk) i.property.2
  cases rev <;> simp only [turn,Bool.false_eq_true,↓reduceIte] at hB hchart hitem ⊢
  · subst z
    obtain ⟨hk',hg'⟩ := view_group hw ((wall_view hitem hchart).mp s)
    exact ⟨_,lift_span k B,hk',lift_work k B,hg'⟩
  · obtain ⟨A,he,ha⟩ := block_preimage hitem s hB
    generalize runAt L p x v i.val = a at hitem s
    rw [← he] at s
    rw [← ha] at hchart
    obtain ⟨hk',hg'⟩ := view_group hw ((wall_view hitem hchart).mpr s)
    exact ⟨A,ha,hk',by rw [← he,lift_work],hg'⟩

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end

/-! Merge retimed histories and establish injectivity of the resulting deck map. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
open private A22.Back.clear_placed from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t k g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {a b c : CA2.Replay d t} {P Q : Finset ℕ} {B C : D4.Block d}
  {σ : Equiv.Perm ℕ} {I : CA2.Part d t}

private theorem zero_step {s s' : CA2.Step} :
    StepShift 0 s s' ↔ s'.origin = s.origin ∧ D4.events s' = D4.events s ∧ s'.runs = s.runs := by
  have hz : entryShift 0 = id := by rfl
  constructor
  · intro h
    exact ⟨h.origin,h.events,by simpa [hz] using h.runs⟩
  · rintro ⟨e,f,g⟩
    exact ⟨e,f,by simpa [hz] using g⟩

private theorem compose_steps {l m n : List CA2.Step} (R S T : CA2.Step → CA2.Step → Prop)
    (a : List.Forall₂ R l m) (b : List.Forall₂ S m n)
    (h : ∀ s s' s'', R s s' → S s' s'' → T s s'') :
    List.Forall₂ T l n := by
  induction a generalizing n with
  | nil => cases b; exact .nil
  | cons h₁ _ ih =>
    cases b with
    | cons h₂ b => exact .cons (h _ _ _ h₁ h₂) (ih b)

private theorem ident_flip (h : Ident a b) : Ident b a := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1.symm,h2.symm,h3.symm,h4.symm,?_⟩
  generalize a.steps = l, b.steps = r at h5 ⊢
  induction h5 with
  | nil => exact .nil
  | cons u _ ih =>
    obtain ⟨e,f,g⟩ := zero_step.mp u
    exact .cons (zero_step.mpr ⟨e.symm,f.symm,g.symm⟩) ih

private theorem pre_shift (h : Ident a b) (hs : HistShift k b c) : HistShift k a c := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨hs.src.trans (by rw [h1]),hs.work.trans (by rw [h2]),hs.fixed.trans (by rw [h3]),
    hs.blockers.trans (by rw [h4]),compose_steps _ _ _ h5 hs.steps ?_⟩
  intro s u v f j
  obtain ⟨e₁,e₂,e₃⟩ := zero_step.mp f
  exact ⟨j.origin.trans (by rw [e₁]),j.events.trans e₂,j.runs.trans (by rw [e₃])⟩

private theorem post_shift (hs : HistShift k a b) (h : Ident b c) : HistShift k a c := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1.trans hs.src,h2.trans hs.work,h3.trans hs.fixed,h4.trans hs.blockers,
    compose_steps _ _ _ hs.steps h5 ?_⟩
  intro s u v j f
  obtain ⟨e₁,e₂,e₃⟩ := zero_step.mp f
  exact ⟨e₁.trans j.origin,e₂.trans j.events,e₃.trans j.runs⟩

private theorem post_hist (hs : Hist σ I a) (h : Ident a b) : Hist σ I b := by
  rcases hs with ⟨k,e,s⟩ | ⟨k,e,s⟩
  · exact .inl ⟨k,e,post_shift s h⟩
  · exact .inr ⟨k,e,pre_shift (ident_flip h) s⟩

private theorem merge_perm (B : D4.Block d) (bs : List (D4.Block d)) :
    (B :: bs).Perm (mergeBlocks [B] bs) := by
  induction bs with
  | nil => simp
  | cons C cs ih =>
    rw [mergeBlocks]
    split
    · simp
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ih)

private theorem move_pieces {us : List (Part d x.t)} {bs : List (D4.Block d)}
    {i j : Path.Index d x.t}
    (h : List.Forall₂ (Hist σ) us (bs.map (piece L p x v i)))
    (e : ∀ B ∈ bs, Ident (piece L p x v i B) (piece L p x v j B)) :
    List.Forall₂ (Hist σ) us (bs.map (piece L p x v j)) := by
  induction bs generalizing us with
  | nil => exact h
  | cons B bs ih =>
    rw [List.map_cons] at h ⊢
    cases h with
    | cons h₁ h₂ =>
      exact .cons (post_hist h₁ (e _ List.mem_cons_self))
        (ih h₂ (fun C hc => e _ (List.mem_cons_of_mem _ hc)))

def SingleHist (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ) (q : D11.Record L p x), Pass L p x v w q σ →
  ∀ i, (i,q.parts) ∈ Occurrence.placed L p x v → ∀ I ∈ q.parts,
  ∃ C : D4.Block d, ∃ j : Gp L p x w [C],
      C.span = (σ (lo I),σ (hi I)) ∧ ClearFree L x w [C] ∧ Hist σ I (piece L p x w j.val C)

private theorem assemble (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (empty : Gp L p x w [])
    (join : ∀ (bs cs : List (D4.Block d)) (i : Gp L p x w bs) (j : Gp L p x w cs),
      Separated L bs cs → ClearFree L x w bs → ClearFree L x w cs →
      ∃ u : Gp L p x w (mergeBlocks bs cs),
        (∀ B ∈ bs, Ident (piece L p x w i.val B) (piece L p x w u.val B)) ∧
        (∀ B ∈ cs, Ident (piece L p x w j.val B) (piece L p x w u.val B)))
    (sg : SingleHist L p x)
    {q : D11.Record L p x} (P : Pass L p x v w q σ) {i : Path.Index d x.t}
    (hi : (i,q.parts) ∈ Occurrence.placed L p x v)
    (us : List (Part d x.t)) (hu : us ⊆ q.parts)
    (hp : us.Pairwise (fun I J => Run.hi I + L.block.g < lo J)) :
    ∃ bs cs : List (D4.Block d), ∃ j : Gp L p x w bs,
      cs.Perm bs ∧ ClearFree L x w bs ∧
      (∀ B ∈ bs, ∃ I ∈ us, B.span = (σ (lo I),σ (Run.hi I))) ∧
      List.Forall₂ (Hist σ) us (cs.map (piece L p x w j.val)) := by
  induction us with
  | nil =>
    exact ⟨[],[],empty,.refl _,by simp [ClearFree],by simp,.nil⟩
  | cons I us ih =>
    have hI : I ∈ q.parts := hu List.mem_cons_self
    have ht : us ⊆ q.parts := fun _ hm => hu (List.mem_cons_of_mem _ hm)
    obtain ⟨hp,htail⟩ := List.pairwise_cons.mp hp
    obtain ⟨bs,cs,j,hperm,hclear,hspan,hpair⟩ := ih ht htail
    obtain ⟨B,ib,hB,hfree,hh⟩ := sg v w σ q P i hi I hI
    obtain ⟨hb₁,hb₂⟩ := pairwise_of_grouped hd L p x hr hg w ib
    obtain ⟨hj₁,hj₂⟩ := pairwise_of_grouped hd L p x hr hg w j
    have esp : ∀ A ∈ [B], ∀ C ∈ bs, A.span.2 + L.block.g < C.span.1 ∨
        C.span.2 + L.block.g < A.span.1 := by
      intro A hA C hC
      obtain ⟨J,hJ,e⟩ := hspan _ hC
      rw [List.mem_singleton.mp hA,hB,e]
      exact window_gap P hg hI (ht hJ) (hp _ hJ)

    have sep : Separated L [B] bs := by
      refine ⟨mergeBlocks_pairwise _ _ _ hb₁ hj₁ hb₂ hj₂ esp,?_,?_⟩
      · intro C hC
        exact ((mergeBlocks_mem_iff [B] bs C).mp hC).elim (hb₂ C) (hj₂ C)
      · intro C hC hC'
        have := hj₂ C hC'
        rcases esp _ hC _ hC' with h|h <;> omega
    obtain ⟨u,heu,he⟩ := join [B] bs ib j sep hfree hclear
    refine ⟨mergeBlocks [B] bs, B::cs,u,(List.Perm.cons B hperm).trans (merge_perm B bs),?_,?_,?_⟩
    · intro C hC
      exact ((mergeBlocks_mem_iff [B] bs C).mp hC).elim (hfree C) (hclear C)
    · intro C hC
      rcases (mergeBlocks_mem_iff [B] bs C).mp hC with h|h
      · rw [List.mem_singleton.mp h]
        exact ⟨_,List.mem_cons_self,hB⟩
      obtain ⟨J,hJ,e⟩ := hspan C h
      exact ⟨_,List.mem_cons_of_mem _ hJ,e⟩
    · exact .cons (post_hist hh (heu _ List.mem_cons_self))
        (move_pieces hpair (fun C hC => he _ (hperm.mem_iff.mp hC)))

section
variable (hd : 2 ≤ d) (quad : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd quad ε h)
variable {v w : Word d x.t}

private theorem some_deck (hx : OK (L₀).K ε p x)
    (join : JoinTwo hd quad ε h p x) (sg : SingleHist L₀ p x)
    {q : D11.Record L₀ p x} (P : Pass L₀ p x v w q σ) {i : Path.Index d x.t}
    (hi : (i,q.parts) ∈ Occurrence.placed L₀ p x v) :
    ∃ z : Deck d x.t, grouped L₀ p x w z ∧
      ∃ hs, List.Perm hs z.2 ∧ List.Forall₂ (Hist σ) q.parts hs := by
  have hp : q.parts.Pairwise (fun I J => Run.hi I + (L₀).block.g < lo J) :=
    (placed_parts_sorted hd quad ε h p x v hx ⟨(i,q.parts),hi⟩).1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨u⟩ := empty_grouped_unique hd quad ε h p x hx w P.liveW
  obtain ⟨bs,cs,j,hperm,_,_,hpair⟩ := assemble hd hx.1 hg u.default (join hx w P.liveW) sg P hi
    q.parts (List.Subset.refl _) hp
  exact ⟨(j.val,bs.map (piece L₀ p x w j.val)), ⟨j.property.1,bs,j.property.2,rfl⟩,
    cs.map (piece L₀ p x w j.val),hperm.map (piece L₀ p x w j.val),hpair⟩
end

def Accurate (us : List (Part d t)) := ∀ I ∈ us, lo I = (Transport.span I.hist).1

private theorem accurate {i : Path.Index d x.t} {us : List (Part d x.t)}
    (hi : (i,us) ∈ Occurrence.placed L p x v) : Accurate us := by
  obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (Occurrence.placed_mem L p x v).mp hi
  obtain ⟨bs,_,hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hidx hsp
  intro I hI
  obtain ⟨B,_,he,_,_,hh⟩ := forall2_mem_left (forall2_shape_of_layout hlay hcomp) hI
  rw [hh,Transport.span_restrict]
  exact he

private theorem copy_shift {us vs : List (Part d t)} {hs : List (CA2.Replay d t)}
    (hu : Accurate us) (hv : Accurate vs) (he : us.map Part.hist = vs.map Part.hist)
    (hh : List.Forall₂ (Hist σ) us hs) : List.Forall₂ (Hist σ) vs hs := by
  induction hh generalizing vs with
  | nil =>
    have : vs = [] := List.map_eq_nil_iff.mp he.symm
    subst vs
    exact .nil
  | @cons I b us hs hI _ ih =>
    cases vs with
    | nil => simp at he
    | cons J vs =>
      obtain ⟨eq,he'⟩ := List.cons.inj he
      have e : I.recd.base.first = J.recd.base.first :=
        (hu I List.mem_cons_self).trans ((congrArg (fun z => (Transport.span z).1) eq).trans
          (hv J List.mem_cons_self).symm)
      refine .cons ?_ (ih (fun _ ha => hu _ (List.mem_cons_of_mem _ ha))
        (fun _ ha => hv _ (List.mem_cons_of_mem _ ha)) he')
      unfold Hist at hI
      rw [e,eq] at hI
      exact hI

section
variable (hd : 2 ≤ d) (quad : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd quad ε h)

private theorem histories_of_single (re : Recover hd quad ε h p x)
    (join : JoinTwo hd quad ε h p x) (sg : OK (L₀).K ε p x → SingleHist L₀ p x) :
    Histories hd quad ε h p x := by
  classical
  intro hx v w σ
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  let Has (z : Deck d x.t) (q : D11.Record L₀ p x) :=
    Pass L₀ p x v w q σ ∧ (z.1,q.parts) ∈ Occurrence.placed L₀ p x v ∧
      z.2 = q.parts.map Part.hist
  have aux : ∀ z : Deck d x.t, ∃ y : Deck d x.t,
      ∀ q, Has z q → grouped L₀ p x w y ∧
        ∃ hs, List.Perm hs y.2 ∧ List.Forall₂ (Hist σ) q.parts hs := by
    intro z
    by_cases e : ∃ q, Has z q
    · obtain ⟨q,P,hi,hz⟩ := e
      obtain ⟨y,hy,hs,hperm,hpair⟩ := some_deck hd quad ε h p x hx join (sg hx) P hi
      refine ⟨y,?_⟩
      rintro r ⟨_,hj,hz'⟩
      exact ⟨hy,hs,hperm,copy_shift (accurate hi) (accurate hj) (hz.symm.trans hz') hpair⟩
    exact ⟨z,fun q hq => (e ⟨q,hq⟩).elim⟩
  choose T hT using aux
  let Image (y z : Deck d x.t) := T z = y ∧ ∃ q, Has z q
  let U (y : Deck d x.t) : Deck d x.t :=
    if e : ∃ z, Image y z then e.choose else y
  refine ⟨T,U,?_⟩
  intro q P i hi
  let z := (i,q.parts.map Part.hist)
  have hz : Has z q := ⟨P,hi,rfl⟩
  refine ⟨?_,hT z q hz⟩
  have e : ∃ y, Image (T z) y := ⟨z,rfl,q,hz⟩
  change U (T z) = z
  unfold U
  rw [dif_pos e]
  obtain ⟨he,r,Pr,hj,he'⟩ := e.choose_spec
  obtain ⟨_,us,hu,hpu⟩ := hT e.choose r ⟨Pr,hj,he'⟩
  obtain ⟨_,vs,hv,hpv⟩ := hT z q hz
  rw [he] at hu
  have hrec := re hx v P.liveV σ _ _ _ _ hj hi (window_fin Pr hg)
    (window_fin P hg) us vs (hu.trans hv.symm) hpu hpv
  rw [← he'] at hrec
  exact hrec

end
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
open private A22.Back.clear_placed from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t k g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {B C : D4.Block d} {σ : Equiv.Perm ℕ}

def RestrictSpec (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ {v w : Word d x.t} {B C : D4.Block d} {k : ℕ}
    (i : Gp L p x v [B]) (j : Gp L p x w [C]),
    C.span = spanShift k B.span →
    Chart L.block.g x.t k B.span (permanents x.P v) (permanents x.P w) →
    Bench L.block.g p.R k B.span
      (CA1V2J.start L p x (permanents x.P v) i.val.1.src)
      (CA1V2J.start L p x (permanents x.P w) j.val.1.src) →
    C.work = B.work.map (shI k) →
    List.Forall₂ (StepShift k) (runAt L p x v i.val).steps (runAt L p x w j.val).steps →
    HistShift k (piece L p x v i.val B) (piece L p x w j.val C)

def FreeSpec (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ {v w : Word d x.t} {B : D4.Block d}
    (i : Gp L p x v [B]) (j : Path.Index d x.t),
    j ∈ Path.indices L p x (permanents x.P w) → ∀ (rev : Bool) (k : ℕ) (z : D2.Span),
    B.span = (if rev then spanShift k z else z) →
    turn rev (Chart L.block.g x.t k z) (permanents x.P v) (permanents x.P w) →
    turn rev (ItemMatch k) (runAt L p x v i.val) (runAt L p x w j) →
    ClearFree L x v [B] → D4.kind B.terminal ≠ .wall →
    ∃ C : D4.Block d, C.span = (if rev then z else spanShift k z) ∧
      D4.kind C.terminal ≠ .wall ∧ turn rev (fun xs ys => ys = xs.map (shI k)) B.work C.work ∧
      (let a := runAt L p x w j; [C] ∈ D4.group L.block.g a a.work [])

section
variable (hd : 2 ≤ d) (quad : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd quad ε h)

private theorem transport_one (hset : Setup hd quad ε h p x) (hsim : Simulate hd quad ε h p x)
    (hx : OK (L₀).K ε p x) (hshift : RestrictSpec L₀ p x) (hfree : FreeSpec L₀ p x)
    {v w : Word d x.t} (hv : x.P.live v) (hw : x.P.live w)
    {I : Part d x.t} {i : Gp L₀ p x v [B]} (hc : ClearFree L₀ x v [B])
    (hi : Ident I.hist (piece L₀ p x v i.val B)) (hf : lo I = B.span.1)
    (rev : Bool) (k : ℕ) (z : D2.Span) (he : B.span = if rev then spanShift k z else z)
    (he' : (σ (lo I), σ (Run.hi I)) = if rev then z else spanShift k z)
    (hchart : turn rev (Chart (L₀).block.g x.t k z) (permanents x.P v) (permanents x.P w)) :
    ∃ C : D4.Block d, ∃ j : Gp L₀ p x w [C],
      C.span = (σ (lo I),σ (Run.hi I)) ∧
      (D4.kind C.terminal = .wall ↔ D4.kind B.terminal = .wall) ∧
      Hist σ I (piece L₀ p x w j.val C) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨r,hv',hb⟩ := hset hx v w hv hw B i rev k z he hchart
  obtain ⟨j,hj,rfl,hitem,hstep⟩ := hsim hx v w hv hw B i rev k z he hchart r hv' hb

  have block : ∃ C : D4.Block d, C.span = (if rev then z else spanShift k z) ∧
      (D4.kind C.terminal = .wall ↔ D4.kind B.terminal = .wall) ∧
      turn rev (fun xs ys => ys = xs.map (shI k)) B.work C.work ∧
      (let a := runAt L₀ p x w j; [C] ∈ D4.group (L₀).block.g a a.work []) := by
    by_cases hk : D4.kind B.terminal = .wall
    · obtain ⟨C,hC,hK,hw,hG⟩ := single_wall_group hd hx.1 hg i j hj rev k z he hchart hitem hk
      exact ⟨C,hC,iff_of_true hK hk,hw,hG⟩
    obtain ⟨C,hC,hK,hw,hG⟩ := hfree i j hj rev k z he hchart hitem hc hk
    exact ⟨C,hC,iff_of_false hK hk,hw,hG⟩
  obtain ⟨C,hC,hwall,hwork,hmem⟩ := block
  let j' : Gp L₀ p x w [C] := ⟨j,hj,hmem⟩
  refine ⟨C,j',hC.trans he'.symm,hwall,?_⟩
  cases rev <;> simp only [turn,Bool.false_eq_true,↓reduceIte] at he he' hC hstep hwork hchart hb
  · rw [← he] at hC he' hchart hb
    have hl := hshift i j' hC hchart hb hwork hstep
    exact .inl ⟨k,(congrArg Prod.fst he').trans (congrArg (· + k) hf.symm),pre_shift hi hl⟩
  · rw [← hC] at he he' hchart hb
    have hl := hshift j' i he hchart hb hwork hstep
    exact .inr ⟨k,hf.trans ((congrArg Prod.fst he).trans
      (congrArg (· + k) (congrArg Prod.fst he').symm)),post_shift hl (ident_flip hi)⟩

private theorem singleton (hset : Setup hd quad ε h p x) (hsim : Simulate hd quad ε h p x)
    (project : ProjectOne hd quad ε h p x)
    (hx : OK (L₀).K ε p x) (hshift : RestrictSpec L₀ p x) (hfree : FreeSpec L₀ p x) :
    SingleHist L₀ p x := by
  intro v w σ q P i hi I hI
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (Occurrence.placed_mem L₀ p x v).mp hi
  obtain ⟨bs,hbs,hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x v) hidx hsp
  let gi : Gp L₀ p x v bs := ⟨i,hidx,hbs⟩
  obtain ⟨B,hB,hf,hl,_,hh⟩ := forall2_mem_left (forall2_shape_of_layout hlay hcomp) hI
  have hsp : (lo I,Run.hi I) = B.span := Prod.ext hf hl
  have hc : ClearFree L₀ x v [B] := by
    intro C hC
    rw [List.mem_singleton.mp hC]
    exact A22.Back.clear_placed hg hlay hcomp B hB
  obtain ⟨ib,he⟩ := project hx v P.liveV bs gi B hB
  have hiden : Ident I.hist (piece L₀ p x v ib.val B) := by rw [hh]; exact he
  obtain ⟨rev,k,z,hz,hw,hchart⟩ := window_chart P hg hI
  obtain ⟨C,j,hC,hwall,htrans⟩ := transport_one hd quad ε h p x hset hsim hx hshift hfree
    P.liveV P.liveW (i := ib) hc hiden hf rev k z (hsp.symm.trans hz) hw hchart
  refine ⟨C,j,hC,?_,htrans⟩
  intro D hD
  rw [List.mem_singleton.mp hD]
  intro hn n hn'
  rw [hC]
  change n + (L₀).block.g < σ (lo I) ∨ σ (Run.hi I) + (L₀).block.g < n
  by_contra! hh'
  obtain ⟨m,_,hm,hm',_,hmw⟩ := window_preimage P hg hI (P3.perm_bound x w n hn') hh'.1 hh'.2
  have hf' : lo I = B.span.1 := hf
  have hl' : Run.hi I = B.span.2 := hl
  have := hc B List.mem_cons_self (mt hwall.mpr hn) m (hmw.mpr hn')
  omega

theorem histories_of_parts
    (re : Recover hd quad ε h p x) (join : JoinTwo hd quad ε h p x)
    (project : ProjectOne hd quad ε h p x)
    (hs : Setup hd quad ε h p x) (sim : Simulate hd quad ε h p x)
    (shift : 1 ≤ p.R → 2 ≤ (L₀).block.g → RestrictSpec L₀ p x)
    (free : 1 ≤ p.R → 2 ≤ (L₀).block.g → FreeSpec L₀ p x) :
    Histories hd quad ε h p x := by
  apply histories_of_single hd quad ε h p x re join
  intro hx
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact singleton hd quad ε h p x hs sim project hx (shift hx.1 hg) (free hx.1 hg)

#print axioms histories_of_parts

end
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
