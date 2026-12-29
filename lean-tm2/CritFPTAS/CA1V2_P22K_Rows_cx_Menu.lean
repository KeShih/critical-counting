import CritFPTAS.CA1V2_P22K_Rows_cx_Availability

/-! # P22K. The single-piece menu on an actual trial -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {n : ℕ} {b : Trial} {z z' : Atom L p x} {s t : Code d}

def Atom.val (w : Word d x.t) (n : ℕ) (z : Atom L p x) :=
  auxVal z.a (D6.vertex x w n) (D6.vertex x w z.i) (Remote.chain x w z.i z.a.width) z.mode

def Atom.step (w : Word d x.t) (n : ℕ) (z : Atom L p x) : Trace.Step L p x :=
  ⟨[D11.auxWrite L p x z.j z.mode],
    [Trace.remote L p x z.a z.j (D6.vertex x w n) (D6.vertex x w z.i)
      (Remote.chain x w z.i z.a.width) z.mode]⟩

theorem mode_inj {m m' : Mode} {q : ReqKind} (h : m ∈ D11.modes q)
    (h' : m' ∈ D11.modes q) (he : D11.modeBits m = D11.modeBits m') : m = m' := by
  cases q <;> cases m <;> cases m' <;> simp_all [D11.modes,D11.modeBits]

theorem atom_inj (hw : x.P.live w) (hn : n ≤ x.t) (h : z.allowed w n b)
    (h' : z'.allowed w n b) (hc : z.code w n = some t) (hc' : z'.code w n = some t) :
    z = z' := by
  unfold Atom.code D11.auxCode at hc hc'
  obtain ⟨_,he,hp,_⟩ := Dictionary.frame_eq p x hc hc'
  have hi := Reports.simple x w hw z.i z'.i (by have := h.2.2.2.1; omega)
    (by have := h'.2.2.2.1; omega) (Finset.singleton_inj.mp he)
  have hname := List.mem_singleton.mp (hp.subset List.mem_cons_self)
  have ha := spelling_injective L p x h.2.1 h'.2.1 (Prod.mk.inj hname).1
    (Prod.mk.inj (Prod.mk.inj hname).2).2
  have hj : z.j = z'.j := Option.some.inj
    (h.2.2.1.symm.trans ((congrArg (D11.desc L p x) ha).trans h'.2.2.1))
  obtain ⟨_,_,h₁,_⟩ := Contour.frame_header p x _ hc
  obtain ⟨_,_,h₂,_⟩ := Contour.frame_header p x _ hc'
  have hem := (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).2
  have hnil (l : List x.V) : l.flatMap (fun _ => ([] : D5.Bits)) = [] := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.nil_append]
  have hm := mode_inj h.1 h'.1 (by simpa only [hnil,List.append_nil] using hem)
  cases z; cases z'; congr

theorem flat_one {α β : Type} {l : List α} {f : α → List β} {a : α} (hn : l.Nodup)
    (ha : a ∈ l) (only : ∀ y ∈ l, ∀ z ∈ f y, y = a) : l.flatMap f = f a := by
  have zero (ys : List α) (hy : ys ⊆ l) (hh : a ∉ ys) : ys.flatMap f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨y,hym,hz⟩ := List.mem_flatMap.mp hz
    exact hh ((only y (hy hym) z hz) ▸ hym)

  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [zero _ (List.subset_cons_of_subset _ (List.Subset.refl _)) (List.nodup_cons.mp hn).1,
        List.append_nil]
    · have hne : y ≠ a := fun e => (List.nodup_cons.mp hn).1 (e.symm ▸ ha)
      have hy : f y = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu =>
        hne (only _ List.mem_cons_self u hu)
      rw [hy,List.nil_append]
      exact ih (List.nodup_cons.mp hn).2 ha (fun z hz => only z (List.mem_cons_of_mem _ hz))
        (fun ys hys => zero ys (List.subset_cons_of_subset _ hys))

theorem aux_origin (hd : 2 ≤ d) (hw : x.P.live w) (hn : n ≤ x.t)
    (ht : t ∈ D11.pieces s) {m : Mode} (hm : m ∈ D11.modes (trialKind b)) {a : Probe x.V}
    (ha : a ∈ D11.probes L p x) {y : x.V} (hy : y ∈ D11.sources x a (D6.vertex x w n) m)
    {e : Trace.Step L p x} (he : Trace.auxStep L p x (Reports.snap x w n hn s) t m a y = some e) :
    ∃ z : Atom L p x, z.allowed w n b ∧ z.code w n = some t ∧
      z.mode = m ∧ z.a = a ∧ D6.vertex x w z.i = y ∧ z.step w n = e := by
  obtain ⟨j,i,hj,hi,rfl,hc,rfl⟩ := (Remote.auxiliary_iff x w a L p hd hw n hn s t ht m y e).mp he
  exact ⟨⟨j,a,m,i⟩,⟨hm,ha,hj,hi,hy⟩,hc,rfl,rfl,rfl,rfl⟩

theorem aux_menu (hd : 2 ≤ d) (hw : x.P.live w) (hn : n ≤ x.t)
    (ht : t ∈ D11.pieces s) (hz : z.allowed w n b) (hc : z.code w n = some t) :
    Trace.auxiliaries L p x (Reports.snap x w n hn s) b t = [z.step w n] := by
  let g := Reports.snap x w n hn s
  have only {m : Mode} (hm : m ∈ D11.modes (trialKind b)) {a : Probe x.V}
      (ha : a ∈ D11.probes L p x) {y : x.V} (hy : y ∈ D11.sources x a g.site m)
      {e} (he : Trace.auxStep L p x g t m a y = some e) :
      z.mode = m ∧ z.a = a ∧ D6.vertex x w z.i = y ∧ z.step w n = e := by
    obtain ⟨z',hz',hc',h⟩ := aux_origin hd hw hn ht hm ha hy he
    rw [atom_inj hw hn hz hz' hc hc']
    exact h
  have hnd : (D11.modes (trialKind b)).Nodup := by cases trialKind b <;> decide
  unfold Trace.auxiliaries
  rw [flat_one hnd hz.1]
  · rw [flat_one (nodup_toList _) (mem_toList.mpr hz.2.1)]
    · rw [List.filterMap_eq_flatMap_toList]
      have hs : D6.vertex x w z.i ∈ (D11.sources x z.a
          (Reports.snap x w n hn s).site z.mode).toList := mem_toList.mpr hz.2.2.2.2
      rw [flat_one (nodup_toList _) hs]
      · have he := (Remote.auxiliary_iff x w z.a L p hd hw n hn s t ht z.mode
          (D6.vertex x w z.i) (z.step w n)).mpr
          ⟨z.j,z.i,hz.2.2.1,hz.2.2.2.1,rfl,hc,rfl⟩
        simp [he]
      · intro y hy e he
        exact (only hz.1 hz.2.1 (mem_toList.mp hy) (Option.mem_toList.mp he)).2.2.1.symm
    · intro a ha e he
      obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp he
      exact (only hz.1 (mem_toList.mp ha) (mem_toList.mp hy) he).2.1.symm
  · intro m hm e he
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp he
    exact (only hm (mem_toList.mp ha) (mem_toList.mp hy) he).1.symm


variable {Q : Quadrature d m} {u : Trace.Base L p x} {k : Fin x.t} {v : x.V}
  {ρ : Fin x.t → Fin m} {G : Label p x → D11.Context x} {D : Finset (Des L p x)}

theorem menu_eq (hq : trialKind b ≠ .rcd) (f : D11.Priorities x m) (g : D11.Context x) :
    Trace.menu Q L p x u f g b = Trace.auxiliaries L p x g b := by
  funext c
  unfold Trace.menu
  cases e : trialKind b <;> first | rfl | exact (hq e).elim

theorem product_one {α β : Type} (l : List α) (f : α → β) :
    D4.product (l.map fun i => [f i]) = [l.map f] := by
  induction l <;> simp_all [D4.product]

theorem prod_origin {α β γ : Type} {l : List α} {f : α → List β}
    {g : γ → β} {P : γ → Prop} {c : γ → α}
    (h : ∀ i ∈ l, ∀ y ∈ f i, ∃ z, P z ∧ c z = i ∧ g z = y)
    {ys} (hy : ys ∈ D4.product (l.map f)) :
    ∃ zs : List γ, (∀ z ∈ zs, P z) ∧ zs.map c = l ∧ zs.map g = ys := by
  induction l generalizing ys with
  | nil => exact ⟨[],by simp, rfl,(List.mem_singleton.mp hy).symm⟩
  | cons a l ih =>
    obtain ⟨y,hy₁,hys₁⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hys₁
    obtain ⟨z,hz,rfl,rfl⟩ := h a List.mem_cons_self y hy₁
    obtain ⟨zs,hp,rfl,rfl⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) hys
    exact ⟨z::zs,List.forall_mem_cons.mpr ⟨hz,hp⟩,rfl,rfl⟩

def Atom.word (w : Word d x.t) (n : ℕ) (z : Atom L p x) := (z.code w n).getD []

def Atom.wr (z : Atom L p x) := D11.auxWrite L p x z.j z.mode

@[simp] theorem wr_addr (z : Atom L p x) : z.wr.addr = z.j := by
  unfold Atom.wr
  cases z.mode <;> rfl

def batch (w : Word d x.t) (n : ℕ) (zs : List (Atom L p x)) : Trace.Term L p x :=
  { opens := (zs.filter fun z => opening z.mode).map Atom.j
    pol := MvPolynomial.C (zs.map (Atom.val w n)).prod }

theorem combine_atoms (zs : List (Atom L p x)) :
    Trace.combine (zs.map (Atom.step w n)) = ⟨zs.map Atom.wr,[batch w n zs]⟩ := by
  induction zs with
  | nil => simp [Trace.combine,Trace.prodExpr,Trace.pureTerm,batch]
  | cons z zs ih =>
    change (⟨[z.wr] ++ (Trace.combine _).writes,
      Trace.times (z.step w n).e (Trace.combine _).e⟩ : Trace.Step L p x) = _
    rw [ih]
    cases z with
    | mk j a m i =>
      cases m <;> simp [Atom.step,Trace.times,batch,Trace.remote,Trace.Term.join,Atom.val,
        auxVal,opening,map_mul]

def ev (w : Word d x.t) (n : ℕ) (b : Trial) (v : x.V) (l : ℕ) (zs : List (Atom L p x)) :
    Run.Event L p x :=
  ⟨b,v,(p.B : ℂ)⁻¹,l,zs.map Atom.wr,batch w n zs⟩

def choices (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)
    (k : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → D11.Context x)
    (a : Label p x) : List (Run.Event L p x) :=
  (Trace.select Q L p x u (D11.byKey x w ρ k) (G a) b (List.ofFn a.2)).flatMap
    (Run.expand b v (p.B : ℂ)⁻¹ a.1.val)

def Encodes (w : Word d x.t) (n : ℕ) (b : Trial) (s : Code d) (zs : List (Atom L p x)) :=
  D11.canonical s ∧ zs.map (Atom.word w n) = D11.pieces s ∧
    ∀ z ∈ zs, z.allowed w n b ∧ z.code w n = some (z.word w n)


variable {a : Label p x}

theorem encodes_of_mem (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    {e} (he : e ∈ choices Q w ρ u k b v G a) :
    ∃ zs : List (Atom L p x), Encodes w (D10.time k b) b (List.ofFn a.2) zs ∧
      e = ev w (D10.time k b) b v a.1.val zs := by
  classical
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
  rw [Trace.select,(Reports.frame_report p x w hw k b hf a).2] at hr
  split at hr
  · rename_i h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hr
    rw [menu_eq hb] at hy
    obtain ⟨zs,hz,hp,rfl⟩ := prod_origin (c := Atom.word w (D10.time k b))
      (g := Atom.step w (D10.time k b) (L := L) (p := p))
      (P := fun z => z.allowed w (D10.time k b) b ∧ z.code w (D10.time k b) = some (z.word w (D10.time k b)))
      (by
        intro t ht y hy
        obtain ⟨m,hm,hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨a',ha,hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨i,hi,hy⟩ := List.mem_filterMap.mp hy
        obtain ⟨z,hz,hc,_,_,_,he⟩ := aux_origin hd hw (Reports.time_le x k b) ht hm
          (mem_toList.mp ha) (mem_toList.mp hi) hy
        exact ⟨z,⟨hz,by simp [Atom.word,hc]⟩,by simp [Atom.word,hc],he⟩) hy
    rw [combine_atoms] at he
    exact ⟨zs,⟨h.2.1,hp,hz⟩,List.mem_singleton.mp he⟩
  · simp at hr

theorem choices_of_encodes (hd : 2 ≤ d) (hw : x.P.live w)
    (hf : P22.frame p x w k b = some (v,G)) (hb : trialKind b ≠ .rcd)
    (hav : AV1 w u D) {zs : List (Atom L p x)}
    (hen : Encodes w (D10.time k b) b (List.ofFn a.2) zs)
    (hD : ∀ z ∈ zs, z.j ∈ D) :
    choices Q w ρ u k b v G a = [ev w (D10.time k b) b v a.1.val zs] := by
  classical
  let n := D10.time k b
  let s := List.ofFn a.2
  let g := Reports.snap x w n (Reports.time_le x k b) s
  have hsucc (t : Code d) (ht : t ∈ D11.pieces s) : D11.success L p x u.fixed g b t = true := by
    unfold D11.success
    rw [Reports.view_eq x w hw k b _ s t ht]
    rw [← hen.2.1] at ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨t,hc,_,_,_,ht⟩ := hav k b z (hD z hz) (hen.2.2 z hz).1
    rwa [← Option.some.inj (hc.symm.trans (hen.2.2 z hz).2)]
  have hhit : D11.hit L p x u.fixed g b s = true := by
    have ht : firstPiece s ∈ D11.pieces s := SC.Words.Succ.firstPiece_mem_splitOn s
    have hne : firstPiece s ≠ [] := fun e => hen.1.2.1 (e ▸ ht)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨by simp [hne],hsucc _ ht⟩,List.all_eq_true.mpr fun t ht => by simp [hsucc t ht]⟩
  have hmenu :
      (D11.pieces s).map (Trace.menu Q L p x u (D11.byKey x w ρ k) g b) =
        zs.map (fun z => [z.step w n]) := by
    rw [menu_eq hb,← hen.2.1,List.map_map]
    apply List.map_congr_left
    intro z hz
    exact aux_menu hd hw _ (show z.word w n ∈ D11.pieces s from
      hen.2.1 ▸ List.mem_map_of_mem (f := Atom.word w n) hz)
      (hen.2.2 z hz).1 (hen.2.2 z hz).2
  rw [choices,Trace.select,(Reports.frame_report p x w hw k b hf a).2,
    if_pos ⟨hhit,hen.1,fun h => (hb h).elim⟩,hmenu,product_one,List.map_singleton,combine_atoms]
  rfl

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
