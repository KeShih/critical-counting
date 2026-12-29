import FPTASBoth.CIT.Instance
import FPTASBoth.CIT.Core
import FPTASBoth.CIT.Cuts

/-! Combine the true law product, two ordered centre lists, whitening
matrices and the actual sample and rounding counts for one core. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT
namespace CoreProgram

noncomputable def rows (p : Problem.Raw) (last : Bool) (a : List Center) :=
  if last then [Centers.root p] else a

noncomputable def gammaTable (d : ℕ) (p : Problem.Raw) (q : Params) (t : ℕ)
    (last : Bool) (k : Keys.Key) (mass : ℚ) (M : ℕ) (a b : List Center) :=
  (rows p last a).map fun u => b.map fun v =>
    gamma d p q.1 q.2.2.1 q.2.1 M t last k u v mass

variable {d n : ℕ}

theorem gammaTable_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (T : PublicTable (Fin n) d)
    (S : KEnum.SuppEnum T) (q : Par) (h : ℕ) (cu : Array (CutD (Fin n) d)) (t : ℕ)
    (k : TKey (Fin n) d) :
    let last := decide (t+1 = h)
    let a := cutAt P cu (t+1)
    let b := cutAt P cu t
    let wa := if last then 1 else wNorm a
    let M := q.MA3 ((citKs P S t).length : ℚ) wa (wNorm b)
    gammaTable d (Problem.pack P) (params q) t last (Keys.packKey k) (lawProd T t k) M
      (a.cs.map center) (b.cs.map center) = gammaMat P T S q h cu t k := by
  intro last a b wa M
  have hM : 0 < M := Nat.succ_pos _
  have ha : rows (Problem.pack P) last (a.cs.map center) =
      (if last then [rootRec P] else a.cs).map center := by
    cases last <;> rfl
  rw [gammaTable,ha]
  change _ = (if last then [rootRec P] else a.cs).map fun u => b.cs.map fun v =>
    gamT P T q.θ q.B q.J M t last k u v
  simp only [List.map_map,Function.comp_def,params,gamma_eq hd P T q.θ q.B q.J M t hM]

theorem gammaTable_poly (d : ℕ) {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw}
    {q : X → Params} {t M : X → ℕ} {last : X → Bool} {k : X → Keys.Key}
    {mass : X → ℚ} {a b : X → List Center}
    (hp : ComputableInPolyTime p e Problem.encRaw) (hq : ComputableInPolyTime q e encParams)
    (ht : ComputableInPolyTime t e encUnary) (hl : ComputableInPolyTime last e encBool)
    (hk : ComputableInPolyTime k e Keys.encKey) (hm : ComputableInPolyTime mass e encRat)
    (hM : ComputableInPolyTime M e encUnary)
    (ha : ComputableInPolyTime a e (encList encCenter))
    (hb : ComputableInPolyTime b e (encList encCenter)) :
    ComputableInPolyTime (fun x => gammaTable d (p x) (q x) (t x) (last x) (k x) (mass x)
      (M x) (a x) (b x)) e LA.encMat := by
  have hr := ComputableInPolyTime.ite hl
    ((cons encCenter).comp ((Centers.root_poly.comp hp).prod (const []))) ha
  have hx := ComputableInPolyTime.fst e encCenter
  have hu := ComputableInPolyTime.snd e encCenter
  have hw := ComputableInPolyTime.fst (encProd e encCenter) encCenter
  have hv := ComputableInPolyTime.snd (encProd e encCenter) encCenter
  have H := hx.comp hw
  let g (x : X) (u v : Center) :=
    gamma d (p x) (q x).1 (q x).2.2.1 (q x).2.1 (M x) (t x) (last x) (k x) u v (mass x)
  have hγ := gamma_poly d (hp.comp H) (hq.fst'.comp H) (hq.snd'.snd'.fst'.comp H)
    (hq.snd'.fst'.comp H) (hM.comp H) (ht.comp H) (hl.comp H) (hk.comp H)
    (hu.comp hw) hv (hm.comp H)
  have hrow := mapWithInput (f := fun (z : X × Center) v => g z.1 z.2 v) (hb.comp hx) hγ
  have htab := mapWithInput (f := fun x u => (b x).map (g x u)) hr hrow
  exact htab
end CoreProgram

variable {d : ℕ} {E A : Type} {e : A ↪ List Bool} {σ : E → A}
  {n h r t : E → ℕ} {η : E → ℚ}

theorem core_realize (hd : 1 ≤ d) (p : Prec)
    (P : ∀ x, DirectedProblem (Fin (n x)) d) (T : ∀ x, PublicTable (Fin (n x)) d)
    (S : ∀ x, KEnum.SuppEnum (T x)) (k : ∀ x, TKey (Fin (n x)) d)
    (hg : Realize e σ Problem.encRaw (fun x => Problem.pack (P x)))
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (ht : Realize e σ encUnary t)
    (hr : Realize e σ encUnary r)
    (hcount : Realize e σ encUnary (fun x => (citKs (P x) (S x) (t x)).length))
    (hk : Realize e σ Keys.encKey (fun x => Keys.packKey (k x)))
    (hlaw : Realize e σ encRat (fun x => lawProd (T x) (t x) (k x))) :
    Realize e σ LA.encMat (fun x =>
      let q := mkPar p (n x) (h x) (η x)
      LA.mat (coreOf (P x) (T x) (S x) q (h x) (citCuts (P x) q (h x)) (r x) (t x) (k x))) := by
  have hn : Realize e σ encUnary n := by
    simpa only [Problem.size_eq] using hg.post Problem.sizePoly
  have hq := mkPar_realize p hn hh hx
  have hi : Realize e σ encUnary (fun x => t x + 1) := by
    obtain ⟨_,hu,he⟩ := ht
    exact ⟨_,unary_add' hu (const 1),fun x => congrArg (· + 1) (he x)⟩
  have hl : Realize e σ encBool (fun x => decide (t x + 1 = h x)) :=
    (hi.pair hh).post ((ComputableInPolyTime.fst encUnary encUnary).decide_eq'
      (ComputableInPolyTime.snd encUnary encUnary))
  have ha := cutAt_realize hd p P hg hh hx hi
  have hb := cutAt_realize hd p P hg hh hx ht
  have hW := ComputableInPolyTime.snd (encList encCenter) LA.encMat
  have hM := coreMA3_realize (t := t) p P hn hh hx hcount hl (ha.post hW) (hb.post hW)
  have hN := Nr_realize p hn hh hx hcount hr
  obtain ⟨_,hgp,eg⟩ := hg
  obtain ⟨_,hqp,eqp⟩ := hq
  obtain ⟨_,htp,et⟩ := ht
  obtain ⟨_,hlp,el⟩ := hl
  obtain ⟨_,hkp,ek⟩ := hk
  obtain ⟨_,hmp,em⟩ := hlaw
  obtain ⟨_,hMp,eM⟩ := hM
  obtain ⟨_,hNp,eN⟩ := hN
  obtain ⟨_,hrp,er⟩ := hr
  obtain ⟨_,hap,ea⟩ := ha
  obtain ⟨_,hbp,eb⟩ := hb
  refine ⟨_,assemble_poly hlp hrp hNp hap.snd' hbp.snd'
    (CoreProgram.gammaTable_poly d hgp hqp htp hlp hkp hmp hMp hap.fst' hbp.fst'),?_⟩
  intro x
  simp only [eg,eqp,et,el,ek,em,eM,eN,er,ea,eb,cut]
  let q := mkPar p (n x) (h x) (η x)
  let cu := citCuts (P x) q (h x)
  exact (congrArg (assemble (decide (t x + 1 = h x)) (r x)
    (q.Nr ((citKs (P x) (S x) (t x)).length : ℚ) (r x))
    (LA.mat (cutAt (P x) cu (t x+1)).W) (LA.mat (cutAt (P x) cu (t x)).W))
    (CoreProgram.gammaTable_eq hd (P x) (T x) (S x) q (h x) cu (t x) (k x))).trans
    (assemble_eq (P x) (T x) (S x) q (h x) cu (r x) (t x) (k x))

#print axioms core_realize
end FPTASBoth.HardInput.CIT
