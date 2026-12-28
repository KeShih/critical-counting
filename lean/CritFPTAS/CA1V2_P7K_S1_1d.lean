import CritFPTAS.CA1V2_P7K_S1_1d_Geo

/-!
# CA-1 v2, P7K, Step 1, piece 1d (scalar unshifted and (G9), cover.md:56–62)

`P7K.Piece1d` (CA1V2_P7K_S1_I.lean) splits by the failing clause of the `.dset` branch of
`D4.scalarTest` on an unshifted face `f` of a free terminal:

* **unshifted** (`D4.unshifted` fails, cover.md:56): PROVED here (`vanishes_unshifted`). The two
  issuing positions `i = q.pos`, `j = f.base` of the arrow differ by at least the gap `g`
  (`arrow_geom`); the later prefix never starts on its predecessor edge (slot roots are not the
  predecessor); so the earlier leg follows the backbone for at least `|j − i| − D_c − 1 ≥ 1` steps,
  which puts it on the successor slot of a directional row, and the class of that row vanishes
  at the mark of the later part (`Cut.vanishes_main` for a heat-bath leg, `Cut.vanishes_test` for
  the test leg of a remote matrix input, CA1V2_P7K_S1_1b_*; the main-leg cut is also proved in
  CA1V2_P7K_S1_1d_Cut/Succ, `D1.vanishes_succ`).
* **(G9)** (`D4.unshifted` holds, the issuing part is ordinary and `FGeom.FG9s` fails,
  shortening.md:32–34): the remaining open piece `Piece1dG9` (statement below, a sub-case of
  `Piece1d` with every hypothesis of that branch kept).

`piece1d_of_G9 : Piece1dG9 hd Q ε h p x → Piece1d hd Q ε h p x` (proved, standard axioms).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open S1

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace S1.D1

/-- The path of a face of a row is a prefix of one of its legs, or has at most one vertex. -/
theorem rowFaces_path {L : Plan d} {x : Instc d} {w : Word d x.t} {q : D4.Inc d}
    {f : D4.Face x.V} (hf : f ∈ D4.rowFaces L x w q) :
    f.base = q.1.pos ∧ (f.path.length ≤ 1 ∨ ∃ ℓ ∈ q.1.legs, ∃ k, f.path = ℓ.take k) := by
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rcases List.mem_singleton.mp hf with rfl
    exact ⟨rfl, Or.inl (by simp)⟩
  · simp at hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨path, hp, hk⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hk
      exact ⟨rfl, Or.inr ⟨path, hp, k, rfl⟩⟩
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hf)
      refine ⟨rfl, ?_⟩
      cases hl : q.1.legs with
      | nil => exact Or.inl (by simp [hl])
      | cons ℓ rest =>
        refine Or.inr ⟨ℓ, by simp [hl], ℓ.length, ?_⟩
        simp [hl]

theorem natural_short {x : Instc d} (w : Word d x.t) (j : ℕ) {l : List ℕ} (hl : l.length ≤ 1) :
    D4.natural x w j l = 0 := by
  match l, hl with
  | [], _ => simp [D4.natural, SC.Phi.Filter.natRun]
  | [a], _ => simp [D4.natural, SC.Phi.Filter.natRun]

theorem vEnc_inj {x : Instc d} {a b : x.V} (h : ConcreteC.vEnc a = ConcreteC.vEnc b) : a = b := by
  have := congrArg (ConcreteC.vDec x.P) h
  rwa [ConcreteC.vDec_vEnc, ConcreteC.vDec_vEnc] at this

/-- The second vertex of a leg prefix is the slot root, never the predecessor. -/
theorem prefix_second {x : Instc d} (w : Word d x.t) {i : ℕ} {s : Fin d} {pin : Bool}
    {path : List x.V} (hp : path ∈ D4.arms x w i s pin) (hi : 1 ≤ i) (k : ℕ)
    (hk : 2 ≤ ((path.map ConcreteC.vEnc).take k).length) :
    ((path.map ConcreteC.vEnc).take k)[1]? ≠ some (ConcreteC.vEnc (SCB25.bareVtx x.P w (i - 1))) := by
  obtain ⟨y, rest, hr, rfl⟩ := arms_start x w hp
  have hne := slotRoot_ne_pred x w hr hi
  intro h
  rw [List.getElem?_take_of_lt (by simp at hk; omega)] at h
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h
  exact hne (vEnc_inj h)

/-- A leg of a terminal row whose natural run is positive: the row is directional, on the
successor slot. -/
theorem succ_of_leg {x : Instc d} {w : Word d x.t} (hw : x.P.live w) {q : D4.Inc d}
    (hs : RowShape x w q) {ℓ : List ℕ} (hℓ : ℓ ∈ q.1.legs) (hn : 1 ≤ D4.natural x w q.1.pos ℓ) :
    q.2.nm = none ∧ D8.successor x w (er q.1) = true ∧ q.1.pos < x.t := by
  obtain ⟨-, s, hsl, hside, hlegs⟩ := hs
  have key : ∃ pin, ∃ path ∈ D4.arms x w q.1.pos s pin, ℓ = path.map ConcreteC.vEnc := by
    rcases hlegs with ⟨-, hl⟩ | ⟨path, hp, hk⟩
    · rw [hl] at hℓ; cases hℓ
    · rcases hk with ⟨-, hl⟩ | ⟨-, hl | ⟨path', hp', hl, -⟩⟩
      · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl; exact ⟨false, path, hp, rfl⟩
      · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl; exact ⟨false, path, hp, rfl⟩
      · rw [hl] at hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact ⟨false, path, hp, rfl⟩
        · rcases List.mem_singleton.mp hℓ with rfl; exact ⟨true, path', hp', rfl⟩
  obtain ⟨pin, path, hp, rfl⟩ := key
  obtain ⟨hroot, hlt⟩ := natural_pos_root x w hp hn
  have hss := C1c.slot_of_root x w hw hlt hroot
  have hnm : q.2.nm = none := by
    cases hq : q.2.nm with
    | none => rfl
    | some nm =>
      obtain ⟨hi, l, hl⟩ := hside (by rw [hq]; rfl)
      exact absurd (hl.symm.trans hss) (C1c.sideSlot_ne _ _)
  refine ⟨hnm, ?_, hlt⟩
  have h1 : AH.slotChron w q.1.pos = some (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hlt⟩)) := by
    unfold AH.slotChron; rw [dif_pos hlt]; rfl
  show decide ((AH.slotChron w q.1.pos).map Fin.val = q.1.slot) = true
  rw [h1, hsl, hss]
  simp

theorem getLast_map_vEnc {x : Instc d} {path : List x.V} {zs : x.V}
    (h : (path.map ConcreteC.vEnc).getLast? = some (ConcreteC.vEnc zs)) :
    path.getLast?.getD x.P.root = zs := by
  rw [List.getLast?_map] at h
  cases hl : path.getLast? with
  | none => rw [hl] at h; cases h
  | some z0 =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [vEnc_inj h]

end S1.D1

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

open S1.D1 in
/-- **The unshifted branch of piece 1d** (cover.md:56). -/
theorem vanishes_unshifted (hx : OK (L₀).K ε p x) (w : Word d x.t) (c : List (Part d x.t))
    (hPl : Placed hd Q ε h p x w c) (i j : Fin c.length) (q : D4.Inc d)
    (hq : q ∈ D4.rows (D4.placed c i)) (htg : q.1.tgt = some (D4.placed c j).base.tmark)
    {o : ℕ} (hout : q.2.out = .dset o) {f : D4.Face x.V}
    (hfm : f ∈ D4.terminalFaces L₀ x w (D4.placed c j)) (hfs : f.shifted = false)
    (hun : ¬ D4.unshifted (L₀).block x w q.1.pos f.base (D4.mainLeg q.1) f.path) :
    ∃ a k, Vanishes L₀ p x w c a k := by
  classical
  obtain ⟨hw, r, hr, bs, hbs, hc⟩ := hPl
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hgrid := (P6.grid hd Q ε h p x).1
  have hok := (P6.grid hd Q ε h p x).2.1
  rw [hgrid] at hok
  have hL : 1 ≤ (L₀).block.Lblk := hok.2.1
  have hω : 0 ≤ (L₀).block.omegaK4 := by
    have h1 := hok.param.two_le
    have h2 := hok.param.pos
    change 2 * (L₀).block.deltaZ1 ≤ (L₀).block.omegaK4 at h1
    change 0 < (L₀).block.deltaZ1 at h2
    linarith
  have hbuf : (L₀).block.Blast + (L₀).block.Dc ≤ (L₀).block.Bbuf ∧
      4 * (L₀).block.Bbuf + 4 < (L₀).block.g := hok.buf
  have hK : (L₀).block.Dc + Probe2Layout.Blast (L₀).block.Lblk (L₀).block.bblk ≤
      4 * (L₀).block.Bbuf + 2 := by
    have h1 : Probe2Layout.Blast (L₀).block.Lblk (L₀).block.bblk ≤ (L₀).block.Blast := hok.2.2.1
    omega
  have hDg : (L₀).block.Dc + 2 ≤ (L₀).block.g := by omega
  obtain ⟨hdec, -, -⟩ := (placedNF_iff L₀ p x w _ c).mp hc
  obtain ⟨hdem, hshq, q', hq', hfq', hshq', hsep⟩ :=
    arrow_geom hd hR hg hr hbs hdec i j hq htg hout hfm hfs
  obtain ⟨hbase, hpath⟩ := rowFaces_path hfq'
  rw [hbase] at hun
  -- the issuing leg
  obtain ⟨hqt, s, hsl, hside, hlegs⟩ := id hshq
  obtain ⟨path, hp, hA⟩ : ∃ path ∈ D4.arms x w q.1.pos s false,
      q.1.legs = [path.map ConcreteC.vEnc] := by
    rcases hlegs with ⟨hf0, -⟩ | ⟨path, hp, hk⟩
    · simp [D4.demand, hf0] at hdem
    · rcases hk with ⟨-, hl⟩ | ⟨hm, -⟩
      · exact ⟨path, hp, hl⟩
      · simp [D4.demand, hm] at hdem
  have hmain : D4.mainLeg q.1 = path.map ConcreteC.vEnc := by simp [D4.mainLeg, hA]
  have hshort : D4.short q.1 = true := by
    unfold D4.demand at hdem
    have : q.1.ch = .phys ∨ q.1.ch = .aux := by simpa using hdem
    rcases this with h1 | h1 <;> simp [D4.short, h1]
  -- the index data of the two rows
  have hPi : c[i.val]? = some (c.get i) := by simp
  have hPj : c[j.val]? = some (c.get j) := by simp
  obtain ⟨kq, hkq⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨kq', hkq'⟩ := List.mem_iff_getElem?.mp hq'
  rcases hsep with ⟨hgap, mk, hmk, hm1, hm2, hm3⟩ | ⟨hgap, mk, hmk, hm1, hm2, hm3⟩
  · -- `i < j`: the issuing row is the earlier one
    have hlt : q.1.pos < q'.1.pos := by omega
    have hB : f.path.length ≤ 1 ∨
        f.path[1]? ≠ some (ConcreteC.vEnc (SCB25.bareVtx x.P w (q'.1.pos - 1))) := by
      rcases hpath with h1 | ⟨ℓ, hℓ, k, hk⟩
      · exact Or.inl h1
      · by_cases h2 : f.path.length ≤ 1
        · exact Or.inl h2
        · right
          obtain ⟨-, s', -, -, hlegs'⟩ := hshq'
          have key : ∃ pin, ∃ path' ∈ D4.arms x w q'.1.pos s' pin,
              ℓ = path'.map ConcreteC.vEnc := by
            rcases hlegs' with ⟨-, hl⟩ | ⟨path0, hp0, hk0⟩
            · rw [hl] at hℓ; cases hℓ
            · rcases hk0 with ⟨-, hl⟩ | ⟨-, hl | ⟨path1, hp1, hl, -⟩⟩
              · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl; exact ⟨false, path0, hp0, rfl⟩
              · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl; exact ⟨false, path0, hp0, rfl⟩
              · rw [hl] at hℓ
                rcases List.mem_cons.mp hℓ with rfl | hℓ
                · exact ⟨false, path0, hp0, rfl⟩
                · rcases List.mem_singleton.mp hℓ with rfl; exact ⟨true, path1, hp1, rfl⟩
          obtain ⟨pin, path', hp', rfl⟩ := key
          rw [hk]
          exact prefix_second w hp' (by omega) k (by rw [← hk]; omega)
    have hnat : q'.1.pos - q.1.pos < D4.natural x w q.1.pos (D4.mainLeg q.1) + (L₀).block.Dc + 2 := by
      by_contra hcon
      push Not at hcon
      exact hun (Or.inl ⟨hlt, hB, hcon⟩)
    have hn1 : 1 ≤ D4.natural x w q.1.pos (D4.mainLeg q.1) := by omega
    have hℓ : D4.mainLeg q.1 ∈ q.1.legs := by rw [hmain, hA]; exact List.mem_singleton_self _
    obtain ⟨hnm, hsucc, -⟩ := succ_of_leg hw hshq hℓ hn1
    exact ⟨i.val, kq, S1.Cut.vanishes_main hd hw hPi hkq hshort hnm hL hω hK hsucc hmk hm1
      hm3 (by omega)⟩
  · -- `j < i`: the receiving row is the earlier one
    have hlt : q'.1.pos < q.1.pos := by omega
    have hAc : (D4.mainLeg q.1).length ≤ 1 ∨
        (D4.mainLeg q.1)[1]? ≠ some (ConcreteC.vEnc (SCB25.bareVtx x.P w (q.1.pos - 1))) := by
      by_cases h2 : (D4.mainLeg q.1).length ≤ 1
      · exact Or.inl h2
      · right
        have e : D4.mainLeg q.1 = (path.map ConcreteC.vEnc).take (path.map ConcreteC.vEnc).length := by
          rw [hmain, List.take_length]
        rw [e]
        exact prefix_second w hp (by omega) _ (by rw [← e]; omega)
    have hnat : q.1.pos - q'.1.pos < D4.natural x w q'.1.pos f.path + (L₀).block.Dc + 2 := by
      by_contra hcon
      push Not at hcon
      exact hun (Or.inr ⟨hlt, hAc, hcon⟩)
    have hn1 : 1 ≤ D4.natural x w q'.1.pos f.path := by omega
    rcases hpath with h1 | ⟨ℓ, hℓ, k, hk⟩
    · rw [natural_short w _ h1] at hn1; omega
    have hnℓ : D4.natural x w q'.1.pos f.path ≤ D4.natural x w q'.1.pos ℓ := by
      rw [hk]; exact natural_take_le x w _ _ _
    obtain ⟨hnm', hsucc', -⟩ := succ_of_leg hw hshq' hℓ (by omega)
    obtain ⟨-, s', -, -, hlegs'⟩ := hshq'
    rcases hlegs' with ⟨-, hl⟩ | ⟨path0, hp0, hk0⟩
    · rw [hl] at hℓ; cases hℓ
    have hsh' : D4.short q'.1 = true := by
      rcases hk0 with ⟨h1 | h1, -⟩ | ⟨h1, -⟩ <;> simp [D4.short, h1]
    -- `ℓ` is the heat-bath leg or the test leg of a remote matrix input
    have hcase : ℓ = D4.mainLeg q'.1 ∨ (q'.1.ch = .mat ∧ q'.1.legs[1]? = some ℓ ∧
        ∀ zs : x.V, (D4.mainLeg q'.1).getLast? = some (ConcreteC.vEnc zs) →
          D4.undart x (q'.1.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS zs) := by
      rcases hk0 with ⟨-, hl⟩ | ⟨hmat, hl | ⟨path1, -, hl, hQ⟩⟩
      · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl
        left; simp [D4.mainLeg, hl]
      · rw [hl] at hℓ; rcases List.mem_singleton.mp hℓ with rfl
        left; simp [D4.mainLeg, hl]
      · rw [hl] at hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · left; simp [D4.mainLeg, hl]
        · rcases List.mem_singleton.mp hℓ with rfl
          right
          refine ⟨hmat, by simp [hl], fun zs hz => ?_⟩
          have hml : D4.mainLeg q'.1 = path0.map ConcreteC.vEnc := by simp [D4.mainLeg, hl]
          rw [hml] at hz
          rw [← getLast_map_vEnc hz]
          exact hQ
    rcases hcase with rfl | ⟨hmat, htest, hQ⟩
    · exact ⟨j.val, kq', S1.Cut.vanishes_main hd hw hPj hkq' hsh' hnm' hL hω hK hsucc'
        hmk hm1 hm3 (by omega)⟩
    · exact ⟨j.val, kq', S1.Cut.vanishes_test hd hw hPj hkq' hmat hnm' htest hQ hL hω hK
        hsucc' hmk hm1 hm3 (by omega)⟩

/-- **The open (G9) branch of piece 1d** (shortening.md:32–34, cover.md:62): an arrow from an
ordinary row onto an unshifted face of another word's free terminal, that passes `D4.unshifted`
and fails the slope test `FGeom.FG9s`, gives a row with vanishing class sum. -/
def Piece1dG9 : Prop :=
  OK (L₀).K ε p x → ∀ (w : Word d x.t) (c : List (Part d x.t)), Placed hd Q ε h p x w c →
    ∀ i j : Fin c.length, ∀ q ∈ D4.rows (D4.placed c i),
      q.1.tgt = some (D4.placed c j).base.tmark → q.1.ch ≠ .mat →
      ∀ (o k n : ℕ) (f : D4.Face x.V), q.2.out = OutK.dset o → q.1.wit = some (Nat.pair k n) →
        (D4.terminalFaces L₀ x w (D4.placed c j))[n]? = some f → f.shifted = false →
        D4.unshifted (L₀).block x w q.1.pos f.base (D4.mainLeg q.1) f.path →
        (D4.placed c i).base.tkind ≠ .D →
        ¬ SC.Phi.Filter.FGeom.FG9s (L₀).block.S9 (L₀).block.K9 ((D4.mainLeg q.1).length - 1)
          (f.path.length - 1) →
        ∃ a k, Vanishes L₀ p x w c a k

/-- **Piece 1d from its (G9) branch.** -/
theorem piece1d_of_G9 (hG9 : Piece1dG9 hd Q ε h p x) : Piece1d hd Q ε h p x := by
  intro hx w c hPl i j q hq htg hch hff hst
  obtain ⟨⟨o, hout⟩, k, n, f, hwit, hfn, hfs⟩ := hff
  have hfm : f ∈ D4.terminalFaces L₀ x w (D4.placed c j) := List.mem_of_getElem? hfn
  by_cases hun : D4.unshifted (L₀).block x w q.1.pos f.base (D4.mainLeg q.1) f.path
  · by_cases hkd : (D4.placed c i).base.tkind ≠ .D
    · by_cases hg9 : SC.Phi.Filter.FGeom.FG9s (L₀).block.S9 (L₀).block.K9
          ((D4.mainLeg q.1).length - 1) (f.path.length - 1)
      · exfalso
        apply hst
        refine ⟨k, n, hwit, ?_⟩
        rw [hout]
        exact ⟨f, hfn, by rw [if_neg (by simp [hfs])]; exact ⟨hun, fun _ => hg9⟩⟩
      · exact hG9 hx w c hPl i j q hq htg hch o k n f hout hwit hfn hfs hun hkd hg9
    · exfalso
      apply hst
      refine ⟨k, n, hwit, ?_⟩
      rw [hout]
      exact ⟨f, hfn, by rw [if_neg (by simp [hfs])]; exact ⟨hun, fun h' => absurd (not_not.mp hkd) h'⟩⟩
  · exact vanishes_unshifted hd Q ε h p x hx w c hPl i j q hq htg hout hfm hfs hun

end Main

end CritFPTAS.CA1V2J.P7K
end
