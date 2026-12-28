import CritFPTAS.CA1V2_P7K_S1_1c_Fixed

/-!
# CA-1 v2, P7K, Step 1, piece 1c: the shifted faces of a declaration and their bases

For piece 1c (`P7K.Piece1c`). A declared set of a frame (CA1V2_D4.lean:526) is the preceding
stretch (`D4.stretchFaces`), a wall decoration (`D4.stars` over a fixed span or an attachment),
or the free terminal (`D4.terminalFaces`), whose shifted faces are the stars of an `O, P` word.
For each shifted face the actual base `D4.baseAt` lies in `[first − 1, last + 1]` of the frame
and is at least a mark of the frame minus one (`face_bases`, cover.md:60: "let `k` be the actual
location of the backbone site or base of the side offshoot"). On its own stretch a base is at
most the terminal mark, attained only at the backbone face `{v_j}` (`own_stretch`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.C1c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

section Faces
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- **The three kinds of declared sets** (CA1V2_D4.lean:526). -/
theorem decl_cases {h : Replay d x.t} {I : IRec2 d} {D : D4.Declaration x.V}
    (hD : D ∈ D4.declarations L x w h I) :
    (D.str = true ∧ ∃ i rest, I.base.strPiv = i :: rest ∧
        D.faces = D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i
          I.base.tmark) ∨
    (D.str = false ∧ ∃ lo hi att, D4.terminal h = .ob lo hi att ∧
        ∃ z, (z ∈ h.fixed ∨ ∃ a ∈ att, z = (a.s, a.e)) ∧ D.faces = D4.stars x w none z) ∨
    (D.str = false ∧ ∃ u, D4.terminal h = .wd u ∧ D.faces = D4.terminalFaces L x w I) := by
  unfold D4.declarations at hD
  dsimp only at hD
  rcases List.mem_append.mp hD with hD | hD
  · split at hD
    · simp at hD
    · rename_i i rest hpiv
      rcases List.mem_singleton.mp hD with rfl
      exact Or.inl ⟨rfl, i, rest, hpiv, rfl⟩
  · split at hD
    · rename_i lo hi att ht
      obtain ⟨⟨⟨k, z⟩, n⟩, hzn, rfl⟩ := List.mem_map.mp hD
      refine Or.inr (Or.inl ⟨rfl, lo, hi, att, ht, z, ?_, rfl⟩)
      have hmem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzn)
      rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact Or.inl hu
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact Or.inr ⟨a, ha, rfl⟩
    · rename_i u ht
      rcases List.mem_singleton.mp hD with rfl
      exact Or.inr (Or.inr ⟨rfl, u, ht, rfl⟩)

theorem stretchFaces_mem {rcv : Option ℕ} {i j : ℕ} {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) :
    f.star = false ∧ i ≤ f.base ∧ f.base ≤ j ∧
      (f.base = j → f.tags = D4.physicalSet {SCB25.bareVtx x.P w j}) := by
  unfold D4.stretchFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
    refine ⟨rfl, hk1, show k ≤ j by omega, fun he => ?_⟩
    change k = j at he
    subst he
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
    refine ⟨rfl, hk1, show k ≤ j by omega, fun he => ?_⟩
    change k = j at he
    omega

theorem stars_mem {rcv : Option ℕ} {z : D2.Span} {f : D4.Face x.V}
    (hf : f ∈ D4.stars x w rcv z) :
    f.star = true ∧ f.shifted = true ∧ z.1 ≤ f.base ∧ f.base ≤ z.2 := by
  unfold D4.stars at hf
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
  exact ⟨rfl, rfl, hk1, show k ≤ z.2 by omega⟩

theorem baseAt_nonstar (a : Key x.V) {f : D4.Face x.V} (hs : f.star = false) :
    D4.baseAt x w a f = f.base := by
  unfold D4.baseAt
  simp [hs]

theorem baseAt_star (a : Key x.V) (f : D4.Face x.V) :
    f.base ≤ D4.baseAt x w a f + 1 ∧ D4.baseAt x w a f ≤ f.base + 1 := by
  unfold D4.baseAt
  dsimp only
  split_ifs <;> omega

theorem rowFaces_unshifted {q : D4.Inc d} {f : D4.Face x.V} (hf : f ∈ D4.rowFaces L x w q) :
    f.shifted = false := by
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rcases List.mem_singleton.mp hf with rfl
    rfl
  · simp at hf
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨path, -, hp⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      rfl
    · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hf)
      rfl

/-- **The shifted faces of a free terminal** are the stars of an `O, P` word. -/
theorem terminalFaces_shifted {I : IRec2 d} {f : D4.Face x.V}
    (hf : f ∈ D4.terminalFaces L x w I) (hs : f.shifted = true) :
    (I.base.tkind = .O ∨ I.base.tkind = .P) ∧
      ∃ rcv, f ∈ D4.stars x w rcv (I.base.term.s, I.base.term.e) := by
  unfold D4.terminalFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hf
    rw [rowFaces_unshifted hq] at hs
    cases hs
  · split at hf
    · rename_i hk
      exact ⟨Or.inl hk, _, hf⟩
    · rename_i hk
      exact ⟨Or.inr hk, _, hf⟩
    · simp at hf

end Faces

/-! ## Positions of the faces of a residual frame -/

section Positions
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem frame_base {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.recd.base.strPiv = (D4.stretch h).map (fun v => v.st.cdPiv.getD 0) ∧
    F.recd.base.str = (D4.stretch h).map WWord.toRec ∧
    F.recd.base.term = D4.termRec p.R h.src (D4.terminal h) ∧
    F.recd.base.tkind = D4.kind (D4.terminal h) ∧
    F.recd.base.tmark = D4.mark (D4.terminal h) := by
  obtain ⟨-, s, -, front, -, back, -, he⟩ := S3w.frame_shape hF
  rw [he]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first stretch pivot of a residual frame is at or after its first site. -/
theorem first_le_strPiv {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b))
    {i : ℕ} {rest : List ℕ} (hpiv : F.recd.base.strPiv = i :: rest) :
    F.recd.base.first ≤ i := by
  obtain ⟨hsp, hsr, -⟩ := frame_base hF
  rw [S3w.restrict_stretch] at hsp hsr
  cases hst : b.stretch with
  | nil => rw [hst, hpiv] at hsp; simp at hsp
  | cons v vs =>
    rw [hst] at hsp hsr
    simp only [List.map_cons] at hsp hsr
    rw [hpiv] at hsp
    have hi : i = v.st.cdPiv.getD 0 := (List.cons.inj hsp).1
    have hfirst : F.recd.base.first = v.s := by
      unfold IRec.first; rw [hsr]
    obtain ⟨j, hj⟩ := hb.stretchCD v (by rw [hst]; simp)
    have hmem : Item.wd v ∈ b.work := by
      rw [D4.Block.work, hst]; simp
    have hpos := (hb.words v hmem).2
    unfold WWord.StPos at hpos
    rw [hj] at hpos
    rw [hfirst, hi, hj]
    exact hpos.1

/-- An `O, P` terminal has its mark at the first site of its terminal word. -/
theorem tmark_of_OP {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h)
    (hk : F.recd.base.tkind = .O ∨ F.recd.base.tkind = .P) :
    F.recd.base.tmark = F.recd.base.term.s := by
  obtain ⟨-, -, hterm, hkind, hmark⟩ := frame_base hF
  rw [hmark, hterm]
  rw [hkind] at hk
  cases ht : D4.terminal h with
  | ob lo hi att => rw [ht] at hk; simp [D4.kind] at hk
  | wd u =>
    rw [ht] at hk
    simp only [D4.kind] at hk
    cases hu : u.st <;> rw [hu] at hk <;> simp [kindOf] at hk <;>
      simp [D4.mark, D4.termRec, hu, WSt.cdPiv]

/-- A wall frame has its mark at the first site of its terminal slice, and its last site at the
end of that slice. -/
theorem wall_frame {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h)
    {lo hi : ℕ} {att : List (Rec d)} (ht : D4.terminal h = .ob lo hi att) :
    F.recd.base.tmark = lo ∧ F.recd.base.last = hi := by
  obtain ⟨-, -, hterm, -, hmark⟩ := frame_base hF
  refine ⟨by rw [hmark, ht]; rfl, ?_⟩
  unfold IRec.last
  rw [hterm, ht]
  rfl

end Positions

end CritFPTAS.CA1V2J.P7K.S1.C1c
end
