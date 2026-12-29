import CritFPTAS.CA1V2_P7K_S3w_Gen

/-!
# CA-1 v2, P7K, Step 3 (declared sets). Owners, wall flags and carriers

Every declared set of a frame (CA1V2_D4.lean:524) is owned by the frame's mark, is a wall
set exactly at a wall, is a stretch set only for a nonempty stretch, and every carrier it
offers is a row of the frame carrying the terminal mark (`decl_facts`, cover.md:32).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem stars_carrier {rcv : Option ℕ} {z : D2.Span} {f : D4.Face x.V}
    (hf : f ∈ D4.stars x w rcv z) : f.carrier = rcv := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  rfl

theorem stretchFaces_carrier {rcv : Option ℕ} {i j : ℕ} {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) : f.carrier = rcv := by
  unfold D4.stretchFaces at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    rfl
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    rfl

/-- The facts of a declared set of a frame. -/
structure DeclOK (F : D4.Frame d x.t) (D : D4.Declaration x.V) : Prop where
  owner : D.owner = F.recd.base.tmark
  wall : D.wall = decide (F.recd.base.tkind = .wall)
  str : D.str = true → F.recd.base.strPiv ≠ []
  strCarrier : D.str = true → ∀ f ∈ D.faces,
    f.carrier = (firstOfWord F.recd.rx F.recd.base.tmark).map (·.rid)
  carrier : ∀ f ∈ D.faces, ∀ n, f.carrier = some n →
    ∃ y ∈ F.recd.rx, y.rid = n ∧ y.wd = F.recd.base.tmark
  isSome : D.wall = false → ∀ f ∈ D.faces, f.carrier.isSome

theorem terminalFaces_carrier {F : D4.Frame d x.t} (hg : FrameGen x F) {f : D4.Face x.V}
    (hf : f ∈ D4.terminalFaces L x w F.recd) :
    (∃ q ∈ D4.rows F.recd, f.carrier = some q.2.rid ∧ q.1.ch ≠ .stop) ∨
      f.carrier = (firstOfWord F.recd.rx F.recd.base.tmark).map (·.rid) := by
  unfold D4.terminalFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨q, hq, hfq⟩ := List.mem_flatMap.mp hf
    exact .inl ⟨q, hq, rowFaces_carrier hfq⟩
  · right
    split at hf
    · exact stars_carrier hf
    · exact stars_carrier hf
    · simp at hf

theorem decl_facts {F : D4.Frame d x.t} (hg : FrameGen x F) {D : D4.Declaration x.V}
    (hD : D ∈ D4.declarations L x w F.hist F.recd) : DeclOK F D := by
  have hfirst : ∀ n, (firstOfWord F.recd.rx F.recd.base.tmark).map (·.rid) = some n →
      ∃ y ∈ F.recd.rx, y.rid = n ∧ y.wd = F.recd.base.tmark := fun n h => first_mem_word h
  have hsome : F.recd.base.tkind ≠ .wall →
      ((firstOfWord F.recd.rx F.recd.base.tmark).map (·.rid)).isSome :=
    fun hw => first_isSome (hg.carrier hw)
  unfold D4.declarations at hD
  dsimp only at hD
  rcases List.mem_append.mp hD with hD | hD
  · split at hD
    · simp at hD
    · rename_i i is hpiv
      rcases List.mem_singleton.mp hD with rfl
      refine ⟨rfl, rfl, fun _ => by rw [hpiv]; simp, ?_, ?_, ?_⟩
      · intro _ f hf
        exact stretchFaces_carrier hf
      · intro f hf n hn
        rw [stretchFaces_carrier hf] at hn
        exact hfirst n hn
      · intro hw f hf
        rw [stretchFaces_carrier hf]
        exact hsome fun h => by simp [h] at hw
  · split at hD
    · rename_i lo hi att ht
      obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp hD
      refine ⟨rfl, rfl, fun h => by simp at h, fun h => by simp at h, ?_, ?_⟩
      · intro f hf n' hn
        change f ∈ D4.stars x w none z at hf
        rw [stars_carrier hf] at hn
        cases hn
      · intro hw
        have hk : F.recd.base.tkind = .wall := by rw [hg.kind, ht]; rfl
        simp [hk] at hw
    · rename_i u ht
      rcases List.mem_singleton.mp hD with rfl
      refine ⟨rfl, rfl, fun h => by simp at h, fun h => by simp at h, ?_, ?_⟩
      · intro f hf n hn
        rcases terminalFaces_carrier hg hf with ⟨q, hq, hc, hst⟩ | hc
        · rw [hc] at hn
          cases hn
          refine ⟨q.2, ?_, rfl, hg.termWd q hq hst⟩
          unfold D4.rows at hq
          exact (List.of_mem_zip hq).2
        · rw [hc] at hn
          exact hfirst n hn
      · intro hw f hf
        have hw' : F.recd.base.tkind ≠ .wall := fun h => by simp [h] at hw
        rcases terminalFaces_carrier hg hf with ⟨q, _, hc, _⟩ | hc
        · rw [hc]
          rfl
        · rw [hc]
          exact hsome hw'

end CritFPTAS.CA1V2J.P7K.S3w
