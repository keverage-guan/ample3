import Ample3.Growth
import Ample3.Local
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# The main theorem, stated for classes `C ⊆ {0,1}^X`

All definitions in this file are spelled out for `X → Bool`, so that the statement of
`main_theorem` can be compared with the paper without looking at the other files.
-/

open Finset
open scoped symmDiff

namespace Paper
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `S` is shattered by `C`: every pattern on `S` is realized. -/
def Shattered (C : Finset (X → Bool)) (S : Finset X) : Prop :=
  ∀ p : X → Bool, ∃ c ∈ C, ∀ x ∈ S, c x = p x

/-- The `S`-cube at `c` lies in `C`: all vectors agreeing with `c` off `S` are in `C`. -/
def CubeIn (C : Finset (X → Bool)) (c : X → Bool) (S : Finset X) : Prop :=
  ∀ c' : X → Bool, (∀ x ∉ S, c' x = c x) → c' ∈ C

open Classical in
/-- Ample: nonempty and `|C| = |X(C)|`. -/
def IsAmple (C : Finset (X → Bool)) : Prop :=
  C.Nonempty ∧ #C = #(univ.filter (Shattered C))

/-- `VC(C) ≤ d`. -/
def VCLe (C : Finset (X → Bool)) (d : ℕ) : Prop := ∀ S, Shattered C S → #S ≤ d

/-- `S ↦ r S` (`S` shattered) is a representation map. -/
def IsRepMap (C : Finset (X → Bool)) (r : Finset X → X → Bool) : Prop :=
  (∀ S, Shattered C S → r S ∈ C ∧ CubeIn C (r S) S) ∧
  ∀ S R, Shattered C S → Shattered C R → S ≠ R → ∃ x ∈ S ∪ R, r S x ≠ r R x

/-- `C` has a proper unlabeled sample compression scheme of size `k`: a compression map `κ`
sending a realizable sample `(Y, s)` to a subset of `Y` of size at most `k`, and a reconstruction
map `ρ`, with `ρ (κ (Y, s)) ∈ C` agreeing with `s` on `Y`. -/
def HasProperScheme (C : Finset (X → Bool)) (k : ℕ) : Prop :=
  ∃ (κ : (Y : Finset X) → (Y → Bool) → Finset X) (ρ : Finset X → X → Bool),
    ∀ (Y : Finset X) (s : Y → Bool), (∃ c ∈ C, ∀ x : Y, c x = s x) →
      κ Y s ⊆ Y ∧ #(κ Y s) ≤ k ∧ ρ (κ Y s) ∈ C ∧ ∀ x : Y, ρ (κ Y s) x = s x

/-! ### Transfer to `Finset (Finset X)` -/

def supp (c : X → Bool) : Finset X := univ.filter fun x => c x = true

@[simp] lemma mem_supp {c : X → Bool} {x : X} : x ∈ supp c ↔ c x = true := by simp [supp]

def ind (s : Finset X) : X → Bool := fun x => decide (x ∈ s)

@[simp] lemma supp_ind (s : Finset X) : supp (ind s) = s := by ext x; simp [ind]
@[simp] lemma ind_supp (c : X → Bool) : ind (supp c) = c := by funext x; simp [ind]

lemma supp_inj : Function.Injective (supp (X := X)) := fun a b h => by
  rw [← ind_supp a, h, ind_supp]

lemma mem_im {C : Finset (X → Bool)} {s : Finset X} : s ∈ C.image supp ↔ ind s ∈ C := by
  rw [mem_image]
  exact ⟨by rintro ⟨c, hc, rfl⟩; rwa [ind_supp], fun h => ⟨_, h, supp_ind s⟩⟩

lemma shat_im {C : Finset (X → Bool)} {S : Finset X} :
    S ∈ (C.image supp).shatterer ↔ Shattered C S := by
  rw [Ample3.shat_iff]
  constructor
  · intro h p
    obtain ⟨u, hu, e⟩ := h (supp p)
    refine ⟨ind u, mem_im.1 hu, fun x hx => ?_⟩
    have := e x hx
    rw [mem_supp] at this
    rw [Bool.eq_iff_iff, ← this]; simp [ind]
  · intro h t
    obtain ⟨c, hc, e⟩ := h (ind t)
    exact ⟨supp c, mem_image_of_mem _ hc, fun x hx => by rw [mem_supp, e x hx]; simp [ind]⟩

lemma cube_im {C : Finset (X → Bool)} {c S : Finset X} :
    Ample3.Cube (C.image supp) c S ↔ CubeIn C (ind c) S := by
  constructor
  · intro h c' hc'
    have h1 : c ∆ supp c' ⊆ S := by
      intro x hx; by_contra hxS
      have := hc' x hxS
      rw [mem_symmDiff, mem_supp, this] at hx
      simp [ind] at hx
    have h2 := h _ h1
    rw [symmDiff_symmDiff_cancel_left, mem_im, ind_supp] at h2; exact h2
  · intro h T hT
    rw [mem_im]
    refine h _ fun x hx => ?_
    have : x ∉ T := fun h => hx (hT h)
    simp [ind, mem_symmDiff, this]

lemma IsAmple.toAmple {C : Finset (X → Bool)} (h : IsAmple C) :
    Ample3.Ample (C.image supp) := by
  classical
  unfold Ample3.Ample
  rw [card_image_of_injective _ supp_inj, h.2]
  congr 1; ext S; rw [shat_im]; simp

/-- **Lemma 2.2 (b).** A representation map gives a proper unlabeled scheme. -/
theorem scheme_of_repMap {C : Finset (X → Bool)} {d : ℕ} (hC : IsAmple C) (hd : VCLe C d)
    {r : Finset X → X → Bool} (hr : IsRepMap C r) : HasProperScheme C d := by
  classical
  have key : ∀ (Y : Finset X) (s : Y → Bool), (∃ c ∈ C, ∀ x : Y, c x = s x) →
      ∃ S, S ⊆ Y ∧ Shattered C S ∧ ∀ x : Y, r S x = s x := by
    rintro Y s ⟨c, hc, hcs⟩
    obtain ⟨S, hS, hSY, e⟩ := Ample3.surj hC.toAmple Y (fun S => supp (r S))
      (fun S hS _ => mem_image_of_mem _ (hr.1 S (shat_im.1 hS)).1)
      (by
        intro S hS R hR hSY hRY hne e
        obtain ⟨x, hx, hx'⟩ := hr.2 S R (shat_im.1 hS) (shat_im.1 hR) hne
        have := Ample3.inter_eq_iff.1 e x (union_subset hSY hRY hx)
        rw [mem_supp, mem_supp] at this
        exact hx' (Bool.eq_iff_iff.2 this)) (mem_image_of_mem supp hc)
    refine ⟨S, hSY, shat_im.1 hS, fun x => ?_⟩
    have := Ample3.inter_eq_iff.1 e x x.2
    rw [mem_supp, mem_supp] at this
    rw [← hcs x]; exact Bool.eq_iff_iff.2 this
  refine ⟨fun Y s => if h : ∃ c ∈ C, ∀ x : Y, c x = s x then (key Y s h).choose else ∅, r, ?_⟩
  intro Y s h
  simp only [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := (key Y s h).choose_spec
  exact ⟨h1, hd _ h2, (hr.1 _ h2).1, h3⟩

/-- **Theorem 4.3.** Every finite ample class of VC dimension at most `3` admits a
representation map, and hence a proper unlabeled sample compression scheme of size `3`. -/
theorem main_theorem (C : Finset (X → Bool)) (hC : IsAmple C) (hd : VCLe C 3) :
    (∃ r, IsRepMap C r) ∧ HasProperScheme C 3 := by
  have hA := hC.toAmple
  have hV : ∀ S ∈ (C.image supp).shatterer, #S ≤ 3 := fun S hS => hd S (shat_im.1 hS)
  obtain ⟨c₀, h₀⟩ := hC.1
  obtain ⟨r₀, -, h1, h2⟩ := Ample3.prop_two hA (mem_image_of_mem supp h₀)
  obtain ⟨r, ⟨hR, -⟩, -⟩ := Ample3.extend_unique hA 3 hV r₀ (fun S hS h => h1 S hS (by omega))
    (fun S hS R hR h h' => h2 S hS R hR (by omega) (by omega))
  have hrep : IsRepMap C (fun S => ind (r S)) := by
    constructor
    · intro S hS
      have := hR.cube S (shat_im.2 hS)
      exact ⟨mem_im.1 this.self, cube_im.1 this⟩
    · intro S R hS hR' hne
      by_contra hcon; push_neg at hcon
      refine hR.noclash S (shat_im.2 hS) R (shat_im.2 hR') hne (Ample3.inter_eq_iff.2 ?_)
      intro x hx
      have := hcon x hx
      simpa [ind] using this
  exact ⟨⟨_, hrep⟩, scheme_of_repMap hC hd hrep⟩

end Paper

#print axioms Paper.main_theorem
