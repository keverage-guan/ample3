import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Convert
import Mathlib.Tactic.ByContra

/-!
# Section 2: ample classes, the standard facts (F1)-(F3), and representation maps

A concept `c ∈ {0,1}^X` is represented by its support, a `Finset α`. A path in the graph of a class
is given by its first vertex and the word (list) of the coordinates that it crosses.
-/

open Finset
open scoped symmDiff

namespace Ample3
variable {α : Type*} [DecidableEq α] {C D : Finset (Finset α)}

@[simp] lemma symmDiff_empty' (c : Finset α) : c ∆ ∅ = c := symmDiff_bot c

/-- `c^x`: flip coordinate `x`. -/
def fl (c : Finset α) (x : α) : Finset α := c ∆ {x}

@[simp] lemma mem_fl {c : Finset α} {x y : α} :
    y ∈ fl c x ↔ (y = x ∧ x ∉ c) ∨ (y ≠ x ∧ y ∈ c) := by
  unfold fl; rw [mem_symmDiff, mem_singleton]
  by_cases h : y = x
  · subst h; tauto
  · tauto

@[simp] lemma fl_fl (c : Finset α) (x : α) : fl (fl c x) x = c := by
  ext y; simp only [mem_fl]; by_cases h : y = x
  · subst h; tauto
  · tauto

lemma fl_comm (c : Finset α) (x y : α) : fl (fl c x) y = fl (fl c y) x := by
  unfold fl; rw [symmDiff_assoc, symmDiff_assoc, symmDiff_comm ({x} : Finset α) {y}]

/-- `C` is ample: `|X(C)| = |C|` (the empty class is allowed here). -/
def Ample (C : Finset (Finset α)) : Prop := #C.shatterer = #C

/-- The `S`-cube at `c` is contained in `C`. -/
def Cube (C : Finset (Finset α)) (c S : Finset α) : Prop := ∀ T ⊆ S, c ∆ T ∈ C

lemma Cube.self {c S : Finset α} (h : Cube C c S) : c ∈ C := by
  simpa using h ∅ (empty_subset _)

lemma inter_eq_iff {c d S : Finset α} : c ∩ S = d ∩ S ↔ ∀ y ∈ S, (y ∈ c ↔ y ∈ d) := by
  constructor
  · intro h y hy
    have := congrArg (y ∈ ·) h
    simpa [hy] using this
  · intro h; ext y; simp only [mem_inter]
    constructor <;> rintro ⟨a, b⟩ <;> [exact ⟨(h y b).1 a, b⟩; exact ⟨(h y b).2 a, b⟩]

lemma shat_iff {S : Finset α} :
    S ∈ C.shatterer ↔ ∀ t : Finset α, ∃ u ∈ C, ∀ y ∈ S, (y ∈ u ↔ y ∈ t) := by
  rw [mem_shatterer]
  constructor
  · intro h t
    obtain ⟨u, hu, e⟩ := h (inter_subset_left (s₁ := S) (s₂ := t))
    refine ⟨u, hu, fun y hy => ?_⟩
    have := congrArg (y ∈ ·) e
    simpa [hy] using this
  · intro h t ht
    obtain ⟨u, hu, e⟩ := h t
    refine ⟨u, hu, ?_⟩
    ext y; simp only [mem_inter]
    exact ⟨fun ⟨a, b⟩ => (e y a).1 b, fun a => ⟨ht a, (e y (ht a)).2 a⟩⟩

lemma shat_mono (h : C ⊆ D) : C.shatterer ⊆ D.shatterer := shatterer_mono h

lemma shat_sub {S T : Finset α} (h : T ⊆ S) (hS : S ∈ C.shatterer) : T ∈ C.shatterer :=
  mem_shatterer.2 ((mem_shatterer.1 hS).mono_right h)

lemma empty_shat (h : C.Nonempty) : ∅ ∈ C.shatterer := by simpa using h

/-- Half of the class at coordinate `x`, kept as a set of full concepts. -/
def side (C : Finset (Finset α)) (x : α) (v : Bool) : Finset (Finset α) :=
  C.filter fun c => decide (x ∈ c) = v

/-- The reduction `C_x`, embedded in the half `v`. -/
def kr (C : Finset (Finset α)) (x : α) (v : Bool) : Finset (Finset α) :=
  (side C x v).filter fun c => fl c x ∈ C

lemma mem_side {x : α} {v : Bool} {c : Finset α} :
    c ∈ side C x v ↔ c ∈ C ∧ decide (x ∈ c) = v := by simp [side]

lemma mem_kr {x : α} {v : Bool} {c : Finset α} :
    c ∈ kr C x v ↔ c ∈ C ∧ decide (x ∈ c) = v ∧ fl c x ∈ C := by
  simp [kr, side, and_assoc]

lemma side_sub {x : α} {v : Bool} : side C x v ⊆ C := filter_subset _ _
lemma kr_sub_side {x : α} {v : Bool} : kr C x v ⊆ side C x v := filter_subset _ _
lemma kr_sub {x : α} {v : Bool} : kr C x v ⊆ C := kr_sub_side.trans side_sub

lemma fl_side {x : α} {v : Bool} {c : Finset α} :
    decide (x ∈ fl c x) = v ↔ decide (x ∈ c) = !v := by
  by_cases h : x ∈ c <;> cases v <;> simp [h]

lemma notMem_of_shat_side {x : α} {v : Bool} {S : Finset α}
    (h : S ∈ (side C x v).shatterer) : x ∉ S := by
  intro hx
  rw [shat_iff] at h
  cases v
  · obtain ⟨u, hu, e⟩ := h {x}
    have := (mem_side.1 hu).2; have := e x hx; simp_all
  · obtain ⟨u, hu, e⟩ := h ∅
    have := (mem_side.1 hu).2; have := e x hx; simp_all

lemma shat_erase {x : α} :
    (C.image (·.erase x)).shatterer = C.shatterer.filter (x ∉ ·) := by
  ext S
  rw [mem_filter, shat_iff, shat_iff]
  constructor
  · intro h
    have hx : x ∉ S := by
      intro hx; obtain ⟨u, hu, e⟩ := h {x}
      obtain ⟨c, -, rfl⟩ := mem_image.1 hu
      have := e x hx; simp at this
    refine ⟨fun t => ?_, hx⟩
    obtain ⟨u, hu, e⟩ := h t
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    refine ⟨c, hc, fun y hy => ?_⟩
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    simpa [hne] using e y hy
  · rintro ⟨h, hx⟩ t
    obtain ⟨c, hc, e⟩ := h t
    refine ⟨_, mem_image_of_mem _ hc, fun y hy => ?_⟩
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    simpa [hne] using e y hy

lemma shat_insert_iff {x : α} (v : Bool) {S : Finset α} (hx : x ∉ S) :
    insert x S ∈ C.shatterer ↔ S ∈ (side C x v).shatterer ∧ S ∈ (side C x (!v)).shatterer := by
  have key : ∀ w : Bool, insert x S ∈ C.shatterer → S ∈ (side C x w).shatterer := by
    intro w h; rw [shat_iff] at h ⊢; intro t
    obtain ⟨u, hu, e⟩ := h (if w then insert x t else t.erase x)
    refine ⟨u, mem_side.2 ⟨hu, ?_⟩, fun y hy => ?_⟩
    · have := e x (mem_insert_self _ _); cases w <;> simp_all
    · have hne : y ≠ x := fun h => hx (h ▸ hy)
      have := e y (mem_insert_of_mem hy); cases w <;> simp_all
  refine ⟨fun h => ⟨key _ h, key _ h⟩, fun ⟨h1, h2⟩ => ?_⟩
  have h3 : ∀ w : Bool, S ∈ (side C x w).shatterer := by
    intro w; cases v <;> cases w <;> assumption
  rw [shat_iff]; intro t
  obtain ⟨u, hu, e⟩ := shat_iff.1 (h3 (decide (x ∈ t))) t
  refine ⟨u, side_sub hu, fun y hy => ?_⟩
  rcases mem_insert.1 hy with rfl | hy
  · simpa using (mem_side.1 hu).2
  · exact e y hy

lemma shat_kr_sub {x : α} {v : Bool} (w : Bool) :
    (kr C x v).shatterer ⊆ (side C x w).shatterer := by
  intro S h
  have hx := notMem_of_shat_side (shat_mono kr_sub_side h)
  rw [shat_iff] at h ⊢; intro t
  obtain ⟨u, hu, e⟩ := h t
  obtain ⟨h1, h2, h3⟩ := mem_kr.1 hu
  by_cases hw : w = v
  · exact ⟨u, mem_side.2 ⟨h1, hw ▸ h2⟩, e⟩
  · refine ⟨fl u x, mem_side.2 ⟨h3, fl_side.2 ?_⟩, fun y hy => ?_⟩
    · rw [h2]; cases v <;> cases w <;> simp_all
    · have hne : y ≠ x := fun h => hx (h ▸ hy)
      simpa [hne] using e y hy

lemma card_side (C : Finset (Finset α)) (x : α) (v : Bool) :
    #(side C x v) + #(side C x (!v)) = #C := by
  have : side C x (!v) = C.filter fun c => ¬ (decide (x ∈ c) = v) := by
    unfold side; congr 1; ext c; cases v <;> simp
  rw [this]; exact card_filter_add_card_filter_not _

lemma erase_eq_erase {c d : Finset α} {x : α} (h : c.erase x = d.erase x) : c = d ∨ d = fl c x := by
  have h' : ∀ y, y ≠ x → (y ∈ c ↔ y ∈ d) := by
    intro y hy; have := congrArg (y ∈ ·) h; simpa [hy] using this
  by_cases hx : x ∈ c ↔ x ∈ d
  · left; ext y; by_cases hy : y = x
    · rw [hy]; exact hx
    · exact h' y hy
  · right; ext y; rw [mem_fl]; by_cases hy : y = x
    · subst hy; tauto
    · have := h' y hy; tauto

lemma erase_fl (c : Finset α) (x : α) : (fl c x).erase x = c.erase x := by
  ext y; simp only [mem_erase, mem_fl]; tauto

lemma card_erase_add (C : Finset (Finset α)) (x : α) (v : Bool) :
    #(C.image (·.erase x)) + #(kr C x v) = #C := by
  have h1 : (C \ kr C x v).image (·.erase x) = C.image (·.erase x) := by
    apply Subset.antisymm (image_subset_image sdiff_subset)
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.1 he
    by_cases hk : c ∈ kr C x v
    · obtain ⟨h1, h2, h3⟩ := mem_kr.1 hk
      refine mem_image.2 ⟨fl c x, mem_sdiff.2 ⟨h3, fun h => ?_⟩, erase_fl c x⟩
      have := fl_side.1 (mem_kr.1 h).2.1
      rw [h2] at this; cases v <;> simp at this
    · exact mem_image.2 ⟨c, mem_sdiff.2 ⟨hc, hk⟩, rfl⟩
  rw [← h1, card_image_of_injOn, card_sdiff_add_card_eq_card kr_sub]
  intro c hc d hd e
  simp only [coe_sdiff, Set.mem_diff, mem_coe] at hc hd
  rcases erase_eq_erase e with h | h
  · exact h
  · exfalso
    by_cases hv : decide (x ∈ c) = v
    · exact hc.2 (mem_kr.2 ⟨hc.1, hv, h ▸ hd.1⟩)
    · refine hd.2 (mem_kr.2 ⟨hd.1, ?_, ?_⟩)
      · rw [h, fl_side]; cases v <;> simp_all
      · rw [h, fl_fl]; exact hc.1

/-- Facts (F1) and (F2), for one coordinate `x`. -/
theorem split (hC : Ample C) (x : α) (v : Bool) :
    Ample (side C x v) ∧ Ample (side C x (!v)) ∧ Ample (kr C x v) ∧
    Ample (C.image (·.erase x)) ∧
    (kr C x v).shatterer = (side C x v).shatterer ∩ (side C x (!v)).shatterer := by
  have pA := card_le_card_shatterer (side C x v)
  have pB := card_le_card_shatterer (side C x (!v))
  have pK := card_le_card_shatterer (kr C x v)
  have pM := card_le_card_shatterer (C.image (·.erase x))
  have cAB := card_side C x v
  have cMK := card_erase_add C x v
  have cU := card_union_add_card_inter (side C x v).shatterer (side C x (!v)).shatterer
  have cP := card_filter_add_card_filter_not (s := C.shatterer) (x ∉ ·)
  have sU : (side C x v).shatterer ∪ (side C x (!v)).shatterer ⊆ C.shatterer.filter (x ∉ ·) := by
    apply union_subset <;> intro S h <;>
      exact mem_filter.2 ⟨shat_mono side_sub h, notMem_of_shat_side h⟩
  have sK : (kr C x v).shatterer ⊆ (side C x v).shatterer ∩ (side C x (!v)).shatterer :=
    subset_inter (shat_kr_sub _) (shat_kr_sub _)
  have cI : #((side C x v).shatterer ∩ (side C x (!v)).shatterer) ≤
      #(C.shatterer.filter fun S => ¬ x ∉ S) := by
    apply card_le_card_of_injOn (insert x)
    · intro S hS
      have hS := mem_inter.1 (mem_coe.1 hS)
      have hx := notMem_of_shat_side hS.1
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨(shat_insert_iff v hx).2 hS, by simp⟩
    · intro S hS T hT e
      have hx := notMem_of_shat_side (mem_inter.1 (mem_coe.1 hS)).1
      have hy := notMem_of_shat_side (mem_inter.1 (mem_coe.1 hT)).1
      rw [← erase_insert hx, ← erase_insert hy, e]
  have cSU := card_le_card sU
  have cSK := card_le_card sK
  rw [← shat_erase] at cP cSU
  unfold Ample at *
  exact ⟨by omega, by omega, by omega, by omega, eq_of_subset_of_card_le sK (by omega)⟩

lemma Ample.side (hC : Ample C) (x : α) (v : Bool) : Ample (side C x v) := (split hC x v).1
lemma Ample.kr (hC : Ample C) (x : α) (v : Bool) : Ample (kr C x v) := (split hC x v).2.2.1
lemma Ample.erase (hC : Ample C) (x : α) : Ample (C.image (·.erase x)) :=
  (split hC x true).2.2.2.1

lemma shat_kr (hC : Ample C) {x : α} {v : Bool} {S : Finset α} :
    S ∈ (kr C x v).shatterer ↔ x ∉ S ∧ insert x S ∈ C.shatterer := by
  rw [(split hC x v).2.2.2.2, mem_inter]
  constructor
  · intro h; have hx := notMem_of_shat_side h.1; exact ⟨hx, (shat_insert_iff v hx).2 h⟩
  · rintro ⟨hx, h⟩; exact (shat_insert_iff v hx).1 h

/-- (F1), projections: `C|_Y` shatters exactly the shattered sets inside `Y`. -/
lemma shat_restrict (C : Finset (Finset α)) (Y : Finset α) :
    (C.image (· ∩ Y)).shatterer = C.shatterer.filter (· ⊆ Y) := by
  ext S
  rw [mem_filter, shat_iff, shat_iff]
  constructor
  · intro h
    have hx : S ⊆ Y := by
      intro x hx; obtain ⟨u, hu, e⟩ := h {x}
      obtain ⟨c, -, rfl⟩ := mem_image.1 hu
      have := e x hx; simp at this; exact this.2
    refine ⟨fun t => ?_, hx⟩
    obtain ⟨u, hu, e⟩ := h t
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    exact ⟨c, hc, fun y hy => by simpa [hx hy] using e y hy⟩
  · rintro ⟨h, hx⟩ t
    obtain ⟨c, hc, e⟩ := h t
    exact ⟨_, mem_image_of_mem _ hc, fun y hy => by simpa [hx hy] using e y hy⟩

lemma Ample.sdiff (hC : Ample C) (Z : Finset α) : Ample (C.image (· \ Z)) := by
  induction Z using Finset.induction_on with
  | empty => simpa using hC
  | insert x Z _ ih =>
    have := ih.erase x
    rw [image_image] at this
    convert this using 2
    ext c y; simp only [mem_sdiff, mem_insert, Function.comp, mem_erase]; tauto

/-- (F1), projections: `C|_Y` is ample. -/
lemma Ample.restrict (hC : Ample C) (Y : Finset α) : Ample (C.image (· ∩ Y)) := by
  have := hC.sdiff (C.sup id \ Y)
  convert this using 1
  apply image_congr
  intro c hc
  have hs : c ⊆ C.sup id := le_sup (f := id) hc
  ext y; simp only [mem_sdiff, mem_inter]
  exact ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩, fun h => ⟨h.1, by_contra fun h' => h.2 ⟨hs h.1, h'⟩⟩⟩

/-- `|C|_Y| = |X(C) ∩ 2^Y|`. -/
lemma card_restrict (hC : Ample C) (Y : Finset α) :
    #(C.image (· ∩ Y)) = #(C.shatterer.filter (· ⊆ Y)) := by
  rw [← shat_restrict]; exact (hC.restrict Y).symm

/-- (F2): the intersection of `C` with a subcube is ample (or empty). -/
lemma Ample.face (hC : Ample C) (Z p : Finset α) :
    Ample (C.filter fun c => ∀ z ∈ Z, (z ∈ c ↔ z ∈ p)) := by
  induction Z using Finset.induction_on with
  | empty => simpa using hC
  | insert x Z _ ih =>
    have := ih.side x (decide (x ∈ p))
    convert this using 1
    ext c; simp only [mem_filter, mem_side, forall_mem_insert, decide_eq_decide]; tauto

/-- `C ∩ cube(u, u^S)`. -/
def inCube (C : Finset (Finset α)) (u S : Finset α) : Finset (Finset α) :=
  C.filter fun c => c ∆ u ⊆ S

lemma mem_inCube {c u S : Finset α} : c ∈ inCube C u S ↔ c ∈ C ∧ c ∆ u ⊆ S := by simp [inCube]

lemma Ample.inCube (hC : Ample C) (u S : Finset α) : Ample (inCube C u S) := by
  have := hC.face ((C.sup id ∪ u) \ S) u
  convert this using 1
  ext c; simp only [mem_inCube, mem_filter]
  refine and_congr_right fun hc => ?_
  have hs : c ⊆ C.sup id := le_sup (f := id) hc
  constructor
  · intro h z hz
    by_contra hne
    exact (mem_sdiff.1 hz).2 (h (mem_symmDiff.2 (by tauto)))
  · intro h z hz
    by_contra hS
    have : z ∈ C.sup id ∪ u := by
      rcases mem_symmDiff.1 hz with h | h
      · exact mem_union_left _ (hs h.1)
      · exact mem_union_right _ h.1
    have := h z (mem_sdiff.2 ⟨this, hS⟩)
    rw [mem_symmDiff] at hz; tauto

/-- (F1), last sentence: if `S` is shattered, then `C` contains an `S`-cube. -/
theorem strong_of_shat (hC : Ample C) {S : Finset α} (hS : S ∈ C.shatterer) :
    ∃ c, Cube C c S := by
  induction S using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨c, hc⟩ := (mem_shatterer.1 hS).nonempty
    exact ⟨c, fun T hT => by rw [subset_empty.1 hT]; simpa using hc⟩
  | insert x S hx ih =>
    obtain ⟨c, hc⟩ := ih (hC.kr x true) ((shat_kr hC).2 ⟨hx, hS⟩)
    refine ⟨c, fun T hT => ?_⟩
    have h1 := hc (T.erase x) (by rwa [← subset_insert_iff])
    by_cases h : x ∈ T
    · have := (mem_kr.1 h1).2.2
      convert this using 1
      unfold fl
      ext y; simp only [mem_symmDiff, mem_erase, mem_singleton]
      by_cases hy : y = x
      · subst hy; tauto
      · tauto
    · rw [erase_eq_of_notMem h] at h1; exact kr_sub h1

/-- Conversely, if `C` contains an `S`-cube then `S` is shattered. -/
lemma Cube.shat {c S : Finset α} (h : Cube C c S) : S ∈ C.shatterer := by
  rw [shat_iff]; intro t
  refine ⟨_, h ((c ∆ t) ∩ S) inter_subset_right, fun y hy => ?_⟩
  simp only [mem_symmDiff, mem_inter]; tauto

/-- (F3), one step: from `u` one can move inside `C` towards any other `v ∈ C`. -/
theorem F3_step (hC : Ample C) {u v : Finset α} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ x ∈ u ∆ v, fl u x ∈ C := by
  -- choose `w ≠ u` in `C ∩ cube(u,v)` closest to `u`
  obtain ⟨w, hw, hmin⟩ := exists_min_image ((inCube C u (u ∆ v)).erase u) (fun w => #(w ∆ u))
    ⟨v, mem_erase.2 ⟨huv.symm, mem_inCube.2 ⟨hv, by rw [symmDiff_comm]⟩⟩⟩
  obtain ⟨hwu, hw⟩ := mem_erase.1 hw
  obtain ⟨hwC, hws⟩ := mem_inCube.1 hw
  have hpair : inCube C u (w ∆ u) ⊆ {u, w} := by
    intro z hz
    obtain ⟨hzC, hzs⟩ := mem_inCube.1 hz
    by_cases hzu : z = u
    · simp [hzu]
    have h1 := hmin z (mem_erase.2 ⟨hzu, mem_inCube.2 ⟨hzC, hzs.trans hws⟩⟩)
    have h2 := eq_of_subset_of_card_le hzs h1
    have := symmDiff_left_injective u h2
    simp [this]
  have hA := hC.inCube u (w ∆ u)
  have hcard : #(inCube C u (w ∆ u)).shatterer ≤ 2 := by
    rw [hA]; exact (card_le_card hpair).trans card_le_two
  have hne : (w ∆ u).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; exact hwu (symmDiff_eq_bot.1 h)
  have huI : u ∈ inCube C u (w ∆ u) := mem_inCube.2 ⟨hu, by simp⟩
  have hwI : w ∈ inCube C u (w ∆ u) := mem_inCube.2 ⟨hwC, Subset.rfl⟩
  have hsub : insert ∅ ((w ∆ u).image ({·})) ⊆ (inCube C u (w ∆ u)).shatterer := by
    intro S hS
    rcases mem_insert.1 hS with rfl | hS
    · exact empty_shat ⟨u, huI⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hS
      rw [shat_iff]; intro t
      rw [mem_symmDiff] at hx
      by_cases h : x ∈ u ↔ x ∈ t
      · exact ⟨u, huI, by simpa using h⟩
      · exact ⟨w, hwI, by simp only [mem_singleton, forall_eq]; tauto⟩
  have h3 := (card_le_card hsub).trans hcard
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective] at h3
  have h4 : #(w ∆ u) = 1 := by have := card_pos.2 hne; omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h4
  refine ⟨x, hws (by simp [hx]), ?_⟩
  have : w = fl u x := by unfold fl; rw [← hx, symmDiff_comm w u, symmDiff_symmDiff_cancel_left]
  rwa [← this]

lemma shat_subset_ground {G S : Finset α} (hG : ∀ c ∈ C, c ⊆ G) (hS : S ∈ C.shatterer) :
    S ⊆ G := by
  obtain ⟨c, hc, h⟩ := (mem_shatterer.1 hS).exists_superset
  exact h.trans (hG c hc)

lemma erase_mem_kr {c : Finset α} {y : α} (h1 : c ∈ C) (h2 : fl c y ∈ C) :
    c.erase y ∈ kr C y false := by
  by_cases hy : y ∈ c
  · have e : fl c y = c.erase y := by
      ext z; simp only [mem_fl, mem_erase]; tauto
    refine mem_kr.2 ⟨e ▸ h2, by simp, ?_⟩
    rw [← e, fl_fl]; exact h1
  · rw [erase_eq_of_notMem hy]; exact mem_kr.2 ⟨h1, by simpa using hy, h2⟩

/-! ### Paths -/

/-- The path from `u` crossing the coordinates of the word stays in `C`. -/
def Walk (C : Finset (Finset α)) : Finset α → List α → Prop
  | u, [] => u ∈ C
  | u, x :: w => u ∈ C ∧ Walk C (fl u x) w

/-- Last vertex of a path. -/
def endpt : Finset α → List α → Finset α
  | u, [] => u
  | u, x :: w => endpt (fl u x) w

lemma Walk.start {u : Finset α} {w : List α} (h : Walk C u w) : u ∈ C := by
  cases w with
  | nil => exact h
  | cons => exact h.1

lemma endpt_append (u : Finset α) (p q : List α) : endpt u (p ++ q) = endpt (endpt u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons x p ih => exact ih _

lemma Walk.end_mem {u : Finset α} {w : List α} (h : Walk C u w) : endpt u w ∈ C := by
  induction w generalizing u with
  | nil => exact h
  | cons x p ih => exact ih h.2

lemma walk_append {u : Finset α} {p q : List α} :
    Walk C u (p ++ q) ↔ Walk C u p ∧ Walk C (endpt u p) q := by
  induction p generalizing u with
  | nil => exact ⟨fun h => ⟨h.start, h⟩, fun h => h.2⟩
  | cons x p ih =>
    simp only [List.cons_append, Walk, endpt, ih, and_assoc]

lemma Walk.mono (h : C ⊆ D) {u : Finset α} {w : List α} (hw : Walk C u w) : Walk D u w := by
  induction w generalizing u with
  | nil => exact h hw
  | cons x p ih => exact ⟨h hw.1, ih hw.2⟩

lemma mem_endpt_of_notMem {u : Finset α} {w : List α} {x : α} (h : x ∉ w) :
    x ∈ endpt u w ↔ x ∈ u := by
  induction w generalizing u with
  | nil => rfl
  | cons y w ih =>
    simp only [List.mem_cons, not_or] at h
    rw [endpt, ih h.2, mem_fl]; tauto

lemma toFinset_of_nodup {u : Finset α} {w : List α} (h : w.Nodup) :
    w.toFinset = u ∆ endpt u w := by
  induction w generalizing u with
  | nil => simp [endpt]
  | cons x w ih =>
    obtain ⟨hx, hw⟩ := List.nodup_cons.1 h
    have h1 := ih (u := fl u x) hw
    have h2 := mem_endpt_of_notMem (u := fl u x) hx
    rw [List.toFinset_cons, endpt, h1]
    ext y; simp only [mem_insert, mem_symmDiff, mem_fl] at *
    by_cases hy : y = x
    · subst hy; tauto
    · tauto

/-- `w` is a geodesic of `C` from `u` to `v`: it crosses no coordinate twice. -/
structure Geo (C : Finset (Finset α)) (u v : Finset α) (w : List α) : Prop where
  walk : Walk C u w
  nodup : w.Nodup
  fin : endpt u w = v

lemma Geo.toFinset {u v : Finset α} {w : List α} (h : Geo C u v w) : w.toFinset = u ∆ v := by
  rw [toFinset_of_nodup (u := u) h.nodup, h.fin]

/-- Geodesics have length equal to the Hamming distance. -/
lemma Geo.length {u v : Finset α} {w : List α} (h : Geo C u v w) : w.length = #(u ∆ v) := by
  rw [← h.toFinset, List.toFinset_card_of_nodup h.nodup]

lemma length_ge {u : Finset α} (w : List α) : #(u ∆ endpt u w) ≤ w.length := by
  refine le_trans (card_le_card ?_) w.toFinset_card_le
  intro x hx
  by_contra h
  have := mem_endpt_of_notMem (u := u) (fun h' => h (List.mem_toFinset.2 h'))
  rw [mem_symmDiff] at hx; tauto

/-- Conversely a path of length `d_H(u,v)` crosses no coordinate twice, so `Geo` agrees with the
definition of geodesic in the paper. -/
lemma geo_iff {u v : Finset α} {w : List α} :
    Geo C u v w ↔ Walk C u w ∧ endpt u w = v ∧ w.length = #(u ∆ v) := by
  refine ⟨fun h => ⟨h.walk, h.fin, h.length⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h2⟩⟩
  have hsub : u ∆ v ⊆ w.toFinset := by
    intro x hx
    by_contra h
    have := mem_endpt_of_notMem (u := u) (fun h' => h (List.mem_toFinset.2 h'))
    rw [h2] at this
    rw [mem_symmDiff] at hx; tauto
  have h4 := card_le_card hsub
  have h5 := w.toFinset_card_le
  have h6 : #w.toFinset = w.length := by omega
  exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h6)

lemma symmDiff_fl {u v : Finset α} {x : α} (hx : x ∈ u ∆ v) : fl u x ∆ v = (u ∆ v).erase x := by
  ext y; simp only [mem_symmDiff, mem_fl, mem_erase] at *
  by_cases hy : y = x
  · subst hy; tauto
  · tauto

lemma geo_cons {u v : Finset α} {x : α} {w : List α} :
    Geo C u v (x :: w) ↔ u ∈ C ∧ x ∈ u ∆ v ∧ Geo C (fl u x) v w := by
  constructor
  · intro h
    refine ⟨h.walk.1, by rw [← h.toFinset]; simp, h.walk.2, (List.nodup_cons.1 h.nodup).2, h.fin⟩
  · rintro ⟨hu, hx, h⟩
    refine ⟨⟨hu, h.walk⟩, List.nodup_cons.2 ⟨fun hw => ?_, h.nodup⟩, h.fin⟩
    have := List.mem_toFinset.2 hw
    rw [h.toFinset, symmDiff_fl hx] at this; simp at this

/-- **(F3)**: ample classes are isometric. -/
theorem F3 (hC : Ample C) {u v : Finset α} (hu : u ∈ C) (hv : v ∈ C) : ∃ w, Geo C u v w := by
  induction h : #(u ∆ v) generalizing u with
  | zero =>
    have : u = v := symmDiff_eq_bot.1 (card_eq_zero.1 h)
    exact ⟨[], hu, List.nodup_nil, this⟩
  | succ n ih =>
    have hne : u ≠ v := by rintro rfl; simp at h
    obtain ⟨x, hx, hxC⟩ := F3_step hC hu hv hne
    obtain ⟨w, hw⟩ := ih hxC (by rw [symmDiff_fl hx, card_erase_of_mem hx, h]; rfl)
    exact ⟨x :: w, geo_cons.2 ⟨hu, hx, hw⟩⟩

/-! ### Representation maps -/

/-- `r` is a representation map: a clash-free system defined on all of `X(C)`. -/
structure Rep (C : Finset (Finset α)) (r : Finset α → Finset α) : Prop where
  cube : ∀ S ∈ C.shatterer, Cube C (r S) S
  noclash : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, S ≠ R → r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R)

/-- The counting argument: roots with distinct restrictions to `Y` exhaust `C|_Y`. -/
lemma surj (hC : Ample C) (Y : Finset α) (r : Finset α → Finset α)
    (hm : ∀ S ∈ C.shatterer, S ⊆ Y → r S ∈ C)
    (hinj : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, S ⊆ Y → R ⊆ Y → S ≠ R → r S ∩ Y ≠ r R ∩ Y)
    {u : Finset α} (hu : u ∈ C) : ∃ S ∈ C.shatterer, S ⊆ Y ∧ r S ∩ Y = u ∩ Y := by
  have h : (C.shatterer.filter (· ⊆ Y)).image (fun S => r S ∩ Y) = C.image (· ∩ Y) := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      exact mem_image_of_mem _ (hm S h1 h2)
    · rw [card_restrict hC, card_image_of_injOn]
      intro S hS R hR e
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hS)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hR)
      by_contra hne; exact hinj S h1 R h3 h2 h4 hne e
  have hu' : u ∩ Y ∈ C.image (· ∩ Y) := mem_image_of_mem _ hu
  rw [← h] at hu'
  obtain ⟨S, hS, e⟩ := mem_image.1 hu'
  exact ⟨S, (mem_filter.1 hS).1, (mem_filter.1 hS).2, e⟩

lemma inter_mono_eq {c d S T : Finset α} (h : S ⊆ T) (e : c ∩ T = d ∩ T) : c ∩ S = d ∩ S :=
  inter_eq_iff.2 fun y hy => inter_eq_iff.1 e y (h hy)

/-- **Lemma 2.2 (a).** For a representation map, `S ↦ c_S|_Y` is a bijection from `X(C) ∩ 2^Y` onto
`C|_Y`. Only distinct restrictions to `Y` are needed for this. -/
lemma bijOn_of_inj (hC : Ample C) (Y : Finset α) (r : Finset α → Finset α)
    (hm : ∀ S ∈ C.shatterer, S ⊆ Y → r S ∈ C)
    (hinj : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, S ⊆ Y → R ⊆ Y → S ≠ R → r S ∩ Y ≠ r R ∩ Y) :
    Set.BijOn (fun S => r S ∩ Y) {S | S ∈ C.shatterer ∧ S ⊆ Y} {p | ∃ u ∈ C, u ∩ Y = p} := by
  refine ⟨fun S hS => ⟨r S, hm S hS.1 hS.2, rfl⟩, fun S hS R hR e => ?_, ?_⟩
  · by_contra hne; exact hinj S hS.1 R hR.1 hS.2 hR.2 hne e
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨S, hS, hSY, e⟩ := surj hC Y r hm hinj hu
    exact ⟨S, ⟨hS, hSY⟩, e⟩

lemma Rep.bijOn (hC : Ample C) {r : Finset α → Finset α} (h : Rep C r) (Y : Finset α) :
    Set.BijOn (fun S => r S ∩ Y) {S | S ∈ C.shatterer ∧ S ⊆ Y} {p | ∃ u ∈ C, u ∩ Y = p} :=
  bijOn_of_inj hC Y r (fun S hS _ => (h.cube S hS).self) fun S hS R hR hSY hRY hne e =>
    h.noclash S hS R hR hne (inter_mono_eq (union_subset hSY hRY) e)

end Ample3
