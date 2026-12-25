import Ample3.Basic

/-!
# Section 3: growing a class by completing squares

Roots for the shattered sets of size at most two, in any VC dimension.
-/

open Finset
open scoped symmDiff

namespace Ample3
variable {α : Type*} [DecidableEq α] {C V : Finset (Finset α)}

/-! ### Lemma 3.1 -/

lemma cube_pair {u : Finset α} {x y : α} :
    Cube C u {x, y} ↔ u ∈ C ∧ fl u x ∈ C ∧ fl u y ∈ C ∧ u ∆ {x, y} ∈ C := by
  constructor
  · intro h
    exact ⟨h.self, h {x} (by simp), h {y} (by simp), h _ Subset.rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩ T hT
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · have : T = {x, y} := Subset.antisymm hT (by simp [insert_subset_iff, hx, hy])
      rwa [this]
    · have : T = {x} := by
        ext z; have := @hT z; simp only [mem_insert, mem_singleton] at *
        constructor
        · intro h; rcases this h with rfl | rfl <;> tauto
        · rintro rfl; exact hx
      rw [this]; exact h1
    · have : T = {y} := by
        ext z; have := @hT z; simp only [mem_insert, mem_singleton] at *
        constructor
        · intro h; rcases this h with rfl | rfl <;> tauto
        · rintro rfl; exact hy
      rw [this]; exact h2
    · have : T = ∅ := by
        ext z; have := @hT z; simp only [mem_insert, mem_singleton, notMem_empty] at *
        constructor
        · intro h; rcases this h with rfl | rfl <;> tauto
        · tauto
      rw [this]; simpa using h0

lemma fl_fl_eq {u : Finset α} {x y : α} (h : x ≠ y) : fl (fl u x) y = u ∆ {x, y} := by
  ext z; simp only [mem_fl, mem_symmDiff, mem_insert, mem_singleton]
  by_cases h1 : z = x
  · subst h1; tauto
  · by_cases h2 : z = y
    · subst h2; tauto
    · tauto

/-- No square of `C` has exactly three vertices in `V`: if a vertex `c` of a square of `C` and both
its neighbours in the square lie in `V`, then so does the fourth vertex. -/
def SqClosed (C V : Finset (Finset α)) : Prop :=
  ∀ c x y, x ≠ y → Cube C c {x, y} → c ∈ V → fl c x ∈ V → fl c y ∈ V → fl (fl c x) y ∈ V

lemma endpt_fl (u : Finset α) (x : α) (w : List α) : endpt (fl u x) w = fl (endpt u w) x := by
  induction w generalizing u with
  | nil => rfl
  | cons t w ih => rw [endpt, endpt, fl_comm, ih]

/-- The ladder in the proof of Lemma 3.1. If `V` contains the path `m` from `u`, all of whose
vertices have `x`-neighbours in `C`, and the `x`-neighbour of its last vertex, then it contains the
parallel path from `u^x`. -/
lemma ladder (hsq : SqClosed C V) {x : α} {b : Bool} {u : Finset α} {m : List α}
    (hV : Walk V u m) (hK : Walk (kr C x b) u m) (hend : fl (endpt u m) x ∈ V) :
    Walk V (fl u x) m := by
  induction m generalizing u with
  | nil => exact hend
  | cons t m ih =>
    have h1 := ih hV.2 hK.2 hend
    obtain ⟨c1, c2, c3⟩ := mem_kr.1 hK.1
    obtain ⟨d1, d2, d3⟩ := mem_kr.1 hK.2.start
    have htx : t ≠ x := by
      rintro rfl
      rw [fl_side, c2] at d2; cases b <;> simp at d2
    refine ⟨?_, by rw [fl_comm]; exact h1⟩
    -- the square on `t, x` with three vertices `u^t`, `u`, `u^{tx}` in `V`
    have := hsq (fl u t) t x htx
      (cube_pair.2 ⟨d1, by rwa [fl_fl], d3, by rwa [← fl_fl_eq htx, fl_fl]⟩)
      hV.2.start (by rw [fl_fl]; exact hV.1) h1.start
    rwa [fl_fl] at this

/-- **Lemma 3.1**, the induction on the length of a walk in `V`. -/
lemma geodesic_mem (hC : Ample C) (hVC : V ⊆ C) (hsq : SqClosed C V) (l : ℕ) :
    ∀ {u w : Finset α} {p g : List α}, p.length ≤ l → Walk V u p → endpt u p = w →
      Geo C u w g → Walk V u g := by
  induction l with
  | zero =>
    intro u w p g hl hp hw hg
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain rfl : u = w := hw
    obtain rfl : g = [] := List.length_eq_zero_iff.1 (by rw [hg.length]; simp)
    exact hp
  | succ l ih =>
    intro u w p g hl hp hw hg
    cases p with
    | nil => exact ih (Nat.zero_le _) hp hw hg
    | cons z p =>
    have hl' : p.length ≤ l := by simpa using hl
    have hu := hp.1
    have hz := hp.2.start
    by_cases hzw : z ∈ u ∆ w
    swap
    · -- `u(z) = w(z)`
      have h1 : Geo C (fl u z) w (z :: g) := by
        refine geo_cons.2 ⟨hVC hz, ?_, by rwa [fl_fl]⟩
        rw [mem_symmDiff] at hzw ⊢; rw [mem_fl]; tauto
      have := (ih hl' hp.2 hw h1).2
      rwa [fl_fl] at this
    cases g with
    | nil => exact hu
    | cons x g =>
    obtain ⟨-, hxw, hg'⟩ := geo_cons.1 hg
    -- it suffices to find a short walk from `u^x` to `w`
    suffices h : ∃ q, q.length ≤ l ∧ Walk V (fl u x) q ∧ endpt (fl u x) q = w by
      obtain ⟨q, h1, h2, h3⟩ := h
      exact ⟨hu, ih h1 h2 h3 hg'⟩
    by_cases hxz : x = z
    · subst hxz; exact ⟨p, hl', hp.2, hw⟩
    -- a geodesic from `u^z` to `w`, crossing `x` along `{a, a^x}`
    have hwV : w ∈ V := hw ▸ hp.end_mem
    obtain ⟨h, hh⟩ := F3 hC (hVC hz) (hVC hwV)
    have hhV := ih hl' hp.2 hw hh
    have hhl : h.length ≤ p.length := by rw [hh.length, ← hw]; exact length_ge p
    have hxh : x ∈ h := by
      rw [← List.mem_toFinset, hh.toFinset, symmDiff_fl hzw]
      exact mem_erase.2 ⟨hxz, hxw⟩
    obtain ⟨h₁, h₂, rfl⟩ := List.append_of_mem hxh
    obtain ⟨k1, k2⟩ := walk_append.1 hhV
    have hw' := hh.fin
    rw [endpt_append] at hw'
    have hxh₁ : x ∉ z :: h₁ := by
      have := hh.nodup
      rw [List.nodup_append] at this
      simp only [List.mem_cons, not_or]
      exact ⟨hxz, fun h => this.2.2 x h x (by simp) rfl⟩
    have hux : fl u x ∈ C := hg'.walk.start
    have ha : Walk V u (z :: h₁) := ⟨hu, k1⟩
    have hxa := mem_endpt_of_notMem (u := u) hxh₁
    simp only [List.length_append, List.length_cons] at hhl
    -- a geodesic from `u` to `a` in the reduction `C_x`
    obtain ⟨m, hm⟩ := F3 (hC.kr x (decide (x ∈ u))) (u := u) (v := endpt u (z :: h₁))
      (mem_kr.2 ⟨hVC hu, rfl, hux⟩)
      (mem_kr.2 ⟨hVC k2.1, by rw [decide_eq_decide]; exact hxa, hVC k2.2.start⟩)
    have hmV : Walk V u m := ih (by simp only [List.length_cons]; omega) ha rfl
      ⟨hm.walk.mono kr_sub, hm.nodup, hm.fin⟩
    have hml : m.length ≤ h₁.length + 1 := by
      rw [hm.length]; exact length_ge (z :: h₁)
    have hlad := ladder hsq hmV hm.walk (by rw [hm.fin]; exact k2.2.start)
    refine ⟨m ++ h₂, by rw [List.length_append]; omega, walk_append.2 ⟨hlad, ?_⟩, ?_⟩
    · rw [endpt_fl, hm.fin]; exact k2.2
    · rw [endpt_append, endpt_fl, hm.fin]; exact hw'

/-- `V` induces a connected subgraph. -/
def Conn (V : Finset (Finset α)) : Prop := ∀ u ∈ V, ∀ v ∈ V, ∃ w, Walk V u w ∧ endpt u w = v

/-- **Lemma 3.1.** Let `V ⊆ C` be connected, such that no square of `C` has exactly three vertices
in `V`. Then every geodesic of `C` between two concepts of `V` lies in `V`. -/
theorem closed (hC : Ample C) (hVC : V ⊆ C) (hconn : Conn V) (hsq : SqClosed C V)
    {u w : Finset α} (hu : u ∈ V) (hw : w ∈ V) {g : List α} (hg : Geo C u w g) : Walk V u g := by
  obtain ⟨p, hp, hpw⟩ := hconn u hu w hw
  exact geodesic_mem hC hVC hsq _ le_rfl hp hpw hg

/-! ### Proposition 3.2: the growth process -/

/-- The sets `V` that occur in the growth process started at `c₀`. -/
inductive Grows (C : Finset (Finset α)) (c₀ : Finset α) : Finset (Finset α) → Prop
  | start : Grows C c₀ {c₀}
  /-- Move (E): add a neighbour in a direction `x` that is constant on `V`. -/
  | extend {V : Finset (Finset α)} {u : Finset α} {x : α} : Grows C c₀ V → u ∈ V →
      (∀ a ∈ V, (x ∈ a ↔ x ∈ u)) → fl u x ∈ C → Grows C c₀ (insert (fl u x) V)
  /-- Move (Q): add the fourth vertex of a square of `C` with three vertices in `V`. -/
  | square {V : Finset (Finset α)} {m : Finset α} {x y : α} : Grows C c₀ V → x ≠ y →
      Cube C m {x, y} → m ∈ V → fl m x ∈ V → fl m y ∈ V → fl (fl m x) y ∉ V →
      Grows C c₀ (insert (fl (fl m x) y) V)

lemma conn_insert (h : Conn V) {u : Finset α} {x : α} (hu : u ∈ V) :
    Conn (insert (fl u x) V) := by
  have hs : V ⊆ insert (fl u x) V := subset_insert _ _
  have hx := mem_insert_self (fl u x) V
  intro a ha b hb
  rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
  · exact ⟨[], hx, rfl⟩
  · obtain ⟨w, h1, h2⟩ := h u hu b hb
    exact ⟨x :: w, ⟨hx, by rw [fl_fl]; exact h1.mono hs⟩, by rw [endpt, fl_fl, h2]⟩
  · obtain ⟨w, h1, h2⟩ := h a ha u hu
    refine ⟨w ++ [x], walk_append.2 ⟨h1.mono hs, ?_⟩, by rw [endpt_append, h2]; rfl⟩
    rw [h2]; exact ⟨hs hu, hx⟩
  · obtain ⟨w, h1, h2⟩ := h a ha b hb
    exact ⟨w, h1.mono hs, h2⟩

lemma Grows.sub {c₀ : Finset α} (h : Grows C c₀ V) (h₀ : c₀ ∈ C) : V ⊆ C := by
  induction h with
  | start => exact singleton_subset_iff.2 h₀
  | extend _ _ _ hx ih => exact insert_subset hx ih
  | square _ hxy hQ _ _ _ _ ih =>
    exact insert_subset (by rw [fl_fl_eq hxy]; exact hQ _ Subset.rfl) ih

lemma Grows.root_mem {c₀ : Finset α} (h : Grows C c₀ V) : c₀ ∈ V := by
  induction h with
  | start => exact mem_singleton_self _
  | extend _ _ _ _ ih => exact mem_insert_of_mem ih
  | square _ _ _ _ _ _ _ ih => exact mem_insert_of_mem ih

lemma Grows.conn {c₀ : Finset α} (h : Grows C c₀ V) : Conn V := by
  induction h with
  | start =>
    intro a ha b hb
    rw [mem_singleton] at ha hb; subst ha; subst hb
    exact ⟨[], mem_singleton_self _, rfl⟩
  | extend _ hu _ _ ih => exact conn_insert ih hu
  | square _ _ _ _ hx _ _ ih => exact conn_insert ih hx

lemma exists_exit {u : Finset α} {w : List α} (hu : u ∈ V)
    (hw : Walk C u w) (hv : endpt u w ∉ V) : ∃ c x, c ∈ V ∧ c ∈ C ∧ fl c x ∈ C ∧ fl c x ∉ V := by
  induction w generalizing u with
  | nil => exact absurd hu hv
  | cons x w ih =>
    by_cases h : fl u x ∈ V
    · exact ih h hw.2 hv
    · exact ⟨u, x, hu, hw.1, hw.2.start, h⟩

/-- The process does not stop before `V = C`. -/
lemma Grows.step (hC : Ample C) {c₀ : Finset α} (h₀ : c₀ ∈ C) (h : Grows C c₀ V) (hne : V ≠ C) :
    ∃ v ∈ C, v ∉ V ∧ Grows C c₀ (insert v V) := by
  by_contra hstop
  push_neg at hstop
  have hVC := h.sub h₀
  -- move (Q) is unavailable
  have hsq : SqClosed C V := by
    intro m x y hxy hQ hm hx hy
    by_contra hv
    exact hstop _ (by rw [fl_fl_eq hxy]; exact hQ _ Subset.rfl) hv (.square h hxy hQ hm hx hy hv)
  obtain ⟨d, hd, hdV⟩ : ∃ d ∈ C, d ∉ V := by
    by_contra h'; push_neg at h'; exact hne (Subset.antisymm hVC h')
  obtain ⟨p, hp⟩ := F3 hC h₀ hd
  obtain ⟨u, x, hu, huC, hxC, hxV⟩ := exists_exit h.root_mem hp.walk (by rwa [hp.fin])
  -- move (E) is unavailable
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ V, x ∈ u ∆ w := by
    by_contra h'; push_neg at h'
    refine hstop _ hxC hxV (.extend h hu (fun a ha => ?_) hxC)
    have := h' a ha
    rw [mem_symmDiff] at this; tauto
  obtain ⟨g, hg⟩ := F3 hC hxC (hVC hw)
  exact hxV (closed hC hVC h.conn hsq hu hw (geo_cons.2 ⟨huC, hwx, hg⟩)).2.start

/-- The process ends with `V = C`. -/
theorem grows_all (hC : Ample C) {c₀ : Finset α} (h₀ : c₀ ∈ C) : Grows C c₀ C := by
  have key : ∀ n V, #C - #V ≤ n → Grows C c₀ V → Grows C c₀ C := by
    intro n
    induction n with
    | zero =>
      intro V hn hV
      rwa [eq_of_subset_of_card_le (hV.sub h₀) (by omega)] at hV
    | succ n ih =>
      intro V hn hV
      by_cases hne : V = C
      · rwa [hne] at hV
      · obtain ⟨v, -, hv, hg⟩ := hV.step hC h₀ hne
        exact ih _ (by rw [card_insert_of_notMem hv]; omega) hg
  exact key _ _ le_rfl .start

/-- If adding `v` completes the shattering of `S`, then no concept of `V` has the pattern `v|_S`. -/
lemma pattern_new {v S : Finset α} (h : S ∈ (insert v V).shatterer) (h' : S ∉ V.shatterer) :
    ∀ c ∈ V, c ∩ S ≠ v ∩ S := by
  intro c hc e
  refine h' (shat_iff.2 fun t => ?_)
  obtain ⟨u, hu, hut⟩ := shat_iff.1 h t
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨c, hc, fun y hy => (inter_eq_iff.1 e y hy).trans (hut y hy)⟩
  · exact ⟨u, hu, hut⟩

lemma fl_inter {c R : Finset α} {x : α} (h : x ∉ R) : fl c x ∩ R = c ∩ R := by
  rw [inter_eq_iff]; intro y hy
  have : y ≠ x := by rintro rfl; exact h hy
  rw [mem_fl]; tauto

/-- A move (E) in direction `x` can only complete `{x}`. -/
lemma new_extend {u S : Finset α} {x : α} (hu : u ∈ V) (hx : ∀ a ∈ V, (x ∈ a ↔ x ∈ u))
    (h : S ∈ (insert (fl u x) V).shatterer) (h' : S ∉ V.shatterer) : S = {x} := by
  have hxS : x ∈ S := by
    by_contra hxS; exact pattern_new h h' u hu (fl_inter hxS).symm
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 hxS)
  rw [mem_singleton]
  by_contra hyx
  -- `u^x` is the only concept with its value at `x`, so it has both values at `y`
  have only : ∀ a ∈ insert (fl u x) V, (x ∈ a ↔ x ∉ u) → a = fl u x := by
    intro a ha hax
    refine (mem_insert.1 ha).resolve_right fun ha => ?_
    have := hx a ha; tauto
  have hxv : x ∈ fl u x ↔ x ∉ u := by simp
  obtain ⟨b, hb, hbt⟩ := shat_iff.1 h (fl (fl u x) y)
  have hbx : x ∈ b ↔ x ∈ fl u x := (hbt x hxS).trans (by
    rw [mem_fl (c := fl u x) (x := y)]; simp only [Ne.symm hyx, false_and, false_or, ne_eq,
      not_false_eq_true, true_and])
  have h3 := hbt y hy
  rw [only b hb (hbx.trans hxv), mem_fl (c := fl u x) (x := y)] at h3
  simp only [true_and, ne_eq, not_true, false_and, or_false] at h3
  exact iff_not_self h3

/-- A move (Q) in directions `x, y` can only complete sets containing `x` and `y`. -/
lemma new_square {m S : Finset α} {x y : α} (hx : fl m x ∈ V) (hy : fl m y ∈ V)
    (h : S ∈ (insert (fl (fl m x) y) V).shatterer) (h' : S ∉ V.shatterer) (h2 : #S ≤ 2)
    (hxy : x ≠ y) : S = {x, y} := by
  have hyS : y ∈ S := by
    by_contra hS; exact pattern_new h h' _ hx (fl_inter hS).symm
  have hxS : x ∈ S := by
    by_contra hS
    exact pattern_new h h' _ hy (by rw [fl_comm]; exact (fl_inter hS).symm)
  exact (eq_of_subset_of_card_le (by simp [insert_subset_iff, hxS, hyS])
    (by rwa [card_pair hxy])).symm

/-- Clash-free roots in `V`, with cubes in `C`, for the sets of size at most two shattered by `V`. -/
structure Sys (C V : Finset (Finset α)) (r : Finset α → Finset α) : Prop where
  mem : ∀ S ∈ V.shatterer, #S ≤ 2 → r S ∈ V
  cube : ∀ S ∈ V.shatterer, #S ≤ 2 → Cube C (r S) S
  noclash : ∀ S ∈ V.shatterer, ∀ R ∈ V.shatterer, #S ≤ 2 → #R ≤ 2 → S ≠ R →
    r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R)

/-- If the added concept `v` completes at most one set of size at most two, it can be made the root
of that set. -/
lemma Sys.insert {r : Finset α → Finset α} (h : Sys C V r) {v T : Finset α}
    (hT : ∀ S ∈ (insert v V).shatterer, S ∉ V.shatterer → #S ≤ 2 → S = T) (hv : Cube C v T) :
    Sys C (insert v V) (fun S => if S ∈ V.shatterer then r S else v) := by
  have cross : ∀ {S R}, S ∈ V.shatterer → R ∈ (Insert.insert v V).shatterer → R ∉ V.shatterer →
      #S ≤ 2 → r S ∩ (S ∪ R) ≠ v ∩ (S ∪ R) := fun hS hR hR' h2 e =>
    pattern_new hR hR' _ (h.mem _ hS h2) (inter_mono_eq subset_union_right e)
  constructor
  · intro S _ h2; dsimp only; split_ifs with h'
    · exact mem_insert_of_mem (h.mem S h' h2)
    · exact mem_insert_self _ _
  · intro S hS h2; dsimp only; split_ifs with h'
    · exact h.cube S h' h2
    · rw [hT S hS h' h2]; exact hv
  · intro S hS R hR hS2 hR2 hne; dsimp only; split_ifs with h1 h2 h2
    · exact h.noclash S h1 R h2 hS2 hR2 hne
    · exact cross h1 hR h2 hS2
    · rw [union_comm]; exact (cross h2 hS h1 hR2).symm
    · exact absurd ((hT S hS h1 hS2).trans (hT R hR h2 hR2).symm) hne

/-- The roots defined by the order in which the concepts enter `V`. -/
lemma Grows.sys {c₀ : Finset α} (h₀ : c₀ ∈ C) (h : Grows C c₀ V) :
    ∃ r, r ∅ = c₀ ∧ Sys C V r := by
  have h0 : ∀ {V}, Grows C c₀ V → ∅ ∈ V.shatterer := fun h => empty_shat ⟨_, h.root_mem⟩
  induction h with
  | start =>
    have key : ∀ S ∈ ({c₀} : Finset (Finset α)).shatterer, S = ∅ := by
      intro S hS; by_contra hne
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨a, ha, ea⟩ := shat_iff.1 hS {y}
      obtain ⟨b, hb, eb⟩ := shat_iff.1 hS ∅
      rw [mem_singleton] at ha hb; subst ha; subst hb
      have h1 := ea y hy; have h2 := eb y hy
      simp only [mem_singleton, notMem_empty] at h1 h2; tauto
    refine ⟨fun _ => c₀, rfl, fun _ _ _ => mem_singleton_self _, ?_, ?_⟩
    · intro S hS _ T hT
      rw [key S hS, subset_empty] at hT; rw [hT, symmDiff_empty']; exact h₀
    · intro S hS R hR _ _ hne; exact absurd ((key S hS).trans (key R hR).symm) hne
  | @extend V u x hV hu hx hxC ih =>
    obtain ⟨r, hr, hs⟩ := ih
    refine ⟨_, ?_, hs.insert (T := {x}) (fun S hS hS' _ => new_extend hu hx hS hS') ?_⟩
    · simp only [if_pos (h0 hV)]; exact hr
    · intro T hT
      rcases subset_singleton_iff.1 hT with rfl | rfl
      · rw [symmDiff_empty']; exact hxC
      · change fl (fl u x) x ∈ C; rw [fl_fl]; exact hV.sub h₀ hu
  | @square V m x y hV hxy hQ hm hx hy hv ih =>
    obtain ⟨r, hr, hs⟩ := ih
    refine ⟨_, ?_, hs.insert (T := {x, y})
      (fun S hS hS' h2 => new_square hx hy hS hS' h2 hxy) ?_⟩
    · simp only [if_pos (h0 hV)]; exact hr
    · intro T hT
      rw [fl_fl_eq hxy, symmDiff_assoc]
      refine hQ _ fun z hz => ?_
      rcases mem_symmDiff.1 hz with h | h
      · exact h.1
      · exact hT h.1

/-- **Proposition 3.2.** Any `c₀ ∈ C` extends, as the root of `∅`, to a clash-free system on the
shattered sets of size at most two. -/
theorem prop_two (hC : Ample C) {c₀ : Finset α} (h₀ : c₀ ∈ C) : ∃ r : Finset α → Finset α,
    r ∅ = c₀ ∧ (∀ S ∈ C.shatterer, #S ≤ 2 → Cube C (r S) S) ∧
    ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, #S ≤ 2 → #R ≤ 2 → S ≠ R →
      r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R) := by
  obtain ⟨r, hr, hs⟩ := (grows_all hC h₀).sys h₀
  exact ⟨r, hr, hs.cube, hs.noclash⟩

end Ample3
