import Ample3.Basic

/-!
# Section 4: clashes are local
-/

open Finset
open scoped symmDiff

namespace Ample3
variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)}

/-- The hypothesis of Theorem 4.1: a system on `C` such that no two distinct sets `S, R` whose union
is shattered clash. -/
structure LocalSys (C : Finset (Finset α)) (r : Finset α → Finset α) : Prop where
  cube : ∀ S ∈ C.shatterer, Cube C (r S) S
  loc : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, S ∪ R ∈ C.shatterer → S ≠ R →
    r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R)

/-- Projections: the hypothesis passes to restrictions. -/
lemma LocalSys.restrict {r : Finset α → Finset α} (h : LocalSys C r) (Y : Finset α) :
    LocalSys (C.image (· ∩ Y)) (fun S => r S ∩ Y) := by
  have key : ∀ {S}, S ∈ (C.image (· ∩ Y)).shatterer → S ∈ C.shatterer ∧ S ⊆ Y := by
    intro S hS; rw [shat_restrict] at hS; exact mem_filter.1 hS
  constructor
  · intro S hS T hT
    obtain ⟨h1, h2⟩ := key hS
    refine mem_image.2 ⟨_, h.cube S h1 T hT, ?_⟩
    ext y; have := @hT y; have := @h2 y
    simp only [mem_inter, mem_symmDiff]; tauto
  · intro S hS R hR hU hne e
    refine h.loc S (key hS).1 R (key hR).1 (key hU).1 hne ?_
    rwa [inter_assoc, inter_assoc, inter_eq_right.2 (key hU).2] at e

/-- Reductions: the hypothesis passes to the reduction `C_y`. Here `proj` is (1) in the paper. -/
lemma LocalSys.reduce (hC : Ample C) {r : Finset α → Finset α} (h : LocalSys C r) {y : α}
    (proj : ∀ W, y ∉ W → Set.BijOn (fun S => r S ∩ W) {S | S ∈ C.shatterer ∧ S ⊆ W}
      {p | ∃ u ∈ C, u ∩ W = p}) :
    LocalSys (kr C y false) (fun S => (r (insert y S)).erase y) := by
  have key : ∀ {S}, S ∈ (kr C y false).shatterer → y ∉ S ∧ insert y S ∈ C.shatterer :=
    fun hS => (shat_kr hC).1 hS
  constructor
  · intro S hS T hT
    obtain ⟨hy, hS'⟩ := key hS
    have hyT : y ∉ T := fun h => hy (hT h)
    have h1 := h.cube _ hS' T (hT.trans (subset_insert _ _))
    have h2 := h.cube _ hS' (insert y T) (insert_subset_insert _ hT)
    have e : fl (r (insert y S) ∆ T) y = r (insert y S) ∆ insert y T := by
      ext z; simp only [mem_fl, mem_symmDiff, mem_insert]
      by_cases hz : z = y
      · subst hz; tauto
      · tauto
    rw [← e] at h2
    convert erase_mem_kr h1 h2 using 1
    ext z; simp only [mem_symmDiff, mem_erase]
    by_cases hz : z = y
    · subst hz; tauto
    · tauto
  · intro S hS S' hS' hU hne e
    obtain ⟨hy, h1⟩ := key hS
    obtain ⟨hy', h1'⟩ := key hS'
    obtain ⟨hyW, hW⟩ := key hU
    -- the roots of `S ∪ {y}` and `S' ∪ {y}` agree on `W = S ∪ S'`
    have e : r (insert y S) ∩ (S ∪ S') = r (insert y S') ∩ (S ∪ S') := by
      rw [inter_eq_iff] at e ⊢
      intro z hz
      have hzy : z ≠ y := by rintro rfl; exact hyW hz
      simpa [hzy] using e z hz
    obtain ⟨R, ⟨hR, hRW⟩, eR⟩ := (proj _ hyW).surjOn ⟨_, (h.cube _ h1).self, rfl⟩
    have hyR : y ∉ R := fun h => hyW (hRW h)
    -- two roots agreeing on `W` and at `y` belong to the same set
    have clash : ∀ {A B}, A ∈ C.shatterer → B ∈ C.shatterer → A ⊆ insert y (S ∪ S') →
        B ⊆ insert y (S ∪ S') → r A ∩ (S ∪ S') = r B ∩ (S ∪ S') → (y ∈ r A ↔ y ∈ r B) → A = B := by
      intro A B hA hB hAW hBW e hy
      by_contra hne
      have hAB := union_subset hAW hBW
      refine h.loc A hA B hB (shat_sub hAB hW) hne (inter_mono_eq hAB ?_)
      rw [inter_eq_iff] at e ⊢
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hy
      · exact e z hz
    have s1 : insert y S ⊆ insert y (S ∪ S') := insert_subset_insert _ subset_union_left
    have s2 : insert y S' ⊆ insert y (S ∪ S') := insert_subset_insert _ subset_union_right
    have s3 : R ⊆ insert y (S ∪ S') := hRW.trans (subset_insert _ _)
    have hdis : ¬ (y ∈ r (insert y S) ↔ y ∈ r (insert y S')) := by
      intro hi; apply hne
      rw [← erase_insert hy, clash h1 h1' s1 s2 e hi, erase_insert hy']
    by_cases hi : y ∈ r R ↔ y ∈ r (insert y S)
    · exact hyR (clash hR h1 s3 s1 eR hi ▸ mem_insert_self _ _)
    · exact hyR (clash hR h1' s3 s2 (eR.trans e) (by tauto) ▸ mem_insert_self _ _)

/-- `m(u)`: the number of shattered sets with root `u`. -/
def mult (C : Finset (Finset α)) (r : Finset α → Finset α) (u : Finset α) : ℕ :=
  #(C.shatterer.filter fun S => r S = u)

/-- Multiplicities: exactly one `S ∌ y` has its root in `{u, u^y}`. -/
lemma one_without {G : Finset α} (hG : ∀ c ∈ C, c ⊆ G) {r : Finset α → Finset α}
    (mem : ∀ S ∈ C.shatterer, r S ∈ C) {y : α}
    (hb : Set.BijOn (fun S => r S ∩ G.erase y) {S | S ∈ C.shatterer ∧ S ⊆ G.erase y}
      {p | ∃ u ∈ C, u ∩ G.erase y = p}) {u : Finset α} (hu : u ∈ C) :
    #(C.shatterer.filter fun S => (r S = u ∨ r S = fl u y) ∧ y ∉ S) = 1 := by
  have hiff : ∀ {c}, c ∈ C → c ∩ G.erase y = c.erase y := by
    intro c hc; rw [inter_erase, inter_eq_left.2 (hG c hc)]
  obtain ⟨Q, ⟨hQ, hQY⟩, e⟩ := hb.surjOn ⟨u, hu, rfl⟩
  dsimp only at e
  rw [hiff hu, hiff (mem Q hQ)] at e
  rw [card_eq_one]
  refine ⟨Q, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hQ, ?_, ?_⟩, ?_⟩⟩
  · rcases erase_eq_erase e.symm with h | h
    · exact .inl h.symm
    · exact .inr h
  · intro h; exact (mem_erase.1 (hQY h)).1 rfl
  · intro S hS
    obtain ⟨hS, h1, hyS⟩ := mem_filter.1 hS
    refine hb.injOn ⟨hS, subset_erase.2 ⟨shat_subset_ground hG hS, hyS⟩⟩ ⟨hQ, hQY⟩ ?_
    dsimp only
    rw [hiff (mem S hS), hiff (mem Q hQ), e]
    rcases h1 with h1 | h1 <;> rw [h1]
    exact erase_fl u y

/-- Multiplicities: if `u^y ∈ C`, exactly one `S ∋ y` has its root in `{u, u^y}`. -/
lemma one_with (hC : Ample C) {G : Finset α} (hG : ∀ c ∈ C, c ⊆ G) {r : Finset α → Finset α}
    {y : α} (hR : Rep (kr C y false) (fun S => (r (insert y S)).erase y))
    {u : Finset α} (hu : u ∈ C) (hv : fl u y ∈ C) :
    #(C.shatterer.filter fun S => (r S = u ∨ r S = fl u y) ∧ ¬ y ∉ S) = 1 := by
  have hKG : ∀ c ∈ kr C y false, c ⊆ G.erase y := by
    intro c hc; obtain ⟨h1, h2, -⟩ := mem_kr.1 hc
    exact subset_erase.2 ⟨hG c h1, by simpa using h2⟩
  have hb := hR.bijOn (hC.kr y false) (G.erase y)
  obtain ⟨S, ⟨hS, hSY⟩, e⟩ := hb.surjOn ⟨_, erase_mem_kr hu hv, rfl⟩
  dsimp only at e
  obtain ⟨-, hS'⟩ := (shat_kr hC).1 hS
  rw [inter_eq_left.2 (hKG _ (hR.cube S hS).self),
    inter_eq_left.2 (hKG _ (erase_mem_kr hu hv))] at e
  rw [card_eq_one]
  refine ⟨insert y S, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hS', ?_, by simp⟩, ?_⟩⟩
  · rcases erase_eq_erase e.symm with h | h
    · exact .inl h.symm
    · exact .inr h
  · intro R hR'
    obtain ⟨hR', h1, hyR⟩ := mem_filter.1 hR'
    rw [not_not] at hyR
    have hRK : R.erase y ∈ (kr C y false).shatterer :=
      (shat_kr hC).2 ⟨by simp, by rwa [insert_erase hyR]⟩
    rw [← hb.injOn ⟨hRK, shat_subset_ground hKG hRK⟩ ⟨hS, hSY⟩ ?_, insert_erase hyR]
    dsimp only
    rw [insert_erase hyR, e]
    congr 1
    rcases h1 with h1 | h1 <;> rw [h1]
    exact erase_fl u y

/-- Multiplicities are all 1: if `m(u) + m(u^y) = 2` on edges and `m(u) = 1` whenever `u^y ∉ C` for some `y`,
then `m = 1`, unless `C` is the whole cube on `G`. -/
lemma mult_eq_one {G : Finset α} (hGC : G ∉ C.shatterer) {r : Finset α → Finset α}
    (edge : ∀ u ∈ C, ∀ y ∈ G, fl u y ∈ C → mult C r u + mult C r (fl u y) = 2)
    (edge' : ∀ u ∈ C, ∀ y ∈ G, fl u y ∉ C → mult C r u = 1) : ∀ u ∈ C, mult C r u = 1 := by
  intro u hu
  by_contra hm
  have spread : ∀ T ⊆ G, u ∆ T ∈ C ∧ mult C r (u ∆ T) ≠ 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [symmDiff_empty']; exact ⟨hu, hm⟩
    | insert y T hyT ihT =>
      intro hT
      obtain ⟨h1, h2⟩ := ihT ((subset_insert _ _).trans hT)
      have hy : y ∈ G := hT (mem_insert_self _ _)
      have e : u ∆ insert y T = fl (u ∆ T) y := by
        ext z; simp only [mem_fl, mem_symmDiff, mem_insert]
        by_cases hz : z = y
        · subst hz; tauto
        · tauto
      have h3 : fl (u ∆ T) y ∈ C := by
        by_contra h3; exact h2 (edge' _ h1 y hy h3)
      have h4 := edge _ h1 y hy h3
      rw [e]; exact ⟨h3, by omega⟩
  exact hGC (Cube.shat (c := u) fun T hT => (spread T hT).1)

/-- **Theorem 4.1**, by induction on the ground set `G`. -/
lemma local_rep_aux (G : Finset α) : ∀ (C : Finset (Finset α)) (r : Finset α → Finset α),
    (∀ c ∈ C, c ⊆ G) → Ample C → LocalSys C r → Rep C r := by
  induction G using Finset.strongInduction with
  | H G ih =>
  intro C r hG hC h
  have hSG : ∀ {S}, S ∈ C.shatterer → S ⊆ G := fun hS => shat_subset_ground hG hS
  by_cases hGC : G ∈ C.shatterer
  · exact ⟨h.cube, fun S hS R hR =>
      h.loc S hS R hR (shat_sub (union_subset (hSG hS) (hSG hR)) hGC)⟩
  have mem : ∀ S ∈ C.shatterer, r S ∈ C := fun S hS => (h.cube S hS).self
  -- the projections: (1) in the paper
  have proj : ∀ y ∈ G, ∀ W, y ∉ W → Set.BijOn (fun S => r S ∩ W)
      {S | S ∈ C.shatterer ∧ S ⊆ W} {p | ∃ u ∈ C, u ∩ W = p} := by
    intro y hy W hyW
    have hlt : G ∩ W ⊂ G := (ssubset_iff_of_subset inter_subset_left).2
      ⟨y, hy, fun h => hyW (mem_inter.1 h).2⟩
    have hR := ih _ hlt (C.image (· ∩ W)) _
      (by
        intro c hc; obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
        exact inter_subset_inter_right (hG b hb))
      (hC.restrict W) (h.restrict W)
    refine bijOn_of_inj hC W r (fun S hS _ => mem S hS) fun S hS R hR' hSW hRW hne e => ?_
    refine hR.noclash S (by rw [shat_restrict]; exact mem_filter.2 ⟨hS, hSW⟩) R
      (by rw [shat_restrict]; exact mem_filter.2 ⟨hR', hRW⟩) hne ?_
    exact congrArg (· ∩ (S ∪ R)) e
  have hKG : ∀ y, ∀ c ∈ kr C y false, c ⊆ G.erase y := by
    intro y c hc; obtain ⟨h1, h2, -⟩ := mem_kr.1 hc
    exact subset_erase.2 ⟨hG c h1, by simpa using h2⟩
  -- the reduction `C_y` and the multiplicities
  have edge : ∀ u ∈ C, ∀ y ∈ G, fl u y ∈ C → mult C r u + mult C r (fl u y) = 2 := by
    intro u hu y hy hv
    have h1 := one_without hG mem (proj y hy (G.erase y) (by simp)) hu
    have h2 := one_with hC hG (ih _ (erase_ssubset hy) (kr C y false) _ (hKG y) (hC.kr y false)
      (h.reduce hC (proj y hy))) hu hv
    have h3 := card_filter_add_card_filter_not
      (s := C.shatterer.filter fun S => r S = u ∨ r S = fl u y) (y ∉ ·)
    rw [filter_filter, filter_filter, h1, h2, filter_or, card_union_of_disjoint] at h3
    · exact h3.symm
    · rw [disjoint_filter]; intro S _ h4 h5
      rw [h4] at h5
      have := congrArg (y ∈ ·) h5; simp at this
  have edge' : ∀ u ∈ C, ∀ y ∈ G, fl u y ∉ C → mult C r u = 1 := by
    intro u hu y hy hv
    rw [← one_without hG mem (proj y hy (G.erase y) (by simp)) hu]
    unfold mult; congr 1
    refine filter_congr fun S hS => ⟨fun e => ⟨.inl e, fun hyS => hv ?_⟩, fun e => ?_⟩
    · rw [← e]; exact h.cube S hS {y} (singleton_subset_iff.2 hyS)
    · exact e.1.resolve_right fun e => hv (e ▸ mem S hS)
  have all := mult_eq_one hGC edge edge'
  refine ⟨h.cube, fun S hS R hR hne e => ?_⟩
  by_cases hU : S ∪ R = G
  · rw [hU, inter_eq_left.2 (hG _ (mem S hS)), inter_eq_left.2 (hG _ (mem R hR))] at e
    exact hne (card_le_one.1 (all _ (mem S hS)).le S (mem_filter.2 ⟨hS, rfl⟩) R
      (mem_filter.2 ⟨hR, e.symm⟩))
  · obtain ⟨y, hy, hyU⟩ := exists_of_ssubset
      ((union_subset (hSG hS) (hSG hR)).ssubset_of_ne hU)
    exact hne ((proj y hy _ hyU).injOn ⟨hS, subset_union_left⟩ ⟨hR, subset_union_right⟩ e)

/-- **Theorem 4.1.** If no two distinct shattered sets whose union is shattered clash, then the
system is a representation map. -/
theorem local_rep (hC : Ample C) {r : Finset α → Finset α} (h : LocalSys C r) : Rep C r :=
  local_rep_aux (C.sup id) C r (fun _ hc => le_sup (f := id) hc) hC h

/-! ### Corollary 4.2 -/

/-- Uniqueness of the `T`-cube: if no shattered set properly contains `T`, any two `T`-cubes of `C`
coincide, i.e. their base points differ only inside `T`. The induction removes the coordinates of
`T` one at a time, i.e. passes to the iterated reduction `C_T`. -/
theorem cube_unique (hC : Ample C) {T c c' : Finset α} (hmax : ∀ S ∈ C.shatterer, T ⊆ S → S = T)
    (hc : Cube C c T) (hc' : Cube C c' T) : c ∆ c' ⊆ T := by
  induction T using Finset.induction_on generalizing C c c' with
  | empty =>
    by_contra h
    have hne : c ≠ c' := by rintro rfl; simp at h
    obtain ⟨x, -, hx⟩ := F3_step hC hc.self hc'.self hne
    have hx' : {x} ∈ C.shatterer := by
      apply Cube.shat (c := c)
      intro U hU
      rcases subset_singleton_iff.1 hU with rfl | rfl
      · rw [symmDiff_empty']; exact hc.self
      · exact hx
    exact singleton_ne_empty x (hmax _ hx' (empty_subset _))
  | insert x T hxT ih =>
    have red : ∀ {b}, Cube C b (insert x T) → Cube (kr C x false) (b.erase x) T := by
      intro b hb U hU
      have hxU : x ∉ U := fun h => hxT (hU h)
      have h1 := hb U (hU.trans (subset_insert _ _))
      have h2 := hb (insert x U) (insert_subset_insert _ hU)
      have e : fl (b ∆ U) x = b ∆ insert x U := by
        ext z; simp only [mem_fl, mem_symmDiff, mem_insert]
        by_cases hz : z = x
        · subst hz; tauto
        · tauto
      rw [← e] at h2
      convert erase_mem_kr h1 h2 using 1
      ext z; simp only [mem_symmDiff, mem_erase]
      by_cases hz : z = x
      · subst hz; tauto
      · tauto
    have := ih (hC.kr x false) (by
      intro S hS hTS
      obtain ⟨hxS, hS'⟩ := (shat_kr hC).1 hS
      rw [← erase_insert hxS, hmax _ hS' (insert_subset_insert _ hTS), erase_insert hxT])
      (red hc) (red hc')
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · refine mem_insert_of_mem (this ?_)
      simp only [mem_symmDiff, mem_erase] at hz ⊢; tauto

/-- For `|T| = d` there is exactly one vertex of the `T`-cube of `C` whose pattern on `T` is not
realized by the roots of the proper subsets of `T`. -/
theorem top_unique (hC : Ample C) {d : ℕ} {r : Finset α → Finset α}
    (hlow : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, #S < d → #R < d → S ≠ R →
      r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R)) (hVC : ∀ S ∈ C.shatterer, #S ≤ d)
    {T : Finset α} (hT : T ∈ C.shatterer) (hTd : #T = d) :
    ∃! t, Cube C t T ∧ ∀ S, S ⊂ T → r S ∩ T ≠ t ∩ T := by
  -- the `2^d - 1` proper subsets of `T` leave exactly one pattern on `T` unused
  have hinj : Set.InjOn (fun S => r S ∩ T) (T.ssubsets : Set (Finset α)) := by
    intro S hS R hR e
    have hS := mem_ssubsets.1 (mem_coe.1 hS)
    have hR := mem_ssubsets.1 (mem_coe.1 hR)
    by_contra hne
    exact hlow S (shat_sub hS.1 hT) R (shat_sub hR.1 hT) (hTd ▸ card_lt_card hS)
      (hTd ▸ card_lt_card hR) hne (inter_mono_eq (union_subset hS.1 hR.1) e)
  have hsub : T.ssubsets.image (fun S => r S ∩ T) ⊆ T.powerset := by
    intro p hp; obtain ⟨S, -, rfl⟩ := mem_image.1 hp
    exact mem_powerset.2 inter_subset_right
  have hone : #(T.powerset \ T.ssubsets.image (fun S => r S ∩ T)) = 1 := by
    have h1 : #T.ssubsets = #T.powerset - 1 := card_erase_of_mem (mem_powerset_self T)
    have h2 : 0 < #T.powerset := card_pos.2 ⟨T, mem_powerset_self T⟩
    rw [card_sdiff_of_subset hsub, card_image_of_injOn hinj, h1]; omega
  obtain ⟨p, hp⟩ := card_eq_one.1 hone
  obtain ⟨hpT, hpn⟩ := mem_sdiff.1 (hp ▸ mem_singleton_self p)
  rw [mem_powerset] at hpT
  have pat : ∀ {b}, (∀ S, S ⊂ T → r S ∩ T ≠ b ∩ T) → b ∩ T = p := by
    intro b hb
    rw [← mem_singleton, ← hp]
    refine mem_sdiff.2 ⟨mem_powerset.2 inter_subset_right, fun h => ?_⟩
    obtain ⟨S, hS, e⟩ := mem_image.1 h
    exact hb S (mem_ssubsets.1 hS) e
  obtain ⟨c, hc⟩ := strong_of_shat hC hT
  have hcp : (c ∆ ((c ∆ p) ∩ T)) ∩ T = p := by
    ext z; have := @hpT z
    simp only [mem_inter, mem_symmDiff]; tauto
  have hcc : Cube C (c ∆ ((c ∆ p) ∩ T)) T := by
    intro U hU
    rw [symmDiff_assoc]
    refine hc _ fun z hz => ?_
    rw [mem_symmDiff, mem_inter] at hz
    have := @hU z; tauto
  refine ⟨_, ⟨hcc, fun S hS e => hpn ?_⟩, ?_⟩
  · exact mem_image.2 ⟨S, mem_ssubsets.2 hS, e.trans hcp⟩
  rintro t ⟨ht, htp⟩
  have hdiff := cube_unique hC (fun S hS hTS =>
    (eq_of_subset_of_card_le hTS (hTd ▸ hVC S hS)).symm) ht hcc
  ext z
  by_cases hz : z ∈ T
  · exact inter_eq_iff.1 ((pat htp).trans hcp.symm) z hz
  · by_contra hne
    exact hz (hdiff (mem_symmDiff.2 (by tauto)))

/-- **Corollary 4.2.** If `VC(C) ≤ d`, every clash-free system on the shattered sets of size `< d`
extends uniquely to a representation map. (`r` is only relevant on shattered sets.) -/
theorem extend_unique (hC : Ample C) (d : ℕ) (hVC : ∀ S ∈ C.shatterer, #S ≤ d)
    (r : Finset α → Finset α) (hcube : ∀ S ∈ C.shatterer, #S < d → Cube C (r S) S)
    (hlow : ∀ S ∈ C.shatterer, ∀ R ∈ C.shatterer, #S < d → #R < d → S ≠ R →
      r S ∩ (S ∪ R) ≠ r R ∩ (S ∪ R)) :
    ∃ r', (Rep C r' ∧ ∀ S ∈ C.shatterer, #S < d → r' S = r S) ∧
      ∀ r'', Rep C r'' → (∀ S ∈ C.shatterer, #S < d → r'' S = r S) →
        ∀ S ∈ C.shatterer, r'' S = r' S := by
  have ex : ∀ T, ∃ t, T ∈ C.shatterer → #T = d →
      (Cube C t T ∧ ∀ S, S ⊂ T → r S ∩ T ≠ t ∩ T) ∧
        ∀ t', (Cube C t' T ∧ ∀ S, S ⊂ T → r S ∩ T ≠ t' ∩ T) → t' = t := by
    intro T
    by_cases h : T ∈ C.shatterer ∧ #T = d
    · obtain ⟨t, h1, h2⟩ := top_unique hC hlow hVC h.1 h.2
      exact ⟨t, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose t ht using ex
  have big : ∀ {S}, S ∈ C.shatterer → ¬ #S < d → #S = d := fun hS h =>
    le_antisymm (hVC _ hS) (not_lt.1 h)
  refine ⟨fun S => if #S < d then r S else t S,
    ⟨local_rep hC ⟨?_, ?_⟩, fun S _ hS => if_pos hS⟩, ?_⟩
  · intro S hS; dsimp only; split_ifs with h
    · exact hcube S hS h
    · exact (ht S hS (big hS h)).1.1
  · -- a set of size `d` equals the union, so the other set is a proper subset of it
    have top : ∀ {S R}, S ∈ C.shatterer → S ∪ R ∈ C.shatterer → S ≠ R → ¬ #S < d →
        S ∪ R = S ∧ #R < d ∧ r R ∩ S ≠ t S ∩ S := by
      intro S R hS hU hne h
      have e : S = S ∪ R := eq_of_subset_of_card_le subset_union_left
        ((hVC _ hU).trans (not_lt.1 h))
      have hRS : R ⊂ S := (e ▸ subset_union_right : R ⊆ S).ssubset_of_ne hne.symm
      exact ⟨e.symm, big hS h ▸ card_lt_card hRS, (ht S hS (big hS h)).1.2 R hRS⟩
    intro S hS R hR hU hne
    by_cases h1 : #S < d
    · by_cases h2 : #R < d
      · simp only [if_pos h1, if_pos h2]; exact hlow S hS R hR h1 h2 hne
      · obtain ⟨e, -, h3⟩ := top hR (union_comm S R ▸ hU) hne.symm h2
        simp only [if_pos h1, if_neg h2]; rw [union_comm, e]; exact h3
    · obtain ⟨e, h2, h3⟩ := top hS hU hne h1
      simp only [if_neg h1, if_pos h2]; rw [e]; exact h3.symm
  · intro r'' hr hr' S hS; dsimp only; split_ifs with h
    · exact hr' S hS h
    · have hd := big hS h
      refine (ht S hS hd).2 _ ⟨hr.cube S hS, fun R hRS e => ?_⟩
      have hR := shat_sub hRS.1 hS
      rw [← hr' R hR (hd ▸ card_lt_card hRS)] at e
      refine hr.noclash R hR S hS hRS.ne ?_
      rwa [union_eq_right.2 hRS.1]

end Ample3
