import Target

abbrev GridPoint := ℕ × ℕ

theorem animal_all_lower_levels (S : Finset GridPoint) (hS : fourAnimal S)
    (p : GridPoint) (hp : p ∈ S) : ∀ k ≤ p.2, ∃ q ∈ S, q.2 = k := by
  have general (a : ℕ) : ∀ p : GridPoint, p ∈ S → p.2 = a →
      ∀ k ≤ a, ∃ q ∈ S, q.2 = k := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro p hp ha k hk
      by_cases he : k = a
      · exact ⟨p, hp, ha.trans he.symm⟩
      · have hl : k < a := lt_of_le_of_ne hk he
        rcases hS.2 p hp with hp0 | ⟨q, hq, d, _, hd⟩
        · rw [hp0] at ha
          simp at ha
          omega
        · have hqd : q.2 + 1 = a := by
            rw [hd] at ha
            exact ha
          exact ih q.2 (by omega) q hq rfl k (by omega)
  exact general p.2 p hp rfl

theorem animal_grid_bound (S : Finset GridPoint) (hS : fourAnimal S)
    (hl : ∀ p ∈ S, leftHalf p) (n : ℕ) (hcard : S.card = n + 1) :
    S ⊆ Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1) := by
  intro p hp
  have hi : Finset.range (p.2 + 1) ⊆ S.image Prod.snd := by
    intro k hk
    obtain ⟨q, hq, h⟩ := animal_all_lower_levels S hS p hp k
      (by have := Finset.mem_range.mp hk; omega)
    exact Finset.mem_image.mpr ⟨q, hq, h⟩
  have hlevel := (Finset.card_le_card hi).trans Finset.card_image_le
  have hy : p.2 < n + 1 := by
    rw [Finset.card_range, hcard] at hlevel
    omega
  have hx : p.1 < 3 * n + 1 := by
    have h := hl p hp
    unfold leftHalf at h
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩

theorem child_mem_iff (p q : GridPoint) (seen : Finset GridPoint) :
    q ∈ unseenChildren p seen ↔
      (∃ d : ℕ, d ≤ 3 ∧ q = (p.1 + d, p.2 + 1)) ∧ leftHalf q ∧ q ∉ seen := by
  unfold unseenChildren leftHalf
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d, h, hd⟩, hq, hseen⟩
    exact ⟨⟨d, by omega, hd.symm⟩, hq, hseen⟩
  · rintro ⟨⟨d, h, hd⟩, hq, hseen⟩
    exact ⟨⟨d, by omega, hd.symm⟩, hq, hseen⟩


def growsFrom (p q : GridPoint) : Prop :=
  ∃ d : ℕ, d ≤ 3 ∧ q = (p.1 + d, p.2 + 1)

def attachedTo (chosen : Finset GridPoint) (p : GridPoint) : Prop :=
  p = (0, 0) ∨ ∃ parent ∈ chosen, growsFrom parent p

structure GrowthState (chosen : Finset GridPoint) (pending : List GridPoint)
    (seen : Finset GridPoint) : Prop where
  originSeen : (0, 0) ∈ seen
  originChosen : chosen.Nonempty → (0, 0) ∈ chosen
  chosenValid : ∀ p ∈ chosen, leftHalf p ∧ attachedTo chosen p
  chosenSeen : chosen ⊆ seen
  pendingValid : ∀ p ∈ pending, leftHalf p ∧ attachedTo chosen p
  pendingSeen : ∀ p ∈ pending, p ∈ seen
  pendingUnchosen : ∀ p ∈ pending, p ∉ chosen
  pendingNodup : pending.Nodup
  childrenSeen : ∀ p ∈ chosen, ∀ q, growsFrom p q → leftHalf q → q ∈ seen

theorem attached_mono {a b : Finset GridPoint} (h : a ⊆ b) (p : GridPoint) :
    attachedTo a p → attachedTo b p := by
  rintro (hp | ⟨parent, hparent, hd⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨parent, h hparent, hd⟩

theorem unseen_nodup (p : GridPoint) (seen : Finset GridPoint) :
    (unseenChildren p seen).Nodup := by
  unfold unseenChildren
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro a b h
    have hfirst := congrArg Prod.fst h
    simp at hfirst
    exact hfirst
  · exact List.nodup_range

theorem skip_state {chosen : Finset GridPoint} {p : GridPoint} {rest : List GridPoint}
    {seen : Finset GridPoint} (h : GrowthState chosen (p :: rest) seen) :
    GrowthState chosen rest seen where
  originSeen := h.originSeen
  originChosen := h.originChosen
  chosenValid := h.chosenValid
  chosenSeen := h.chosenSeen
  pendingValid := fun q hq => h.pendingValid q (List.mem_cons_of_mem _ hq)
  pendingSeen := fun q hq => h.pendingSeen q (List.mem_cons_of_mem _ hq)
  pendingUnchosen := fun q hq => h.pendingUnchosen q (List.mem_cons_of_mem _ hq)
  pendingNodup := h.pendingNodup.tail
  childrenSeen := h.childrenSeen

theorem choose_state {chosen : Finset GridPoint} {p : GridPoint} {rest : List GridPoint}
    {seen : Finset GridPoint} (h : GrowthState chosen (p :: rest) seen) :
    GrowthState (insert p chosen) ((unseenChildren p seen).reverse ++ rest)
      (seen ∪ (unseenChildren p seen).toFinset) := by
  let fresh := unseenChildren p seen
  have hp : p ∈ p :: rest := List.mem_cons_self
  have hins : chosen ⊆ insert p chosen := Finset.subset_insert _ _
  have hpn := h.pendingNodup
  rw [List.nodup_cons] at hpn
  refine ⟨Finset.mem_union_left _ h.originSeen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rcases (h.pendingValid p hp).2 with rfl | ⟨q, hq, _⟩
    · exact Finset.mem_insert_self _ _
    · exact hins (h.originChosen ⟨q, hq⟩)
  · intro q hq
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      exact ⟨(h.pendingValid p hp).1, attached_mono hins p (h.pendingValid p hp).2⟩
    · exact ⟨(h.chosenValid q hq).1, attached_mono hins q (h.chosenValid q hq).2⟩
  · intro q hq
    apply Finset.mem_union_left
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      exact h.pendingSeen p hp
    · exact h.chosenSeen hq
  · intro q hq
    rw [List.mem_append, List.mem_reverse] at hq
    rcases hq with hfresh | hrest
    · have hc := (child_mem_iff p q seen).mp hfresh
      exact ⟨hc.2.1, Or.inr ⟨p, Finset.mem_insert_self _ _, hc.1⟩⟩
    · have hv := h.pendingValid q (List.mem_cons_of_mem _ hrest)
      exact ⟨hv.1, attached_mono hins q hv.2⟩
  · intro q hq
    rw [List.mem_append, List.mem_reverse] at hq
    rcases hq with hfresh | hrest
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hfresh)
    · exact Finset.mem_union_left _ (h.pendingSeen q (List.mem_cons_of_mem _ hrest))
  · intro q hq hq'
    rw [List.mem_append, List.mem_reverse] at hq
    rcases hq with hfresh | hrest
    · apply ((child_mem_iff p q seen).mp hfresh).2.2
      rcases Finset.mem_insert.mp hq' with he | hh
      · subst q
        exact h.pendingSeen p hp
      · exact h.chosenSeen hh
    · rcases Finset.mem_insert.mp hq' with he | hh
      · subst q
        exact hpn.1 hrest
      · exact h.pendingUnchosen q (List.mem_cons_of_mem _ hrest) hh
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (unseen_nodup p seen), hpn.2, ?_⟩
    intro q hq r hrest he
    subst r
    have hfresh := List.mem_reverse.mp hq
    exact ((child_mem_iff p q seen).mp hfresh).2.2
      (h.pendingSeen q (List.mem_cons_of_mem _ hrest))
  · intro q hq r hr hl
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      by_cases hs : r ∈ seen
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((child_mem_iff p r seen).mpr ⟨hr, hl, hs⟩))
    · exact Finset.mem_union_left _ (h.childrenSeen q hq r hr hl)


noncomputable def animalFamily (n : ℕ) : Finset (Finset GridPoint) := by
  classical
  exact (((Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).powerset).filter
    (fun S => S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, leftHalf p))

theorem animalFamily_mem {n : ℕ} {S : Finset GridPoint} :
    S ∈ animalFamily n ↔ S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, leftHalf p := by
  classical
  unfold animalFamily
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨hcard, hS, hl⟩
    exact ⟨animal_grid_bound S hS hl n hcard, hcard, hS, hl⟩

noncomputable def extensions (n : ℕ) (chosen : Finset GridPoint)
    (pending : List GridPoint) (seen : Finset GridPoint) : Finset (Finset GridPoint) := by
  classical
  exact (animalFamily n).filter fun S =>
    chosen ⊆ S ∧ ∀ q ∈ S, q ∈ seen → q ∈ chosen ∨ q ∈ pending

theorem mem_extensions {n : ℕ} {chosen S : Finset GridPoint}
    {pending : List GridPoint} {seen : Finset GridPoint} :
    S ∈ extensions n chosen pending seen ↔
      S ∈ animalFamily n ∧ chosen ⊆ S ∧ ∀ q ∈ S, q ∈ seen → q ∈ chosen ∨ q ∈ pending := by
  unfold extensions
  rw [Finset.mem_filter]

theorem choose_extensions {n : ℕ} {chosen seen : Finset GridPoint}
    {p : GridPoint} {rest : List GridPoint} :
    extensions n (insert p chosen) ((unseenChildren p seen).reverse ++ rest)
      (seen ∪ (unseenChildren p seen).toFinset) =
      (extensions n chosen (p :: rest) seen).filter (fun S => p ∈ S) := by
  classical
  ext S
  simp only [Finset.mem_filter, mem_extensions]
  constructor
  · rintro ⟨hS, hchosen, hall⟩
    refine ⟨⟨hS, (Finset.subset_insert _ _).trans hchosen, ?_⟩,
      hchosen (Finset.mem_insert_self _ _)⟩
    intro q hq hqseen
    rcases hall q hq (Finset.mem_union_left _ hqseen) with hqchosen | hqnext
    · rcases Finset.mem_insert.mp hqchosen with eq | hc
      · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
      · exact Or.inl hc
    · rw [List.mem_append, List.mem_reverse] at hqnext
      rcases hqnext with hf | hr
      · exact (((child_mem_iff p q seen).mp hf).2.2 hqseen).elim
      · exact Or.inr (List.mem_cons_of_mem _ hr)
  · rintro ⟨⟨hS, hchosen, hall⟩, hp⟩
    refine ⟨hS, Finset.insert_subset hp hchosen, ?_⟩
    intro q hq hqseen
    rcases Finset.mem_union.mp hqseen with ho | hf
    · rcases hall q hq ho with hc | hn
      · exact Or.inl (Finset.mem_insert_of_mem hc)
      · rcases List.mem_cons.mp hn with he | hr
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl he))
        · exact Or.inr (List.mem_append.mpr (Or.inr hr))
    · exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (List.mem_toFinset.mp hf))))

theorem skip_extensions {n : ℕ} {chosen seen : Finset GridPoint}
    {p : GridPoint} {rest : List GridPoint} (h : GrowthState chosen (p :: rest) seen) :
    extensions n chosen rest seen =
      (extensions n chosen (p :: rest) seen).filter (fun S => p ∉ S) := by
  classical
  ext S
  simp only [Finset.mem_filter, mem_extensions]
  constructor
  · rintro ⟨hS, hc, hall⟩
    refine ⟨⟨hS, hc, ?_⟩, ?_⟩
    · intro q hq hs
      exact (hall q hq hs).imp_right (List.mem_cons_of_mem _)
    · intro hp
      have pp : p ∈ p :: rest := List.mem_cons_self
      have hrest := (List.nodup_cons.mp h.pendingNodup).1
      exact (hall p hp (h.pendingSeen p pp)).elim (h.pendingUnchosen p pp) hrest
  · rintro ⟨⟨hS, hc, hall⟩, hp⟩
    refine ⟨hS, hc, ?_⟩
    intro q hq hs
    rcases hall q hq hs with hqchosen | hqn
    · exact Or.inl hqchosen
    · rcases List.mem_cons.mp hqn with rfl | hr
      · exact (hp hq).elim
      · exact Or.inr hr

theorem extensions_split {n : ℕ} {chosen seen : Finset GridPoint}
    {p : GridPoint} {rest : List GridPoint} (h : GrowthState chosen (p :: rest) seen) :
    (extensions n (insert p chosen) ((unseenChildren p seen).reverse ++ rest)
        (seen ∪ (unseenChildren p seen).toFinset)).card +
      (extensions n chosen rest seen).card = (extensions n chosen (p :: rest) seen).card := by
  classical
  rw [choose_extensions, skip_extensions h]
  exact Finset.card_filter_add_card_filter_not (fun S : Finset GridPoint => p ∈ S)

theorem empty_pending_forces_eq {n : ℕ} {chosen S seen : Finset GridPoint}
    (h : GrowthState chosen [] seen) (hs : S ∈ extensions n chosen [] seen) : S = chosen := by
  obtain ⟨hS, hchosen, hall⟩ := mem_extensions.mp hs
  have hanimal := (animalFamily_mem.mp hS).2.1
  have hside := (animalFamily_mem.mp hS).2.2
  have claim (height : ℕ) : ∀ p : GridPoint, p ∈ S → p.2 = height → p ∈ chosen := by
    induction height using Nat.strong_induction_on with
    | h height ih =>
      intro p hp hh
      have hpseen : p ∈ seen := by
        rcases hanimal.2 p hp with he | ⟨q, hq, d, hd, he⟩
        · simpa [he] using h.originSeen
        · have hheight : q.2 < height := by rw [he] at hh; omega
          exact h.childrenSeen q (ih q.2 hheight q hq rfl) p ⟨d, hd, he⟩ (hside p hp)
      exact (hall p hp hpseen).elim id (fun hn => (List.not_mem_nil hn).elim)
  exact Finset.Subset.antisymm (fun p hp => claim p.2 p hp rfl) hchosen

theorem animal_chosen {chosen seen : Finset GridPoint} {pending : List GridPoint}
    (h : GrowthState chosen pending seen) (hne : chosen.Nonempty) : fourAnimal chosen :=
  ⟨h.originChosen hne, fun p hp => (h.chosenValid p hp).2⟩

theorem zero_fuel_extensions {n : ℕ} {chosen seen : Finset GridPoint} {pending : List GridPoint}
    (h : GrowthState chosen pending seen) (hc : chosen.card = n + 1) :
    (extensions n chosen pending seen).card = 1 := by
  classical
  have hne : chosen.Nonempty := Finset.card_pos.mp (by omega)
  have one : chosen ∈ extensions n chosen pending seen := by
    apply mem_extensions.mpr
    exact ⟨animalFamily_mem.mpr ⟨hc, animal_chosen h hne, fun q hq => (h.chosenValid q hq).1⟩,
      Finset.Subset.rfl, fun q hq _ => Or.inl hq⟩
  have all : extensions n chosen pending seen = {chosen} := by
    ext S
    constructor
    · intro hs
      obtain ⟨hS, hsub, _⟩ := mem_extensions.mp hs
      have h₁ := (animalFamily_mem.mp hS).1
      exact Finset.mem_singleton.mpr
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · intro hs
      rw [Finset.mem_singleton.mp hs]
      exact one
  simp [all]

theorem empty_pending_extensions {n k : ℕ} {chosen seen : Finset GridPoint}
    (h : GrowthState chosen [] seen) (hc : chosen.card + (k + 1) = n + 1) :
    extensions n chosen [] seen = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hs
  have c := (animalFamily_mem.mp (mem_extensions.mp hs).1).1
  rw [empty_pending_forces_eq h hs] at c
  omega

theorem growth_count_extensions (n k : ℕ) (chosen : Finset GridPoint)
    (pending : List GridPoint) (seen : Finset GridPoint)
    (h : GrowthState chosen pending seen) (hc : chosen.card + k = n + 1) :
    growthCount k pending seen = (extensions n chosen pending seen).card := by
  induction k generalizing chosen pending seen with
  | zero =>
    rw [growthCount]
    exact (zero_fuel_extensions h (by omega)).symm
  | succ k ih =>
    rw [growthCount]
    induction pending with
    | nil =>
      rw [scanFrontier, empty_pending_extensions h hc, Finset.card_empty]
    | cons p rest scan =>
      rw [scanFrontier]
      have selected : (insert p chosen).card + k = n + 1 := by
        rw [Finset.card_insert_of_notMem (h.pendingUnchosen _ List.mem_cons_self)]
        omega
      rw [ih (insert p chosen) _ _ (choose_state h) selected, scan (skip_state h)]
      exact extensions_split h

theorem initial_state : GrowthState (∅ : Finset GridPoint) [(0, 0)] {(0, 0)} := by
  constructor <;> simp [attachedTo, leftHalf]

theorem initial_extensions (n : ℕ) :
    extensions n ∅ [(0, 0)] {(0, 0)} = animalFamily n := by
  ext S
  rw [mem_extensions]
  simp only [Finset.empty_subset, true_and, Finset.notMem_empty, List.mem_singleton,
    Finset.mem_singleton, false_or]
  exact ⟨And.left, fun h => ⟨h, fun _ _ eq => eq⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  rw [growth_count_extensions n (n + 1) ∅ [(0, 0)] {(0, 0)} initial_state (by simp)]
  rw [initial_extensions]
  rfl
