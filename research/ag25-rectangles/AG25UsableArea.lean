import AG25ArcMembership

/-- If two of the three rectangles covering the nonincidences at \(p\) share
a second point on the anchor oval, their third partner contributes at most
39 entries beyond the full anchor rectangle. -/
theorem ag25_third_rectangle_new_area_le_39 :
    ∀ (p q : Fin 25) (A B C : Finset (Fin 25)),
      let M : List ℕ :=
        [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,
         83921032,68227344,138938625,142643714,151068708,135413832,136578192,
         276906113,285345026,269748740,271061032,272670800,553914433,538452098,
         539017476,541132296,545392688]
      let hit := fun (r : Fin 25) (l : Fin 30) => (M.getD r.val 0).testBit l.val = true
      let ext := fun (R : Finset (Fin 25)) =>
        Finset.univ.filter (fun l : Fin 30 => ∀ r ∈ R, ¬ hit r l)
      (∀ l, ¬ hit p l → l ∈ ext A ∨ l ∈ ext B ∨ l ∈ ext C) →
      (∀ l, (A.filter (fun r => hit r l)).card ≤ 2) →
      A.card = 6 → (ext A).card = 9 → p ≠ q → p ∈ A → q ∈ A → q ∈ B → p ∈ C →
      C.card * (ext C).card - (A ∩ C).card * (ext A ∩ ext C).card ≤ 39 := by
  intro p q A B C M hit ext cover arc six nine different pA qA qB pC
  apply AG25ArcMembership.otherNewAreaBound (B := B) ?_ arc six nine different pA qA qB pC
  intro l avoids
  simpa only [ext, hit, M, AG25ArcMembership.Incident, AG25SixLineFacts.masks,
    Finset.mem_filter, Finset.mem_univ, true_and] using cover l avoids
