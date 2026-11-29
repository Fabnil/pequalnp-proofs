import CrownProfileConstraints
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_fiberwise
#check Finset.sum_filter
#check Fintype.sum_prod_type
#check Fintype.sum_bool
#check Finset.sum_congr
#check Finset.card_pos.mp
#check Finset.one_lt_card
#check Finset.sum_const_nat
#check WellFoundedLT.wf

set_option maxHeartbeats 500000 in
example (c p q r pq pr qr : ℕ)
    (total : c + p + q + r + pq + pr + qr = 8)
    (weighted : 8*c + 4*(p+q+r) + 2*(pq+pr+qr) ≤ 32)
    (pc : p ≤ 2) (qc : q ≤ 2) (rc : r ≤ 2)
    (pqc : pq ≤ 2) (prc : pr ≤ 2) (qrc : qr ≤ 2)
    (ps : p = 2 → pq = 0 ∧ pr = 0)
    (qs : q = 2 → pq = 0 ∧ qr = 0)
    (rs : r = 2 → pr = 0 ∧ qr = 0)
    (pqd : pq = 2 → p = 0 ∧ pr = 0)
    (prd : pr = 2 → p = 0 ∧ pq = 0)
    (qrd : qr = 2 → q = 0 ∧ pq = 0) : False := by
  omega
