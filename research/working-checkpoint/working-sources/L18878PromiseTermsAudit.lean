import Lean

namespace PEqualNP.L18878Tests

def positivePairs : List (BitVec 17) := [65, 80, 129, 130, 160, 257, 260, 514,
  520, 1026, 1028, 2052, 2056, 2064, 4097, 4104,
  8208, 8224, 16386, 16400, 32772, 32800, 65544, 65568]

def optionalTriples : List (BitVec 17) := [28, 35, 448, 1664, 3328, 4288, 4416, 4480,
  6656, 8960, 10304, 13312, 17024, 17536, 17920, 18496,
  24640, 26624, 33344, 34048, 35072, 35840, 41088, 53248,
  66624, 68096, 70144, 71680, 73856, 82176, 98432, 106496]

def packedNegatives : List Nat := [281543717167105, 651160092454932, 985600698181675, 1267221783511097, 1760052214155338, 2305685010485361, 2692893580236939, 3537610689826982,
  4523391793434826, 4875373125320963, 5790441807626534, 6265860495411532, 7110594856223088, 9081967958958530, 9346005670588934, 10437219664876067,
  11264241484087890, 11968461732612741, 13569900619899585, 14115679579419397, 18022236323324712, 18269601219499016, 18692019943695382, 19501647178892338,
  20698483063532672, 21472925960184992, 23672903176834307, 25907935866160450, 27597954511547904, 31556677642882593, 7654115080]

def pointMasks : List Nat := [71, 282, 564, 1128, 417, 1666]

def decodeNegative (j : Nat) : BitVec 17 :=
  let raw := (packedNegatives.getD (j / 5) 0 >>> (11 * (j % 5))) % 2048
  BitVec.ofNat 17 (64 * raw + ((List.range 6).map fun i =>
    if pointMasks.getD i 0 &&& raw = 0 then 2 ^ i else 0).sum)

def negatives : List (BitVec 17) := [110, 314, 362, 565, 1081, 1336, 1432, 1585,
  1888, 2402, 2752, 2912, 2944, 3264, 3617, 3680,
  4150, 4198, 4402, 4660, 4756, 5728, 5936, 6242,
  6434, 7264, 7296, 8207, 8270, 8396, 8900, 9416,
  9544, 9608, 9792, 10624, 10880, 11392, 11777, 12868,
  12932, 14464, 14594, 16429, 16492, 16588, 16933, 17248,
  17449, 17768, 18816, 18977, 19232, 19489, 21092, 21280,
  21600, 21792, 22656, 22816, 23584, 24589, 24716, 24968,
  25864, 28804, 28928, 29188, 32795, 33050, 33176, 33680,
  33817, 33944, 33992, 35008, 35456, 37520, 37648, 37952,
  38032, 38416, 38978, 39040, 40971, 41290, 42056, 42497,
  43011, 43521, 45122, 45314, 45568, 47106, 49352, 49480,
  49544, 49920, 50248, 51328, 51713, 57608, 57857, 58377,
  65559, 66069, 66196, 66244, 66368, 66448, 66960, 67344,
  67776, 67906, 67968, 68736, 69654, 69780, 70800, 70928,
  73735, 74050, 74308, 75008, 75265, 75779, 76034, 76801,
  77894, 78082, 82116, 82500, 84096, 84993, 86084, 86148,
  87040, 90629, 91137, 94212, 98323, 98626, 99088, 99857,
  100355, 100418, 102466, 102674, 103440, 114752, 115201, 115713,
  116737]

theorem negatives_eq : negatives = (List.range 153).map decodeNegative := by
  decide +kernel

def subset (a b : BitVec 17) : Bool := a &&& b == a

inductive CoverCertificate where
  | permitted (term : BitVec 17)
  | rejected (row : BitVec 17)
  | split (index : Nat) (off on : CoverCertificate)

def terms : List (BitVec 17) := positivePairs ++ optionalTriples

def CoverCertificate.valid : CoverCertificate → BitVec 17 → BitVec 17 → Bool
  | .permitted t, yes, _ => terms.contains t && subset t yes
  | .rejected r, _, no => negatives.contains r && subset (~~~r) no
  | .split i off on, yes, no =>
    let b := BitVec.twoPow 17 i
    off.valid yes (no ||| b) && on.valid (yes ||| b) no

private theorem subset_iff_get {a b : BitVec 17} :
    subset a b = true ↔ ∀ i, i < 17 → a.getLsbD i = true → b.getLsbD i = true := by
  constructor
  · intro h i _ hi
    have e : a &&& b = a := beq_iff_eq.mp h
    have hh := congrArg (fun x : BitVec 17 => x.getLsbD i) e
    simpa [hi] using hh
  · intro h
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hb : a.getLsbD i
    · simp [hb]
    · simp [hb, h i hi hb]

private theorem subset_trans {a b c : BitVec 17} :
    subset a b = true → subset b c = true → subset a c = true := by
  intro h₁ h₂
  exact subset_iff_get.mpr fun i hi hh => subset_iff_get.mp h₂ i hi (subset_iff_get.mp h₁ i hi hh)

private theorem subset_union {a b c : BitVec 17} :
    subset a c = true → subset b c = true → subset (a ||| b) c = true := by
  intro h₁ h₂
  apply subset_iff_get.mpr
  intro i hi h
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at h
  exact h.elim (subset_iff_get.mp h₁ i hi) (subset_iff_get.mp h₂ i hi)

private theorem subset_contravariant {a b : BitVec 17} :
    subset (~~~a) (~~~b) = true → subset b a = true := by
  intro h
  apply subset_iff_get.mpr
  intro i hi hb
  cases ha : a.getLsbD i
  · have hna : (~~~a).getLsbD i = true := by
      simp only [BitVec.getLsbD_not, ha, Bool.not_false, Bool.and_true]
      exact decide_eq_true hi
    have hnb := subset_iff_get.mp h i hi hna
    simp only [BitVec.getLsbD_not, hb, Bool.not_true, Bool.and_false] at hnb
    exact hnb
  · rfl

private theorem decide_bit (i : Nat) (s : BitVec 17) :
    subset (BitVec.twoPow 17 i) (~~~s) = true ∨ subset (BitVec.twoPow 17 i) s = true := by
  cases h : s.getLsbD i with
  | false =>
    left
    apply subset_iff_get.mpr
    intro j hj hb
    simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hji := hb.2
    subst j
    simp only [BitVec.getLsbD_not, h, Bool.not_false, Bool.and_true]
    exact decide_eq_true hj
  | true =>
    right
    apply subset_iff_get.mpr
    intro j _ hb
    simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at hb
    simpa only [← hb.2] using h

theorem CoverCertificate.sound (cert : CoverCertificate) (s yes no : BitVec 17)
    (checked : cert.valid yes no = true)
    (present : subset yes s = true) (absent : subset no (~~~s) = true) :
    (terms.any fun t => subset t s) = true ∨ (negatives.any fun r => subset s r) = true := by
  induction cert generalizing yes no with
  | permitted t =>
    simp only [CoverCertificate.valid, Bool.and_eq_true, List.contains_iff_mem] at checked
    exact Or.inl (List.any_eq_true.mpr ⟨t, checked.1, subset_trans checked.2 present⟩)
  | rejected r =>
    simp only [CoverCertificate.valid, Bool.and_eq_true, List.contains_iff_mem] at checked
    exact Or.inr (List.any_eq_true.mpr
      ⟨r, checked.1, subset_contravariant (subset_trans checked.2 absent)⟩)
  | split i l r lh rh =>
    simp only [CoverCertificate.valid, Bool.and_eq_true] at checked
    rcases decide_bit i s with left | right
    · exact lh yes (no ||| BitVec.twoPow 17 i) checked.1 present (subset_union absent left)
    · exact rh (yes ||| BitVec.twoPow 17 i) no checked.2 (subset_union present right) absent

theorem terms_disjoint :
    (terms.all fun t => negatives.all fun r => !(subset t r)) = true := by
  decide +kernel

theorem terms_antichain :
    terms.Nodup ∧ (terms.all fun t => terms.all fun u => t == u || !(subset t u)) = true := by
  decide +kernel


set_option maxRecDepth 12000 in
def certificate : CoverCertificate :=
  .split 11
    (.split 7
      (.split 16
        (.split 15
          (.split 13
            (.split 1
              (.split 4
                (.split 0
                  (.split 3
                    (.split 2
                      (.split 14
                        (.split 12
                          (.rejected 1888)
                          (.split 8
                            (.rejected 5728)
                            (.split 6
                              (.rejected 5936)
                              (.permitted 4416))))
                        (.split 10
                          (.split 6
                            (.rejected 21280)
                            (.split 12
                              (.rejected 17248)
                              (.split 8
                                (.rejected 21092)
                                (.permitted 4416))))
                          (.split 9
                            (.split 8
                              (.rejected 21600)
                              (.split 12
                                (.rejected 17768)
                                (.split 6
                                  (.rejected 21792)
                                  (.permitted 4416))))
                            (.permitted 17920))))
                      (.split 10
                        (.split 8
                          (.rejected 21092)
                          (.permitted 260))
                        (.permitted 1028)))
                    (.split 12
                      (.split 9
                        (.split 2
                          (.rejected 17768)
                          (.split 10
                            (.split 8
                              (.rejected 16492)
                              (.permitted 260))
                            (.permitted 1028)))
                        (.permitted 520))
                      (.permitted 4104)))
                  (.split 12
                    (.split 8
                      (.split 6
                        (.split 10
                          (.split 3
                            (.rejected 16933)
                            (.split 9
                              (.rejected 16429)
                              (.permitted 520)))
                          (.split 2
                            (.split 9
                              (.rejected 17449)
                              (.split 14
                                (.split 3
                                  (.rejected 1585)
                                  (.permitted 520))
                                (.permitted 17920)))
                            (.permitted 1028)))
                        (.permitted 65))
                      (.permitted 257))
                    (.permitted 4097)))
                (.split 6
                  (.split 14
                    (.split 3
                      (.split 2
                        (.split 0
                          (.rejected 5936)
                          (.split 12
                            (.split 8
                              (.rejected 1585)
                              (.permitted 257))
                            (.permitted 4097)))
                        (.split 8
                          (.split 10
                            (.split 0
                              (.rejected 4660)
                              (.split 12
                                (.rejected 565)
                                (.permitted 4097)))
                            (.permitted 1028))
                          (.permitted 260)))
                      (.split 2
                        (.split 12
                          (.split 9
                            (.split 0
                              (.rejected 1336)
                              (.split 8
                                (.rejected 1081)
                                (.permitted 257)))
                            (.permitted 520))
                          (.permitted 4104))
                        (.permitted 28)))
                    (.permitted 16400))
                  (.permitted 80)))
              (.split 14
                (.split 10
                  (.split 9
                    (.split 0
                      (.split 4
                        (.split 12
                          (.split 2
                            (.rejected 362)
                            (.split 8
                              (.rejected 110)
                              (.permitted 260)))
                          (.split 3
                            (.split 8
                              (.rejected 4198)
                              (.split 6
                                (.split 2
                                  (.rejected 4402)
                                  (.permitted 260))
                                (.permitted 4416)))
                            (.permitted 4104)))
                        (.split 6
                          (.split 3
                            (.split 2
                              (.rejected 4402)
                              (.split 8
                                (.rejected 4150)
                                (.permitted 260)))
                            (.split 2
                              (.split 12
                                (.rejected 314)
                                (.permitted 4104))
                              (.permitted 28)))
                          (.permitted 80)))
                      (.split 12
                        (.split 8
                          (.split 6
                            (.split 5
                              (.split 4
                                (.rejected 8207)
                                (.split 3
                                  (.rejected 65559)
                                  (.split 2
                                    (.rejected 32795)
                                    (.permitted 28))))
                              (.permitted 35))
                            (.permitted 65))
                          (.permitted 257))
                        (.permitted 4097)))
                    (.permitted 514))
                  (.permitted 1026))
                (.permitted 16386)))
            (.split 4
              (.split 5
                (.split 12
                  (.split 9
                    (.split 14
                      (.split 10
                        (.split 8
                          (.split 6
                            (.rejected 8207)
                            (.split 0
                              (.rejected 8270)
                              (.permitted 65)))
                          (.split 0
                            (.split 2
                              (.rejected 41290)
                              (.permitted 260))
                            (.permitted 257)))
                        (.split 2
                          (.split 1
                            (.split 0
                              (.rejected 9544)
                              (.split 8
                                (.split 6
                                  (.rejected 58377)
                                  (.permitted 65))
                                (.permitted 257)))
                            (.permitted 1026))
                          (.permitted 1028)))
                      (.split 6
                        (.split 1
                          (.split 8
                            (.split 10
                              (.rejected 24589)
                              (.split 2
                                (.rejected 58377)
                                (.permitted 1028)))
                            (.split 2
                              (.split 0
                                (.rejected 25864)
                                (.permitted 257))
                              (.permitted 260)))
                          (.permitted 16386))
                        (.permitted 24640)))
                    (.split 8
                      (.split 1
                        (.split 3
                          (.split 14
                            (.split 10
                              (.split 6
                                (.rejected 90629)
                                (.split 0
                                  (.rejected 8900)
                                  (.permitted 65)))
                              (.split 2
                                (.split 6
                                  (.rejected 11777)
                                  (.split 0
                                    (.rejected 9792)
                                    (.permitted 65)))
                                (.permitted 1028)))
                            (.split 10
                              (.split 6
                                (.rejected 90629)
                                (.permitted 24640))
                              (.permitted 17920)))
                          (.permitted 520))
                        (.permitted 514))
                      (.permitted 8960)))
                  (.split 10
                    (.split 0
                      (.split 3
                        (.split 8
                          (.split 14
                            (.split 9
                              (.rejected 77894)
                              (.split 1
                                (.rejected 12868)
                                (.permitted 514)))
                            (.split 1
                              (.split 6
                                (.rejected 29188)
                                (.permitted 24640))
                              (.permitted 16386)))
                          (.split 9
                            (.split 6
                              (.split 2
                                (.split 14
                                  (.rejected 14594)
                                  (.split 1
                                    (.rejected 28928)
                                    (.permitted 16386)))
                                (.permitted 260))
                              (.permitted 4416))
                            (.permitted 8960)))
                        (.permitted 4104))
                      (.permitted 4097))
                    (.permitted 13312)))
                (.permitted 8224))
              (.permitted 8208)))
          (.split 2
            (.split 5
              (.split 14
                (.split 8
                  (.split 12
                    (.split 9
                      (.split 6
                        (.split 13
                          (.split 10
                            (.rejected 32795)
                            (.split 1
                              (.rejected 33817)
                              (.permitted 1026)))
                          (.split 4
                            (.split 10
                              (.rejected 40971)
                              (.split 1
                                (.rejected 58377)
                                (.permitted 1026)))
                            (.permitted 8208)))
                        (.split 4
                          (.split 0
                            (.split 10
                              (.rejected 41290)
                              (.split 1
                                (.rejected 42056)
                                (.permitted 1026)))
                            (.permitted 65))
                          (.permitted 80)))
                      (.split 6
                        (.split 1
                          (.split 3
                            (.split 13
                              (.rejected 99857)
                              (.split 4
                                (.rejected 42497)
                                (.permitted 8208)))
                            (.permitted 520))
                          (.permitted 514))
                        (.permitted 33344)))
                    (.split 3
                      (.split 0
                        (.split 13
                          (.split 9
                            (.split 10
                              (.split 6
                                (.rejected 102674)
                                (.split 4
                                  (.rejected 38978)
                                  (.permitted 80)))
                              (.split 1
                                (.split 6
                                  (.rejected 38032)
                                  (.split 4
                                    (.rejected 37952)
                                    (.permitted 80)))
                                (.permitted 1026)))
                            (.split 6
                              (.split 1
                                (.rejected 38416)
                                (.permitted 514))
                              (.permitted 33344)))
                          (.split 10
                            (.split 4
                              (.split 9
                                (.rejected 45122)
                                (.split 6
                                  (.split 1
                                    (.rejected 45568)
                                    (.permitted 514))
                                  (.permitted 33344)))
                              (.permitted 8208))
                            (.permitted 13312)))
                        (.permitted 4097))
                      (.permitted 4104)))
                  (.split 10
                    (.split 0
                      (.split 9
                        (.split 12
                          (.split 4
                            (.rejected 41290)
                            (.split 13
                              (.split 6
                                (.rejected 33050)
                                (.permitted 80))
                              (.permitted 8208)))
                          (.split 6
                            (.split 3
                              (.split 13
                                (.rejected 102674)
                                (.split 4
                                  (.rejected 45314)
                                  (.permitted 8208)))
                              (.permitted 4104))
                            (.permitted 4416)))
                        (.split 6
                          (.split 13
                            (.split 3
                              (.split 1
                                (.rejected 37648)
                                (.permitted 514))
                              (.permitted 520))
                            (.permitted 8960))
                          (.permitted 33344)))
                      (.permitted 257))
                    (.permitted 34048)))
                (.split 12
                  (.split 4
                    (.split 1
                      (.split 9
                        (.split 8
                          (.split 6
                            (.rejected 58377)
                            (.split 13
                              (.split 0
                                (.rejected 50248)
                                (.permitted 65))
                              (.permitted 24640)))
                          (.split 0
                            (.split 10
                              (.split 13
                                (.rejected 49480)
                                (.split 6
                                  (.rejected 57608)
                                  (.permitted 24640)))
                              (.permitted 34048))
                            (.permitted 257)))
                        (.split 6
                          (.split 10
                            (.split 3
                              (.split 8
                                (.rejected 57857)
                                (.split 13
                                  (.split 0
                                    (.rejected 49920)
                                    (.permitted 257))
                                  (.permitted 8960)))
                              (.permitted 520))
                            (.permitted 17920))
                          (.permitted 33344)))
                      (.permitted 16386))
                    (.permitted 16400))
                  (.permitted 53248)))
              (.permitted 32800))
            (.permitted 32772)))
        (.split 5
          (.split 3
            (.split 14
              (.split 10
                (.split 9
                  (.split 8
                    (.split 15
                      (.split 6
                        (.split 13
                          (.split 12
                            (.rejected 65559)
                            (.split 0
                              (.rejected 69654)
                              (.permitted 4097)))
                          (.split 4
                            (.split 12
                              (.rejected 73735)
                              (.split 0
                                (.rejected 77894)
                                (.permitted 4097)))
                            (.permitted 8208)))
                        (.split 4
                          (.split 0
                            (.rejected 77894)
                            (.permitted 65))
                          (.permitted 80)))
                      (.split 13
                        (.split 2
                          (.split 6
                            (.split 12
                              (.rejected 98323)
                              (.split 0
                                (.rejected 102674)
                                (.permitted 4097)))
                            (.split 0
                              (.split 4
                                (.rejected 102466)
                                (.permitted 80))
                              (.permitted 65)))
                          (.permitted 32772))
                        (.permitted 106496)))
                    (.split 0
                      (.split 2
                        (.split 13
                          (.split 6
                            (.rejected 102674)
                            (.split 12
                              (.split 4
                                (.rejected 98626)
                                (.permitted 80))
                              (.permitted 4416)))
                          (.split 4
                            (.split 15
                              (.split 12
                                (.rejected 74050)
                                (.split 6
                                  (.rejected 78082)
                                  (.permitted 4416)))
                              (.permitted 106496))
                            (.permitted 8208)))
                        (.permitted 260))
                      (.permitted 257)))
                  (.split 12
                    (.split 1
                      (.split 15
                        (.split 8
                          (.split 6
                            (.split 13
                              (.rejected 66069)
                              (.split 4
                                (.rejected 90629)
                                (.permitted 8208)))
                            (.split 4
                              (.split 0
                                (.rejected 74308)
                                (.permitted 65))
                              (.permitted 80)))
                          (.split 13
                            (.split 0
                              (.split 2
                                (.split 6
                                  (.rejected 66448)
                                  (.split 4
                                    (.rejected 66368)
                                    (.permitted 80)))
                                (.permitted 260))
                              (.permitted 257))
                            (.permitted 8960)))
                        (.split 13
                          (.split 6
                            (.split 2
                              (.split 8
                                (.rejected 99857)
                                (.split 0
                                  (.rejected 99088)
                                  (.permitted 257)))
                              (.permitted 32772))
                            (.permitted 33344))
                          (.permitted 106496)))
                      (.permitted 514))
                    (.permitted 70144)))
                (.split 6
                  (.split 2
                    (.split 1
                      (.split 13
                        (.split 12
                          (.split 8
                            (.rejected 99857)
                            (.split 15
                              (.split 0
                                (.rejected 67344)
                                (.permitted 257))
                              (.permitted 34048)))
                          (.split 0
                            (.split 9
                              (.split 15
                                (.rejected 70928)
                                (.split 8
                                  (.rejected 103440)
                                  (.permitted 34048)))
                              (.permitted 70144))
                            (.permitted 4097)))
                        (.split 12
                          (.split 15
                            (.split 4
                              (.split 8
                                (.rejected 75265)
                                (.split 9
                                  (.split 0
                                    (.rejected 75008)
                                    (.permitted 257))
                                  (.permitted 8960)))
                              (.permitted 8208))
                            (.permitted 106496))
                          (.permitted 13312)))
                      (.permitted 1026))
                    (.permitted 1028))
                  (.permitted 66624)))
              (.split 8
                (.split 4
                  (.split 1
                    (.split 15
                      (.split 10
                        (.split 12
                          (.split 6
                            (.rejected 90629)
                            (.split 13
                              (.split 0
                                (.rejected 82500)
                                (.permitted 65))
                              (.permitted 24640)))
                          (.split 0
                            (.split 9
                              (.split 13
                                (.rejected 86084)
                                (.split 6
                                  (.rejected 94212)
                                  (.permitted 24640)))
                              (.permitted 70144))
                            (.permitted 4097)))
                        (.split 6
                          (.split 9
                            (.split 2
                              (.split 12
                                (.rejected 91137)
                                (.split 13
                                  (.split 0
                                    (.rejected 87040)
                                    (.permitted 4097))
                                  (.permitted 13312)))
                              (.permitted 1028))
                            (.permitted 17920))
                          (.permitted 66624)))
                      (.split 12
                        (.split 13
                          (.split 2
                            (.split 6
                              (.split 10
                                (.rejected 115201)
                                (.split 9
                                  (.rejected 115713)
                                  (.permitted 17920)))
                              (.split 10
                                (.split 9
                                  (.split 0
                                    (.rejected 114752)
                                    (.permitted 65))
                                  (.permitted 33344))
                                (.permitted 66624)))
                            (.permitted 32772))
                          (.permitted 106496))
                        (.permitted 53248)))
                    (.permitted 16386))
                  (.permitted 16400))
                (.permitted 82176)))
            (.permitted 65544))
          (.permitted 65568)))
      (.split 5
        (.split 1
          (.split 0
            (.split 16
              (.split 14
                (.split 8
                  (.split 15
                    (.split 12
                      (.split 4
                        (.split 10
                          (.split 9
                            (.rejected 8396)
                            (.split 3
                              (.rejected 8900)
                              (.permitted 520)))
                          (.split 9
                            (.split 2
                              (.rejected 9416)
                              (.permitted 1028))
                            (.permitted 1664)))
                        (.split 13
                          (.split 6
                            (.split 3
                              (.split 10
                                (.rejected 4756)
                                (.split 9
                                  (.split 2
                                    (.rejected 1432)
                                    (.permitted 1028))
                                  (.permitted 1664)))
                              (.split 9
                                (.split 2
                                  (.rejected 1432)
                                  (.permitted 28))
                                (.permitted 520)))
                            (.permitted 80))
                          (.permitted 8208)))
                      (.split 3
                        (.split 6
                          (.split 10
                            (.split 13
                              (.rejected 4756)
                              (.split 4
                                (.rejected 12932)
                                (.permitted 8208)))
                            (.split 13
                              (.split 9
                                (.split 2
                                  (.rejected 38032)
                                  (.permitted 1028))
                                (.permitted 1664))
                              (.permitted 13312)))
                          (.permitted 4288))
                        (.permitted 4104)))
                    (.split 13
                      (.split 2
                        (.split 9
                          (.split 12
                            (.split 6
                              (.rejected 33944)
                              (.split 4
                                (.rejected 33992)
                                (.permitted 80)))
                            (.split 6
                              (.split 3
                                (.rejected 38032)
                                (.permitted 4104))
                              (.permitted 4288)))
                          (.split 6
                            (.split 3
                              (.split 10
                                (.rejected 37520)
                                (.permitted 1664))
                              (.permitted 520))
                            (.permitted 33344)))
                        (.permitted 32772))
                      (.permitted 41088)))
                  (.split 12
                    (.split 2
                      (.split 6
                        (.split 13
                          (.split 10
                            (.split 9
                              (.rejected 33176)
                              (.split 3
                                (.rejected 33680)
                                (.permitted 520)))
                            (.split 9
                              (.split 15
                                (.rejected 1432)
                                (.permitted 34048))
                              (.permitted 1664)))
                          (.split 9
                            (.split 15
                              (.split 4
                                (.rejected 9608)
                                (.permitted 8208))
                              (.permitted 41088))
                            (.permitted 8960)))
                        (.permitted 448))
                      (.permitted 260))
                    (.permitted 4480)))
                (.split 10
                  (.split 9
                    (.split 4
                      (.split 12
                        (.split 15
                          (.split 8
                            (.split 13
                              (.rejected 16588)
                              (.split 6
                                (.rejected 24716)
                                (.permitted 24640)))
                            (.split 6
                              (.split 2
                                (.rejected 24968)
                                (.permitted 260))
                              (.permitted 448)))
                          (.split 13
                            (.split 2
                              (.split 8
                                (.rejected 49352)
                                (.split 6
                                  (.rejected 49544)
                                  (.permitted 448)))
                              (.permitted 32772))
                            (.permitted 41088)))
                        (.split 8
                          (.split 15
                            (.split 6
                              (.split 3
                                (.rejected 28804)
                                (.permitted 4104))
                              (.permitted 4288))
                            (.permitted 53248))
                          (.permitted 4480)))
                      (.permitted 16400))
                    (.permitted 17024))
                  (.permitted 17536)))
              (.split 15
                (.split 13
                  (.split 3
                    (.split 14
                      (.split 6
                        (.split 12
                          (.split 10
                            (.split 8
                              (.rejected 66196)
                              (.split 2
                                (.rejected 66448)
                                (.permitted 260)))
                            (.split 2
                              (.split 9
                                (.rejected 66960)
                                (.permitted 1664))
                              (.permitted 1028)))
                          (.split 9
                            (.split 8
                              (.split 10
                                (.rejected 69780)
                                (.split 2
                                  (.rejected 70800)
                                  (.permitted 1028)))
                              (.permitted 4480))
                            (.permitted 70144)))
                        (.split 12
                          (.split 10
                            (.split 8
                              (.split 4
                                (.rejected 66244)
                                (.permitted 80))
                              (.permitted 448))
                            (.permitted 66624))
                          (.permitted 4288)))
                      (.split 10
                        (.split 8
                          (.split 9
                            (.split 4
                              (.split 12
                                (.rejected 82116)
                                (.split 6
                                  (.rejected 86148)
                                  (.permitted 4288)))
                              (.permitted 16400))
                            (.permitted 17024))
                          (.permitted 82176))
                        (.permitted 17536)))
                    (.permitted 65544))
                  (.permitted 73856))
                (.permitted 98432)))
            (.permitted 129))
          (.permitted 130))
        (.permitted 160)))
    (.split 4
      (.split 3
        (.split 2
          (.split 7
            (.split 16
              (.split 15
                (.split 13
                  (.split 1
                    (.split 12
                      (.split 14
                        (.split 8
                          (.split 6
                            (.rejected 3617)
                            (.split 0
                              (.rejected 3680)
                              (.permitted 65)))
                          (.split 0
                            (.split 10
                              (.rejected 2912)
                              (.permitted 3328))
                            (.permitted 257)))
                        (.split 6
                          (.split 10
                            (.split 8
                              (.rejected 18977)
                              (.split 0
                                (.rejected 19232)
                                (.permitted 257)))
                            (.split 8
                              (.split 9
                                (.rejected 19489)
                                (.permitted 17920))
                              (.permitted 3328)))
                          (.permitted 18496)))
                      (.split 0
                        (.split 9
                          (.split 8
                            (.split 14
                              (.rejected 7264)
                              (.split 6
                                (.rejected 23584)
                                (.permitted 18496)))
                            (.split 6
                              (.split 10
                                (.rejected 22816)
                                (.permitted 3328))
                              (.permitted 4416)))
                          (.permitted 6656))
                        (.permitted 4097)))
                    (.split 14
                      (.split 10
                        (.split 9
                          (.split 0
                            (.split 12
                              (.rejected 2402)
                              (.split 8
                                (.rejected 6242)
                                (.split 6
                                  (.rejected 6434)
                                  (.permitted 4416))))
                            (.split 12
                              (.split 8
                                (.split 6
                                  (.split 5
                                    (.rejected 43011)
                                    (.permitted 35))
                                  (.permitted 65))
                                (.permitted 257))
                              (.permitted 4097)))
                          (.permitted 514))
                        (.permitted 1026))
                      (.permitted 16386)))
                  (.split 14
                    (.split 6
                      (.split 5
                        (.split 12
                          (.split 8
                            (.split 1
                              (.rejected 11777)
                              (.split 10
                                (.split 9
                                  (.rejected 43011)
                                  (.permitted 514))
                                (.permitted 1026)))
                            (.split 10
                              (.split 9
                                (.split 0
                                  (.rejected 14594)
                                  (.permitted 257))
                                (.permitted 8960))
                              (.permitted 3328)))
                          (.split 10
                            (.split 9
                              (.split 0
                                (.rejected 14594)
                                (.permitted 4097))
                              (.permitted 6656))
                            (.permitted 13312)))
                        (.permitted 8224))
                      (.permitted 10304))
                    (.permitted 26624)))
                (.split 10
                  (.split 8
                    (.split 5
                      (.split 14
                        (.split 9
                          (.split 6
                            (.split 12
                              (.rejected 43011)
                              (.split 0
                                (.rejected 47106)
                                (.permitted 4097)))
                            (.split 0
                              (.split 13
                                (.rejected 38978)
                                (.permitted 10304))
                              (.permitted 65)))
                          (.split 6
                            (.split 12
                              (.split 1
                                (.rejected 43521)
                                (.permitted 514))
                              (.permitted 6656))
                            (.permitted 33344)))
                        (.split 6
                          (.split 12
                            (.split 1
                              (.split 13
                                (.rejected 51713)
                                (.permitted 26624))
                              (.permitted 16386))
                            (.permitted 53248))
                          (.permitted 18496)))
                      (.permitted 32800))
                    (.permitted 35072))
                  (.permitted 35840)))
              (.split 12
                (.split 9
                  (.split 5
                    (.split 14
                      (.split 10
                        (.split 15
                          (.split 6
                            (.split 8
                              (.rejected 75779)
                              (.split 0
                                (.rejected 76034)
                                (.permitted 257)))
                            (.split 0
                              (.split 13
                                (.rejected 67906)
                                (.permitted 10304))
                              (.permitted 65)))
                          (.split 13
                            (.split 8
                              (.split 6
                                (.rejected 100355)
                                (.split 0
                                  (.rejected 100418)
                                  (.permitted 65)))
                              (.permitted 35072))
                            (.permitted 106496)))
                        (.split 15
                          (.split 6
                            (.split 8
                              (.split 1
                                (.rejected 76801)
                                (.permitted 1026))
                              (.permitted 3328))
                            (.permitted 66624))
                          (.permitted 35840)))
                      (.split 8
                        (.split 6
                          (.split 13
                            (.split 1
                              (.split 15
                                (.rejected 84993)
                                (.split 10
                                  (.rejected 116737)
                                  (.permitted 35840)))
                              (.permitted 16386))
                            (.permitted 26624))
                          (.permitted 18496))
                        (.permitted 82176)))
                    (.permitted 65568))
                  (.permitted 68096))
                (.permitted 71680)))
            (.split 5
              (.split 1
                (.split 0
                  (.split 16
                    (.split 14
                      (.split 8
                        (.split 15
                          (.split 12
                            (.split 13
                              (.split 10
                                (.rejected 2752)
                                (.split 9
                                  (.rejected 3264)
                                  (.permitted 1664)))
                              (.split 6
                                (.split 10
                                  (.rejected 10880)
                                  (.split 9
                                    (.rejected 11392)
                                    (.permitted 1664)))
                                (.permitted 10304)))
                            (.split 9
                              (.split 6
                                (.split 13
                                  (.rejected 7296)
                                  (.split 10
                                    (.rejected 14464)
                                    (.permitted 13312)))
                                (.permitted 4288))
                              (.permitted 6656)))
                          (.split 13
                            (.split 10
                              (.split 12
                                (.split 9
                                  (.rejected 35008)
                                  (.split 6
                                    (.rejected 35456)
                                    (.permitted 33344)))
                                (.split 9
                                  (.split 6
                                    (.rejected 39040)
                                    (.permitted 4288))
                                  (.permitted 6656)))
                              (.permitted 35840))
                            (.permitted 41088)))
                        (.split 15
                          (.split 12
                            (.split 10
                              (.split 6
                                (.split 13
                                  (.rejected 2944)
                                  (.split 9
                                    (.rejected 10624)
                                    (.permitted 8960)))
                                (.permitted 448))
                              (.permitted 3328))
                            (.permitted 4480))
                          (.permitted 35072)))
                      (.split 10
                        (.split 6
                          (.split 13
                            (.split 9
                              (.split 15
                                (.split 12
                                  (.rejected 18816)
                                  (.split 8
                                    (.rejected 22656)
                                    (.permitted 4480)))
                                (.split 12
                                  (.split 8
                                    (.rejected 51328)
                                    (.permitted 35072))
                                  (.permitted 53248)))
                              (.permitted 17024))
                            (.permitted 26624))
                          (.permitted 18496))
                        (.permitted 17536)))
                    (.split 15
                      (.split 12
                        (.split 13
                          (.split 9
                            (.split 14
                              (.split 10
                                (.split 8
                                  (.rejected 67776)
                                  (.split 6
                                    (.rejected 67968)
                                    (.permitted 448)))
                                (.split 8
                                  (.split 6
                                    (.rejected 68736)
                                    (.permitted 66624))
                                  (.permitted 3328)))
                              (.split 10
                                (.split 8
                                  (.split 6
                                    (.rejected 84096)
                                    (.permitted 18496))
                                  (.permitted 82176))
                                (.permitted 17536)))
                            (.permitted 68096))
                          (.permitted 73856))
                        (.permitted 71680))
                      (.permitted 98432)))
                  (.permitted 129))
                (.permitted 130))
              (.permitted 160)))
          (.permitted 2052))
        (.permitted 2056))
      (.permitted 2064))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem certificate_checked : certificate.valid 0 0 = true := by
  decide +kernel

theorem avoiding_iff_contained (s : BitVec 17) :
    !(terms.any fun term => subset term s) =
      (negatives.any fun row => subset s row) := by
  have hd := certificate.sound s 0 0 certificate_checked (by simp [subset]) (by simp [subset])
  rcases hd with h | h
  · rw [h]
    cases hbad : negatives.any (fun row => subset s row)
    · rfl
    · obtain ⟨t, ht, hts⟩ := List.any_eq_true.mp h
      obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp hbad
      have disagree := List.all_eq_true.mp (List.all_eq_true.mp terms_disjoint t ht) r hr
      simp [subset_trans hts hsr] at disagree
  · rw [h]
    cases hexists : terms.any (fun t => subset t s)
    · rfl
    · obtain ⟨t, ht, hts⟩ := List.any_eq_true.mp hexists
      obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
      have disagree := List.all_eq_true.mp (List.all_eq_true.mp terms_disjoint t ht) r hr
      simp [subset_trans hts hsr] at disagree

theorem term_counts :
    positivePairs.length = 24 ∧ optionalTriples.length = 32 ∧
      (optionalTriples.filter fun t => t.toNat < 64).length = 2 ∧
      (optionalTriples.all fun t =>
        decide (((List.range 17).filter fun i => t.getLsbD i).length = 3 ∧
          (t.toNat < 64 ∨ t.toNat % 64 = 0))) = true := by
  decide +kernel

end PEqualNP.L18878Tests

#print axioms PEqualNP.L18878Tests.negatives_eq
#print axioms PEqualNP.L18878Tests.terms_antichain
#print axioms PEqualNP.L18878Tests.avoiding_iff_contained
#print axioms PEqualNP.L18878Tests.term_counts
