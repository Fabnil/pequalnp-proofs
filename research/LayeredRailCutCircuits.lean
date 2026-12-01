import LayeredRailEmbedding
import NearFischerSaturatedOrdinary

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m L a : ℕ}

private theorem railActiveBank_eq_iff (positive : 0 < m) {w : ℕ}
    (cap : w ≤ railStateWeight m L) (i : Fin (L+1)) :
    railActiveBank m L w = i ↔ (2*m)*i.val ≤ w ∧ w < railEdgeWeight m i.val := by
  have divisor : 0 < 2*m := by omega
  have lower : i.val ≤ w/(2*m) ↔ (2*m)*i.val ≤ w := by
    rw [Nat.le_div_iff_mul_le divisor,Nat.mul_comm i.val]
  have upper : w/(2*m) < i.val+1 ↔ w < railEdgeWeight m i.val := by
    rw [Nat.div_lt_iff_lt_mul divisor,railEdgeWeight,Nat.mul_comm (i.val+1)]
  constructor
  · intro same
    have quotient : w/(2*m) = i.val := by rw [← railActiveBank_val positive cap,same]
    exact ⟨lower.mp (by omega),upper.mp (by omega)⟩
  · rintro ⟨lo,hi⟩
    apply Fin.ext
    rw [railActiveBank_val positive cap]
    have ge := lower.mpr lo
    have lt := upper.mpr hi
    omega

def layerRailCutGateBudget (m L p a : ℕ) : ℕ :=
  let H := hammingWeightThresholdBudget (2*m*(L+1)+p)
  (L+1)*(a+2*H+4)+1+2*H+4

/-- The lifted cut uses ordinary weight guards and one circuit per bank. -/
theorem cb_layerRailCut (p : ℕ) (positive : 0 < m)
    {c : Fin (L+1) → LayeredWord m → Bool} (compiled : ∀ i, Cb (Fin m) a (c i)) :
    Cb (Fin (2*m*(L+1)+p)) (layerRailCutGateBudget m L p a) (layerRailCut c) := by
  let N := 2*m*(L+1)+p
  let H := hammingWeightThresholdBudget N
  let test (i : Fin (L+1)) (X : LayerRailWord m L p) : Bool :=
    (decide ((2*m)*i.val ≤ hammingWeight X) && !(decide (railEdgeWeight m i.val ≤ hammingWeight X))) &&
      c i (layerDecode i X)
  have each (i : Fin (L+1)) : Cb (Fin N) (a+2*H+3) (test i) := by
    have lo := cb_hammingWeight_threshold N ((2*m)*i.val)
    have hi := cb_hammingWeight_threshold N (railEdgeWeight m i.val)
    have bit := Cmp.sel (layerDataPort (p:=p) i · 1) (compiled i)
    exact (((lo.and hi.not).and bit).mono (by change H+(H+1)+1+a+1 ≤ _; omega))
  let lookup (X : LayerRailWord m L p) : Bool := decide (∃ i, test i X = true)
  have all : Cb (Fin N) ((L+1)*(a+2*H+4)+1) lookup := by
    have result := Cb.bigOr each
    simp only [Fintype.card_fin,show a+2*H+3+1 = a+2*H+4 by omega] at result
    exact result.congr (fun X => Bool.eq_iff_iff.mpr (by simp only [lookup,decide_eq_true_eq]))
  have lookup_exact (X : LayerRailWord m L p) (cap : hammingWeight X ≤ railStateWeight m L) :
      lookup X = c (railActiveBank m L (hammingWeight X)) (layerDecode (railActiveBank m L (hammingWeight X)) X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [lookup,decide_eq_true_eq,test,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_le]
    constructor
    · rintro ⟨i,guards,out⟩
      have same := (railActiveBank_eq_iff positive cap i).mpr guards
      simpa only [same] using out
    · intro out
      exact ⟨_,(railActiveBank_eq_iff positive cap _).mp rfl,out⟩
  have before := (cb_hammingWeight_threshold N m).not
  have cap := (cb_hammingWeight_threshold N (railStateWeight m L+1)).not
  have built := before.or (cap.and all)
  refine (built.mono (by
    change H+1+(H+1+((L+1)*(a+2*H+4)+1)+1)+1 ≤ (L+1)*(a+2*H+4)+1+2*H+4
    omega)).congr ?_
  intro X
  by_cases below : hammingWeight X < m
  · simp [layerRailCut,below,not_le_of_gt below]
  · by_cases above : railStateWeight m L < hammingWeight X
    · simp [layerRailCut,below,above,Nat.le_of_not_gt below,Nat.succ_le_of_lt above]
    · have bounded : hammingWeight X ≤ railStateWeight m L := Nat.le_of_not_gt above
      have notBeyond : ¬ railStateWeight m L+1 ≤ hammingWeight X := by omega
      simp [layerRailCut,below,above,Nat.le_of_not_gt below,notBeyond,lookup_exact X bounded]

private def railWordWires (p : ℕ) (i : Fin (L+1)) (j : Fin (2*m*(L+1)+p)) :
    (Fin m ⊕ Fin m) ⊕ Bool :=
  match (layerRailIndex m L p).symm j with
  | .inr _ => .inr false
  | .inl (k,(u,sign)) =>
    if k < i then .inr true
    else if k = i then .inl (if sign = 0 then .inr u else .inl u)
    else .inr false

/-- Construct a canonical rail word from its raw bits, charging only their
complements and the two shared constant wires. -/
theorem cmp_layerRailWord (p : ℕ) (i : Fin (L+1)) :
    Cmp (Fin m) (Fin (2*m*(L+1)+p)) (m+2) (layerRailWord p i) := by
  have negated : Cmp (Fin m) (Fin m) m (fun z j => !z j) := by
    simpa only [Fintype.card_fin,Nat.zero_add,Nat.mul_one] using Cmp.ofBits (fun j : Fin m => (Cb.var j).not)
  have constants : Cmp (Fin m ⊕ Fin m) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool,Nat.mul_one] using Cmp.ofBits (fun b : Bool => Cb.const (ι:=Fin m ⊕ Fin m) b)
  have built := (negated.keep.comp constants.keep).comp (Cmp.wire (railWordWires p i))
  refine (built.mono (by omega)).congr ?_
  intro x j
  change Sum.elim (Sum.elim x (fun k => !x k)) id (railWordWires p i j) = layerRailWord p i x j
  rcases place : (layerRailIndex m L p).symm j with ⟨k,u,sign⟩ | pad
  · have address : layerDataPort (p:=p) k u sign = j := by simp [layerDataPort,← place]
    rw [← address,layerRailWord_dataPort]
    by_cases before : k < i
    · simp [railWordWires,layerDataPort,before]
    · by_cases same : k = i
      · fin_cases sign <;> simp [railWordWires,layerDataPort,same]
      · simp [railWordWires,layerDataPort,before,same]
  · have address : layerPadPort (m:=m) (L:=L) pad = j := by simp [layerPadPort,← place]
    rw [← address,layerRailWord_padPort]
    simp [railWordWires,layerPadPort]

theorem cb_graphCutOfLayerRail (G : LayeredCutGraph m L) (p : ℕ)
    {s aStart aFinish : ℕ} {d : LayerRailWord m L p → Bool}
    (rail : Cb (Fin (2*m*(L+1)+p)) s d)
    (start : Cb (Fin m) aStart G.start) (finish : Cb (Fin m) aFinish G.finish) (i : Fin (L+1)) :
    Cb (Fin m) (m+2+s+aStart+aFinish+2) (graphCutOfLayerRail G d i) := by
  have value := Cb.comp (cmp_layerRailWord p i) rail
  by_cases first : i = 0
  · exact ((start.and value).mono (by omega)).congr (fun _ => by simp [graphCutOfLayerRail,first])
  · by_cases last : i = Fin.last L
    · exact ((finish.not.or value).mono (by omega)).congr
        (fun _ => by simp only [graphCutOfLayerRail,ite_eq_right first,ite_eq_left last])
    · exact (value.mono (by omega)).congr
        (fun _ => by simp only [graphCutOfLayerRail,ite_eq_right first,ite_eq_right last])

end PEqualNP.ResolutionCover.SliceComparator
