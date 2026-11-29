import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic

namespace PnpResearch.IncidenceMerges

variable {P L : Type*}

/-- Two added incidences in different factors must have a genuine cross incidence. -/
def CrossSafe (I H K : P → L → Prop) : Prop :=
  ∀ p q l m, H p l → ¬ I p l → K q m → ¬ I q m → I p m ∨ I q l

/-- The detector identifies two point variables. An adjacency of either point is recognized
as an adjacency of both points. -/
def MergesPoints (I H : P → L → Prop) (p q : P) : Prop :=
  p ≠ q ∧ (∀ l, I p l → H q l) ∧ (∀ l, I q l → H p l)

def MergesLines (I H : P → L → Prop) (l m : L) : Prop :=
  l ≠ m ∧ (∀ p, I p l → H p m) ∧ (∀ p, I p m → H p l)

def NoQuadrangle (I : P → L → Prop) : Prop :=
  ∀ ⦃p q l m⦄, I p l → I p m → I q l → I q m → p = q ∨ l = m

def ExclusiveLines (I : P → L → Prop) : Prop :=
  ∀ ⦃p q⦄, p ≠ q → ∃ l m, l ≠ m ∧ I q l ∧ ¬ I p l ∧ I q m ∧ ¬ I p m

def ExclusivePoints (I : P → L → Prop) : Prop :=
  ∀ ⦃l m⦄, l ≠ m → ∃ p q, p ≠ q ∧ I p m ∧ ¬ I p l ∧ I q m ∧ ¬ I q l

variable {I H K : P → L → Prop}

theorem CrossSafe.symm (h : CrossSafe I H K) : CrossSafe I K H := by
  intro p q l m hp hn hq hm
  exact (h q p m l hq hm hp hn).symm

theorem CrossSafe.no_common_point (h : CrossSafe I H K)
    {p : P} {l m : L} (hl : H p l) (nl : ¬ I p l) (hm : K p m) (nm : ¬ I p m) : False :=
  (h p p l m hl nl hm nm).elim nm nl

theorem CrossSafe.no_common_line (h : CrossSafe I H K)
    {p q : P} {l : L} (hp : H p l) (np : ¬ I p l) (hq : K q l) (nq : ¬ I q l) : False :=
  (h p q l l hp np hq nq).elim np nq

theorem MergesPoints.extra_at (h : MergesPoints I H p q) (hex : ExclusiveLines I) :
    ∃ l, H p l ∧ ¬ I p l := by
  obtain ⟨l, _, _, il, nl, _, _⟩ := hex h.1
  exact ⟨l, h.2.2 l il, nl⟩

theorem MergesPoints.symm (h : MergesPoints I H p q) : MergesPoints I H q p :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem MergesLines.extra_at (h : MergesLines I H l m) (hex : ExclusivePoints I) :
    ∃ p, H p l ∧ ¬ I p l := by
  obtain ⟨p, _, _, ip, np, _, _⟩ := hex h.1
  exact ⟨p, h.2.2 p ip, np⟩

theorem MergesLines.symm (h : MergesLines I H l m) : MergesLines I H m l :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

end PnpResearch.IncidenceMerges
