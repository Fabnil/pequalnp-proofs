import ParityCutProbeExtension

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

abbrev CutTranscript (n : ℕ) := List (CutWord n × Bool)

def CutTranscript.Reads (trace : CutTranscript n) (c : CutWord n → Bool) : Prop :=
  ∀ X b, (X,b) ∈ trace → c X = b

theorem CutTranscript.reads_cons {X : CutWord n} {choice : Bool} {trace : CutTranscript n}
    {c : CutWord n → Bool} :
    CutTranscript.Reads ((X,choice)::trace) c ↔ c X = choice ∧ trace.Reads c := by
  constructor
  · intro reads
    exact ⟨reads X choice List.mem_cons_self,fun Y b mem => reads Y b (List.mem_cons_of_mem _ mem)⟩
  · rintro ⟨answer,reads⟩ Y b hit
    cases List.mem_cons.mp hit with
    | inl eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact answer
    | inr earlier => exact reads Y b earlier

def CutTranscript.marks (trace : CutTranscript n) (b : Bool) : Set (CutWord n) :=
  {X | (X,b) ∈ trace}

theorem criticalCut_reads_transcript_iff (f : CutWord n → Bool) (trace : CutTranscript n) :
    (∃ c, CriticalCut f c ∧ trace.Reads c) ↔
      ¬ CutMarksConflict f (trace.marks true) (trace.marks false) := by
  rw [← criticalCut_extends_marks_iff]
  constructor
  · rintro ⟨c,cut,reads⟩
    exact ⟨c,cut,fun X hit => reads X true hit,fun X hit => reads X false hit⟩
  · rintro ⟨c,cut,yes,no⟩
    refine ⟨c,cut,?_⟩
    intro X b hit
    cases b
    · exact no X hit
    · exact yes X hit

/-- A deterministic oracle readout branches only on the answer bits. -/
inductive CutQueryTree (n : ℕ) where
  | returnBit (b : Bool)
  | query (X : CutWord n) (ifFalse ifTrue : CutQueryTree n)

namespace CutQueryTree

def eval : CutQueryTree n → (CutWord n → Bool) → Bool
  | .returnBit b, _ => b
  | .query X ifFalse ifTrue, c => if c X then ifTrue.eval c else ifFalse.eval c

def depth : CutQueryTree n → ℕ
  | .returnBit _ => 0
  | .query _ ifFalse ifTrue => max ifFalse.depth ifTrue.depth + 1

def transcripts : CutQueryTree n → Bool → List (CutTranscript n)
  | .returnBit b, target => if b = target then [[]] else []
  | .query X ifFalse ifTrue, target =>
    (ifFalse.transcripts target).map ((X,false)::·) ++
    (ifTrue.transcripts target).map ((X,true)::·)

theorem eval_eq_iff_reads (T : CutQueryTree n) (c : CutWord n → Bool) (b : Bool) :
    T.eval c = b ↔ ∃ tr ∈ T.transcripts b, tr.Reads c := by
  induction T with
  | returnBit a =>
    by_cases same : a = b <;> simp [eval,transcripts,same,CutTranscript.Reads]
  | query X lo hi lower upper =>
    constructor
    · intro hit
      cases answer : c X
      · obtain ⟨tr,inside,reads⟩ := lower.mp (by simpa [eval,answer] using hit)
        exact ⟨(X,false)::tr, List.mem_append_left _ (List.mem_map.mpr ⟨tr,inside,rfl⟩),
          CutTranscript.reads_cons.mpr ⟨answer,reads⟩⟩
      · obtain ⟨tr,inside,reads⟩ := upper.mp (by simpa [eval,answer] using hit)
        exact ⟨(X,true)::tr, List.mem_append_right _ (List.mem_map.mpr ⟨tr,inside,rfl⟩),
          CutTranscript.reads_cons.mpr ⟨answer,reads⟩⟩
    · rintro ⟨tr,inside,reads⟩
      simp only [transcripts,List.mem_append,List.mem_map] at inside
      rcases inside with ⟨xs,earlier,rfl⟩ | ⟨xs,earlier,rfl⟩
      · obtain ⟨answer,tail⟩ := CutTranscript.reads_cons.mp reads
        simpa [eval,answer] using lower.mpr ⟨xs,earlier,tail⟩
      · obtain ⟨answer,tail⟩ := CutTranscript.reads_cons.mp reads
        simpa [eval,answer] using upper.mpr ⟨xs,earlier,tail⟩

theorem length_le_depth (T : CutQueryTree n) (b : Bool) {tr : CutTranscript n}
    (hit : tr ∈ T.transcripts b) : tr.length ≤ T.depth := by
  induction T generalizing tr with
  | returnBit a =>
    by_cases same : a = b <;> simp [transcripts,same] at hit
    simp [hit,depth]
  | query X lo hi lower upper =>
    simp only [transcripts,List.mem_append,List.mem_map] at hit
    rcases hit with ⟨xs,earlier,rfl⟩ | ⟨xs,earlier,rfl⟩
    · simpa only [List.length_cons,depth,Nat.add_le_add_iff_right] using
        (lower earlier).trans (Nat.le_max_left lo.depth hi.depth)
    · simpa only [List.length_cons,depth,Nat.add_le_add_iff_right] using
        (upper earlier).trans (Nat.le_max_right lo.depth hi.depth)

theorem transcript_count_le (T : CutQueryTree n) (b : Bool) :
    (T.transcripts b).length ≤ 2^T.depth := by
  induction T with
  | returnBit a => by_cases same : a = b <;> simp [transcripts,depth,same]
  | query X lo hi lower upper =>
    have loBound := lower.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.le_max_left lo.depth hi.depth))
    have hiBound := upper.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.le_max_right lo.depth hi.depth))
    simp only [transcripts,List.length_append,List.length_map,depth,pow_succ]
    omega

/-- A forced outcome is equivalent to one conflicting path for each
transcript ending at the other outcome. -/
theorem forced_iff_conflict_transcripts (T : CutQueryTree n) (f : CutWord n → Bool) (b : Bool) :
    (∀ c, CriticalCut f c → T.eval c = b) ↔
      ∀ tr ∈ T.transcripts (!b), CutMarksConflict f (tr.marks true) (tr.marks false) := by
  classical
  constructor
  · intro forced tr hit
    by_contra clear
    obtain ⟨c,valid,reads⟩ := (criticalCut_reads_transcript_iff f tr).mpr clear
    have bad := (T.eval_eq_iff_reads c (!b)).mpr ⟨tr,hit,reads⟩
    cases b <;> simp_all only [Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true]
  · intro conflicts c valid
    by_contra wrong
    have bad : T.eval c = !b := by cases h : T.eval c <;> cases b <;> simp_all
    obtain ⟨tr,hit,reads⟩ := (T.eval_eq_iff_reads c (!b)).mp bad
    exact (criticalCut_reads_transcript_iff f tr).mp ⟨c,valid,reads⟩ (conflicts tr hit)

end CutQueryTree

end PEqualNP.ResolutionCover.SliceComparator
