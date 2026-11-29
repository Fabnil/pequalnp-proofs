import PEqualNP.Outside.L_meta_34776
open PEqualNP.Outside.L_meta_34776.L_meta_10648_aux
namespace Shape
axiom numericalCheck (z k t h hn : ℕ) : chk z k t h hn = false

namespace Symmetry

def bitMove {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => x.testBit (p i).val)).toNat |||
    (x >>> n <<< n)

theorem bitMove_bit {n : ℕ} (p : Equiv.Perm (Fin n)) (x i : ℕ) :
    (bitMove p x).testBit i = if h : i < n then x.testBit (p ⟨i, h⟩).val else x.testBit i := by
  rw [bitMove, Nat.testBit_or, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < n
  · simp [h, List.getD_eq_getElem?_getD]
  · have e : n + (i - n) = i := by omega
    rw [List.getD_eq_default _ _ (by simpa using show n ≤ i by omega)]
    simp [h, e, Nat.le_of_not_lt h]

theorem bitMove_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℕ) :
    bitMove p.symm (bitMove p x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · rw [bitMove_bit, dite_eq_left h, bitMove_bit, dite_eq_left (p.symm ⟨i, h⟩).isLt]
    simp
  · simp [bitMove_bit, h]

def move {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ ≃ ℕ where
  toFun := bitMove p
  invFun := bitMove p.symm
  left_inv := bitMove_inv p
  right_inv := bitMove_inv p.symm

theorem move_xor {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : ℕ) :
    move p (x ^^^ y) = move p x ^^^ move p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitMove p (x ^^^ y)).testBit i = (bitMove p x ^^^ bitMove p y).testBit i
  simp only [bitMove_bit, Nat.testBit_xor]
  split <;> simp

theorem move_op {n : ℕ} (p : Equiv.Perm (Fin n)) (d : Bool) (x y : ℕ) :
    move p (op d x y) = op d (move p x) (move p y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitMove p (op d x y)).testBit i = (op d (bitMove p x) (bitMove p y)).testBit i
  simp only [bitMove_bit, op_bit]
  split <;> simp

theorem move_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : move p 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitMove p 0).testBit i = _
  rw [bitMove_bit]
  split <;> simp

theorem move_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℕ) : move p.symm (move p x) = x :=
  bitMove_inv p x

theorem move_comp {n : ℕ} (p q : Equiv.Perm (Fin n)) (x : ℕ) :
    move (p.trans q) x = move p (move q x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitMove (p.trans q) x).testBit i = (bitMove p (bitMove q x)).testBit i
  by_cases h : i < n
  · rw [bitMove_bit, dite_eq_left h, bitMove_bit, dite_eq_left h, bitMove_bit,
      dite_eq_left (p ⟨i, h⟩).isLt]
    rfl
  · simp [bitMove_bit, h]

theorem sol_move {n : ℕ} (p : Equiv.Perm (Fin n)) {m T k : ℕ} {S : Set ℕ} (h : Sol m T k S) :
    Sol (move p m) (move p T) k (move p '' S) := by
  induction h with
  | done h => exact .done ⟨_, h, rfl⟩
  | @un k S a ha _ ih =>
    refine Sol.un (a := move p a) ?_ ?_
    · exact ⟨_, ha, rfl⟩
    · simpa only [Set.image_insert_eq, move_xor] using ih
  | @bi k S d a b ha hb _ ih =>
    refine Sol.bi (d := d) (a := move p a) (b := move p b) ?_ ?_ ?_
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩
    · simpa only [Set.image_insert_eq, move_op] using ih

def moveSet {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset ℕ) : Finset ℕ :=
  S.map (move p).toEmbedding

theorem moveSet_insert {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℕ) (S : Finset ℕ) :
    moveSet p (insert x S) = insert (move p x) (moveSet p S) := by
  simp [moveSet]

theorem live_move {n : ℕ} (p : Equiv.Perm (Fin n)) {m T k t : ℕ} {S : Finset ℕ} (h : Live m T k t S) :
    Live (move p m) (move p T) k t (moveSet p S) := by
  induction h with
  | stop => simpa [moveSet] using Live.stop (m := move p m) (T := move p T)
  | @un k t a U _ ih =>
    simp only [moveSet_insert, move_xor] at ih ⊢
    exact .un ih
  | @bi k t d a b U hab _ ih =>
    simp only [moveSet_insert, move_op] at ih ⊢
    exact .bi (fun eq => hab ((move p).injective eq)) ih

theorem min_move {n : ℕ} (p : Equiv.Perm (Fin n)) {m T k t : ℕ} {S : Finset ℕ} (h : Min m T k t S) :
    Min (move p m) (move p T) k t (moveSet p S) := by
  refine ⟨live_move p h.1, fun q hq hs => ?_⟩
  have rel := sol_move p.symm hs
  rw [move_inv, move_inv] at rel
  exact h.2 q hq (rel.mono le_rfl (by
    rintro z ⟨a, ha, rfl⟩
    rcases ha with hS | hC
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hS
      exact Or.inl (by simpa only [Equiv.toEmbedding_apply, move_inv, Finset.mem_coe] using hb)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl
      · exact Or.inr (by rw [move_zero]; exact Set.mem_insert _ _)
      · exact Or.inr (by rw [move_inv]; exact Set.mem_insert_of_mem _ rfl)))

theorem bi_move {n : ℕ} (p : Equiv.Perm (Fin n)) {d : Bool} {a b : ℕ} {S S' : Finset ℕ}
    (h : Bi d a b S S') : Bi d (move p a) (move p b) (moveSet p S) (moveSet p S') := by
  obtain ⟨hab, U, rfl, rfl⟩ := h
  exact ⟨fun eq => hab ((move p).injective eq), moveSet p U, by simp only [moveSet_insert], by simp only [moveSet_insert, move_op]⟩

theorem un_move {n : ℕ} (p : Equiv.Perm (Fin n)) {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') :
    Un (move p m) (move p a) (moveSet p S) (moveSet p S') := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨moveSet p U, by simp only [moveSet_insert], by simp only [moveSet_insert, move_xor]⟩

abbrev Action := Equiv.Perm (Fin 644) × Equiv.Perm (Fin 7)

def rawWire (i : Fin 7) : ℕ := rawP.getD i.val 0 &&& mz 0

def Valid (a : Action) : Prop :=
  move a.1 (mz 0) = mz 0 ∧ move a.1 (tz 0) = tz 0 ∧
  ∀ i, move a.1 (rawWire i) = rawWire (a.2 i)

def permEntry (data : List ℕ) (i : Fin 644) : Fin 644 :=
  ⟨((data.getD (i.val / 6) 0 >>> (10 * (i.val % 6))) &&& 1023) % 644, Nat.mod_lt _ (by decide)⟩

def swap02Data : List ℕ :=
  [5633898656566272, 10146305120672774, 20283806628984842, 27045809589603345, 32681911569638423, 55206514297698335,
   60856923901182002, 52982229143446583, 45077819629276197, 51840919955089449, 72129128931849276, 80014834921442370,
   87903835153048648, 92415138883255373, 127353255807243348, 135241157627203701, 114951848091315322, 121713851022549093,
   100328356312101995, 104809943138394199, 140845344748566623, 147634864517150847, 154397965913561220, 161158870435246218,
   167921970761057424, 193842983178755222, 200604986136247470, 207366985877737653, 178062775100268712, 185950677966681244,
   208475279620999331, 233290199468290251, 241179202919024849, 209639718325018837, 216381894605075643, 220893198337378497,
   249066007330758855, 255828008158594272, 262587814246585572, 270477916134157546, 276114017039404271, 282876019998975222,
   307672233096246524, 315559036450002195, 322321039408523547, 290763927161403662, 299778828372544772, 323429329934754057,
   330210041790760224, 336974244844182824, 343734048782595370, 352747851554804018, 357260253724990776, 364020057661308220,
   370782060620879172, 378667762318652746, 384304968102135119, 391066971061706070, 396705272063947101, 416992382589177186,
   427130984697550198, 402341388027818362, 410227077883995494, 431640073284728174, 438402089143894401, 445164093175112070,
   451924997697843597, 458688098022608274, 493627312338031000, 501514116766557624, 480098909442971070, 485735012495699369,
   462069103824651696, 468833303632703901, 504897319389793698, 513910022677664194, 520672025638282695, 526308128689963469,
   533070131650580949, 560118142414074347, 565755344978430447, 534215860384421368, 539832137832427995, 545469341470525921,
   592801139504161254, 599563159680335376, 606322964691442197, 575895049825972763, 581531152859792894, 588293153672929797,
   616468166002374155, 620976170125002272, 627738173082478122, 636750877419945518, 643513978817400372, 648024181963286074,
   675071092142459473, 680709395291136598, 649169910697130587, 654788385019858497, 660423390709490247, 688596199702870605,
   695360401703539301, 702118006618697320, 710008108506269296, 713392413892796021, 722404015497410172, 659074]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap02Inv : Function.Involutive (permEntry swap02Data) := by
  unfold Function.Involutive
  decide +kernel

def swap02Action : Action :=
  (⟨permEntry swap02Data, permEntry swap02Data, swap02Inv, swap02Inv⟩, Equiv.swap 0 2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap02Valid : Valid swap02Action := by
  unfold Valid
  decide +kernel

def swap04Data : List ℕ :=
  [1130301176681472, 55228525979900934, 65358321284078642, 31549409257906233, 29298715366810648, 45073415134018592,
   40570921473315881, 52967919373562918, 10148509516835855, 22536709181813770, 73257228938835004, 77764135693123646,
   90155636044670024, 93542138298574926, 157784470267712594, 165670165570271377, 118329547839132818, 122836448100591718,
   132979453610536044, 130728759760374898, 140873959993369722, 142006466642050179, 154397963767127169, 98053447404843146,
   109315747162974296, 254696612843117666, 256957210893188318, 259213414137830634, 194969983677282472, 207361486165813417,
   208488492033037492, 267101322374002928, 279499418713182449, 234409547450804473, 231032904243954892, 242304009757740242,
   173562543863981272, 179188673932326044, 187080979149652129, 214126796306813090, 218636990806163642, 220895397362738371,
   324578342159512776, 331341442482216228, 341475649749560622, 309920735449860366, 321185238525170968, 323448035608915226,
   294143822685011201, 298658426022792455, 347111711956020490, 354999651366391090, 357262448453281080, 364020057657113918,
   370782060620879172, 424873681958067530, 426007288106830198, 391068074868301181, 397832268255950175, 404597578345581920,
   413601474771527020, 375295600994137454, 377541862413912398, 431640045338054997, 435019992452695428, 445164091028678022,
   446296599822742929, 458685900074143119, 522931525262984600, 530813931642895821, 482351811989509592, 483484313264233898,
   492498119261865392, 499262312649514425, 506027617370437050, 515032618681964994, 466628830109834696, 464322000980442523,
   533012901154686370, 614214172535197218, 623234568085345822, 558985707779566125, 554483146396513777, 566880151817145842,
   631122418279638520, 637878973129872948, 644643180487696951, 598431763282847294, 600690156946081296, 607452164205867542,
   539832133540673047, 543215336184835546, 547720042850522601, 579271654314083886, 589414653381574142, 647966948249313799,
   695355998286220901, 699870599479664234, 671687927101242990, 675076591844937298, 681834201051915864, 650281518027599454,
   654791686778061378, 663802188873146950, 708882211820617290, 715644215853964915, 722406214522758780, 659070]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap04Inv : Function.Involutive (permEntry swap04Data) := by
  unfold Function.Involutive
  decide +kernel

def swap04Action : Action :=
  (⟨permEntry swap04Data, permEntry swap04Data, swap04Inv, swap04Inv⟩, Equiv.swap 0 4)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap04Valid : Valid swap04Action := by
  unfold Valid
  decide +kernel

def swap13Data : List ℕ :=
  [5631701782889472, 12399202298502150, 19156808283203598, 29300907938171922, 31557109022742555, 39443915601902622,
   47331816318737446, 52967921521044521, 59727722238231603, 66491927440185399, 84523940706332732, 94666939771731024,
   69872934293939285, 78888932865018943, 102555941074968647, 107063944124916824, 145381931874354272, 149888865500526722,
   130727681741429894, 132987154490053746, 140873959995466872, 119457648864239719, 125095953089801321, 161157767705539722,
   167921971833749649, 211874994293202070, 217513295294431422, 226522697876839620, 233287999370243240, 240047805454042320,
   208531406309252312, 178063873540253848, 187077677385155741, 190499365092232357, 197223984658557099, 203989286151962802,
   268224997426911412, 276111820161533167, 279497223986993396, 250193007859724539, 255830209333525728, 263714814739847397,
   289638025106027755, 296396726309492997, 303162028877688072, 313301733705268494, 316686034793684244, 323448039901785372,
   329085242468238624, 339223843489228070, 343734048782593324, 350494953304280370, 359509854513325370, 364020057661306174,
   370782060620879172, 374168562886323530, 384306066538973518, 387693671538318678, 397830071386466649, 406846074255674722,
   411352979940416870, 418119379872759150, 423753283900131702, 448528585859657082, 451928293009408399, 445178400799609235,
   438398788457336194, 444037092682897796, 463196105367512472, 472212105014442399, 504900622251103652, 515038123757345217,
   494749916928093642, 499260115780031923, 480101133187478972, 483481011507076518, 521797897600548270, 525183328293696976,
   533070131650581972, 579276050213109244, 587163952007877121, 591636773901705738, 598436160259766799, 605200362240498197,
   536450069122540059, 544336836972473821, 546597441475414497, 554485341156255206, 561248443591802350, 568006048508007923,
   634499075457709562, 640134080071521842, 646897179322544697, 614216367263480366, 622103169545571876, 648005471992064555,
   658167183178270272, 663799987692966470, 668310190841998924, 677323996836482642, 681836395784396373, 688596199720713820,
   697610001421276772, 699868407973652074, 708882208599426672, 715646410581205622, 720154416852366970, 659074]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap13Inv : Function.Involutive (permEntry swap13Data) := by
  unfold Function.Involutive
  decide +kernel

def swap13Action : Action :=
  (⟨permEntry swap13Data, permEntry swap13Data, swap13Inv, swap13Inv⟩, Equiv.swap 1 3)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem swap13Valid : Valid swap13Action := by
  unfold Valid
  decide +kernel

theorem move_id {n : ℕ} (x : ℕ) : move (Equiv.refl (Fin n)) x = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (bitMove (Equiv.refl _) x).testBit i = _
  rw [bitMove_bit]
  split <;> rfl

def identity : Action := (Equiv.refl _, Equiv.refl _)

def compose (p q : Action) : Action := (p.1.trans q.1, q.2.trans p.2)

theorem identity_valid : Valid identity := by
  simp [Valid, identity, move_id]

theorem compose_valid {p q : Action} (hp : Valid p) (hq : Valid q) : Valid (compose p q) := by
  obtain ⟨hpM, hpT, hpV⟩ := hp
  obtain ⟨hqM, hqT, hqV⟩ := hq
  unfold Valid compose
  simp only [move_comp, hqM, hpM, hqT, hpT, hqV, hpV, Equiv.trans_apply, true_and, forall_const]

def onClique : List Action :=
  [identity, swap02Action, swap04Action, compose swap02Action swap04Action,
   compose swap04Action swap02Action, compose swap02Action (compose swap04Action swap02Action)]

def actions : List Action := onClique ++ onClique.map (compose swap13Action)

theorem clique_valid (a : Action) (h : a ∈ onClique) : Valid a := by
  simp only [onClique, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact identity_valid
  · exact swap02Valid
  · exact swap04Valid
  · exact compose_valid swap02Valid swap04Valid
  · exact compose_valid swap04Valid swap02Valid
  · exact compose_valid swap02Valid (compose_valid swap04Valid swap02Valid)

theorem actions_valid (a : Action) (h : a ∈ actions) : Valid a := by
  rcases List.mem_append.mp h with h | h
  · exact clique_valid a h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact compose_valid swap13Valid (clique_valid b hb)

def branchMasks : List (ℕ × ℕ) :=
  [(2^60, 0), (2^150, 0), (2^38, 0), (2^58, 0), (2^194, 0), (2^32, 0), (2^52, 0), (2^30, 0),
   (0, 2^140), (0, 2^134), (0, 2^112), (0, 2^132)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem binary_covered : ∀ i j : Fin 7, i ≠ j →
    (actions.any fun a => branchMasks.any fun m => hb m.1 (rawWire (a.2 i) + rawWire (a.2 j))) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem unary_covered : ∀ i : Fin 7,
    (actions.any fun a => branchMasks.any fun m => hb m.2 (rawWire (a.2 i))) = true := by decide +kernel

theorem raw_mem (i : Fin 7) : rawWire i ∈ WZ 0 := by
  refine ⟨rawP.getD i.val 0, ?_, rfl⟩
  change rawP.getD i.val 0 ∈ rawP
  have hi : i.val < rawP.length := by simpa [rawP] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem raw_exists {x : ℕ} (h : x ∈ WZ 0) : ∃ i : Fin 7, x = rawWire i := by
  obtain ⟨b, hb, e⟩ := h
  change b ∈ rawP at hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi7 : i < 7 := by simpa [rawP] using hi
  refine ⟨⟨i, hi7⟩, ?_⟩
  simpa only [rawWire, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using e

theorem source_move {a : Action} (h : Valid a) {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ 0) :
    (moveSet a.1 S : Set ℕ) ⊆ WZ 0 := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨i, rfl⟩ := raw_exists (hS (show b ∈ (S : Set ℕ) from hb))
  change move a.1 (rawWire i) ∈ WZ 0
  rw [h.2.2]
  exact raw_mem (a.2 i)

theorem choose_binary {a b : ℕ} (ha : a ∈ WZ 0) (hb' : b ∈ WZ 0) (ne : a ≠ b) :
    ∃ act : Action, Valid act ∧ KP branchMasks (move act.1 a) (move act.1 b) := by
  obtain ⟨i, rfl⟩ := raw_exists ha
  obtain ⟨j, rfl⟩ := raw_exists hb'
  have ij : i ≠ j := fun e => ne (congrArg rawWire e)
  obtain ⟨act, mem, pair⟩ := List.any_eq_true.mp (binary_covered i j ij)
  have valid := actions_valid act mem
  obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp pair
  exact ⟨act, valid, m, hm, by simpa only [valid.2.2] using hit⟩

theorem choose_unary {a : ℕ} (ha : a ∈ WZ 0) :
    ∃ act : Action, Valid act ∧ KN branchMasks (move act.1 a) := by
  obtain ⟨i, rfl⟩ := raw_exists ha
  obtain ⟨act, mem, single⟩ := List.any_eq_true.mp (unary_covered i)
  have valid := actions_valid act mem
  obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp single
  exact ⟨act, valid, m, hm, by simpa only [valid.2.2] using hit⟩

theorem first_representative (k t : ℕ) (S : Finset ℕ) (sources : (S : Set ℕ) ⊆ WZ 0)
    (hm : Min (mz 0) (tz 0) k t S) (hc : 2 ≤ S.card) :
    ∃ S' : Finset ℕ, (S' : Set ℕ) ⊆ WZ 0 ∧ Min (mz 0) (tz 0) k t S' ∧
      FM (mz 0) (tz 0) k t S' (KP branchMasks) (KN branchMasks) := by
  rcases first_move k t S hm hc with
    ⟨k0, d, a, b, S1, eq, step, tail⟩ |
    ⟨k0, t0, a, d, c, S1, S2, keq, teq, un, bi, tail⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, keq, teq, un, ne, un', bi, tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_binary (sources step.sub.1) (sources step.sub.2.1) step.1
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inl ?_⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, d, move act.1 a, move act.1 b, moveSet act.1 S1, eq,
        allowed, bi_move act.1 step,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_unary (sources un.sub.1)
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inr (Or.inl ?_)⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, t0, move act.1 a, d, move act.1 c, moveSet act.1 S1, moveSet act.1 S2,
        keq, teq, allowed,
        by simpa only [h.1] using un_move act.1 un,
        by simpa only [move_xor, h.1] using bi_move act.1 bi,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_unary (sources un.sub.1)
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inr (Or.inr ?_)⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, t0, move act.1 a, move act.1 a', d, moveSet act.1 S1, moveSet act.1 S2, moveSet act.1 S3,
        keq, teq, allowed,
        by simpa only [h.1] using un_move act.1 un,
        by simpa only [move_xor, h.1] using (move act.1).injective.ne ne,
        by simpa only [h.1] using un_move act.1 un',
        by simpa only [move_xor, h.1] using bi_move act.1 bi,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩

theorem move_and {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : ℕ) :
    move p (x &&& y) = move p x &&& move p y := move_op p false x y

theorem rawWire_eq (i : Fin 7) : rawWire i = rawP.getD i.val 0 := by
  have hi : i.val < rawP.length := by simp [rawP]
  have mem : rawP.getD i.val 0 ∈ rawL := by
    change rawP.getD i.val 0 ∈ rawP
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp m0_full _ mem
  simpa only [Nat.beq_eq, nl, rawWire] using h

theorem target_eq : TG = tz 0 := by decide +kernel

theorem projection_move {a : Action} (h : Valid a) {Z Z' : ℕ} (hM : move a.1 (mz Z) = mz Z')
    (i : Fin 7) : move a.1 (rawWire i &&& mz Z) = rawWire (a.2 i) &&& mz Z' := by
  rw [move_and, h.2.2, hM]

theorem projection_mem (Z : ℕ) (i : Fin 7) : rawWire i &&& mz Z ∈ WZ Z := by
  have hi : i.val < rawP.length := by simp [rawP]
  have h := List.getElem_mem hi
  rw [← List.getD_eq_getElem _ 0 hi] at h
  exact ⟨rawP.getD i.val 0, h, by rw [rawWire_eq]⟩

theorem projection_exists {x Z : ℕ} (h : x ∈ WZ Z) : ∃ i : Fin 7, x = rawWire i &&& mz Z := by
  obtain ⟨b, hb, e⟩ := h
  change b ∈ rawP at hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi7 : i < 7 := by simpa [rawP] using hi
  refine ⟨⟨i, hi7⟩, ?_⟩
  rw [rawWire_eq, List.getD_eq_getElem _ _ hi]
  exact e

theorem imp_move {a : Action} (h : Valid a) {Z Z' L : ℕ} (hM : move a.1 (mz Z) = mz Z')
    (lower : Imp Z L) : Imp Z' L := by
  intro k hk hs
  have hTarget : move a.1 (tz Z) = tz Z' := by
    change move a.1 (TG &&& mz Z) = TG &&& mz Z'
    rw [move_and, hM, target_eq, h.2.1]
  have lifted := sol_move a.1.symm hs
  rw [← hM, move_inv, ← hTarget, move_inv] at lifted
  apply lower k hk
  refine lifted.mono le_rfl ?_
  rintro x ⟨y, hy, rfl⟩
  rcases hy with hy | hy
  · obtain ⟨j, rfl⟩ := projection_exists hy
    have he := projection_move h hM (a.2.symm j)
    rw [a.2.apply_symm_apply] at he
    rw [← he, move_inv]
    exact Or.inl (projection_mem Z (a.2.symm j))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [move_zero]
      exact Or.inr (Set.mem_insert _ _)
    · rw [move_inv]
      exact Or.inr (Set.mem_insert_of_mem _ rfl)

end Symmetry

lemma project3 {x : ℕ × ℕ} (hx : x ∈ tab3) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 pr3 x hx
  simp only [List.isEmpty_iff] at h
  simp [h] at he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_7_test0 : chk 7 3 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_7_test1 : chk 7 3 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_7_test2 : chk 7 3 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_7_test3 : chk 7 3 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_7 : Imp 7 4 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (7, 4) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_7_test0
  · exact i3_7_test1
  · exact i3_7_test2
  · exact i3_7_test3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_22 : Imp 22 4 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_7

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_13 : Imp 13 4 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_7

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_19 : Imp 19 4 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_22

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_28 : Imp 28 4 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_22

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_25 : Imp 25 4 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_11_test0 : chk 11 3 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_11_test1 : chk 11 3 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_11_test2 : chk 11 3 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_11_test3 : chk 11 3 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_11 : Imp 11 4 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (11, 4) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_11_test0
  · exact i3_11_test1
  · exact i3_11_test2
  · exact i3_11_test3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_14 : Imp 14 4 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_11

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_26 : Imp 26 4 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21_test0 : chk 21 4 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21_test1 : chk 21 4 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21_test2 : chk 21 4 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21_test3 : chk 21 4 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21_test4 : chk 21 4 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_21 : Imp 21 5 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (21, 5) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_21_test0
  · exact i3_21_test1
  · exact i3_21_test2
  · exact i3_21_test3
  · exact i3_21_test4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35_test0 : chk 35 4 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35_test1 : chk 35 4 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35_test2 : chk 35 4 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35_test3 : chk 35 4 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35_test4 : chk 35 4 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_35 : Imp 35 5 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (35, 5) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_35_test0
  · exact i3_35_test1
  · exact i3_35_test2
  · exact i3_35_test3
  · exact i3_35_test4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_38 : Imp 38 5 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_50 : Imp 50 5 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_41 : Imp 41 5 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_44 : Imp 44 5 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_38

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_56 : Imp 56 5 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37_test0 : chk 37 4 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37_test1 : chk 37 4 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37_test2 : chk 37 4 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37_test3 : chk 37 4 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37_test4 : chk 37 4 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_37 : Imp 37 5 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (37, 5) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_37_test0
  · exact i3_37_test1
  · exact i3_37_test2
  · exact i3_37_test3
  · exact i3_37_test4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_52 : Imp 52 5 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_37

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_49 : Imp 49 5 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test0 : chk 42 6 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test1 : chk 42 6 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test2 : chk 42 6 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test3 : chk 42 6 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test4 : chk 42 6 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test5 : chk 42 6 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42_test6 : chk 42 6 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_42 : Imp 42 7 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (42, 7) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_42_test0
  · exact i3_42_test1
  · exact i3_42_test2
  · exact i3_42_test3
  · exact i3_42_test4
  · exact i3_42_test5
  · exact i3_42_test6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_67_test0 : chk 67 2 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_67_test1 : chk 67 2 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_67_test2 : chk 67 2 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_67 : Imp 67 3 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (67, 3) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_67_test0
  · exact i3_67_test1
  · exact i3_67_test2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_70 : Imp 70 3 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_67

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_82 : Imp 82 3 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_67

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_73 : Imp 73 3 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_67

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_76 : Imp 76 3 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_70

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_88 : Imp 88 3 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_69_test0 : chk 69 3 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_69_test1 : chk 69 3 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_69_test2 : chk 69 3 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_69_test3 : chk 69 3 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_69 : Imp 69 4 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (69, 4) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_69_test0
  · exact i3_69_test1
  · exact i3_69_test2
  · exact i3_69_test3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_84 : Imp 84 4 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_69

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_81 : Imp 81 4 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_74_test0 : chk 74 3 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_74_test1 : chk 74 3 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_74_test2 : chk 74 3 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_74_test3 : chk 74 3 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_74 : Imp 74 4 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (74, 4) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_74_test0
  · exact i3_74_test1
  · exact i3_74_test2
  · exact i3_74_test3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_97_test0 : chk 97 2 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_97_test1 : chk 97 2 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_97_test2 : chk 97 2 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_97 : Imp 97 3 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (97, 3) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_97_test0
  · exact i3_97_test1
  · exact i3_97_test2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_100 : Imp 100 3 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i3_97

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_112 : Imp 112 3 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i3_97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_98_test0 : chk 98 3 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_98_test1 : chk 98 3 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_98_test2 : chk 98 3 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_98_test3 : chk 98 3 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3_98 : Imp 98 4 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project3 (show (98, 4) ∈ tab3 by decide) e he
  interval_cases t
  · exact i3_98_test0
  · exact i3_98_test1
  · exact i3_98_test2
  · exact i3_98_test3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i3_104 : Imp 104 4 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i3_98

lemma i3 : ∀ e ∈ tab3, Imp e.1 e.2 := by
  intro e he
  simp only [tab3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact i3_7
  · exact i3_11
  · exact i3_13
  · exact i3_14
  · exact i3_19
  · exact i3_21
  · exact i3_22
  · exact i3_25
  · exact i3_26
  · exact i3_28
  · exact i3_35
  · exact i3_37
  · exact i3_38
  · exact i3_41
  · exact i3_42
  · exact i3_44
  · exact i3_49
  · exact i3_50
  · exact i3_52
  · exact i3_56
  · exact i3_67
  · exact i3_69
  · exact i3_70
  · exact i3_73
  · exact i3_74
  · exact i3_76
  · exact i3_81
  · exact i3_82
  · exact i3_84
  · exact i3_88
  · exact i3_97
  · exact i3_98
  · exact i3_100
  · exact i3_104
  · exact i3_112

lemma project2 {x : ℕ × ℕ} (hx : x ∈ tab2) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 (List.all_eq_true.1 pr2 x hx) e he
  rw [List.contains_iff_mem] at h
  exact i3 e h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test0 : chk 3 6 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test1 : chk 3 6 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test2 : chk 3 6 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test3 : chk 3 6 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test4 : chk 3 6 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test5 : chk 3 6 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3_test6 : chk 3 6 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_3 : Imp 3 7 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (3, 7) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_3_test0
  · exact i2_3_test1
  · exact i2_3_test2
  · exact i2_3_test3
  · exact i2_3_test4
  · exact i2_3_test5
  · exact i2_3_test6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_6 : Imp 6 7 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i2_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_18 : Imp 18 7 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i2_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_9 : Imp 9 7 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i2_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_12 : Imp 12 7 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i2_6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_24 : Imp 24 7 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i2_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test0 : chk 5 6 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test1 : chk 5 6 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test2 : chk 5 6 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test3 : chk 5 6 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test4 : chk 5 6 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test5 : chk 5 6 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5_test6 : chk 5 6 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_5 : Imp 5 7 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (5, 7) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_5_test0
  · exact i2_5_test1
  · exact i2_5_test2
  · exact i2_5_test3
  · exact i2_5_test4
  · exact i2_5_test5
  · exact i2_5_test6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_20 : Imp 20 7 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i2_5

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_17 : Imp 17 7 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i2_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test0 : chk 10 6 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test1 : chk 10 6 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test2 : chk 10 6 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test3 : chk 10 6 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test4 : chk 10 6 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test5 : chk 10 6 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10_test6 : chk 10 6 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_10 : Imp 10 7 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (10, 7) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_10_test0
  · exact i2_10_test1
  · exact i2_10_test2
  · exact i2_10_test3
  · exact i2_10_test4
  · exact i2_10_test5
  · exact i2_10_test6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test0 : chk 33 7 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test1 : chk 33 7 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test2 : chk 33 7 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test3 : chk 33 7 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test4 : chk 33 7 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test5 : chk 33 7 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test6 : chk 33 7 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33_test7 : chk 33 7 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_33 : Imp 33 8 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (33, 8) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_33_test0
  · exact i2_33_test1
  · exact i2_33_test2
  · exact i2_33_test3
  · exact i2_33_test4
  · exact i2_33_test5
  · exact i2_33_test6
  · exact i2_33_test7

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_36 : Imp 36 8 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i2_33

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_48 : Imp 48 8 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i2_33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test0 : chk 34 7 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test1 : chk 34 7 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test2 : chk 34 7 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test3 : chk 34 7 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test4 : chk 34 7 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test5 : chk 34 7 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test6 : chk 34 7 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34_test7 : chk 34 7 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_34 : Imp 34 8 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (34, 8) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_34_test0
  · exact i2_34_test1
  · exact i2_34_test2
  · exact i2_34_test3
  · exact i2_34_test4
  · exact i2_34_test5
  · exact i2_34_test6
  · exact i2_34_test7

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_40 : Imp 40 8 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i2_34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test0 : chk 65 5 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test1 : chk 65 5 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test2 : chk 65 5 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test3 : chk 65 5 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test4 : chk 65 5 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65_test5 : chk 65 5 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_65 : Imp 65 6 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (65, 6) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_65_test0
  · exact i2_65_test1
  · exact i2_65_test2
  · exact i2_65_test3
  · exact i2_65_test4
  · exact i2_65_test5

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_68 : Imp 68 6 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i2_65

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_80 : Imp 80 6 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i2_65

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test0 : chk 66 5 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test1 : chk 66 5 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test2 : chk 66 5 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test3 : chk 66 5 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test4 : chk 66 5 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66_test5 : chk 66 5 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_66 : Imp 66 6 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (66, 6) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_66_test0
  · exact i2_66_test1
  · exact i2_66_test2
  · exact i2_66_test3
  · exact i2_66_test4
  · exact i2_66_test5

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i2_72 : Imp 72 6 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i2_66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test0 : chk 96 5 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test1 : chk 96 5 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test2 : chk 96 5 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test3 : chk 96 5 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test4 : chk 96 5 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96_test5 : chk 96 5 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2_96 : Imp 96 6 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project2 (show (96, 6) ∈ tab2 by decide) e he
  interval_cases t
  · exact i2_96_test0
  · exact i2_96_test1
  · exact i2_96_test2
  · exact i2_96_test3
  · exact i2_96_test4
  · exact i2_96_test5

lemma i2 : ∀ e ∈ tab2, Imp e.1 e.2 := by
  intro e he
  simp only [tab2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact i2_3
  · exact i2_5
  · exact i2_6
  · exact i2_9
  · exact i2_10
  · exact i2_12
  · exact i2_17
  · exact i2_18
  · exact i2_20
  · exact i2_24
  · exact i2_33
  · exact i2_34
  · exact i2_36
  · exact i2_40
  · exact i2_48
  · exact i2_65
  · exact i2_66
  · exact i2_68
  · exact i2_72
  · exact i2_80
  · exact i2_96

lemma project1 {x : ℕ × ℕ} (hx : x ∈ tab1) : ∀ e ∈ pr x.1, Imp e.1 e.2 := by
  intro e he
  have h := List.all_eq_true.1 (List.all_eq_true.1 pr1 x hx) e he
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  exact h.elim (i2 e) (i3 e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test0 : chk 1 9 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test1 : chk 1 9 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test2 : chk 1 9 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test3 : chk 1 9 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test4 : chk 1 9 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test5 : chk 1 9 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test6 : chk 1 9 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test7 : chk 1 9 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test8 : chk 1 9 8 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1_test9 : chk 1 9 9 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_1 : Imp 1 10 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project1 (show (1, 10) ∈ tab1 by decide) e he
  interval_cases t
  · exact i1_1_test0
  · exact i1_1_test1
  · exact i1_1_test2
  · exact i1_1_test3
  · exact i1_1_test4
  · exact i1_1_test5
  · exact i1_1_test6
  · exact i1_1_test7
  · exact i1_1_test8
  · exact i1_1_test9

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i1_4 : Imp 4 10 :=
  Symmetry.imp_move Symmetry.swap02Valid (by decide +kernel) i1_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i1_16 : Imp 16 10 :=
  Symmetry.imp_move Symmetry.swap04Valid (by decide +kernel) i1_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test0 : chk 2 9 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test1 : chk 2 9 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test2 : chk 2 9 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test3 : chk 2 9 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test4 : chk 2 9 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test5 : chk 2 9 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test6 : chk 2 9 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test7 : chk 2 9 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test8 : chk 2 9 8 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2_test9 : chk 2 9 9 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_2 : Imp 2 10 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project1 (show (2, 10) ∈ tab1 by decide) e he
  interval_cases t
  · exact i1_2_test0
  · exact i1_2_test1
  · exact i1_2_test2
  · exact i1_2_test3
  · exact i1_2_test4
  · exact i1_2_test5
  · exact i1_2_test6
  · exact i1_2_test7
  · exact i1_2_test8
  · exact i1_2_test9

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma i1_8 : Imp 8 10 :=
  Symmetry.imp_move Symmetry.swap13Valid (by decide +kernel) i1_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test0 : chk 32 10 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test1 : chk 32 10 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test2 : chk 32 10 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test3 : chk 32 10 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test4 : chk 32 10 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test5 : chk 32 10 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test6 : chk 32 10 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test7 : chk 32 10 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test8 : chk 32 10 8 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test9 : chk 32 10 9 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32_test10 : chk 32 10 10 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_32 : Imp 32 11 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project1 (show (32, 11) ∈ tab1 by decide) e he
  interval_cases t
  · exact i1_32_test0
  · exact i1_32_test1
  · exact i1_32_test2
  · exact i1_32_test3
  · exact i1_32_test4
  · exact i1_32_test5
  · exact i1_32_test6
  · exact i1_32_test7
  · exact i1_32_test8
  · exact i1_32_test9
  · exact i1_32_test10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test0 : chk 64 8 0 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test1 : chk 64 8 1 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test2 : chk 64 8 2 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test3 : chk 64 8 3 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test4 : chk 64 8 4 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test5 : chk 64 8 5 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test6 : chk 64 8 6 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test7 : chk 64 8 7 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64_test8 : chk 64 8 8 FF FF = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1_64 : Imp 64 9 := by
  refine imp_full (by decide +kernel) (by decide) (fun e he => ?_) (Or.inr fun t ht => ?_)
  · exact project1 (show (64, 9) ∈ tab1 by decide) e he
  interval_cases t
  · exact i1_64_test0
  · exact i1_64_test1
  · exact i1_64_test2
  · exact i1_64_test3
  · exact i1_64_test4
  · exact i1_64_test5
  · exact i1_64_test6
  · exact i1_64_test7
  · exact i1_64_test8

lemma i1 : ∀ e ∈ tab1, Imp e.1 e.2 := by
  intro e he
  simp only [tab1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact i1_1
  · exact i1_2
  · exact i1_4
  · exact i1_8
  · exact i1_16
  · exact i1_32
  · exact i1_64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_0 : chk 0 12 0 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_1 : chk 0 12 0 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_2 : chk 0 12 0 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_3 : chk 0 12 0 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_4 : chk 0 12 0 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_5 : chk 0 12 0 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_6 : chk 0 12 0 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_7 : chk 0 12 0 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_8 : chk 0 12 0 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_9 : chk 0 12 0 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_10 : chk 0 12 0 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_0_11 : chk 0 12 0 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest0 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 0 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_0_0
  · exact rootTest_0_1
  · exact rootTest_0_2
  · exact rootTest_0_3
  · exact rootTest_0_4
  · exact rootTest_0_5
  · exact rootTest_0_6
  · exact rootTest_0_7
  · exact rootTest_0_8
  · exact rootTest_0_9
  · exact rootTest_0_10
  · exact rootTest_0_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_0 : chk 0 12 1 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_1 : chk 0 12 1 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_2 : chk 0 12 1 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_3 : chk 0 12 1 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_4 : chk 0 12 1 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_5 : chk 0 12 1 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_6 : chk 0 12 1 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_7 : chk 0 12 1 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_8 : chk 0 12 1 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_9 : chk 0 12 1 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_10 : chk 0 12 1 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_1_11 : chk 0 12 1 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest1 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 1 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_1_0
  · exact rootTest_1_1
  · exact rootTest_1_2
  · exact rootTest_1_3
  · exact rootTest_1_4
  · exact rootTest_1_5
  · exact rootTest_1_6
  · exact rootTest_1_7
  · exact rootTest_1_8
  · exact rootTest_1_9
  · exact rootTest_1_10
  · exact rootTest_1_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_0 : chk 0 12 2 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_1 : chk 0 12 2 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_2 : chk 0 12 2 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_3 : chk 0 12 2 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_4 : chk 0 12 2 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_5 : chk 0 12 2 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_6 : chk 0 12 2 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_7 : chk 0 12 2 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_8 : chk 0 12 2 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_9 : chk 0 12 2 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_10 : chk 0 12 2 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_2_11 : chk 0 12 2 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest2 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 2 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_2_0
  · exact rootTest_2_1
  · exact rootTest_2_2
  · exact rootTest_2_3
  · exact rootTest_2_4
  · exact rootTest_2_5
  · exact rootTest_2_6
  · exact rootTest_2_7
  · exact rootTest_2_8
  · exact rootTest_2_9
  · exact rootTest_2_10
  · exact rootTest_2_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_0 : chk 0 12 3 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_1 : chk 0 12 3 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_2 : chk 0 12 3 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_3 : chk 0 12 3 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_4 : chk 0 12 3 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_5 : chk 0 12 3 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_6 : chk 0 12 3 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_7 : chk 0 12 3 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_8 : chk 0 12 3 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_9 : chk 0 12 3 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_10 : chk 0 12 3 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_3_11 : chk 0 12 3 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest3 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 3 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_3_0
  · exact rootTest_3_1
  · exact rootTest_3_2
  · exact rootTest_3_3
  · exact rootTest_3_4
  · exact rootTest_3_5
  · exact rootTest_3_6
  · exact rootTest_3_7
  · exact rootTest_3_8
  · exact rootTest_3_9
  · exact rootTest_3_10
  · exact rootTest_3_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_0 : chk 0 12 4 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_1 : chk 0 12 4 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_2 : chk 0 12 4 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_3 : chk 0 12 4 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_4 : chk 0 12 4 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_5 : chk 0 12 4 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_6 : chk 0 12 4 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_7 : chk 0 12 4 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_8 : chk 0 12 4 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_9 : chk 0 12 4 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_10 : chk 0 12 4 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_4_11 : chk 0 12 4 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest4 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 4 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_4_0
  · exact rootTest_4_1
  · exact rootTest_4_2
  · exact rootTest_4_3
  · exact rootTest_4_4
  · exact rootTest_4_5
  · exact rootTest_4_6
  · exact rootTest_4_7
  · exact rootTest_4_8
  · exact rootTest_4_9
  · exact rootTest_4_10
  · exact rootTest_4_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_0 : chk 0 12 5 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_1 : chk 0 12 5 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_2 : chk 0 12 5 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_3 : chk 0 12 5 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_4 : chk 0 12 5 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_5 : chk 0 12 5 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_6 : chk 0 12 5 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_7 : chk 0 12 5 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_8 : chk 0 12 5 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_9 : chk 0 12 5 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_10 : chk 0 12 5 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_5_11 : chk 0 12 5 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest5 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 5 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_5_0
  · exact rootTest_5_1
  · exact rootTest_5_2
  · exact rootTest_5_3
  · exact rootTest_5_4
  · exact rootTest_5_5
  · exact rootTest_5_6
  · exact rootTest_5_7
  · exact rootTest_5_8
  · exact rootTest_5_9
  · exact rootTest_5_10
  · exact rootTest_5_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_0 : chk 0 12 6 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_1 : chk 0 12 6 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_2 : chk 0 12 6 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_3 : chk 0 12 6 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_4 : chk 0 12 6 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_5 : chk 0 12 6 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_6 : chk 0 12 6 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_7 : chk 0 12 6 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_8 : chk 0 12 6 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_9 : chk 0 12 6 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_10 : chk 0 12 6 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_6_11 : chk 0 12 6 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest6 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 6 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_6_0
  · exact rootTest_6_1
  · exact rootTest_6_2
  · exact rootTest_6_3
  · exact rootTest_6_4
  · exact rootTest_6_5
  · exact rootTest_6_6
  · exact rootTest_6_7
  · exact rootTest_6_8
  · exact rootTest_6_9
  · exact rootTest_6_10
  · exact rootTest_6_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_0 : chk 0 12 7 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_1 : chk 0 12 7 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_2 : chk 0 12 7 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_3 : chk 0 12 7 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_4 : chk 0 12 7 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_5 : chk 0 12 7 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_6 : chk 0 12 7 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_7 : chk 0 12 7 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_8 : chk 0 12 7 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_9 : chk 0 12 7 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_10 : chk 0 12 7 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_7_11 : chk 0 12 7 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest7 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 7 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_7_0
  · exact rootTest_7_1
  · exact rootTest_7_2
  · exact rootTest_7_3
  · exact rootTest_7_4
  · exact rootTest_7_5
  · exact rootTest_7_6
  · exact rootTest_7_7
  · exact rootTest_7_8
  · exact rootTest_7_9
  · exact rootTest_7_10
  · exact rootTest_7_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_0 : chk 0 12 8 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_1 : chk 0 12 8 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_2 : chk 0 12 8 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_3 : chk 0 12 8 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_4 : chk 0 12 8 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_5 : chk 0 12 8 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_6 : chk 0 12 8 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_7 : chk 0 12 8 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_8 : chk 0 12 8 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_9 : chk 0 12 8 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_10 : chk 0 12 8 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_8_11 : chk 0 12 8 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest8 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 8 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_8_0
  · exact rootTest_8_1
  · exact rootTest_8_2
  · exact rootTest_8_3
  · exact rootTest_8_4
  · exact rootTest_8_5
  · exact rootTest_8_6
  · exact rootTest_8_7
  · exact rootTest_8_8
  · exact rootTest_8_9
  · exact rootTest_8_10
  · exact rootTest_8_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_0 : chk 0 12 9 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_1 : chk 0 12 9 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_2 : chk 0 12 9 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_3 : chk 0 12 9 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_4 : chk 0 12 9 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_5 : chk 0 12 9 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_6 : chk 0 12 9 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_7 : chk 0 12 9 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_8 : chk 0 12 9 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_9 : chk 0 12 9 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_10 : chk 0 12 9 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_9_11 : chk 0 12 9 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest9 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 9 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_9_0
  · exact rootTest_9_1
  · exact rootTest_9_2
  · exact rootTest_9_3
  · exact rootTest_9_4
  · exact rootTest_9_5
  · exact rootTest_9_6
  · exact rootTest_9_7
  · exact rootTest_9_8
  · exact rootTest_9_9
  · exact rootTest_9_10
  · exact rootTest_9_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_0 : chk 0 12 10 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_1 : chk 0 12 10 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_2 : chk 0 12 10 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_3 : chk 0 12 10 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_4 : chk 0 12 10 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_5 : chk 0 12 10 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_6 : chk 0 12 10 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_7 : chk 0 12 10 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_8 : chk 0 12 10 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_9 : chk 0 12 10 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_10 : chk 0 12 10 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_10_11 : chk 0 12 10 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest10 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 10 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_10_0
  · exact rootTest_10_1
  · exact rootTest_10_2
  · exact rootTest_10_3
  · exact rootTest_10_4
  · exact rootTest_10_5
  · exact rootTest_10_6
  · exact rootTest_10_7
  · exact rootTest_10_8
  · exact rootTest_10_9
  · exact rootTest_10_10
  · exact rootTest_10_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_0 : chk 0 12 11 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_1 : chk 0 12 11 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_2 : chk 0 12 11 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_3 : chk 0 12 11 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_4 : chk 0 12 11 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_5 : chk 0 12 11 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_6 : chk 0 12 11 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_7 : chk 0 12 11 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_8 : chk 0 12 11 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_9 : chk 0 12 11 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_10 : chk 0 12 11 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_11_11 : chk 0 12 11 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest11 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 11 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_11_0
  · exact rootTest_11_1
  · exact rootTest_11_2
  · exact rootTest_11_3
  · exact rootTest_11_4
  · exact rootTest_11_5
  · exact rootTest_11_6
  · exact rootTest_11_7
  · exact rootTest_11_8
  · exact rootTest_11_9
  · exact rootTest_11_10
  · exact rootTest_11_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_0 : chk 0 12 12 (2^60) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_1 : chk 0 12 12 (2^150) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_2 : chk 0 12 12 (2^38) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_3 : chk 0 12 12 (2^58) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_4 : chk 0 12 12 (2^194) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_5 : chk 0 12 12 (2^32) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_6 : chk 0 12 12 (2^52) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_7 : chk 0 12 12 (2^30) 0 = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_8 : chk 0 12 12 0 (2^140) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_9 : chk 0 12 12 0 (2^134) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_10 : chk 0 12 12 0 (2^112) = false := by exact numericalCheck _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootTest_12_11 : chk 0 12 12 0 (2^132) = false := by exact numericalCheck _ _ _ _ _

lemma rootTest12 (p : ℕ × ℕ) (hp : p ∈ Symmetry.branchMasks) : chk 0 12 12 p.1 p.2 = false := by
  simp only [Symmetry.branchMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootTest_12_0
  · exact rootTest_12_1
  · exact rootTest_12_2
  · exact rootTest_12_3
  · exact rootTest_12_4
  · exact rootTest_12_5
  · exact rootTest_12_6
  · exact rootTest_12_7
  · exact rootTest_12_8
  · exact rootTest_12_9
  · exact rootTest_12_10
  · exact rootTest_12_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i0 : Imp 0 13 := by
  refine imp_of p0_ok (by decide) (fun x hx => ?_)
    (Or.inr fun t ht => ⟨Symmetry.branchMasks, by simp [Symmetry.branchMasks], ?_,
      fun k S hS hm hc => Symmetry.first_representative k t S hS hm hc⟩)
  · have h := List.all_eq_true.1 pr0 x hx
    rw [Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem, List.contains_iff_mem] at h
    exact h.elim (fun h' => h'.elim (i1 x) (i2 x)) (i3 x)
  intro p hp
  interval_cases t
  · exact rootTest0 p hp
  · exact rootTest1 p hp
  · exact rootTest2 p hp
  · exact rootTest3 p hp
  · exact rootTest4 p hp
  · exact rootTest5 p hp
  · exact rootTest6 p hp
  · exact rootTest7 p hp
  · exact rootTest8 p hp
  · exact rootTest9 p hp
  · exact rootTest10 p hp
  · exact rootTest11 p hp
  · exact rootTest12 p hp

end Shape

#print axioms Shape.i0
