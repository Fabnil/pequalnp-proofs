import PEqualNP.Outside.L_meta_34776

open PEqualNP.Outside.L_meta_34776.L_meta_10648_aux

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
  ⟨data.getD i.val i.val % 644, Nat.mod_lt _ (by decide)⟩

def swap02Data : List ℕ :=
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 11, 12, 9, 10, 14, 13, 15, 16, 18, 17, 19, 20, 21,
   22, 24, 23, 25, 27, 26, 28, 29, 31, 30, 32, 33, 34, 49, 50, 48, 52, 51, 53, 54, 55, 57,
   56, 58, 59, 47, 37, 35, 36, 39, 38, 40, 41, 42, 44, 43, 45, 46, 60, 61, 63, 62, 65, 64,
   66, 67, 68, 70, 69, 71, 72, 73, 75, 74, 76, 78, 77, 79, 80, 81, 83, 82, 84, 85, 86, 114,
   115, 113, 117, 116, 118, 119, 121, 120, 122, 123, 124, 99, 100, 102, 101, 104, 103, 105, 106, 108, 107, 109,
   110, 111, 112, 89, 87, 88, 91, 90, 92, 93, 95, 94, 96, 97, 98, 125, 127, 126, 128, 130, 129, 131,
   132, 134, 133, 135, 136, 137, 138, 140, 139, 142, 141, 143, 144, 145, 147, 146, 148, 149, 150, 151, 169, 170,
   171, 172, 174, 175, 173, 176, 177, 178, 181, 180, 182, 179, 183, 184, 168, 152, 153, 154, 155, 158, 156, 157,
   159, 160, 161, 165, 163, 162, 164, 166, 167, 185, 203, 204, 206, 205, 208, 207, 209, 210, 211, 212, 215, 214,
   213, 216, 217, 218, 202, 186, 187, 189, 188, 191, 190, 192, 193, 194, 195, 198, 197, 196, 199, 200, 201, 219,
   220, 221, 224, 225, 222, 223, 226, 227, 228, 229, 232, 231, 230, 233, 234, 235, 236, 237, 238, 240, 239, 243,
   242, 241, 244, 245, 246, 249, 248, 247, 250, 251, 252, 253, 271, 272, 274, 273, 275, 277, 276, 278, 279, 280,
   283, 282, 281, 284, 285, 286, 270, 254, 255, 257, 256, 258, 260, 259, 261, 262, 263, 266, 265, 264, 267, 268,
   269, 287, 288, 289, 291, 290, 292, 293, 296, 295, 294, 297, 300, 299, 298, 301, 302, 303, 304, 305, 306, 308,
   307, 309, 310, 313, 312, 311, 314, 315, 318, 317, 316, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329,
   330, 333, 334, 331, 332, 336, 335, 337, 338, 340, 339, 341, 342, 343, 344, 346, 345, 347, 349, 348, 350, 351,
   353, 352, 354, 355, 356, 371, 372, 370, 374, 373, 375, 376, 377, 379, 378, 380, 381, 369, 359, 357, 358, 361,
   360, 362, 363, 364, 366, 365, 367, 368, 382, 383, 385, 384, 387, 386, 388, 389, 390, 392, 391, 393, 394, 395,
   397, 396, 398, 400, 399, 401, 402, 403, 405, 404, 406, 407, 408, 436, 437, 435, 439, 438, 440, 441, 443, 442,
   444, 445, 446, 421, 422, 424, 423, 426, 425, 427, 428, 430, 429, 431, 432, 433, 434, 411, 409, 410, 413, 412,
   414, 415, 417, 416, 418, 419, 420, 447, 449, 448, 450, 452, 451, 453, 454, 456, 455, 457, 458, 459, 460, 462,
   461, 464, 463, 465, 466, 467, 469, 468, 470, 471, 472, 473, 491, 492, 493, 494, 496, 497, 495, 498, 499, 500,
   503, 502, 504, 501, 505, 506, 490, 474, 475, 476, 477, 480, 478, 479, 481, 482, 483, 487, 485, 484, 486, 488,
   489, 507, 525, 526, 528, 527, 530, 529, 531, 532, 533, 534, 537, 536, 535, 538, 539, 540, 524, 508, 509, 511,
   510, 513, 512, 514, 515, 516, 517, 520, 519, 518, 521, 522, 523, 541, 542, 543, 546, 547, 544, 545, 548, 549,
   550, 551, 554, 553, 552, 555, 556, 557, 558, 559, 560, 562, 561, 565, 564, 563, 566, 567, 568, 571, 570, 569,
   572, 573, 574, 575, 593, 594, 596, 595, 597, 599, 598, 600, 601, 602, 605, 604, 603, 606, 607, 608, 592, 576,
   577, 579, 578, 580, 582, 581, 583, 584, 585, 588, 587, 586, 589, 590, 591, 609, 610, 611, 613, 612, 614, 615,
   618, 617, 616, 619, 622, 621, 620, 623, 624, 625, 626, 627, 628, 630, 629, 631, 632, 635, 634, 633, 636, 637,
   640, 639, 638, 641, 642, 643]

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
  [0, 5, 2, 3, 4, 1, 6, 7, 8, 53, 54, 49, 50, 55, 52, 48, 51, 58, 57, 56, 59, 21,
   22, 28, 24, 25, 29, 27, 23, 26, 32, 31, 30, 33, 34, 40, 41, 37, 42, 39, 35, 36, 38, 45,
   44, 43, 46, 47, 15, 11, 12, 16, 14, 9, 10, 13, 19, 18, 17, 20, 60, 61, 66, 63, 67, 65,
   62, 64, 68, 71, 70, 69, 72, 73, 79, 75, 76, 80, 78, 74, 77, 81, 84, 83, 82, 85, 86, 143,
   144, 140, 145, 142, 139, 141, 148, 147, 146, 149, 150, 99, 100, 105, 102, 106, 104, 101, 103, 109, 108, 107,
   110, 111, 112, 118, 114, 115, 119, 117, 113, 116, 122, 121, 120, 123, 124, 125, 131, 127, 128, 132, 130, 126,
   129, 135, 134, 133, 136, 137, 138, 92, 89, 93, 91, 87, 88, 90, 96, 95, 94, 97, 98, 151, 224, 225,
   221, 226, 222, 223, 220, 227, 229, 228, 234, 231, 235, 232, 233, 230, 168, 174, 175, 171, 172, 173, 169, 170,
   176, 177, 178, 184, 180, 181, 182, 183, 179, 185, 240, 238, 242, 243, 239, 237, 241, 244, 245, 246, 251, 248,
   249, 250, 252, 247, 202, 208, 204, 209, 206, 207, 203, 205, 210, 211, 212, 218, 214, 215, 216, 217, 213, 219,
   158, 154, 156, 157, 152, 153, 155, 159, 161, 160, 167, 163, 165, 166, 162, 164, 236, 191, 187, 190, 186, 192,
   188, 189, 193, 194, 195, 201, 197, 198, 199, 196, 200, 253, 291, 289, 290, 288, 292, 295, 296, 293, 297, 294,
   302, 299, 300, 301, 298, 303, 270, 274, 272, 273, 271, 275, 280, 277, 278, 279, 276, 285, 282, 283, 284, 281,
   286, 287, 257, 255, 256, 254, 258, 261, 263, 259, 260, 262, 268, 265, 266, 267, 264, 269, 304, 308, 306, 307,
   305, 309, 310, 315, 312, 313, 314, 311, 320, 317, 318, 319, 316, 321, 322, 323, 324, 325, 326, 327, 328, 329,
   330, 375, 376, 371, 372, 377, 374, 370, 373, 380, 379, 378, 381, 343, 344, 350, 346, 347, 351, 349, 345, 348,
   354, 353, 352, 355, 356, 362, 363, 359, 364, 361, 357, 358, 360, 367, 366, 365, 368, 369, 337, 333, 334, 338,
   336, 331, 332, 335, 341, 340, 339, 342, 382, 383, 388, 385, 389, 387, 384, 386, 390, 393, 392, 391, 394, 395,
   401, 397, 398, 402, 400, 396, 399, 403, 406, 405, 404, 407, 408, 465, 466, 462, 467, 464, 461, 463, 470, 469,
   468, 471, 472, 421, 422, 427, 424, 428, 426, 423, 425, 431, 430, 429, 432, 433, 434, 440, 436, 437, 441, 439,
   435, 438, 444, 443, 442, 445, 446, 447, 453, 449, 450, 454, 452, 448, 451, 457, 456, 455, 458, 459, 460, 414,
   411, 415, 413, 409, 410, 412, 418, 417, 416, 419, 420, 473, 546, 547, 543, 548, 544, 545, 542, 549, 551, 550,
   556, 553, 557, 554, 555, 552, 490, 496, 497, 493, 494, 495, 491, 492, 498, 499, 500, 506, 502, 503, 504, 505,
   501, 507, 562, 560, 564, 565, 561, 559, 563, 566, 567, 568, 573, 570, 571, 572, 574, 569, 524, 530, 526, 531,
   528, 529, 525, 527, 532, 533, 534, 540, 536, 537, 538, 539, 535, 541, 480, 476, 478, 479, 474, 475, 477, 481,
   483, 482, 489, 485, 487, 488, 484, 486, 558, 513, 509, 512, 508, 514, 510, 511, 515, 516, 517, 523, 519, 520,
   521, 518, 522, 575, 613, 611, 612, 610, 614, 617, 618, 615, 619, 616, 624, 621, 622, 623, 620, 625, 592, 596,
   594, 595, 593, 597, 602, 599, 600, 601, 598, 607, 604, 605, 606, 603, 608, 609, 579, 577, 578, 576, 580, 583,
   585, 581, 582, 584, 590, 587, 588, 589, 586, 591, 626, 630, 628, 629, 627, 631, 632, 637, 634, 635, 636, 633,
   642, 639, 640, 641, 638, 643]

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
  [0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 13, 11, 14, 10, 12, 16, 15, 17, 18, 19, 20, 21,
   25, 26, 27, 22, 23, 24, 29, 28, 30, 31, 32, 33, 34, 35, 38, 39, 36, 37, 40, 42, 41, 43,
   44, 45, 46, 47, 51, 49, 52, 48, 50, 53, 55, 54, 56, 57, 58, 59, 60, 76, 77, 78, 74, 75,
   80, 79, 81, 82, 83, 84, 85, 73, 64, 65, 61, 62, 63, 67, 66, 68, 69, 70, 71, 72, 86, 87,
   90, 91, 88, 89, 93, 92, 94, 95, 96, 97, 98, 99, 128, 129, 130, 126, 127, 132, 131, 133, 134, 135,
   136, 137, 112, 116, 114, 117, 113, 115, 119, 118, 120, 121, 122, 123, 124, 125, 103, 104, 100, 101, 102, 106,
   105, 107, 108, 109, 110, 111, 138, 141, 142, 139, 140, 143, 145, 144, 146, 147, 148, 149, 150, 151, 186, 189,
   187, 188, 190, 192, 191, 194, 195, 193, 196, 199, 200, 198, 197, 201, 168, 203, 205, 204, 206, 207, 208, 209,
   211, 212, 210, 213, 216, 215, 217, 214, 218, 185, 152, 154, 155, 153, 156, 158, 157, 161, 159, 160, 162, 166,
   165, 163, 164, 167, 202, 169, 171, 170, 172, 173, 174, 175, 178, 176, 177, 179, 183, 181, 180, 182, 184, 219,
   237, 238, 239, 241, 240, 243, 242, 245, 244, 246, 247, 250, 249, 248, 251, 252, 236, 220, 221, 222, 224, 223,
   226, 225, 228, 227, 229, 230, 233, 232, 231, 234, 235, 253, 254, 255, 256, 257, 261, 262, 260, 258, 259, 263,
   264, 267, 266, 265, 268, 269, 270, 271, 272, 273, 274, 278, 276, 279, 275, 277, 280, 281, 284, 283, 282, 285,
   286, 287, 288, 289, 290, 291, 293, 292, 294, 297, 296, 295, 298, 301, 300, 299, 302, 303, 304, 305, 306, 307,
   308, 310, 309, 311, 314, 313, 312, 315, 316, 319, 318, 317, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329,
   330, 331, 335, 333, 336, 332, 334, 338, 337, 339, 340, 341, 342, 343, 347, 348, 349, 344, 345, 346, 351, 350,
   352, 353, 354, 355, 356, 357, 360, 361, 358, 359, 362, 364, 363, 365, 366, 367, 368, 369, 373, 371, 374, 370,
   372, 375, 377, 376, 378, 379, 380, 381, 382, 398, 399, 400, 396, 397, 402, 401, 403, 404, 405, 406, 407, 395,
   386, 387, 383, 384, 385, 389, 388, 390, 391, 392, 393, 394, 408, 409, 412, 413, 410, 411, 415, 414, 416, 417,
   418, 419, 420, 421, 450, 451, 452, 448, 449, 454, 453, 455, 456, 457, 458, 459, 434, 438, 436, 439, 435, 437,
   441, 440, 442, 443, 444, 445, 446, 447, 425, 426, 422, 423, 424, 428, 427, 429, 430, 431, 432, 433, 460, 463,
   464, 461, 462, 465, 467, 466, 468, 469, 470, 471, 472, 473, 508, 511, 509, 510, 512, 514, 513, 516, 517, 515,
   518, 521, 522, 520, 519, 523, 490, 525, 527, 526, 528, 529, 530, 531, 533, 534, 532, 535, 538, 537, 539, 536,
   540, 507, 474, 476, 477, 475, 478, 480, 479, 483, 481, 482, 484, 488, 487, 485, 486, 489, 524, 491, 493, 492,
   494, 495, 496, 497, 500, 498, 499, 501, 505, 503, 502, 504, 506, 541, 559, 560, 561, 563, 562, 565, 564, 567,
   566, 568, 569, 572, 571, 570, 573, 574, 558, 542, 543, 544, 546, 545, 548, 547, 550, 549, 551, 552, 555, 554,
   553, 556, 557, 575, 576, 577, 578, 579, 583, 584, 582, 580, 581, 585, 586, 589, 588, 587, 590, 591, 592, 593,
   594, 595, 596, 600, 598, 601, 597, 599, 602, 603, 606, 605, 604, 607, 608, 609, 610, 611, 612, 613, 615, 614,
   616, 619, 618, 617, 620, 623, 622, 621, 624, 625, 626, 627, 628, 629, 630, 632, 631, 633, 636, 635, 634, 637,
   638, 641, 640, 639, 642, 643]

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

def pairMask : ℕ := [60, 150, 38, 58, 194, 32, 52, 30].foldr (fun i m => 2^i + m) 0

def notMask : ℕ := [140, 134, 112, 132].foldr (fun i m => 2^i + m) 0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem binary_covered : ∀ i j : Fin 7, i ≠ j →
    (actions.any fun a => hb pairMask (rawWire (a.2 i) + rawWire (a.2 j))) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem unary_covered : ∀ i : Fin 7,
    (actions.any fun a => hb notMask (rawWire (a.2 i))) = true := by decide +kernel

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
    ∃ act : Action, Valid act ∧ hb pairMask (move act.1 a + move act.1 b) = true := by
  obtain ⟨i, rfl⟩ := raw_exists ha
  obtain ⟨j, rfl⟩ := raw_exists hb'
  have ij : i ≠ j := fun e => ne (congrArg rawWire e)
  obtain ⟨act, mem, pair⟩ := List.any_eq_true.mp (binary_covered i j ij)
  have valid := actions_valid act mem
  exact ⟨act, valid, by simpa only [valid.2.2] using pair⟩

theorem choose_unary {a : ℕ} (ha : a ∈ WZ 0) :
    ∃ act : Action, Valid act ∧ hb notMask (move act.1 a) = true := by
  obtain ⟨i, rfl⟩ := raw_exists ha
  obtain ⟨act, mem, single⟩ := List.any_eq_true.mp (unary_covered i)
  have valid := actions_valid act mem
  exact ⟨act, valid, by simpa only [valid.2.2] using single⟩

theorem first_representative (k t : ℕ) (S : Finset ℕ) (sources : (S : Set ℕ) ⊆ WZ 0)
    (hm : Min (mz 0) (tz 0) k t S) (hc : 2 ≤ S.card) :
    ∃ S' : Finset ℕ, (S' : Set ℕ) ⊆ WZ 0 ∧ Min (mz 0) (tz 0) k t S' ∧
      FM (mz 0) (tz 0) k t S' (KP [(pairMask, notMask)]) (KN [(pairMask, notMask)]) := by
  rcases first_move k t S hm hc with
    ⟨k0, d, a, b, S1, eq, step, tail⟩ |
    ⟨k0, t0, a, d, c, S1, S2, keq, teq, un, bi, tail⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, keq, teq, un, ne, un', bi, tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_binary (sources step.sub.1) (sources step.sub.2.1) step.1
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inl ?_⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, d, move act.1 a, move act.1 b, moveSet act.1 S1, eq,
        ⟨(pairMask, notMask), by simp, allowed⟩, bi_move act.1 step,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_unary (sources un.sub.1)
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inr (Or.inl ?_)⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, t0, move act.1 a, d, move act.1 c, moveSet act.1 S1, moveSet act.1 S2,
        keq, teq, ⟨(pairMask, notMask), by simp, allowed⟩,
        by simpa only [h.1] using un_move act.1 un,
        by simpa only [move_xor, h.1] using bi_move act.1 bi,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩
  · obtain ⟨act, h, allowed⟩ := choose_unary (sources un.sub.1)
    refine ⟨moveSet act.1 S, source_move h sources, ?_, Or.inr (Or.inr ?_)⟩
    · simpa only [h.1, h.2.1] using min_move act.1 hm
    · exact ⟨k0, t0, move act.1 a, move act.1 a', d, moveSet act.1 S1, moveSet act.1 S2, moveSet act.1 S3,
        keq, teq, ⟨(pairMask, notMask), by simp, allowed⟩,
        by simpa only [h.1] using un_move act.1 un,
        by simpa only [move_xor, h.1] using (move act.1).injective.ne ne,
        by simpa only [h.1] using un_move act.1 un',
        by simpa only [move_xor, h.1] using bi_move act.1 bi,
        by simpa only [h.1, h.2.1] using live_move act.1 tail⟩

end Symmetry

#print axioms Symmetry.first_representative
