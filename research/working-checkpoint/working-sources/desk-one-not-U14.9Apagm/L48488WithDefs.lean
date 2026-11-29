import PEqualNP.Defs
namespace RuntimeProbe
def bigNat_0 : Nat := 0x3fffbfff7ffefffefffdfffbfffbffeaddfffb6efffdb75ffefff7ffbbbbffedbffedafffefffedfffeffff7fffafffefffebfffbfffbfff0000000000000000
def bigNat_1 : Nat := 0x444400124001250001000120001000080005000100014000400040000000000000000000
def bigNat_2 : Nat := 0x4000400080010001000200040004001522000491000248a001000800000000000000000000000000000000000000000000000000000000000000000000000000
def bigNat_3 : Nat := 0x7fff00000001fffc0000600000070000038fff7ff800000c246242462409260926012060903048b8091609160243824382430000000000000000099f8b3f167eb67e1cfc39fa79f8e7eac463f92e31fc97467e33f19f8038000d8000dafffefffe0000000007fffafffefffebfffbfffbfffaaaaaaaaaaaaaaaa
def bigNat_4 : Nat := 0x3fff00000000fffc0001fff100fffc307ffe1820007ff80000c04ba084ba09129a12da6255212bd0954912ca12ea44b884bc84bd000000000000000016a5954b7a965a96652dea59aa5ba96249b55862da6c315a96d4b6a58383ffe1bffe1a0000fffec0000ffff000020000fffe80003fffbfffcccccccccccccccc
def bigNat_5 : Nat := 0x1fff800000007ffe00000001fff400fffd807ffec02fff0000000c0093c4093c4124dc249c6497c24aa1255124ec24cc493d0939093e0000000000000000274abe952d2a6d2afa54d4a9d4abd2a891d9ab04ecb5825d2ae9574ab803ffec3ffec2fffe0000dfffe000000002fffe0000bfff80003ffff0f0f0f0f0f0f0f0
def bigNat_6 : Nat := 0x1fffc000000000007ffefffdfffc00000e0000007ffedb800000000015551c8011c86c4708470828e98474c23a604708470851ce11ce11c800000000000000003a7324e649cc89ccb3996732e7311cc01c9e32484f39b709cc4e62733bb800003ffed800000000dfffeffff7fff800000000bfffbfff8000ff00ff00ff00ff00
def bigNat_7 : Nat := 0x1fffdfffbfff7fff00000000000000000efffdb700000000000000001999e106de1000781078104f0e078703c381787078701e101e101e1000000000000000003c7c38f871f0f1f0c3e187c307c21f001d1fc36e8fc12411f08f847c3bbbffed80000000000000dfffeffff7fffafffefffe000000000000ffff0000ffff0000
def bigNat_8 : Nat := 0x1fffdfffbfff7fff7ffefffdfffdfff56000000000000000000000001dddfe06dfe06d7fe07fe00ff007f803fc007f807f801fe01fe01fe000000000000000003f803f007e00fe00fc01f803f803e00ac1e00000f000001e00f007803bbbffedbffedafffefffe0000000000000000000000000000000000ffffffff00000000
def bigNat_9 : Nat := 0x0
def bigNat_10 : Nat := 0x0
def bigNat_11 : Nat := 0x3fffbfff7ffefffefffdfffbfffbffeaddfffb6efffdb75ffefff7ffbbbbffedbffedafffefffedfffeffff7fffafffefffebfffbfffbffffee8e8a8fea8a880
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 511
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) ((bif d then l else (Nat.land s l)))
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := ((bif (Nat.beq (Nat.land (Nat.land f e) HX) 0) then (false) else (((bif (Nat.beq (Nat.land (Nat.land f e) HY) 0) then (false) else (true))))))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => ((bif (hit f e) then (true) else (ih)))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => ((bif (hits (flag d l o w) m) then (true) else (ih (flag d l o w :: m))))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => (bif (hits f c.a) then ((bif (hits f c.b) then true else (ih (app c.b S) (app c.a O) R))) else ((bif (hits f c.b) then (ih (app c.a S) (app c.b O) R) else (ih S O (c :: R)))))) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => (bif (hits f t) then true else ih)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => (bif (hit f e) then t else (e :: ih))) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => (bif (hits f t) then ((bif (anyE t) then ((bif (hits f (rmF f t)) then false else ((bif (anyE (rmF f t)) then false else true)))) else true)) else ih)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => (bif (Nat.beq w.s x) then (ih h) else ((bif (Nat.beq w.s y) then (ih h) else (ih (fun r => h (w :: r))))))) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => (bif (Nat.ble w.s o.s) then ((bif (Nat.beq o.s w.s) then false else (h (o :: w :: t)))) else (ih (fun r => h (w :: r))))) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  (bif (Nat.beq (Nat.land z g) g) then (st z (fun z => mk (f z))) else false)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => ((bif (Nat.beq s 0) then (false) else (((bif (Nat.beq s m) then (false) else ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))))))))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  ((bif (((bif (oa) then (((bif (oc) then (c (fun h => mk (fun r => rm a c' r h)) z) else (false)))) else (false)))) then (true) else (((bif (((bif (Nat.ble (Nat.succ n) e) then (((bif (((bif (oc) then (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) else (false)))) then (true) else (((bif (oa) then (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) else (false))))))) else (false)))) then (true) else (((bif (Nat.ble (Nat.succ (Nat.succ n)) e) then (c mk (Nat.sub (Nat.sub z x) y)) else (false)))))))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  ((bif (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g) then ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) else (false)))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (bif (Nat.beq da 0) then ((bif (Nat.beq dc 0) then (h a c 0 0 s x y) else false)) else false)
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (bif (Nat.beq da 0) then (h a c 0 dc s x y) else ((bif (Nat.beq dc 0) then (h a c 1 0 s x y) else false)))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  h a.w c.w (a.u &&& c.q) (c.u &&& a.q) (a.s ||| c.s) (a.w.a &&& c.w.a) (a.w.b ||| c.w.b) ||
  h a.w c.w ((a.u &&& c.s) ^^^ a.u) ((c.u &&& a.s) ^^^ c.u) (a.s &&& c.s) (a.w.a ||| c.w.a) (a.w.b &&& c.w.b)
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => ((bif (p c) then (true) else (jh)))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => ((bif (scan (h a) r) then (true) else (ih)))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => ((bif (Nat.beq a.s q) then (scan (fun c => ((bif (Nat.beq c.s q) then (false) else (h a c)))) xs) else (false)))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => ((bif (Nat.beq a.s q) then (scan (fun c => ((bif (Nat.beq c.s q') then (h a c) else (false)))) xs) else (false)))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => (bif (Nat.beq a.w.r 0) then (a :: ih) else ih)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => (bif (Nat.beq a.w.r 0) then ih else (a :: ih))) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  (bif (pairs h (fr xs)) then true else (scan (fun a => scan (h a) (fs xs)) (fr xs)))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => ((bif (((bif (Nat.beq (Nat.succ a.s) q) then (false) else ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => ((bif (((bif (Nat.ble n e) then (child (f s) g (rm a.s a.s v) z) else (false)))) then (true) else (((bif (Nat.ble (Nat.succ n) e) then (child (f s) g (fun h => h v) (Nat.sub z a.c)) else (false))))))))))))))) then (true) else (ih)))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => (bif (Nat.ble n e) then ((bif (Nat.ble (Nat.succ n) e) then (go (pair (f2 h)) xs) else (go (pair (f1 h)) xs))) else (go (pair (f0 h)) xs)))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  (bif d then b else ((bif (Nat.beq (cov d l v) l) then b else false)))
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => (bif (Nat.beq n e) then ((bif (rect d l (wst d l v) v []) then false else (F 0))) else ((bif (Nat.beq (Nat.succ n) e) then ((bif (bip l (wst d l v) v []) then false else ((bif (flk l (wst d l v) v star) then (F 0) else (F 1))))) else (F 0))))) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => (bif (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN) then true else (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      (bif (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)) then true else (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v))))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)))) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => (bif (Nat.ble v.length 1) then true else (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)))) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => (bif (Nat.ble v.length 1) then true else (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      (bif (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS) then true else (mv (look l m g K) l m g k t z v y)))))) fuel
def rawP : List Nat := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : Nat × Nat) : Nat := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (Nat × Nat)) : List Nat := rawP ++ E.map xw
def six : List (Nat × Nat) := []
def rawG : List Nat := rawL six
def FPM : Nat := 2 ^ 64 - 1
def FULL : Nat := 2 ^ NN - 1
def TG : Nat := bigNat_11
def kz (Z : Nat) : Nat := (List.range 6).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : Nat) : Nat := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : Nat) : Nat := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : Nat) : Nat := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : Nat) : Nat := Nat.land TG (mz Z)
def pL (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
def bit01 (b : Bool) : Nat := bif b then 1 else 0
def mkW (P : List Nat) (s : Nat) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => (bif (Nat.ble w.s o.s) then ((bif (Nat.beq o.s w.s) then (w :: t) else (o :: w :: t))) else (w :: ih))) v
def avl (P : List Nat) (m : Nat) (L : List Nat) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => (bif (Nat.beq (Nat.land w m) 0) then ih else ((bif (Nat.beq (Nat.land w m) m) then ih else (addS (mkW P (Nat.land w m)) ih))))) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : Nat) (v : List W) : Nat → (List W → Bool) → Bool := List.rec (motive := fun _ => Nat → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => (bif (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r)) then true else ((bif (Nat.beq (Nat.lor c (cov d l t)) l) then (ih c h) else false)))) v
def sumc (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : Nat := 214
def hb (H x : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => (bif (scan (fun x => (bif (hb H (Nat.add a.s x.s)) then (h a x) else false)) r) then true else ih)) xs
def topC (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  (bif (Nat.ble v.length 1) then true else (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    (bif (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))) then true else ((bif (Nat.beq ph 1) then (mv (look l m g K) l m g k t z v y) else false))))))
def hasP (p : Nat) (v : List W) : Bool := (bif (Nat.beq p 0) then true else (List.rec (motive := fun _ => Bool) false (fun w _ ih => (bif (Nat.beq w.s p) then true else ih)) v))
def startv (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  (bif (hasP p v) then ((bif (Nat.ble v.length (Nat.sub (Nat.succ K) t)) then (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v))) else false)) else false)
def mFull (M : List (Nat × Nat)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
def PZ (Q : List (Nat × Nat)) : List Nat := Q.map (fun e => mz e.1)
def pOk (Z : Nat) (Q : List (Nat × Nat)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (Nat × Nat)) (Z : Nat) : Nat := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
def chk (E Q : List (Nat × Nat)) (Z K t H ph : Nat) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
def FF : Nat := 2 ^ MM - 1
def okT (E Q : List (Nat × Nat)) (Z L : Nat) (ts : List Nat) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
def okE (E Q : List (Nat × Nat)) (e : Nat × Nat) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 2)))
def rt3 : List (Nat × Nat) := [(26, 2), (28, 2), (35, 2), (37, 2), (38, 2), (42, 2), (44, 2), (50, 2), (52, 2), (56, 2)]
def rt2 : List (Nat × Nat) := [(3, 2), (5, 2), (6, 2), (9, 3), (10, 3), (12, 3), (17, 3), (18, 3), (20, 3), (24, 5), (33, 3), (34, 7), (36, 7), (40, 5), (48, 5)]
def rt1 : List (Nat × Nat) := [(1, 8), (2, 8), (4, 8), (8, 9), (16, 9), (32, 9)]
def pr (T : List (Nat × Nat)) (Z : Nat) : List (Nat × Nat) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (Nat × Nat) := rt1 ++ rt2 ++ rt3

end RuntimeProbe


open RuntimeProbe in
def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let report := fun (line : String) => do
    stdout.putStrLn line
    stdout.flush
  let budget := 13
  let groups : List (Nat × Nat) := [(0, 1), (26328072917043514235964755299757610476481098086679179590276743167, 0), (262144, 0), (16777216, 0), (70368744177664, 0), (4503599627370496, 0), (4611686018427387904, 0), (295147905179352825856, 0), (1180591620717411303424, 0), (75557863725914323419136, 0), (324518553658426726783156020576256, 0), (21267647932558653966460912964485513216, 0), (5444517870735015415413993718908291383296, 0), (5708990770823839524233143877797980545530986496, 0), (1461501637330902918203684832716283019655932542976, 0), (95780971304118053647396689196894323976171195136475136, 0)]
  match args with
  | ["projection"] =>
    let mut ok := true
    for (table, minors) in [(rt3, []), (rt2, rt3), (rt1, rt2 ++ rt3)] do
      let failures := table.filter (fun e => !(okE [] (pr minors e.1) e))
      report s!"Projection failures: {failures.toArray}"
      if !failures.isEmpty then ok := false
    return (if ok then 0 else 2)
  | ["root", p] =>
    if p != "0" && p != "1" then return 3
    let t := p.toNat?.getD 0
    let result := chk [] rt 0 budget t FF 1
    report s!"Root {t} at budget {budget}: {result}"
    return 0
  | ["hash", p, group] =>
    if p != "0" && p != "1" then return 3
    if let some g := group.toNat? then
      if let some choice := groups[g]? then
        let t := p.toNat?.getD 0
        let result := chk [] rt 0 budget t choice.1 choice.2
        report s!"Root {t}, hash group {g}: {result}"
        return 0
    return 3
  | _ =>
    report s!"Hash groups: {groups.length}"
    return 3
