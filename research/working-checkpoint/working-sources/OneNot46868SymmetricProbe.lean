import Init

notation "ℕ" => Nat
namespace RuntimeProbe
universe u v

def listRec {α : Type u} {motive : List α → Sort v} (nil : motive [])
    (cons : ∀ head tail, motive tail → motive (head :: tail)) :
    (items : List α) → motive items
  | [] => nil
  | head :: tail => cons head tail (listRec nil cons tail)
def bigNat_0 : Nat := 0xfffdfffb7ffedbffebfff6dfff5bffebffeafff7ffbff557ff55ffd7ff57ff57ff5ffd5ffdffd5ffd7ff7ff0000000000000000
def bigNat_1 : Nat := 0x400aa800aa002800a800a800a002a002002a0028008000000000000000000
def bigNat_2 : Nat := 0x100020004800124001400092000a4001400150008000000000000000000000000000000000000000000000000000000000000000
def bigNat_3 : Nat := 0x1ffe0000040000400010004000400040010001001000100040040000000000000000225c44b9092e4832e8297241374825e825ea09704b800110004400100057ff100040015ffc0015ffd7ff7ffaaaaaaaaaaaaaaaa
def bigNat_4 : Nat := 0x7ffc000003ffe07ffc7ffc40000000b8000b8002e00b82138013804e0856056085a217017800000000000000005da4bb4a36d291ed21d6948ee911db21daa27693b4800447ff11ffc7ff100047ff1ffc4001ffc40010007ffcccccccccccccccc
def bigNat_5 : Nat := 0x3fff0fffc300007ffe18000300007ffd00000003480a548299207488648a6881b221a21aa21a22698690000000000000000084a9c9505a541a45425aa0d24a1a4a424ac892a4953ff05000140007ff400050001ffd0001ffd00017ff000f0f0f0f0f0f0f0f0
def bigNat_6 : Nat := 0x1fff80000fffd800007ffec000037ffd00000000000550a09502ad42a500a50aad0aa402a42ac2aac0aa0aa00000000000000000e93112605c98c289829cc6148c1a938a9300a4c5263ff5000015ffd000000057ff40000001ffd5ffc000000ff00ff00ff00ff00
def bigNat_7 : Nat := 0x1fffbfff60000000007ffedbffe8000000000000000660aae6083180c600c60ace0b382b3833003300cc0cc00000000000000000f1c1e38360e0030e031f06d8f0431c031c00c706383ff557ff40000000000057ff5ffd5ffc0000000000000ffff0000ffff0000
def bigNat_8 : Nat := 0x1fffbfff6fffdb7ffd0000000000000000000000000780aaf80abe02f80af800f003c003c03c003c00f00f000000000000000000fe01fc037f00dbf00be0001f0003e003e000f807c03ff557ff55ffd7ff57ff0000000000000000000000000ffffffff00000000
def bigNat_9 : Nat := 0x0
def bigNat_10 : Nat := 0x0
def bigNat_11 : Nat := 0xfffdfffb7ffedbffebfff6dfff5bffebffeafff7ffbff557ff55ffd7ff57ff57ff5ffd5ffdffd5ffd7ff7fffeeeeeeaeeeaeaa8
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
def NN : Nat := 413
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) ((bif d then l else (Nat.land s l)))
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  listRec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  listRec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := ((bif (Nat.beq (Nat.land (Nat.land f e) HX) 0) then (false) else (((bif (Nat.beq (Nat.land (Nat.land f e) HY) 0) then (false) else (true))))))
def hits (f : Nat) (m : List Nat) : Bool := (listRec (motive := fun _ => Bool) (false) (fun e _ ih => ((bif (hit f e) then (true) else (ih)))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  listRec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => ((bif (hits (flag d l o w) m) then (true) else (ih (flag d l o w :: m))))) v
def app (x y : List Nat) : List Nat := listRec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  listRec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => (bif (hits f c.a) then ((bif (hits f c.b) then true else (ih (app c.b S) (app c.a O) R))) else ((bif (hits f c.b) then (ih (app c.a S) (app c.b O) R) else (ih S O (c :: R)))))) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  listRec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := listRec (motive := fun _ => Bool) false (fun f t ih => (bif (hits f t) then true else ih)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  listRec (motive := fun _ => List Nat) [] (fun e t ih => (bif (hit f e) then t else (e :: ih))) m
def star (m : List Nat) : Bool := listRec (motive := fun _ => Bool) true (fun f t ih => (bif (hits f t) then ((bif (anyE t) then ((bif (hits f (rmF f t)) then false else ((bif (anyE (rmF f t)) then false else true)))) else true)) else ih)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  listRec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  listRec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  listRec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => (bif (Nat.beq w.s x) then (ih h) else ((bif (Nat.beq w.s y) then (ih h) else (ih (fun r => h (w :: r))))))) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  listRec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => (bif (Nat.ble w.s o.s) then ((bif (Nat.beq o.s w.s) then false else (h (o :: w :: t)))) else (ih (fun r => h (w :: r))))) v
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
def scan (p : X → Bool) (xs : List X) : Bool := (listRec (motive := fun _ => Bool) (false) (fun c _ jh => ((bif (p c) then (true) else (jh)))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (listRec (motive := fun _ => Bool) (false) (fun a r ih => ((bif (scan (h a) r) then (true) else (ih)))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => ((bif (Nat.beq a.s q) then (scan (fun c => ((bif (Nat.beq c.s q) then (false) else (h a c)))) xs) else (false)))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => ((bif (Nat.beq a.s q) then (scan (fun c => ((bif (Nat.beq c.s q') then (h a c) else (false)))) xs) else (false)))) xs
def fr (xs : List X) : List X := listRec (motive := fun _ => List X) [] (fun a _ ih => (bif (Nat.beq a.w.r 0) then (a :: ih) else ih)) xs
def fs (xs : List X) : List X := listRec (motive := fun _ => List X) [] (fun a _ ih => (bif (Nat.beq a.w.r 0) then ih else (a :: ih))) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  (bif (pairs h (fr xs)) then true else (scan (fun a => scan (h a) (fs xs)) (fr xs)))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (listRec (motive := fun _ => Bool) (false) (fun a _ ih => ((bif (((bif (Nat.beq (Nat.succ a.s) q) then (false) else ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => ((bif (((bif (Nat.ble n e) then (child (f s) g (rm a.s a.s v) z) else (false)))) then (true) else (((bif (Nat.ble (Nat.succ n) e) then (child (f s) g (fun h => h v) (Nat.sub z a.c)) else (false))))))))))))))) then (true) else (ih)))) (r))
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
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_11
def kz (Z : ℕ) : ℕ := (List.range 6).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
def pL (L : List ℕ) : ℕ := listRec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
def addS (o : W) (v : List W) : List W := listRec (motive := fun _ => List W) [o]
  (fun w t ih => (bif (Nat.ble w.s o.s) then ((bif (Nat.beq o.s w.s) then (w :: t) else (o :: w :: t))) else (w :: ih))) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := listRec (motive := fun _ => List W) []
  (fun w _ ih => (bif (Nat.beq (Nat.land w m) 0) then ih else ((bif (Nat.beq (Nat.land w m) m) then ih else (addS (mkW P (Nat.land w m)) ih))))) L
def frc (v : List W) : (List W → Bool) → Bool := listRec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := listRec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => (bif (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r)) then true else ((bif (Nat.beq (Nat.lor c (cov d l t)) l) then (ih c h) else false)))) v
def sumc (v : List W) : ℕ := listRec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  listRec (motive := fun _ => Bool) false (fun a r ih => (bif (scan (fun x => (bif (hb H (Nat.add a.s x.s)) then (h a x) else false)) r) then true else ih)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  (bif (Nat.ble v.length 1) then true else (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    (bif (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))) then true else ((bif (Nat.beq ph 1) then (mv (look l m g K) l m g k t z v y) else false))))))
def hasP (p : ℕ) (v : List W) : Bool := (bif (Nat.beq p 0) then true else (listRec (motive := fun _ => Bool) false (fun w _ ih => (bif (Nat.beq w.s p) then true else ih)) v))
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  (bif (hasP p v) then ((bif (Nat.ble v.length (Nat.sub (Nat.succ K) t)) then (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v))) else false)) else false)
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
def FF : ℕ := 2 ^ MM - 1
def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 2)))
def rt3 : List (ℕ × ℕ) := [(13, 2), (14, 2), (21, 2), (22, 2), (25, 2), (26, 2), (28, 2), (37, 2), (38, 2), (41, 2), (42, 2), (44, 2), (49, 2), (50, 2), (52, 2), (56, 2)]
def rt2 : List (ℕ × ℕ) := [(3, 3), (5, 5), (6, 3), (9, 5), (10, 3), (12, 6), (17, 5), (18, 3), (20, 6), (24, 6), (33, 5), (34, 3), (36, 6), (40, 6), (48, 6)]
def rt1 : List (ℕ × ℕ) := [(1, 9), (2, 8), (4, 9), (8, 9), (16, 9), (32, 9)]
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3

end RuntimeProbe

open RuntimeProbe in
def main : IO Unit := do
  let stdout ← IO.getStdout
  let report := fun (line : String) => do
    stdout.putStrLn line
    stdout.flush
  report s!"First pair 0,1: {chk [] rt 0 12 1 0x100000000 0}"
  report s!"First pair 0,2: {chk [] rt 0 12 1 0x10000000000000000000000000000000000000000000000000 0}"
  report s!"First pair 1,2: {chk [] rt 0 12 1 0x40000000000000000000000000 0}"
  report s!"First pair 2,3: {chk [] rt 0 12 1 0x400 0}"
  report s!"First NOT: {chk [] rt 0 12 1 0 1}"
