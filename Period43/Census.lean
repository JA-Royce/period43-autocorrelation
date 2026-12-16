import Period43.Symmetry
namespace Period43

def weight (i : J) (b : Bool) : Int :=
   (if b then (-1:Int) else 1) * ((26:Int)^i.val % 211)
def score (w : Nat) : Int := tot fun i : J => weight i (w.testBit i.val)
def Pass (w : Nat) : Prop := score w % 211 = 0
instance (w : Nat) : Decidable (Pass w) := by unfold Pass;infer_instance

private theorem cancel26 (x y : Int) (h : (26*x)%211=y%211) : x%211=0 ↔ y%211=0 := by
  have aux : ∀ z : Fin 211, (26*z.val)%211=0 ↔ z.val=0 := by native_decide
  have a := aux ⟨(x%211).toNat, by omega⟩
  rw [←h, Int.mul_emod]
  change (26 * (x%211).toNat)%211=0 ↔ (x%211).toNat=0 at a
  change x%211=0 ↔ 26 * (x%211)%211=0
  omega

theorem step_score {w : Nat} (hw : w < bound) : Pass (rot w) ↔ Pass w := by
  have a : ∀ i b, (26 * weight i b) % 211 = weight (next i) (tw i b) % 211 :=
    by native_decide
  have b (i : J) : (26 * weight i ((rot w).testBit i.val)) % 211 =
      weight (next i) (w.testBit (next i).val) % 211 := by
    rw [a,bitrot _ hw]
  have lift {f g : J → Int} (h : ∀ i, f i % 211 = g i % 211) :
      tot f % 211 = tot g % 211 := by
    unfold tot;induction List.finRange 21 with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [Int.add_emod, h, ih, ←Int.add_emod]
  have perm : ((List.finRange 21).map next).Perm (List.finRange 21) := by native_decide
  have same (f : J → Int) : tot (fun i => f (next i)) = tot f := by
    have aux {l m : List J} (e : l.Perm m) : (l.map f).sum = (m.map f).sum := by
      induction e with
      | nil => rfl
      | cons a _ ih => simp [ih]
      | swap => simp only [List.map_cons,List.sum_cons]; omega
      | trans _ _ ih ij => exact ih.trans ij
    simpa only [List.map_map, Function.comp_def] using aux perm
  have e := lift b
  rw [sum_mul,same (fun i => weight i (w.testBit i.val))] at e
  exact cancel26 _ _ e

def minimalFrom (w : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | t, n+1 => decide (w ≤ t) && minimalFrom w (rot t) n

def minimal (w : Nat) := minimalFrom w (rot w) 42

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem from_all {f : Nat → Bool} {n} (h : allBelow f n = true)
    (w : Nat) (hw : w < n) : f w = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : w=n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def digit (c : UInt8) : Nat :=
  if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

def getByte (b : ByteArray) (i : Nat) : Nat :=
   16 * digit (b[i]?.getD 0) + digit (b[i+1]?.getD 0)

def maskAt (b : ByteArray) (r : Nat) : Nat :=
   let p := 93*r
   65536 * getByte b p + 256 * getByte b (p+2) + getByte b (p+4)

def seek (b : ByteArray) (w : Nat) : Nat → Nat → Nat → Nat
  | i, _, 0 => i
  | i, j, n+1 =>
    let m := (i+j)/2
    if maskAt b m < w then seek b w (m+1) j n else seek b w i m n

-- The index is just a hint. Neither sorting nor even parsing correctness is assumed.
def row (b : ByteArray) (w : Nat) : Array Int :=
  let pos := 93 * seek b w 0 49940 17 + 6
  Array.ofFn (fun i : I => (getByte b (pos+2*i.val) : Int) - 128)

def readRow (v : Array Int) : Seq := fun i => v.getD i.val 0
def witness (b : ByteArray) (w : Nat) : Seq := readRow (row b w)

def Accept (w : Nat) (y : Seq) : Prop :=
  Has y w ∧
    if Pass w then Solution y ∧ strong y ∧ 7 ≤ outside y
    else dot y y + 22 * (tot y * tot y) < 947 * tot y
instance (w : Nat) (y : Seq) : Decidable (Accept w y) := by
  unfold Accept; split <;> infer_instance

-- Keep evaluation of the array outside the inner Fourier sum.
@[noinline] def checkRow (w : Nat) (r : Array Int) := decide (Accept w (readRow r))

def checkOne (b : ByteArray) (w : Nat) : Bool :=
  if minimal w then checkRow w (row b w) else true

def bytes : ByteArray := (include_str "../certificates/lean-witnesses.hex").toUTF8

def tally (p : Nat → Bool) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => tally p n (if p n then a+1 else a)
def count (p : Nat → Bool) := tally p bound 0

def low (a : Nat) := tot fun i : J => if i.val < 10 then weight i (a.testBit i.val) else 0
def high (b : Nat) := tot fun i : J => if i.val < 10 then 0 else weight i (b.testBit (i.val-10))
def lows := (Array.range 1024).map low
def highs := (Array.range 2048).map high
def fast (w : Nat) : Bool :=
  decide ((lows.getD (w%1024) 0 + highs.getD (w/1024) 0)%211 = 0)

theorem fast_correct {w : Nat} (h : w < bound) : fast w = true ↔ Pass w := by
  have a : ∀ i : Fin 1024, lows.getD i.val 0 = low i.val := by native_decide
  have b : ∀ i : Fin 2048, highs.getD i.val 0 = high i.val := by native_decide
  unfold bound at h
  have l : lows.getD (w%1024) 0 = low (w%1024) := a ⟨_,by omega⟩
  have u : highs.getD (w/1024) 0 = high (w/1024) := b ⟨_,by omega⟩
  have eq : low (w%1024) + high (w/1024) = score w := by
    unfold low high score;rw [←sum_add];apply sum_congr;intro i
    split
    next e =>
      have m := Nat.testBit_mod_two_pow w 10 i.val
      have m' : (w%1024).testBit i.val = w.testBit i.val := by simpa [e] using m
      rw [m',Int.add_zero]
    next e =>
      have m : (w/1024).testBit (i.val-10) = w.testBit (i.val-10+10) :=
        Nat.testBit_div_two_pow (n:=10) w _
      rw [m,Nat.sub_add_cancel (by omega),Int.zero_add]
  unfold fast Pass
  rw [l,u,eq,decide_eq_true_eq]

end Period43
