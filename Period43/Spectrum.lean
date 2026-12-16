import Period43.Energy

namespace Period43

-- The only field operations needed for the certificate proof are finite tables
-- and ordinary congruences of integers. The zero frequency is handled separately.
def powers : Array (Array Int) := (Array.range 42).map fun k =>
  let u := (22 : Int) ^ ((3:Nat)^k % 43) % 947
  (Array.range 43).map fun j => u^j % 947

def chi (i : J) (b : Bool) (t : I) : Int :=
  (powers.getD (i.val + if b then 21 else 0) #[]).getD t.val 0

def hat (x : Seq) (i : J) (b : Bool) := dot x (chi i b) % 947
def Has (x : Seq) (w : Nat) : Prop := ∀ i : J, hat x i (w.testBit i.val) = 0
instance (x : Seq) (w : Nat) : Decidable (Has x w) := by unfold Has; infer_instance

def kernel (t u : I) := 1 + tot (fun i : J =>
  chi i false u * chi i true t + chi i true u * chi i false t)

theorem orth : ∀ t u : I, kernel t u % 947 = (if t=u then 43 else 0) := by native_decide
theorem character : ∀ (i : J) (b : Bool) (j t : I),
    (chi i (!b) j * chi i b (j+t)) % 947 = chi i b t % 947 := by native_decide
theorem flat : ∀ (i : J) (b : Bool), hat target i b = 0 := by native_decide

theorem sum_mod {n} {f g : Fin n → Int}
    (h : ∀ i, f i % 947 = g i % 947) : tot f % 947 = tot g % 947 := by
  unfold tot
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod, h, ih, ←Int.add_emod]

theorem sum_zero {n} {f : Fin n → Int}
    (h : ∀ i, f i % 947 = 0) : tot f % 947 = 0 := by
  unfold tot
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Int.add_emod, h, ih];rfl

theorem zero_left (a b : Int) (h : a%947=0) : a*b%947=0 := by
  rw [Int.mul_emod,h,Int.zero_mul];rfl
theorem zero_right (a b : Int) (h : b%947=0) : a*b%947=0 := by
  rw [Int.mul_comm];exact zero_left _ _ h

theorem cross_hat (y x : Seq) (i : J) (b : Bool) :
    hat (cross y x) i b = (dot y (chi i (!b)) * dot x (chi i b)) % 947 := by
  let a := chi i (!b)
  let c := chi i b
  unfold hat dot cross
  simp only [←sum_right]
  rw [sum_swap (fun t j => y j * x (j+t) * c t)]
  apply sum_mod
  intro j
  rw [←shift_sum j (fun k => x k * c k), ←sum_mul]
  apply sum_mod
  intro t
  change y j * x (j+t) * c t % 947 = (y j * a j) * (x (j+t) * c (j+t)) % 947
  have e : y j * a j * (x (j+t)*c (j+t)) = y j * x (j+t) * (a j * c (j+t)) := by grind
  rw [e, Int.mul_emod, Int.mul_emod (y j*x (j+t)) (a j*c (j+t)), character]

theorem no_divisors (a b : Int) (h : (a*b)%947=0) : a%947=0 ∨ b%947=0 := by
  have test : ∀ x y : Fin 947, (x.val*y.val)%947=0 → x.val=0 ∨ y.val=0 := by native_decide
  let x : Fin 947 := ⟨(a%947).toNat,by omega⟩
  let y : Fin 947 := ⟨(b%947).toNat,by omega⟩
  have hx : (x.val : Int) = a%947 := by dsimp [x];omega
  have hy : (y.val : Int) = b%947 := by dsimp [y];omega
  rw [Int.mul_emod, ←hx, ←hy, ←Int.natCast_mul] at h
  have r := test x y (by omega)
  omega

theorem vanishes {x : Seq} (s : Solution x) (i : J) :
    hat x i true = 0 ∨ hat x i false = 0 := by
  have e : hat (cross x x) i false = 0 := by rw [funext s.2]; exact flat _ _
  rw [cross_hat] at e
  exact no_divisors _ _ e

def encode (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * encode (fun j => f (j+1)) n + (if f 0 then 1 else 0)

theorem enc_lt (f : Nat → Bool) (n : Nat) : encode f n < 2^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    have := ih (fun j => f (j+1))
    split <;> omega

theorem enc_bit (f : Nat → Bool) (n i : Nat) (h : i<n) :
    (encode f n).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [encode]
    cases i with
    | zero => rw [Nat.testBit_zero];split <;> simp_all <;> omega
    | succ j =>
      rw [Nat.testBit_succ]
      have e : (2 * encode (fun j => f (j+1)) n + (if f 0 then 1 else 0)) / 2 =
                 encode (fun j => f (j+1)) n := by split <;> omega
      rw [e];exact ih (fun j => f (j+1)) j (by omega)

theorem orient {x : Seq} (s : Solution x) : ∃ w : Nat, w < 2097152 ∧ Has x w := by
  let g := fun j => decide (hat x (Fin.ofNat 21 j) true = 0)
  refine ⟨encode g 21,enc_lt g 21,?_⟩
  intro i
  rw [enc_bit g 21 i.val i.isLt]
  have h : Fin.ofNat 21 i.val = i := by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt
  dsimp only [g];rw [h]
  by_cases e : hat x i true = 0
  · simp [e]
  · simpa [e] using (vanishes s i).resolve_left e

theorem pair_zero {x y : Seq} {w : Nat} (xw : Has x w) (yw : Has y w)
    (i : J) (b : Bool) : hat (cross y x) i b = 0 := by
  rw [cross_hat]
  by_cases h : w.testBit i.val = b
  · apply zero_right
    rw [←h];exact xw i
  · have e : w.testBit i.val = !b := by cases b <;> simp_all
    apply zero_left
    rw [←e];exact yw i

theorem synth (d : Seq) (t : I) (hz : ∀ i b, hat d i b = 0) :
    (43 * d t) % 947 = tot d % 947 := by
  let g (u : I) (i : J) := d u * (chi i false u * chi i true t + chi i true u * chi i false t)
  have gz : tot (fun u => tot (g u)) % 947 = 0 := by
    rw [sum_swap g];apply sum_zero;intro i
    have e : tot (fun u => g u i) =
        dot d (chi i false)*chi i true t + dot d (chi i true)*chi i false t := by
      unfold dot
      rw [←sum_right,←sum_right,←sum_add]
      apply sum_congr;intro u;unfold g;grind
    rw [e,Int.add_emod,zero_left _ _ (hz i false),zero_left _ _ (hz i true)]
    rfl
  calc
    _ = tot (fun u => 43 * (if t=u then d u else 0)) % 947 := by rw [sum_mul,delta]
    _ = tot (fun u => d u * kernel t u) % 947 := by
       apply sum_mod;intro u
       rw [Int.mul_emod (d u), orth]
       split
       · rw [Int.mul_comm,Int.mul_emod (d u)];rfl
       · simp
    _ = tot (fun u => d u + tot (g u)) % 947 := by
       apply sum_mod;intro u;unfold g kernel;rw [sum_mul,Int.mul_add,Int.mul_one]
    _ = _ := by rw [sum_add,Int.add_emod,gz];omega

theorem compatible {x y : Seq} {w : Nat} (hx : Solution x) (xw : Has x w) (yw : Has y w) :
    Compatible x y := by
  intro t
  have a := synth (cross y x) t (pair_zero xw yw)
  rw [cross_sum,hx.1,Int.mul_one] at a
  omega

end Period43
