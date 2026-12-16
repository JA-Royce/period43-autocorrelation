/- Period 43. Integer identities with cyclic indices. No mathlib dependency. -/
import Init

namespace Period43
abbrev I := Fin 43
abbrev J := Fin 21
abbrev Seq := I → Int

def tot {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum
def dot (x y : Seq) : Int := tot fun i => x i * y i
def cross (x y : Seq) (t : I) : Int := tot fun j => x j * y (j+t)
def target (t : I) : Int := if t = 0 then 925 else -22
def Solution (x : Seq) : Prop := tot x = 1 ∧ ∀ t, cross x x t = target t
instance (x : Seq) : Decidable (Solution x) := by unfold Solution; infer_instance

def allowed (v : Int) : Bool := [0,1,4,5,6,9,10,11].contains v.natAbs
def outside (x : Seq) : Int := tot fun i => if allowed (x i) then 0 else 1

theorem sum_congr {n} {f g : Fin n → Int} (h : ∀ i, f i = g i) : tot f = tot g :=
  congrArg tot (funext h)

theorem sum_add {n} (f g : Fin n → Int) :
    tot (fun i => f i + g i) = tot f + tot g := by
  unfold tot
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul {n} (k : Int) (f : Fin n → Int) :
    tot (fun i => k * f i) = k * tot f := by
  unfold tot
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_right {n} (f : Fin n → Int) (k : Int) :
    tot (fun i => f i * k) = tot f * k := by
  unfold tot
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sum_const (k : Int) : tot (fun _ : I => k) = 43 * k := by
  have h := sum_right (fun _ : I => (1:Int)) k
  have h1 : tot (fun _ : I => (1:Int)) = 43 := by decide +kernel
  simpa only [Int.one_mul, h1] using h

theorem sum_swap {n m} (f : Fin n → Fin m → Int) :
    tot (fun i => tot (f i)) = tot (fun j => tot (fun i => f i j)) := by
  have step (l : List (Fin n)) :
      (l.map fun i => tot (f i)).sum = tot (fun j => (l.map fun i => f i j).sum) := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      unfold tot
      induction List.finRange m with
      | nil => rfl
      | cons a l h => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact h
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      rw [sum_add]
  exact step _

theorem perm_tot (p : I → I)
    (hp : ((List.finRange 43).map p).Perm (List.finRange 43)) (f : Seq) :
    tot (fun i => f (p i)) = tot f := by
  have aux {l m : List I} (e : l.Perm m) : (l.map f).sum = (m.map f).sum := by
    induction e with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap => simp only [List.map_cons,List.sum_cons]; omega
    | trans _ _ ih ij => exact ih.trans ij
  simpa only [List.map_map, Function.comp_def] using aux hp

theorem shift_sum (a : I) (f : Seq) : tot (fun i => f (a+i)) = tot f := by
  have p : ∀ b : I, ((List.finRange 43).map fun i => b+i).Perm (List.finRange 43) :=
    by native_decide
  exact perm_tot _ (p a) f

theorem addC : ∀ a b : I, a+b=b+a := by native_decide
theorem addA : ∀ a b c : I, a+b+c=a+(b+c) := by native_decide
theorem addZ : ∀ a : I, a+0=a := by decide +kernel
theorem subZ : ∀ a b : I, (b-a=0 ↔ a=b) := by native_decide
theorem diffid : ∀ a b t : I, (a+t)+(b-a)=b+t := by native_decide

theorem shift_right (a : I) (f : Seq) : tot (fun i => f (i+a)) = tot f := by
  rw [sum_congr (g:=fun i => f (a+i)) (fun i => congrArg f (addC i a)), shift_sum]

theorem delta (a : I) (f : Seq) : tot (fun i => if a=i then f i else 0) = f a := by
  have h : ∀ b : I, tot (fun i => if b=i then (1:Int) else 0) = 1 := by native_decide
  calc
    _ = tot (fun i => (if a=i then (1:Int) else 0) * f a) := by
        apply sum_congr; intro i; split <;> simp_all
    _ = f a := by rw [sum_right,h,Int.one_mul]

theorem cross_sum (x y : Seq) : tot (cross x y) = tot x * tot y := by
  unfold cross
  rw [sum_swap (fun t j => x j * y (j+t))]
  simp only [sum_mul,shift_sum,sum_right]

theorem sqdot {x : Seq} (hx : Solution x) : dot x x = 925 := by
  simpa only [cross,addZ,target,if_true,dot] using hx.2 0

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sum_pos {f : Seq} (hn : ∀ i, 0 ≤ f i) (i : I) : f i ≤ tot f := by
  have aux (l : List I) : 0 ≤ (l.map f).sum ∧ (i ∈ l → f i ≤ (l.map f).sum) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      have := hn a
      constructor
      · omega
      · rintro (rfl|e)
        · omega
        · have := ih.2 e; omega
  exact (aux _).2 (List.mem_finRange _)

theorem zero_sq (x : Int) (h : x*x ≤ 0) : x=0 := by
  by_cases a : x > 0
  · have := Int.mul_pos a a; omega
  by_cases b : -x > 0
  · have := Int.mul_pos b b
    rw [Int.neg_mul_neg] at this
    omega
  omega

end Period43
