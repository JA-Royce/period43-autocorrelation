import Period43.Basics
namespace Period43

theorem lin_prod {n} (f : Fin n → Int) (k : Int) :
    k * tot f = tot (fun i => k * f i) := (sum_mul _ _).symm

theorem prod_sum {n} (f g : Fin n → Int) :
    tot f * tot g = tot (fun i => tot (fun j => (f i)*(g j))) := by
  simp only [sum_mul, sum_right]

theorem kernel_entry {x : Seq} (hx : Solution x) (i j : I) :
    tot (fun t => x (i+t) * x (j+t)) = target (j-i) := by
  rw [← hx.2 (j-i)]
  exact (sum_congr (fun t => congrArg (fun b => x (i+t) * x b) (diffid i j t).symm)).trans
    (shift_sum i (fun t => x t * x (t+(j-i))))

theorem projector (y : Seq) (i : I) :
    tot (fun j => y j * target (j-i)) = 947*y i - 22*tot y := by
  calc
    _ = tot (fun j => 947*(if i=j then y j else 0) + (-22)*y j) := by
        apply sum_congr; intro j; unfold target; simp only [subZ];split <;> grind
    _ = _ := by rw [sum_add,sum_mul,delta,sum_mul];omega

theorem energy {x : Seq} (hx : Solution x) (y : Seq) :
    dot (cross y x) (cross y x) = 947 * dot y y - 22 * (tot y * tot y) := by
  let f (t i j : I) := y i * (y j * (x (i+t) * x (j+t)))
  calc
    _ = tot (fun t => tot (fun i => tot (f t i))) := by
        apply sum_congr; intro t
        unfold cross; rw [prod_sum]
        apply sum_congr; intro i; apply sum_congr; intro j
        unfold f; grind
    _ = tot (fun i => tot (fun j => tot (fun t => f t i j))) := by
        rw [sum_swap (fun t i => tot (f t i))]
        exact sum_congr (fun i => sum_swap (fun t j => f t i j))
    _ = tot (fun i => 947 * (y i * y i) + (-22 * tot y)*y i) := by
        apply sum_congr; intro i
        simp only [f, sum_mul, kernel_entry hx, projector]
        grind
    _ = _ := by rw [sum_add,sum_mul,sum_mul];unfold dot;grind

def Compatible (x y : Seq) : Prop :=
  ∀ i, (cross y x i + 22 * tot y) % 947 = 0

def transfer (x y : Seq) : Seq := fun i => (cross y x i + 22 * tot y) / 947

theorem transfer_eq {x y : Seq} (h : Compatible x y) (i : I) :
    947 * transfer x y i = cross y x i + 22 * tot y :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (h i))

theorem mass {x y : Seq} (hx : Solution x) (h : Compatible x y) :
    tot (transfer x y) = tot y := by
  have he := sum_congr (transfer_eq h)
  rw [sum_mul,sum_add,cross_sum,hx.1,sum_const] at he
  omega

private theorem arithmetic (a b c : Int)
    (h : 947 * (947 * a) = (947 * b - 22 * (c*c)) + (44*c)*c + 43 * (484 * (c*c))) :
    947*a=b+22*(c*c) := by rw [Int.mul_assoc 44] at h; omega

theorem transfer_norm {x y : Seq} (hx : Solution x) (h : Compatible x y) :
    947 * dot (transfer x y) (transfer x y) = dot y y + 22 * (tot y * tot y) := by
  let s := tot y
  let d := cross y x
  let w := transfer x y
  have he : 947 * (947 * dot w w) = dot d d + (44*s)*tot d + 43*(484*(s*s)) := by
    unfold dot
    rw [← sum_mul,← sum_mul,← sum_mul,← sum_const,← sum_add,← sum_add]
    apply sum_congr; intro i
    have hh : 947*w i = d i + 22*s := transfer_eq h i
    have hh2 := congrArg (fun z : Int => z*z) hh
    grind
  have hd : tot d = s := by dsimp only [d,s];rw [cross_sum,hx.1,Int.mul_one]
  rw [hd] at he
  have hh : dot d d = 947 * dot y y - 22 * (s*s) := energy hx y
  rw [hh] at he
  exact arithmetic _ _ _ he

theorem sum_le_dot (z : Seq) : tot z ≤ dot z z := by
  have h (i : I) : z i ≤ z i * z i := by
    by_cases hz : z i ≤ 0
    · have := sq_nonneg (z i); omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z i by omega) (show 0 ≤ z i by omega)
      omega
  unfold tot dot
  unfold tot
  induction List.finRange 43 with
  | nil => exact Int.le_refl _
  | cons i l ih => simp only [List.map_cons,List.sum_cons];exact Int.add_le_add (h i) ih

theorem reject {x y : Seq} (hx : Solution x) (h : Compatible x y)
    (lt : dot y y + 22*(tot y * tot y) < 947 * tot y) : False := by
  have a := transfer_norm hx h
  have b := sum_le_dot (transfer x y)
  rw [mass hx h] at b
  omega

theorem peak {z : Seq} (h : tot z = 1) : ∃ i, 1 ≤ z i := by
  apply Classical.byContradiction
  intro e
  have he (i : I) : z i ≤ 0 := by
    have : ¬ 1 ≤ z i := fun r => e ⟨i,r⟩
    omega
  have : tot z ≤ 0 := by
    unfold tot
    induction List.finRange 43 with
    | nil => exact Int.le_refl _
    | cons i l ih => simp only [List.map_cons,List.sum_cons];have := he i; omega
  omega

def Translates (x y : Seq) : Prop := ∃ t : I, ∀ j, y j = x (j+t)

theorem unique {x y : Seq} (hx : Solution x) (hy : Solution y) (h : Compatible x y) :
    Translates x y := by
  obtain ⟨t,ht⟩ := peak ((mass hx h).trans hy.1)
  have hh := transfer_eq h t
  rw [hy.1] at hh
  let f (i : I) := (y i - x (i+t)) * (y i - x (i+t))
  have e : tot f = dot y y + dot x x + (-2)*cross y x t := by
    have aux : tot (fun i => x (i+t) * x (i+t)) = dot x x :=
      shift_right t (fun j => x j * x j)
    rw [←aux];unfold dot cross
    rw [←sum_mul,←sum_add,←sum_add]
    apply sum_congr;intro i;unfold f;grind
  rw [sqdot hx, sqdot hy] at e
  refine ⟨t,fun j => ?_⟩
  have b : (y j-x (j+t))*(y j-x (j+t)) ≤ tot f :=
    sum_pos (f:=f) (fun i => sq_nonneg _) j
  have := zero_sq (y j-x (j+t)) (by omega)
  omega

end Period43
