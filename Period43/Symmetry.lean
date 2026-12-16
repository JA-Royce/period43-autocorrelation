import Period43.Spectrum
namespace Period43

def bound := 2097152
def rot (w : Nat) : Nat := w/2 + (1-w%2)*1048576
def next (i : J) : J := i+1
def tw (i : J) (b : Bool) : Bool := if i.val = 20 then !b else b
def dil (x : Seq) : Seq := fun j => x (29*j)
def back (x : Seq) : Seq := fun j => x (3*j)
def shift (x : Seq) (a : I) : Seq := fun i => x (i+a)
def strong (x : Seq) : Prop := ∀ i : J, hat x i true ≠ 0 ∨ hat x i false ≠ 0
instance (x : Seq) : Decidable (strong x) := by unfold strong; infer_instance

theorem rot_lt {w} (h : w < bound) : rot w < bound := by
  unfold bound rot at *;omega
theorem rot_inj {w v} (h : w < bound) (g : v < bound) (e : rot w = rot v) : w=v := by
  unfold bound rot at *;omega
theorem bitrot (w : Nat) (h : w < bound) (i : J) :
    tw i ((rot w).testBit i.val) = w.testBit (next i).val := by
  unfold bound at h; unfold tw rot
  split
  next hi =>
    have : i = (20:J) := by apply Fin.ext;exact hi
    subst i
    change (!(Nat.testBit _ 20)) = w.testBit 0
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_zero]
    by_cases z : w%2=0
    · have hh : (w/2+1048576)/2^20%2=1 := by omega
      simp only [z, Nat.sub_zero,Nat.one_mul,hh]
      rfl
    · have zz : w%2=1 := by omega
      have hh : (w/2)/2^20%2=0 := by omega
      simp only [zz, Nat.sub_self,Nat.zero_mul,Nat.add_zero,hh]
      rfl
  next hi =>
    have lt : i.val < 20 := by omega
    have e : (next i).val = i.val+1 := by
      change (i.val+1)%21=i.val+1
      apply Nat.mod_eq_of_lt;omega
    rw [e,Nat.testBit_add_one]
    have u : ∀ a : J, a.val < 20 → ∀ x : Nat, (x+1048576).testBit a.val = x.testBit a.val := by
      intro a ha x
      have lt' : a.val<20 := ha
      have h1 := Nat.testBit_mod_two_pow (x+1048576) 20 a.val
      have h2 := Nat.testBit_mod_two_pow x 20 a.val
      have hh : (x+1048576)%2^20=x%2^20 := by omega
      rw [hh,h2] at h1
      simpa [lt'] using h1.symm
    by_cases z : w%2=0
    · simp only [z,Nat.sub_zero,Nat.one_mul];exact u _ lt _
    · have : w%2=1 := by omega
      simp [this]

theorem chi_dil : ∀ (i : J) (b : Bool) (j : I),
    chi i b j = chi (next i) (tw i b) (29*j) := by native_decide
theorem next_back : ∀ i : J, next (i-1) = i := by native_decide
theorem perm29 : ((List.finRange 43).map (fun j => (29:I)*j)).Perm (List.finRange 43) := by native_decide
theorem perm3 : ((List.finRange 43).map (fun j => (3:I)*j)).Perm (List.finRange 43) := by native_decide
theorem undil : ∀ i : I, 3*(29*i)=i := by native_decide
theorem reindex {a : I} (p : ((List.finRange 43).map (fun j => a*j)).Perm (List.finRange 43))
    (m : ∀ j t : I, a*(j+t)=a*j+a*t) (z : ∀ t, target (a*t)=target t)
    {x : Seq} (sx : Solution x) : Solution (fun j => x (a*j)) := by
  constructor
  · exact (perm_tot _ p x).trans sx.1
  · intro t;unfold cross
    simp only [m]
    exact (perm_tot _ p (fun j => x j * x (j+a*t))).trans ((sx.2 _).trans (z t))
theorem sol_dil {x : Seq} (h : Solution x) : Solution (dil x) :=
  reindex perm29 (by native_decide) (by native_decide) h
theorem sol_back {x : Seq} (h : Solution x) : Solution (back x) :=
  reindex perm3 (by native_decide) (by native_decide) h
theorem out_dil (x : Seq) : outside (dil x) = outside x :=
  perm_tot _ perm29 (fun i => if allowed (x i) then 0 else 1)
theorem hat_dil (x : Seq) (i : J) (b : Bool) :
    hat (dil x) i b = hat x (next i) (tw i b) := by
  unfold hat dot dil
  conv => lhs;arg 1;arg 1;ext j;rw [chi_dil i b j]
  rw [perm_tot _ perm29 (fun j => x j * chi (next i) (tw i b) j)]

theorem dir_dil (x : Seq) {w} (h : w < bound) : Has (dil x) (rot w) ↔ Has x w := by
  unfold Has
  simp only [hat_dil, bitrot _ h]
  constructor
  · intro a i
    have := a (i-1);rw [next_back] at this;exact this
  · exact fun a i => a _

theorem strong_dil {x : Seq} (h : strong (dil x)) : strong x := by
  intro i
  have a := h (i-1)
  rw [hat_dil,hat_dil,next_back] at a
  unfold tw at a; split at a <;> simp_all [or_comm]

theorem shift_sol {x : Seq} (sx : Solution x) (a : I) : Solution (shift x a) := by
  refine ⟨(shift_right a x).trans sx.1,fun t => ?_⟩
  have hh := shift_right a (fun j => x j * x (j+t))
  unfold shift cross
  rw [←sx.2 t]
  unfold cross
  have ac : ∀ j : I, j+t+a=j+a+t := fun j =>
    (addA j t a).trans ((congrArg (fun k => j+k) (addC t a)).trans (addA j a t).symm)
  simp only [ac]
  exact hh

theorem shift_hat_zero {x : Seq} (a : I) (i : J) (b : Bool) (h : hat x i b = 0) :
    hat (shift x a) i b = 0 := by
  have e : hat (shift x a) i b = (chi i (!b) a * dot x (chi i b)) % 947 := by
    unfold hat dot shift
    rw [←shift_right a (fun j => x j * chi i b j), ←sum_mul]
    apply sum_mod; intro j
    have ee : chi i (!b) a * (x (j+a) * chi i b (j+a)) =
        x (j+a) * (chi i (!b) a * chi i b (j+a)) := by grind
    rw [ee,Int.mul_emod (x (j+a)) (chi i (!b) a * chi i b (j+a)),
        addC j a, character, ← Int.mul_emod]
  rw [e];exact zero_right _ _ h

theorem shift_has {x : Seq} {w} (h : Has x w) (a : I) : Has (shift x a) w :=
  fun i => shift_hat_zero a i _ (h i)

theorem shift_out (x : Seq) (a : I) : outside (shift x a) = outside x :=
  shift_right a (fun j => if allowed (x j) then 0 else 1)

theorem has_unique {x : Seq} (s : strong x) {w v : Nat} (hw : w < bound)
    (hv : v < bound) (a : Has x w) (b : Has x v) : w=v := by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases h : j < 21
  · let i : J := ⟨j,h⟩
    have c : hat x i (w.testBit j) = 0 := a i
    have d : hat x i (v.testBit j) = 0 := b i
    have f := s i
    cases e : w.testBit j <;> cases g : v.testBit j <;> simp_all
  · have lt : bound ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) (show 21≤j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw lt),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv lt)]
end Period43
