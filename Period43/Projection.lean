import Period43.Basics
namespace Period43

-- The four-block application starts at the projected coset sums B.
abbrev Block := Bool → Seq
def Half (a : Int) : Prop := a.natAbs = 1 ∨ a.natAbs = 9 ∨ a.natAbs = 11
def diff (b : Block) : Seq := fun i => (b false i - b true i) / 2
def projected (b : Block) (t : I) : Int :=
  cross (b false) (b false) t + cross (b true) (b true) t -
  cross (b false) (b true) t - cross (b true) (b false) t

theorem half_signs (u v w : Int) (h : u.natAbs = 1) (g : v.natAbs = 1)
    (k : w.natAbs = 1) : Half (u + 5*v + 5*w) := by
  unfold Half; omega

private theorem parity (a b : Int) (h : Half a) (g : Half b) :
    2*((a-b)/2)=a-b ∧ allowed ((a-b)/2) = true := by
  have d : ∀ i j : Fin 23,
      Half ((i.val:Int)-11) → Half ((j.val:Int)-11) →
      2*((((i.val:Int)-11)-(j.val-11))/2)=((i.val:Int)-11)-(j.val-11) ∧
      allowed ((((i.val:Int)-11)-(j.val-11))/2) = true := by
    unfold Half; native_decide
  unfold Half at h g
  let i : Fin 23 := ⟨(a+11).toNat,by omega⟩
  let j : Fin 23 := ⟨(b+11).toNat,by omega⟩
  have u : (i.val:Int)-11 = a := by unfold i; simp only;omega
  have v : (j.val:Int)-11 = b := by unfold j; simp only;omega
  have e := d i j
  rw [u,v] at e
  exact e h g

theorem diff_allowed {b : Block} (h : ∀ a i, Half (b a i)) (i : I) :
    allowed (diff b i) = true := (parity _ _ (h false i) (h true i)).2

theorem diff_mass {b : Block} (h : ∀ a i, Half (b a i))
    (e : tot (b false) - tot (b true) = 2) : tot (diff b) = 1 := by
  have m : 2*tot (diff b) + tot (b true) = tot (b false) := by
    rw [← sum_mul,← sum_add]
    apply sum_congr
    intro i
    have a := (parity _ _ (h false i) (h true i)).1
    unfold diff;omega
  omega

theorem diff_corr {b : Block} (h : ∀ a i, Half (b a i)) (t : I) :
    projected b t = 4 * cross (diff b) (diff b) t := by
  have prod (a c u v : Int) :
      (2*((a-c)/2)=a-c) → (2*((u-v)/2)=u-v) →
      a*u+c*v=4*(((a-c)/2)*((u-v)/2)) + a*v+c*u := by
    intro h1 h2
    have e : 4*(((a-c)/2)*((u-v)/2)) = (2*((a-c)/2))*(2*((u-v)/2)) := by
      grind
    rw [e,h1,h2,Int.sub_mul,Int.mul_sub,Int.mul_sub];omega
  unfold projected
  suffices cross (b false) (b false) t + cross (b true) (b true) t =
      4*cross (diff b) (diff b) t + cross (b false) (b true) t + cross (b true) (b false) t by omega
  unfold cross
  rw [← sum_mul,← sum_add,← sum_add,← sum_add]
  apply sum_congr
  intro i
  exact prod _ _ _ _ (parity _ _ (h false i) (h true i)).1
    (parity _ _ (h false (i+t)) (h true (i+t))).1

end Period43
