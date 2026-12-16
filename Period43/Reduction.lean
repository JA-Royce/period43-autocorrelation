import Period43.Census

namespace Period43

structure Classified (w : Nat) : Prop where
  makes : Pass w → ∃ x, Solution x ∧ Has x w
  forces : ∀ x, Solution x → Has x w → Pass w ∧ 7 ≤ outside x ∧ strong x

theorem of_witness {w : Nat} {y : Seq} (hc : Accept w y) : Classified w := by
  obtain ⟨hy, proof⟩ := hc
  by_cases e : Pass w
  · rw [if_pos e] at proof
    refine ⟨fun _ => ⟨y,proof.1,hy⟩, ?_⟩
    intro x hx hw
    obtain ⟨t,ht⟩ := unique hx proof.1 (compatible hx hw hy)
    have ey : y = shift x t := funext ht
    subst y
    rw [shift_out] at proof
    refine ⟨e, proof.2.2, ?_⟩
    intro i
    rcases proof.2.1 i with a | b
    · exact Or.inl fun z => a (shift_hat_zero t i true z)
    · exact Or.inr fun z => b (shift_hat_zero t i false z)
  · rw [if_neg e] at proof
    exact ⟨fun h => (e h).elim, fun _ hx hw => (reject hx (compatible hx hw hy) proof).elim⟩

theorem descend {w} (hw : w < bound) (cr : Classified (rot w)) : Classified w := by
  constructor
  · intro p
    obtain ⟨x,hx,hw'⟩ := cr.makes ((step_score hw).mpr p)
    refine ⟨back x,sol_back hx,(dir_dil (back x) hw).mp ?_⟩
    have eq : dil (back x) = x := funext fun j => congrArg x (undil j)
    rwa [eq]
  · intro x hx h
    obtain ⟨p,b,s⟩ := cr.forces _ (sol_dil hx) ((dir_dil x hw).mpr h)
    rw [out_dil] at b
    exact ⟨(step_score hw).mp p,b,strong_dil s⟩

-- Only the existence of a smaller encountered mask is needed here.
private theorem reduce_walk {w} (ih : ∀ v, v < w → Classified v)
    (n v : Nat) (hv : v < bound) (h : minimalFrom w v n = false) : Classified v := by
  induction n generalizing v with
  | zero => simp [minimalFrom] at h
  | succ n hi =>
    by_cases e : v < w
    · exact ih v e
    · apply descend hv
      apply hi _ (rot_lt hv)
      simpa [minimalFrom,show w ≤ v by omega] using h

theorem at_min {w} (c : allBelow (checkOne bytes) bound = true)
    (hw : w < bound) (e : minimal w = true) : Accept w (witness bytes w) := by
  have p := from_all c w hw
  simpa only [checkOne,checkRow,witness,e,if_true,decide_eq_true_eq] using p

theorem classify (c : allBelow (checkOne bytes) bound = true)
    (w : Nat) (hw : w < bound) : Classified w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases e : minimal w = true
    · exact of_witness (at_min c hw e)
    · apply descend hw
      apply reduce_walk (w:=w) (fun v h => ih v h (by omega)) 42 _ (rot_lt hw)
      exact Bool.eq_false_iff.mpr e

theorem free_shift {x : Seq} (hx : Solution x) {a b : I} (eq : shift x a = shift x b) : a=b := by
  have z : cross x x (b-a) = dot x x := by
    unfold cross dot
    rw [←shift_sum a (fun i => x i * x (i+(b-a))), ←shift_sum a (fun i => x i * x i)]
    apply sum_congr
    intro j
    have e : x (a+j) = x (b+j) := by
      rw [addC a,addC b]; exact congrFun eq j
    rw [diffid, ←e]
  rw [hx.2,sqdot hx] at z
  unfold target at z
  split at z
  next h => exact (subZ _ _).mp h
  next => contradiction

theorem tally_spec (p : Nat → Bool) (n a : Nat) :
    tally p n a = ((List.range n).filter p).length + a := by
  induction n generalizing a with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,List.range_succ,List.filter_append,List.length_append]
    cases h : p n <;> simp [h] <;> omega

end Period43
