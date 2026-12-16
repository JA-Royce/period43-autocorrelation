import Period43.Verified
import Period43.Affine
import Period43.Projection

namespace Period43

theorem criterion {w} (hw : w < bound) : (∃ x, Solution x ∧ Has x w) ↔ Pass w := by
  have h := classify coverage w hw
  exact ⟨fun ⟨x,s,t⟩ => (h.forces x s t).1,h.makes⟩

theorem minimum {x} (s : Solution x) : 7 ≤ outside x ∧ strong x := by
  obtain ⟨w,hw,h⟩ := orient s
  exact ((classify coverage w hw).forces x s h).2

theorem noAlphabet {x} (s : Solution x) (h : ∀ i, allowed (x i) = true) : False := by
  have a := (minimum s).1
  have eq : outside x = 0 := by
    unfold outside
    simp only [h,if_true,sum_const,Int.mul_zero]
  omega

theorem uniqueMask {x} (sx : Solution x) {w v} (hw : w < bound) (hv : v < bound)
    (a : Has x w) (b : Has x v) : w = v := has_unique (minimum sx).2 hw hv a b

theorem oneClass {x y} (sx : Solution x) (sy : Solution y) {w} (xw : Has x w)
    (yw : Has y w) : Translates x y := unique sx sy (compatible sx xw yw)

def Param := { w : Nat // w < bound ∧ fast w = true }
private theorem existsRep (p : Param) : ∃ x, Solution x ∧ Has x p.val :=
  (criterion p.property.1).mpr ((fast_correct p.property.1).mp p.property.2)

noncomputable def rep (p : Param) := Classical.choose (existsRep p)
theorem rep_spec (p : Param) : Solution (rep p) ∧ Has (rep p) p.val :=
  Classical.choose_spec (existsRep p)

noncomputable def entry (p : Param) (i : I) : Seq := shift (rep p) i

theorem enumeration (x : Seq) : Solution x ↔ ∃ p i, x = entry p i := by
  constructor
  · intro s
    obtain ⟨w,hw,g⟩ := orient s
    let p : Param := ⟨w,hw,(fast_correct hw).mpr ((criterion hw).mp ⟨x,s,g⟩)⟩
    obtain ⟨i,e⟩ := oneClass (rep_spec p).1 s (rep_spec p).2 g
    exact ⟨p,i,funext e⟩
  · rintro ⟨p,i,rfl⟩
    exact shift_sol (rep_spec p).1 i

theorem distinct {p q : Param} {i j} (h : entry p i = entry q j) : p = q ∧ i = j := by
  have e : p = q := by
    apply Subtype.ext
    apply uniqueMask (x:=entry q j) (shift_sol (rep_spec q).1 j) p.property.1 q.property.1
    · rw [←h];exact shift_has (rep_spec p).2 i
    · exact shift_has (rep_spec q).2 j
  subst q
  exact ⟨rfl,free_shift (rep_spec p).1 h⟩

def canonical (w : Nat) := fast w && minimal w

theorem representative {w} (hw : w < bound) (c : canonical w = true) :
    Solution (witness bytes w) ∧ Has (witness bytes w) w := by
  obtain ⟨f,m⟩ := Bool.and_eq_true _ _ |>.mp c
  obtain ⟨a,b⟩ := at_min coverage hw m
  rw [if_pos ((fast_correct hw).mp f)] at b
  exact ⟨b.1,a⟩

theorem affineCover {x} (s : Solution x) :
    ∃ w, w < bound ∧ canonical w = true ∧ Affine x (witness bytes w) := by
  obtain ⟨y,w,sy,yw,hw,m,f⟩ := aff_min s
  have c : canonical w = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨(fast_correct hw).mpr ((criterion hw).mp ⟨y,sy,yw⟩),m⟩
  obtain ⟨t,e⟩ := oneClass sy (representative hw c).1 yw (representative hw c).2
  exact ⟨w,hw,c,aff_trans f ⟨1,t,by decide,fun i => by rw [idmul_public]; exact e i⟩⟩
  where idmul_public : ∀ i : I, 1*i=i := by decide +kernel

theorem affineDistinct {w v} (hw : w < bound) (hv : v < bound) (cw : canonical w = true)
    (cv : canonical v = true) (f : Affine (witness bytes w) (witness bytes v)) : w = v := by
  obtain ⟨a,b⟩ := representative hw cw
  obtain ⟨c,d⟩ := representative hv cv
  have m := ((Bool.and_eq_true _ _).mp cw).2
  have n := ((Bool.and_eq_true _ _).mp cv).2
  exact Nat.le_antisymm (aff_le f hw b m hv d (minimum c).2)
    (aff_le (aff_symm f) hv d n hw b (minimum a).2)

theorem aff_out {x y} (f : Affine x y) : outside y = outside x := by
  obtain ⟨a,b,ha,e⟩ := f
  have p : ∀ a : I, a ≠ 0 →
      ((List.finRange 43).map (fun i => a*i)).Perm (List.finRange 43) := by native_decide
  have eq : y = fun i => shift x b (a*i) := funext e
  rw [eq,←shift_out x b]
  exact perm_tot _ (p a ha) (fun i => if allowed (shift x b i) then 0 else 1)

theorem equalityCase {x} (s : Solution x) :
    outside x = 7 ↔ Affine x (witness bytes 81284) := by
  constructor
  · intro h
    obtain ⟨w,hw,c,f⟩ := affineCover s
    have u := from_all tight_check w hw
    have t : tight w = true := by
      unfold tight
      rw [if_pos (show (fast w && minimal w) = true from c),decide_eq_true_eq,aff_out f,h]
    have e : w = 81284 := by simpa [t] using u
    exact e ▸ f
  · intro f;exact (aff_out f).symm.trans sharpWitness.2.2

theorem totals :
    ((List.range bound).filter fast).length = 9920 ∧
    ((List.range bound).filter fast).length * 43 = 426560 ∧
    ((List.range bound).filter canonical).length = 244 ∧
    ((List.range bound).filter minimal).length = 49940 := by
  have t (p : Nat → Bool) (n : Nat) :
      ((List.range n).filter p).length = tally p n 0 := by
    rw [tally_spec,Nat.add_zero]
  have u : ((List.range bound).filter fast).length = 9920 :=
    (t fast bound).trans counts.1
  have v : ((List.range bound).filter canonical).length = 244 :=
    (t canonical bound).trans counts.2.1
  have m : ((List.range bound).filter minimal).length = 49940 :=
    (t minimal bound).trans counts.2.2
  exact ⟨u,congrArg (fun n : Nat => n * 43) u,v,m⟩

end Period43

namespace Period43

-- The projected equations are explicit hypotheses, without any symmetry in F_43.
theorem ordinary_obstruction (b c d e : Block)
    (hb : ∀ a i, Half (b a i)) (hc : ∀ a i, Half (c a i))
    (hd : ∀ a i, Half (d a i)) (he : ∀ a i, Half (e a i))
    (massB : tot (b false) - tot (b true) = 2)
    (corr : ∀ t, projected b t + projected c t + projected d t + projected e t =
        (if t = 0 then 3788 else 0) - 88) :
    ¬ ((∀ i, diff c i = 0) ∧ (∀ i, diff d i = 0) ∧ (∀ i, diff e i = 0)) := by
  rintro ⟨u,v,w⟩
  have z {f : Seq} (h : ∀ i, f i = 0) (t : I) : cross f f t = 0 := by
    unfold cross
    simp only [h,sum_const,Int.mul_zero]
  apply noAlphabet (x:=diff b) _ (diff_allowed hb)
  refine ⟨diff_mass hb massB,fun t => ?_⟩
  have g := corr t
  rw [diff_corr hb,diff_corr hc,diff_corr hd,diff_corr he,z u,z v,z w] at g
  unfold target
  by_cases ht : t = 0
  · rw [if_pos ht] at g ⊢
    omega
  · rw [if_neg ht] at g ⊢
    omega

end Period43
