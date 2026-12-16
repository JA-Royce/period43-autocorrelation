import Period43.Reduction

namespace Period43

def Affine (x y : Seq) : Prop :=
  ∃ a b : I, a ≠ 0 ∧ ∀ i, y i = x (a*i+b)

def pow29 : Nat → I
  | 0 => 1
  | n+1 => pow29 n * 29

private theorem generators : ∀ a : I, a ≠ 0 → ∃ n : Fin 42, pow29 n.val = a :=
  by native_decide
private theorem assoc : ∀ a b i : I, a*(b*i) = a*b*i := by native_decide
private theorem dist : ∀ a i b : I, a*(i+b) = a*i+a*b := by native_decide
private theorem idmul : ∀ i : I, 1*i=i := by decide +kernel
private theorem inverses : ∀ a : I, a ≠ 0 → ∃ c : I, c ≠ 0 ∧ ∀ i, a*(c*i)=i :=
  by native_decide

theorem aff_id (x : Seq) : Affine x x :=
  ⟨1,0,by decide,fun i => by rw [idmul,addZ]⟩

theorem aff_symm {x y : Seq} (h : Affine x y) : Affine y x := by
  obtain ⟨a,b,ha,f⟩ := h
  obtain ⟨c,hc,e⟩ := inverses a ha
  have cancel : ∀ i b : I, i+(0-b)+b=i := by native_decide
  refine ⟨c,c*(0-b),hc,fun i => ?_⟩
  rw [f,←dist,e,cancel]

theorem aff_trans {x y z : Seq} (h : Affine x y) (g : Affine y z) : Affine x z := by
  obtain ⟨a,b,ha,f⟩ := h
  obtain ⟨c,d,hc,k⟩ := g
  have nz : ∀ u v : I, u ≠ 0 → v ≠ 0 → u*v ≠ 0 := by native_decide
  refine ⟨a*c,a*d+b,nz _ _ ha hc,fun i => ?_⟩
  rw [k,f,dist,assoc,addA]

private theorem aff_dil (x : Seq) : Affine x (dil x) :=
  ⟨29,0,by decide,fun i => by rw [addZ];rfl⟩

private theorem least {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ u, P u → k ≤ u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ u, u < n ∧ P u
    · obtain ⟨u,lt,hp⟩ := e
      exact ih u lt hp
    · exact ⟨n,h,fun u hu => Nat.le_of_not_gt fun lt => e ⟨u,lt,hu⟩⟩

theorem aff_min {x : Seq} (hx : Solution x) :
    ∃ y w, Solution y ∧ Has y w ∧ w < bound ∧ minimal w = true ∧ Affine x y := by
  let P := fun w => w < bound ∧ ∃ y, Solution y ∧ Has y w ∧ Affine x y
  obtain ⟨u,hu,xu⟩ := orient hx
  obtain ⟨w,⟨hw,y,hy,yw,xy⟩,small⟩ := least (P:=P) u ⟨hu,x,hx,xu,aff_id x⟩
  have walk (n v : Nat) (h : P v) : minimalFrom w v n = true := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [minimalFrom,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨small v h,ih _ ?_⟩
      obtain ⟨hv,z,hz,hzv,xz⟩ := h
      exact ⟨rot_lt hv,_,sol_dil hz,(dir_dil z hv).mpr hzv,aff_trans xz (aff_dil z)⟩
  exact ⟨y,w,hy,yw,hw,walk 42 _ ⟨rot_lt hw,_,sol_dil hy,(dir_dil y hw).mpr yw,
    aff_trans xy (aff_dil y)⟩,xy⟩

private theorem walk_dil {w u} {x : Seq} (hw : w < bound) (xw : Has x w)
    (n m : Nat) (nm : n ≤ m) (e : minimalFrom u (rot w) m = true) (base : u ≤ w) :
    ∃ v, v < bound ∧ u ≤ v ∧ Has (fun i => x (pow29 n*i)) v := by
  induction n generalizing x w m with
  | zero =>
    simp only [pow29,idmul]; exact ⟨w,hw,base,xw⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [minimalFrom,Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨v,hv,le,g⟩ := ih (rot_lt hw) ((dir_dil x hw).mpr xw) m (by omega) e.2 e.1
      have commute : ∀ a i : I, 29*(a*i)=(a*29)*i := by native_decide
      simp only [dil,commute] at g
      exact ⟨v,hv,le,g⟩

theorem aff_le {x y : Seq} {w v} (f : Affine x y) (hw : w < bound)
    (xw : Has x w) (h : minimal w = true) (hv : v < bound) (yv : Has y v)
    (s : strong y) : w ≤ v := by
  obtain ⟨a,b,ha,eq⟩ := f
  obtain ⟨n,rfl⟩ := generators a ha
  obtain ⟨u,hu,le,g⟩ := walk_dil hw xw n.val 42 (Nat.le_of_lt n.isLt) h (Nat.le_refl w)
  obtain ⟨c,_,inv⟩ := inverses _ ha
  have eq' : y = shift (fun i => x (pow29 n.val*i)) (c*b) := by
    funext i
    dsimp only [shift]
    rw [eq,dist,inv]
  have yu : Has y u := eq'.symm ▸ shift_has g (c*b)
  exact (has_unique s hu hv yu yv) ▸ le

end Period43
