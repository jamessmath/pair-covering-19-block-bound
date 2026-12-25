import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Prod

namespace General

/-- Indexed blocks may repeat. Each block is a set of distinct points. -/
def Covers {v b : ℕ} (k : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ j, (B j).card = k) ∧
  ∀ x y, x ≠ y → ∃ j, x ∈ B j ∧ y ∈ B j

def Feasible (v k b : ℕ) : Prop := ∃ B : Fin b → Finset (Fin v), Covers k B

end General

namespace General
open Finset
variable {v b k : ℕ} (B : Fin b → Finset (Fin v))

def degree (x : Fin v) := (univ.filter fun j => x ∈ B j).card

def inc (x : Fin v) (j : Fin b) : ℚ := if x ∈ B j then 1 else 0

/-- Common block count minus one, including on the diagonal. -/
def excess (x y : Fin v) : ℚ := (∑ j, inc B x j * inc B y j) - 1

theorem inc_sum (x : Fin v) : (∑ j, inc B x j) = degree B x := by
  simp [inc, degree, sum_boole]

theorem block_sum (h : Covers k B) (j : Fin b) : (∑ x, inc B x j) = k := by
  simp [inc, sum_boole, h.1]

theorem total_degree (h : Covers k B) :
    (∑ x, (degree B x : ℚ)) = b * (k : ℚ) := by
  simp_rw [← inc_sum]
  rw [sum_comm]
  simp [block_sum B h]

theorem excess_diag (x : Fin v) : excess B x x = degree B x - (1 : ℚ) := by
  unfold excess
  rw [← inc_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold inc
  split <;> simp

theorem excess_sum (h : Covers k B) (x : Fin v) :
    (∑ y, excess B x y) = k * (degree B x : ℚ) - v := by
  unfold excess
  rw [sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, block_sum B h, ← sum_mul, inc_sum]
  simp [mul_comm]

theorem excess_nonneg (h : Covers k B) (hv : 2 ≤ v) (x y : Fin v) :
    0 ≤ excess B x y := by
  have pair : ∃ j, x ∈ B j ∧ y ∈ B j := by
    by_cases e : x = y
    · subst y
      let z : Fin v := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have ne : x ≠ z := by
        intro eq
        have eq' := congrArg Fin.val eq
        unfold z at eq'
        split at eq' <;> simp_all
      obtain ⟨j, hj, _⟩ := h.2 x z ne
      exact ⟨j, hj, hj⟩
    exact h.2 x y e
  obtain ⟨j, hj, hj'⟩ := pair
  apply sub_nonneg.mpr
  have hn (l : Fin b) (_ : l ∈ univ) : 0 ≤ inc B x l * inc B y l := by
    unfold inc
    split_ifs <;> norm_num
  simpa only [inc, if_pos hj, if_pos hj', one_mul] using single_le_sum hn (mem_univ j)

/-- Counting partners of one point, using the diagonal of the excess matrix. -/
theorem partner_bound (h : Covers k B) (hv : 2 ≤ v) (x : Fin v) :
    (v : ℚ) - 1 ≤ ((k : ℚ) - 1) * degree B x := by
  have diag := single_le_sum (s := univ) (f := excess B x)
    (fun y _ => excess_nonneg B h hv x y) (mem_univ x)
  rw [excess_diag, excess_sum B h] at diag
  linarith

theorem degree_two_le (h : Covers k B) (hk : 2 ≤ k) (hkv : k < v) (x : Fin v) :
    2 ≤ degree B x := by
  have p := partner_bound B h (by omega) x
  have kl : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kv : (k : ℚ) < v := by exact_mod_cast hkv
  by_contra! hd
  have dl : (degree B x : ℚ) ≤ 1 := by exact_mod_cast (show degree B x ≤ 1 by omega)
  linarith [mul_le_mul_of_nonneg_left dl (sub_nonneg.mpr kl)]

end General

namespace General
open Finset
variable {X : Type} {b : ℕ}

/-- A kernel direction of nonpositive total, oriented for subtraction. -/
theorem kernel_direction (s : Finset X) (A : X → Fin b → ℚ)
    (nn : ∀ x j, 0 ≤ A x j) (nz : ∀ x, ∃ j, 0 < A x j) (h : b < s.card) :
    ∃ f : X → ℚ, (∑ x ∈ s, f x) ≤ 0 ∧
      (∀ j, ∑ x ∈ s, f x * A x j = 0) ∧ ∃ x ∈ s, 0 < f x := by
  classical
  have dep : ¬ LinearIndependent ℚ (fun x : s => A x) := by
    intro li
    have le := li.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at le
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have aux : ∃ u : s → ℚ, (∑ x, u x) ≤ 0 ∧ (∑ x, u x • A x) = 0 ∧ u i ≠ 0 := by
    by_cases e : (∑ x, g x) ≤ 0
    · exact ⟨g,e,hg,hi⟩
    exact ⟨fun x => -g x,by rw [sum_neg_distrib]; linarith,
      by simp only [neg_smul,sum_neg_distrib,hg,neg_zero],neg_ne_zero.mpr hi⟩
  obtain ⟨u,hu,zero,nonzero⟩ := aux
  have eq (j) : ∑ x : s, u x * A x j = 0 := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
      congrArg (fun z : Fin b → ℚ => z j) zero
  have pos : ∃ x, 0 < u x := by
    by_contra! hn
    obtain ⟨j,hj⟩ := nz i
    have e := (sum_eq_zero_iff_of_nonpos (s := univ) (f := fun x => u x * A x j)
      (fun x _ => mul_nonpos_of_nonpos_of_nonneg (hn x) (nn x j))).mp (eq j) i (mem_univ _)
    exact mul_ne_zero nonzero hj.ne' e
  obtain ⟨x,hx⟩ := pos
  let f (a : X) := if ha : a ∈ s then u ⟨a,ha⟩ else 0
  refine ⟨f,?_,?_,x,x.property,by simpa [f,x.property] using hx⟩
  · rw [sum_subtype (F := inferInstanceAs (Fintype ↥s)) s (fun _ => Iff.rfl)]
    simpa [f] using hu
  · intro j
    rw [sum_subtype (F := inferInstanceAs (Fintype ↥s)) s (fun _ => Iff.rfl)]
    simpa [f] using eq j

/-- Compress nonnegative rational incidence weights without decreasing their total. -/
theorem sparse_weights (A : X → Fin b → ℚ) (nn : ∀ x j, 0 ≤ A x j)
    (nz : ∀ x, ∃ j, 0 < A x j) (s : Finset X) (w : X → ℚ)
    (pos : ∀ x ∈ s, 0 < w x) :
    ∃ (t : Finset X) (u : X → ℚ), t.card ≤ b ∧ (∀ x ∈ t, 0 < u x) ∧
      (∑ x ∈ s, w x) ≤ ∑ x ∈ t, u x ∧
      ∀ j, ∑ x ∈ t, u x * A x j = ∑ x ∈ s, w x * A x j := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases h : s.card ≤ b
    · exact ⟨s,w,h,pos,le_rfl,fun _ => rfl⟩
    obtain ⟨f,neg,zero,a,ha,fa⟩ := kernel_direction s A nn nz (lt_of_not_ge h)
    obtain ⟨i,hi,hmin⟩ := exists_min_image (s.filter fun x => 0 < f x)
      (fun x => w x / f x) ⟨a,mem_filter.mpr ⟨ha,fa⟩⟩
    obtain ⟨hi,fi⟩ := mem_filter.mp hi
    let c := w i / f i
    have hc : 0 < c := div_pos (pos i hi) fi
    let g x := w x - c*f x
    have hg (x) (hx : x ∈ s) : 0 ≤ g x := by
      apply sub_nonneg.mpr
      by_cases e : 0 < f x
      · exact (le_div_iff₀ e).mp (hmin x (mem_filter.mpr ⟨hx,e⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt e)).trans (pos x hx).le
    let t := s.filter fun x => 0 < g x
    have sub : t ⊂ s := by
      refine ⟨filter_subset _ _,fun e => ?_⟩
      have l := (mem_filter.mp (e hi)).2
      simp [g,c,div_mul_cancel₀ _ fi.ne'] at l
    have drop (z : X → ℚ) : (∑ x ∈ t, g x * z x) = ∑ x ∈ s, g x * z x := by
      apply sum_subset sub.1
      intro x hx hn
      have e : g x = 0 := le_antisymm (le_of_not_gt fun l => hn (mem_filter.mpr ⟨hx,l⟩)) (hg x hx)
      rw [e,zero_mul]
    obtain ⟨r,u,card,up,tot,load⟩ := ih t sub g (fun x hx => (mem_filter.mp hx).2)
    refine ⟨r,u,card,up,le_trans ?_ tot,fun j => (load j).trans ?_⟩
    · have e := drop (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      unfold g
      rw [sum_sub_distrib,← mul_sum]
      exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hc.le neg)
    · rw [drop (fun x => A x j)]
      simp only [g,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,zero,mul_zero,sub_zero]

end General

namespace General
open Finset
variable {v b k : ℕ} {B : Fin b → Finset (Fin v)}

/-- For an exclusion at ratio 56/15 use the normalization of block load 15. -/
theorem normalized_support (h : Covers k B) (hk : 2 ≤ k) (hkv : k < v)
    (ratio : 56*k ≤ 15*v) :
    ∃ (s : Finset (Fin v)) (w : Fin v → ℚ), s.card ≤ b ∧
      (∀ i ∈ s, 0 < w i) ∧ 56 ≤ (∑ i ∈ s, w i) ∧
      ∀ j, ∑ i ∈ s, w i * inc B i j = 15 := by
  have kp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have nn (i j) : 0 ≤ inc B i j := by unfold inc; split <;> norm_num
  have nz (i) : ∃ j, 0 < inc B i j := by
    by_contra! he
    have z : (∑ j, inc B i j) ≤ 0 := sum_nonpos fun j _ => he j
    rw [inc_sum] at z
    have := degree_two_le B h hk hkv i
    exact (not_lt.mpr z) (by exact_mod_cast (show 0 < degree B i by omega))
  obtain ⟨s,w,c,p,tot,col⟩ := sparse_weights (inc B) nn nz univ (fun _ => 15/(k : ℚ))
    (fun _ _ => div_pos (by norm_num) kp)
  refine ⟨s,w,c,p,le_trans ?_ tot,fun j => (col j).trans ?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ kp,mul_comm (v : ℚ)]
    exact_mod_cast ratio
  · rw [← mul_sum,block_sum B h,div_mul_cancel₀ _ kp.ne']

theorem excess_unit (B : Fin b → Finset (Fin v)) (x y : Fin v)
    (hp : 0 < excess B x y) : 1 ≤ excess B x y := by
  have eq : excess B x y =
      ((univ.filter fun j => x ∈ B j ∧ y ∈ B j).card : ℚ)-1 := by
    unfold excess
    rw [← sum_boole]
    congr 1
    exact sum_congr rfl fun _ _ => by unfold inc; split_ifs <;> simp_all
  rw [eq] at hp ⊢
  have e := sub_pos.mp hp
  have l : 1 < (univ.filter fun j => x ∈ B j ∧ y ∈ B j).card := by exact_mod_cast e
  linarith only [show (2 : ℚ) ≤ (univ.filter fun j => x ∈ B j ∧ y ∈ B j).card by exact_mod_cast l]

theorem load_identities (s : Finset (Fin v)) (w : Fin v → ℚ)
    (col : ∀ j, ∑ i ∈ s, w i * inc B i j = 15) :
    (∑ i ∈ s, w i * degree B i) = b * (15 : ℚ) ∧
    ∀ i, (∑ x ∈ s, w x * excess B i x) =
      15 * (degree B i : ℚ) - ∑ x ∈ s, w x := by
  constructor
  · simp_rw [← inc_sum,mul_sum]
    rw [sum_comm]
    simp [col]
  intro i
  simp only [excess,mul_sub,mul_one,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  simp_rw [mul_left_comm (w _) (inc B i _), ← mul_sum,col,← sum_mul,inc_sum,mul_comm]

theorem pair_le_sum {X : Type} [DecidableEq X] {s : Finset X} (f : X → ℚ)
    (nn : ∀ i ∈ s, 0 ≤ f i) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    f x + f y ≤ ∑ i ∈ s, f i := by
  rw [← sum_erase_add _ _ hy]
  exact add_le_add_right (single_le_sum (fun i hi => nn i (mem_erase.mp hi).2)
    (mem_erase.mpr ⟨ne,hx⟩)) _

end General

namespace General
open Finset
variable {X : Type}

theorem degree_cap {p : ℕ} {w T : ℚ} (hw : 0 < w) (ht : 56 ≤ T)
    (cap : w * ((p : ℚ)-1) ≤ 15*p-T) (hp : 2 ≤ p) :
    4 ≤ p ∧ (p = 4 → w ≤ 4/3) ∧ (5 ≤ p → w ≤ 19/4 + w*((p : ℚ)-5)/2) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    have : (p : ℚ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
    nlinarith only [cap,ht,this,mul_pos hw (show (0 : ℚ) < (p : ℚ)-1 by linarith)]
  · rintro rfl
    norm_num at cap
    linarith
  intro hi
  by_cases e : p = 5
  · subst p; norm_num at *; linarith
  by_cases e : p = 6
  · subst p; norm_num at *; linarith
  have l : (7 : ℚ) ≤ p := by exact_mod_cast (show 7 ≤ p by omega)
  nlinarith only [mul_le_mul_of_nonneg_left l hw.le]

theorem type_counts (s : Finset X) (w : X → ℚ) (p : X → ℕ)
    (size : s.card ≤ 18) (pos : ∀ i ∈ s, 0 < w i)
    (total : 56 ≤ (∑ i ∈ s, w i))
    (mass : (∑ i ∈ s, w i * p i) ≤ 270)
    (hp : ∀ i ∈ s, 2 ≤ p i)
    (cap : ∀ i ∈ s, w i * ((p i : ℚ)-1) ≤ 15*p i - ∑ x ∈ s, w x) :
    let l := s.filter fun i => p i = 4
    let h := s.filter fun i => ¬ p i = 4
    l.card = 8 ∧ h.card = 10 ∧ (∀ i ∈ h, p i = 5) := by
  intro l h
  let e (i) := w i*((p i : ℚ)-5)
  have partition (f : X → ℚ) : (∑ i ∈ l, f i) + (∑ i ∈ h, f i) = ∑ i ∈ s, f i :=
    sum_filter_add_sum_filter_not _ _ _
  have size' : (l.card : ℚ) + h.card ≤ 18 := by
    have t := partition (fun _ => 1)
    simp at t
    exact t.le.trans (by exact_mod_cast size)
  have item (i) (hi : i ∈ s) := degree_cap (pos i hi) total (cap i hi) (hp i hi)
  have high (i) (hi : i ∈ h) : 5 ≤ p i :=
    lt_of_le_of_ne (item i (mem_filter.mp hi).1).1 (Ne.symm (mem_filter.mp hi).2)
  have en (i) (hi : i ∈ h) : 0 ≤ e i := mul_nonneg (pos i (mem_filter.mp hi).1).le
    (sub_nonneg.mpr (by exact_mod_cast high i hi))
  have lc : (∑ i ∈ l, w i) ≤ l.card * (4/3 : ℚ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (item i (mem_filter.mp hi).1).2.1 (mem_filter.mp hi).2
  have hc (i) (hi : i ∈ h) : w i ≤ 19/4 + e i/2 :=
    (item i (mem_filter.mp hi).1).2.2 (high i hi)
  have hs : (∑ i ∈ h, w i) ≤ h.card * (19/4 : ℚ) + (∑ i ∈ h, e i)/2 := by
    have := sum_le_sum hc
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul] using this
  have es : (∑ i ∈ h, e i) ≤ (∑ i ∈ l, w i)-10 := by
    have eq : (∑ i ∈ l, e i) = -(∑ i ∈ l, w i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by simp [e,(mem_filter.mp hi).2]; ring
    have part := partition e
    rw [eq] at part
    have id : (∑ i ∈ s, e i) = (∑ i ∈ s, w i*p i) - (∑ i ∈ s, w i)*5 := by
      simp only [e,mul_sub,sum_sub_distrib,← sum_mul]
    linarith only [part,id,total,mass]
  have el := sum_nonneg en
  have lo : l.card = 8 := by
    have low : (7:ℚ) < l.card := by linarith only [lc,el,es]
    have up : (l.card : ℚ) < 9 := by linarith only [lc,hs,es,size',total,partition w]
    have : 7 < l.card := by exact_mod_cast low
    have : l.card < 9 := by exact_mod_cast up
    omega
  rw [lo,Nat.cast_ofNat] at lc size'
  have hi : h.card = 10 := by
    have low : (9 : ℚ) < h.card := by linarith only [lc,hs,es,total,partition w]
    have up : (h.card : ℚ) ≤ 10 := by linarith only [size']
    have : 9 < h.card := by exact_mod_cast low
    have : h.card ≤ 10 := by exact_mod_cast up
    omega
  refine ⟨lo,hi,?_⟩
  intro i hmem
  by_contra ne
  have ge : (6:ℚ) ≤ p i := by exact_mod_cast (show 6 ≤ p i by have := high i hmem; omega)
  have le : w i ≤ e i := by
    unfold e
    nlinarith only [mul_le_mul_of_nonneg_left ge (pos i (mem_filter.mp hmem).1).le]
  have bound := single_le_sum (f := fun j => 19/4 + e j/2 - w j)
    (fun j hj => sub_nonneg.mpr (hc j hj)) hmem
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hi,
    div_eq_mul_inv,← sum_mul] at bound
  norm_num at bound
  linarith only [le,bound,lc,es,single_le_sum en hmem,total,partition w]

end General

namespace General
open Finset
variable {v b k : ℕ}

/- An exclusion for the entire ratio interval above and including 56/15. -/
set_option maxHeartbeats 1600000 in
theorem barrier19 (hk : 2 ≤ k) (hkv : k < v) (ratio : 56*k ≤ 15*v) :
    ∀ b < 19, ¬ Feasible v k b := by
  rintro b hb ⟨B,c⟩
  obtain ⟨s,w,sc,pos,total,col⟩ := normalized_support c hk hkv ratio
  let T := ∑ x ∈ s, w x
  let l := s.filter fun i => degree B i = 4
  let h := s.filter fun i => ¬ degree B i = 4
  let L := ∑ x ∈ l, w x
  let R := ∑ x ∈ h, w x
  have part (f : Fin v → ℚ) : (∑ i ∈ l, f i) + (∑ i ∈ h, f i) = ∑ i ∈ s, f i :=
    sum_filter_add_sum_filter_not _ _ _
  have splitT : L+R=T := part w
  have tt : 56 ≤ T := total
  obtain ⟨mass,row⟩ := load_identities s w col
  have nn (i x) (hx : x ∈ s) : 0 ≤ w x * excess B i x :=
    mul_nonneg (pos x hx).le (excess_nonneg B c (by omega) i x)
  have cap (i) (hi : i ∈ s) : w i * ((degree B i : ℚ)-1) ≤ 15*degree B i-T := by
    have le := single_le_sum (nn i) hi
    rw [row,excess_diag] at le
    exact le
  have upper : (b : ℚ) ≤ 18 := by exact_mod_cast (show b ≤ 18 by omega)
  obtain ⟨lc,hc,five⟩ := type_counts s w (degree B) (by omega) pos total
    (by linarith only [mass,upper]) (fun i _ => degree_two_le B c hk hkv i) cap
  change l.card = 8 at lc
  change h.card = 10 at hc
  change ∀ i ∈ h, degree B i = 5 at five
  have card := part (fun _ => 1)
  simp [lc,hc] at card
  have bc : b = 18 := by
    have : 18 = s.card := by exact_mod_cast card
    omega
  have four (i) (hi : i ∈ l) : degree B i = 4 := (mem_filter.mp hi).2
  have eq : 4*L+5*R=270 := by
    have p := part (fun i => w i * degree B i)
    have el : (∑ i ∈ l, w i * degree B i) = L*4 := by
      unfold L; rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [four i hi]
    have eh : (∑ i ∈ h, w i * degree B i) = R*5 := by
      unfold R; rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [five i hi]
    rw [el,eh,mass,bc] at p
    norm_num at p
    linarith only [p]
  have low (i) (hi : i ∈ l) : 0 ≤ 4/3-w i := by
    have e := cap i (mem_filter.mp hi).1
    rw [four i hi] at e
    norm_num at e
    linarith only [tt,e]
  have high (i) (hi : i ∈ h) : 0 ≤ (75-T)/4-w i := by
    have e := cap i (mem_filter.mp hi).1
    rw [five i hi] at e
    norm_num at e
    linarith only [e]
  have small : T < 225/4 := by
    have p := sum_nonneg low
    rw [sum_sub_distrib,sum_const,lc,nsmul_eq_mul] at p
    norm_num at p
    change L ≤ 32/3 at p
    linarith only [eq,p,splitT]
  have overlap (i j) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (he : 0 < excess B i j) :
      w i * ((degree B i : ℚ)-1) + w j ≤ 15*degree B i - T := by
    have a := pair_le_sum _ (nn i) hi hj ne
    rw [row,excess_diag] at a
    have e := mul_le_mul_of_nonneg_left (excess_unit B i j he) (pos j hj).le
    rw [mul_one] at e
    exact (add_le_add_left e _).trans a
  have unique (i) (hi : i ∈ h) (j) (hj : j ∈ s) (ne : i ≠ j) : excess B i j = 0 := by
    apply le_antisymm _ (excess_nonneg B c (by omega) i j)
    apply le_of_not_gt
    intro he
    have sym : excess B j i = excess B i j := by
      unfold excess
      exact congrArg (fun a : ℚ => a-1) (sum_congr rfl fun _ _ => mul_comm _ _)
    have a := overlap j i hj (mem_filter.mp hi).1 ne.symm (by rw [sym]; exact he)
    by_cases d : degree B j = 4
    · have jl : j ∈ l := mem_filter.mpr ⟨hj,d⟩
      have e := single_le_sum low jl
      have f := single_le_sum high hi
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,lc] at e
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at f
      rw [d] at a
      norm_num at e f a
      unfold L R at splitT eq
      linarith only [a,e,f,tt,splitT,eq,small]
    · have jh : j ∈ h := mem_filter.mpr ⟨hj,d⟩
      have e := pair_le_sum _ high hi jh ne
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at e
      have f := overlap i j (mem_filter.mp hi).1 hj ne he
      rw [five j jh] at a
      rw [five i hi] at f
      norm_num at e a f
      unfold R at splitT eq
      linarith only [e,a,f,small,splitT,eq]
  have sat (i) (hi : i ∈ h) : w i * 4 = 75-T := by
    have a := row i
    rw [sum_eq_single_of_mem i (mem_filter.mp hi).1 (fun j hj ne => by
      rw [unique i hi j hj ne.symm,mul_zero]),excess_diag,five i hi] at a
    norm_num at a
    exact a
  have f := sum_congr (s₁ := h) rfl sat
  rw [← sum_mul,sum_const,hc,nsmul_eq_mul] at f
  norm_num at f
  unfold R at splitT eq
  linarith only [f,eq,splitT,tt]

end General

namespace General

/-- A nonzero intersection of two bounded masks supplies a common block index. -/
theorem common_bit {b a c : ℕ} (ha : a < 2 ^ b) (hne : a &&& c ≠ 0) :
    ∃ j : Fin b, a.testBit j.val = true ∧ c.testBit j.val = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < b
  · cases h₁ : a.testBit i <;> cases h₂ : c.testBit i <;> try rfl
    exact (h ⟨⟨i, hi⟩, h₁, h₂⟩).elim
  · have hi' : b ≤ i := Nat.le_of_not_lt hi
    have lt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi')
    rw [Nat.testBit_lt_two_pow lt]
    rfl

/-- Each mask records the indices of the blocks containing the point. -/
theorem pairs_of_masks {v b : ℕ} (labels : Fin b → List ℕ) (mask : Fin v → ℕ)
    (bound : ∀ x, mask x < 2 ^ b)
    (valid : ∀ x j, (mask x).testBit j.val = true ↔ x.val ∈ labels j)
    (meet : ∀ x y, mask x &&& mask y ≠ 0) (x y : Fin v) :
    ∃ j : Fin b, x.val ∈ labels j ∧ y.val ∈ labels j := by
  obtain ⟨j, hx, hy⟩ := common_bit (bound x) (meet x y)
  exact ⟨j, (valid x j).mp hx, (valid y j).mp hy⟩

end General

-- Generated from blocks.txt with one subtracted from every label.
namespace General.C71_19

def rows : List (List Nat) := [
  [1, 3, 5, 16, 17, 20, 21, 24, 28, 29, 38, 42, 45, 46, 52, 57, 62, 68, 69],
  [12, 14, 18, 23, 30, 32, 34, 36, 37, 42, 46, 47, 48, 57, 58, 59, 61, 63, 65],
  [6, 7, 10, 12, 13, 23, 24, 31, 34, 43, 44, 46, 48, 49, 51, 55, 59, 60, 64],
  [0, 1, 4, 8, 11, 12, 16, 19, 23, 28, 34, 39, 45, 48, 50, 52, 56, 59, 62],
  [4, 6, 8, 10, 11, 13, 19, 22, 25, 40, 42, 50, 51, 53, 56, 57, 64, 66, 67],
  [1, 6, 7, 18, 20, 21, 29, 30, 31, 32, 38, 39, 43, 44, 51, 55, 61, 63, 65],
  [0, 1, 2, 4, 18, 19, 24, 30, 32, 33, 40, 41, 46, 50, 54, 56, 61, 63, 70],
  [2, 6, 14, 16, 28, 33, 36, 37, 41, 45, 47, 49, 51, 52, 54, 58, 60, 62, 70],
  [3, 4, 5, 7, 9, 17, 19, 31, 36, 37, 43, 44, 47, 50, 55, 56, 58, 68, 69],
  [0, 8, 10, 13, 20, 21, 29, 36, 37, 38, 39, 40, 42, 47, 49, 57, 58, 60, 64],
  [1, 9, 11, 15, 22, 24, 25, 26, 27, 35, 36, 37, 39, 46, 47, 53, 58, 66, 67],
  [2, 3, 5, 8, 10, 13, 14, 17, 24, 33, 39, 41, 46, 54, 64, 65, 68, 69, 70],
  [2, 12, 20, 21, 22, 23, 25, 29, 33, 34, 38, 41, 48, 53, 54, 59, 66, 67, 70],
  [3, 5, 8, 11, 17, 18, 22, 25, 30, 32, 49, 53, 60, 61, 63, 66, 67, 68, 69],
  [1, 4, 9, 11, 14, 15, 19, 20, 21, 26, 27, 29, 35, 38, 49, 50, 56, 60, 65],
  [1, 9, 10, 13, 15, 16, 18, 26, 27, 28, 30, 32, 35, 45, 52, 61, 62, 63, 64],
  [0, 3, 5, 6, 9, 12, 15, 17, 23, 26, 27, 34, 35, 40, 48, 51, 59, 68, 69],
  [0, 7, 14, 16, 22, 25, 28, 31, 40, 43, 44, 45, 52, 53, 55, 62, 65, 66, 67],
  [2, 7, 8, 9, 11, 15, 26, 27, 31, 33, 35, 41, 42, 43, 44, 54, 55, 57, 70]
]

theorem table_valid : rows.length = 19 ∧ ∀ r ∈ rows,
    r.length = 19 ∧ r.Nodup ∧ ∀ n ∈ r, n < 71 := by decide +kernel

def labels (j : Fin 19) : List Nat := rows.get ⟨j.val, j.isLt⟩

def witness (j : Fin 19) : Finset (Fin 71) :=
  Finset.univ.filter fun x => x.val ∈ labels j

set_option maxHeartbeats 8000000 in
theorem block_sizes : ∀ j, (witness j).card = 19 := by decide +kernel

def masks : List Nat := [197192, 50281, 268480, 76033, 16728, 76033, 65716, 393508, 272920, 378112, 35348, 287768, 69646, 35348, 149634, 377856, 163977, 76033, 41058, 16728, 21025, 21025, 144400, 69646, 3141, 144400, 377856, 377856, 163977, 21025, 41058, 393508, 41058, 268480, 69646, 377856, 1922, 1922, 21025, 3624, 197200, 268480, 262675, 393508, 393508, 163977, 3143, 1922, 69646, 25220, 16728, 65716, 163977, 144400, 268480, 393508, 16728, 262675, 1922, 69646, 25220, 41058, 163977, 41058, 35348, 149538, 144400, 144400, 76033, 76033, 268480]

def mask (x : Fin 71) := masks.get ⟨x.val, x.isLt⟩

theorem mask_bound : ∀ x, mask x < 2 ^ 19 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem mask_valid : ∀ (x : Fin 71) (j : Fin 19),
    (mask x).testBit j.val = true ↔ x.val ∈ labels j := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem mask_meet : ∀ x y, mask x &&& mask y ≠ 0 := by decide +kernel

theorem label_pairs : ∀ x y : Fin 71, ∃ j : Fin 19,
    x.val ∈ labels j ∧ y.val ∈ labels j :=
  pairs_of_masks labels mask mask_bound mask_valid mask_meet

theorem witness_covers : Covers 19 witness := by
  refine ⟨block_sizes, fun x y _ => ?_⟩
  simpa [witness] using label_pairs x y

theorem upper : Feasible 71 19 19 := ⟨witness, witness_covers⟩

end General.C71_19

namespace General
open Finset
variable {s v k m q V K : ℕ}

/-- Copy number, then original point. -/
def blowUp (s : ℕ) (B : Fin m → Finset (Fin v)) (j : Fin m) :=
  ((univ : Finset (Fin s)) ×ˢ B j).map finProdFinEquiv.toEmbedding

theorem blowUp_mem (B : Fin m → Finset (Fin v)) (j : Fin m) (x : Fin (s*v)) :
    x ∈ blowUp s B j ↔ (finProdFinEquiv.symm x).2 ∈ B j := by
  simp [blowUp,mem_map_equiv]

theorem blowUp_covers {B : Fin m → Finset (Fin v)} (h : Covers k B)
    (hv : 2 ≤ v) (s : ℕ) : Covers (s*k) (blowUp s B) := by
  constructor
  · intro j
    simp [blowUp,h.1]
  intro x y _
  simp only [blowUp_mem]
  let a := (finProdFinEquiv.symm x).2
  let b := (finProdFinEquiv.symm y).2
  change ∃ j, a ∈ B j ∧ b ∈ B j
  by_cases e : a = b
  · let c : Fin v := if a.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : a ≠ c := by
      intro he
      have := congrArg Fin.val he
      unfold c at this
      split at this <;> simp_all
    obtain ⟨j,hj,_⟩ := h.2 a c ne
    exact ⟨j,hj,e ▸ hj⟩
  exact h.2 a b e

theorem scale_upper (hv : 2 ≤ v) (h : Feasible v k m) (s : ℕ) :
    Feasible (s*v) (s*k) m := by
  obtain ⟨B,c⟩ := h
  exact ⟨_,blowUp_covers c hv s⟩

end General

namespace General
variable {v k : ℕ}

theorem family_barrier (hk : 2 ≤ k) (hkv : k < v) (ratio : 56*k ≤ 15*v)
    (upper : Feasible v k 19) (s : ℕ) (hs : 0 < s) :
    Feasible (s*v) (s*k) 19 ∧ ∀ b < 19, ¬ Feasible (s*v) (s*k) b := by
  refine ⟨scale_upper (by omega) upper s,barrier19 (hk.trans (Nat.le_mul_of_pos_left _ hs))
    (Nat.mul_lt_mul_of_pos_left hkv hs) ?_⟩
  rw [mul_left_comm 56, mul_left_comm 15]
  exact Nat.mul_le_mul_left _ ratio

theorem family_C71_19 (s : ℕ) (hs : 0 < s) :
    Feasible (s*71) (s*19) 19 ∧ ∀ b < 19, ¬ Feasible (s*71) (s*19) b :=
  family_barrier (by decide) (by decide) (by decide) C71_19.upper s hs

theorem exact_C71_19 : Feasible 71 19 19 ∧ ∀ b < 19, ¬ Feasible 71 19 b := by
  simpa using family_C71_19 1 (by decide)

end General
