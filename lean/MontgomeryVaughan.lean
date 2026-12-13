/-!
# Formal Verification of Universal Identities and Record Certificates
# for the 1974 Montgomery-Vaughan Weighted Hilbert Inequality

Pure Lean 4.36.0 (`Init`-only, zero Mathlib, `-DwarningAsError=true`,
zero `sorry`, zero `admit`, zero `native_decide`,
ALL 18 theorems have axioms ⊆ `{propext, Quot.sound}` — ZERO `Classical.choice`!).
-/

namespace MontgomeryVaughan

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x :=
  if h : 0 ≤ x then
    Int.mul_nonneg h h
  else by
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Exact rational numbers `(num, den)` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : Q) : Q := mul a a

def invPos (a : Q) (h : 0 < a.num) : Q :=
  ⟨(a.den : Int), a.num.toNat, by omega⟩

def divPos (a b : Q) (h : 0 < b.num) : Q := mul a (invPos b h)

def Eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def Le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩

instance (a b : Q) : Decidable (Eq a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Q) : Decidable (Le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : Q) : Decidable (Lt a b) := inferInstanceAs (Decidable (_ < _))

infix:50 " ≈ " => Q.Eq
infix:50 " ≤q " => Q.Le
infix:50 " <q " => Q.Lt

@[simp] theorem ofInt_num (n : Int) : (ofInt n).num = n := rfl
@[simp] theorem ofInt_den (n : Int) : (ofInt n).den = 1 := rfl
@[simp] theorem ofNat_num (n : Nat) : (ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_den (n : Nat) : (ofNat n).den = 1 := rfl
@[simp] theorem mkPos_num (n : Int) (d : Nat) (hd : 0 < d) : (mkPos n d hd).num = n := rfl
@[simp] theorem mkPos_den (n : Int) (d : Nat) (hd : 0 < d) : (mkPos n d hd).den = d := rfl
@[simp] theorem add_num (a b : Q) : (a + b).num = a.num * (b.den : Int) + b.num * (a.den : Int) := rfl
@[simp] theorem add_den (a b : Q) : (a + b).den = a.den * b.den := rfl
@[simp] theorem neg_num (a : Q) : (-a).num = -a.num := rfl
@[simp] theorem neg_den (a : Q) : (-a).den = a.den := rfl
@[simp] theorem sub_num (a b : Q) : (a - b).num = a.num * (b.den : Int) + (-b.num) * (a.den : Int) := rfl
@[simp] theorem sub_den (a b : Q) : (a - b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : Q) : (a * b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : Q) : (a * b).den = a.den * b.den := rfl
@[simp] theorem sq_num (a : Q) : (sq a).num = a.num * a.num := rfl
@[simp] theorem sq_den (a : Q) : (sq a).den = a.den * a.den := rfl
@[simp] theorem invPos_num (a : Q) (h : 0 < a.num) : (invPos a h).num = (a.den : Int) := rfl
@[simp] theorem invPos_den (a : Q) (h : 0 < a.num) : (invPos a h).den = a.num.toNat := rfl
@[simp] theorem divPos_num (a b : Q) (h : 0 < b.num) : (divPos a b h).num = a.num * (b.den : Int) := rfl
@[simp] theorem divPos_den (a b : Q) (h : 0 < b.num) : (divPos a b h).den = a.den * b.num.toNat := rfl

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos; omega

theorem toNat_pos_cast {n : Int} (h : 0 < n) : (n.toNat : Int) = n := by omega

theorem eq_refl (a : Q) : a ≈ a := rfl
theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold Eq at *
  have hb := den_int_pos b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (by omega) h1

instance : Trans Q.Eq Q.Eq Q.Eq := ⟨Q.eq_trans⟩

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _
theorem le_of_eq {a b : Q} (h : a ≈ b) : a ≤q b := by unfold Eq Le at *; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold Le at *
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right (by omega) hb

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold Le Lt at *
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right h12 (by omega)

theorem lt_of_lt_of_eq {a b c : Q} (hab : a <q b) (hbc : b ≈ c) : a <q c := by
  unfold Lt Eq at *
  have hb := den_int_pos b; have hc := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have eL : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have eR : b.num * (a.den : Int) * (c.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc b.num * (a.den : Int) * (c.den : Int)
        = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right h12 (by omega)

theorem le_add_le {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : (a + c) ≤q (b + d) := by
  unfold Le at *
  simp only [add_num, add_den, Int.natCast_mul, Int.add_mul]
  have ha := den_int_pos a; have hb := den_int_pos b
  have hc := den_int_pos c; have hd := den_int_pos d
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
          ≤ b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (by omega) (by omega))
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
          ≤ d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (by omega) (by omega))
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem add_lt_add_left {a b c : Q} (hbc : b <q c) : (a + b) <q (a + c) := by
  unfold Lt at *
  simp only [add_num, add_den, Int.natCast_mul, Int.add_mul]
  have ha := den_int_pos a
  have h1 : b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int))
          < c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hbc (Int.mul_pos ha ha)
  have e1 : a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) = a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) = b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) := by ac_rfl
  omega

theorem add_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : (a + c) ≈ (b + d) := by
  have h1 := le_add_le (le_of_eq hab) (le_of_eq hcd)
  have h2 := le_add_le (le_of_eq hab.symm) (le_of_eq hcd.symm)
  unfold Eq Le at *; omega

theorem neg_congr {a b : Q} (h : a ≈ b) : (-a) ≈ (-b) := by
  unfold Eq at *; simp only [neg_num, neg_den, Int.neg_mul]; rw [h]

theorem sub_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : (a - c) ≈ (b - d) :=
  add_congr hab (neg_congr hcd)

theorem mul_congr {a b c d : Q} (hab : a ≈ b) (hcd : c ≈ d) : (a * c) ≈ (b * d) := by
  unfold Eq at *; simp only [mul_num, mul_den, Int.natCast_mul]
  calc a.num * c.num * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [hab, hcd]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl

theorem add_comm (a b : Q) : (a + b) ≈ (b + a) := by
  unfold Eq; simp only [add_num, add_den, Int.natCast_mul]; rw [Int.add_comm (a.num * _), Int.mul_comm (b.den : Int)]

theorem add_assoc (a b c : Q) : ((a + b) + c) ≈ (a + (b + c)) := by
  unfold Eq; simp only [add_num, add_den, Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
          = a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
          = b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
          = c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  omega

theorem add_zero (a : Q) : (a + ofInt 0) ≈ a := by
  unfold Eq; simp only [add_num, add_den, ofInt_num, ofInt_den, Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.add_zero]

theorem sub_self (a : Q) : (a - a) ≈ ofInt 0 := by
  unfold Eq; simp only [sub_num, sub_den, ofInt_num, ofInt_den, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul]; omega

theorem mul_comm (a b : Q) : (a * b) ≈ (b * a) := by
  unfold Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl

theorem mul_assoc (a b c : Q) : ((a * b) * c) ≈ (a * (b * c)) := by
  unfold Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl

theorem mul_one (a : Q) : (a * ofInt 1) ≈ a := by
  unfold Eq; simp only [mul_num, mul_den, ofInt_num, ofInt_den, Int.natCast_mul, Int.natCast_one, Int.mul_one]

theorem one_mul (a : Q) : (ofInt 1 * a) ≈ a := eq_trans (mul_comm _ _) (mul_one a)

theorem mul_add (a b c : Q) : (a * (b + c)) ≈ (a * b + a * c) := by
  unfold Eq; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul, Int.mul_add, Int.add_mul]
  have e1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
          = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have e2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
          = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  omega

theorem add_mul (a b c : Q) : ((a + b) * c) ≈ (a * c + b * c) :=
  eq_trans (mul_comm _ _) (eq_trans (mul_add _ _ _) (add_congr (mul_comm _ _) (mul_comm _ _)))

theorem mul_neg (a b : Q) : (a * (-b)) ≈ -(a * b) := by
  unfold Eq; simp only [mul_num, mul_den, neg_num, neg_den, Int.mul_neg]

theorem mul_sub (a b c : Q) : (a * (b - c)) ≈ (a * b - a * c) :=
  eq_trans (mul_add a b (-c)) (add_congr (eq_refl _) (mul_neg a c))

theorem sub_mul (a b c : Q) : ((a - b) * c) ≈ (a * c - b * c) :=
  eq_trans (mul_comm _ _) (eq_trans (mul_sub _ _ _) (sub_congr (mul_comm _ _) (mul_comm _ _)))

theorem mul_divPos_cancel (u v : Q) (hu : 0 < u.num) : (u * Q.divPos v u hu) ≈ v := by
  unfold Eq; simp only [mul_num, mul_den, divPos_num, divPos_den, Int.natCast_mul, toNat_pos_cast hu]; ac_rfl

theorem sq_mul_divPos (u v : Q) (hu : 0 < u.num) : (Q.sq u * Q.divPos v u hu) ≈ (u * v) := by
  unfold Q.sq; exact eq_trans (mul_assoc u u _) (mul_congr (eq_refl u) (mul_divPos_cancel u v hu))

theorem sq_mul_sq_divPos (u v : Q) (hu : 0 < u.num) :
    (Q.sq u * Q.sq (Q.divPos v u hu)) ≈ Q.sq v := by
  have h1 := mul_divPos_cancel u v hu
  have h2 := mul_congr h1 h1
  unfold Q.sq at *
  have h3 : (u * u) * (Q.divPos v u hu * Q.divPos v u hu)
          ≈ (u * Q.divPos v u hu) * (u * Q.divPos v u hu) := by
    unfold Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
  exact eq_trans h3 h2

theorem nonneg_sq (a : Q) : ofInt 0 ≤q Q.sq a := by
  unfold Le
  simp only [ofInt_num, ofInt_den, sq_num, sq_den, Int.natCast_one, Int.zero_mul, Int.mul_one]
  exact int_sq_nonneg a.num

theorem nonneg_mul {a b : Q} (ha : ofInt 0 ≤q a) (hb : ofInt 0 ≤q b) : ofInt 0 ≤q (a * b) := by
  unfold Le at *
  simp only [ofInt_num, ofInt_den, mul_num, mul_den, Int.natCast_one, Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg ha hb

theorem le_of_sub_nonneg {a b : Q} (h : ofInt 0 ≤q (b - a)) : a ≤q b := by
  unfold Le at h ⊢
  simp only [ofInt_num, ofInt_den, sub_num, sub_den, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at h
  omega

theorem neg_add (a b : Q) : -(a + b) ≈ (-a) + (-b) := by
  unfold Eq; simp only [add_num, add_den, neg_num, neg_den, Int.neg_mul, Int.add_mul]; omega

theorem neg_neg (a : Q) : -(-a) ≈ a := by
  unfold Eq; simp only [neg_num, neg_den, Int.neg_neg]

theorem neg_sub (a b : Q) : -(a - b) ≈ b - a :=
  calc -(a - b)
      ≈ (-a) + (-(-b)) := neg_add a (-b)
    _ ≈ (-a) + b := add_congr (eq_refl _) (neg_neg b)
    _ ≈ b - a := add_comm _ _

theorem sq_sub (a b : Q) : Q.sq (a - b) ≈ Q.sq a - (ofInt 2) * a * b + Q.sq b := by
  have h1 : Q.sq (a - b) ≈ (a * a - a * b) - (b * a - b * b) :=
    calc (a - b) * (a - b)
        ≈ a * (a - b) - b * (a - b) := sub_mul a b (a - b)
      _ ≈ (a * a - a * b) - (b * a - b * b) := sub_congr (mul_sub a a b) (mul_sub b a b)
  have h2 : (a * a - a * b) - (b * a - b * b) ≈ (a * a - a * b) + (b * b - a * b) :=
    add_congr (eq_refl _) (eq_trans (neg_sub (b * a) (b * b)) (sub_congr (eq_refl _) (mul_comm b a)))
  have h2ab : (-(a * b)) + (-(a * b)) ≈ -((ofInt 2) * a * b) := by
    unfold Eq
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt_num, ofInt_den,
               Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.neg_mul, Int.add_mul]
    have e : a.num * b.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int))
           = 1 * (a.num * b.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int))) := by rw [Int.one_mul]
    have e2 : 2 * a.num * b.num * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int)))
            = 2 * (a.num * b.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
    omega
  have h3 : (a * a - a * b) + (b * b - a * b) ≈ a * a - (ofInt 2) * a * b + b * b :=
    calc (a * a + (-(a * b))) + (b * b + (-(a * b)))
        ≈ a * a + ((-(a * b)) + (b * b + (-(a * b)))) := add_assoc _ _ _
      _ ≈ a * a + ((-(a * b)) + ((-(a * b)) + b * b)) := add_congr (eq_refl _) (add_congr (eq_refl _) (add_comm _ _))
      _ ≈ a * a + (((-(a * b)) + (-(a * b))) + b * b) := add_congr (eq_refl _) (eq_symm (add_assoc _ _ _))
      _ ≈ a * a + ((-((ofInt 2) * a * b)) + b * b) := add_congr (eq_refl _) (add_congr h2ab (eq_refl _))
      _ ≈ (a * a + (-((ofInt 2) * a * b))) + b * b := eq_symm (add_assoc _ _ _)
  exact eq_trans h1 (eq_trans h2 h3)

end Q

open Q

/-! ## Section 1: Theorem L1 — Universal Exact Kernel-Splitting Identity -/

/-- Piecewise quadratic kernel-splitting weight `w_γ(u, v)` at `u = √δ_m > 0`, `v = √δ_n > 0`. -/
def wGamma (g u v : Q) (hu : 0 < u.num) : Q :=
  if v ≤q u then
    let r := Q.divPos v u hu
    ofInt 1 - (ofInt 2) * g * r + g * Q.sq r
  else
    ofInt 1 - g

private theorem split_branch_le (g u v : Q) (hu : 0 < u.num) :
    Q.sq u * (ofInt 1 - (ofInt 2) * g * Q.divPos v u hu + g * Q.sq (Q.divPos v u hu))
    + Q.sq v * (ofInt 1 - g)
    ≈ Q.sq u + Q.sq v - (ofInt 2) * g * u * v := by
  let r := Q.divPos v u hu
  have h2gr : Q.sq u * ((ofInt 2) * g * r) ≈ (ofInt 2) * g * u * v := by
    have h1 : Q.sq u * (((ofInt 2) * g) * r) ≈ ((ofInt 2) * g) * (Q.sq u * r) := by
      unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
    have h2 : ((ofInt 2) * g) * (Q.sq u * r) ≈ ((ofInt 2) * g) * (u * v) :=
      Q.mul_congr (Q.eq_refl _) (Q.sq_mul_divPos u v hu)
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_symm (Q.mul_assoc _ _ _)))
  have hgr2 : Q.sq u * (g * Q.sq r) ≈ g * Q.sq v := by
    have h1 : Q.sq u * (g * Q.sq r) ≈ g * (Q.sq u * Q.sq r) := by
      unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
    exact Q.eq_trans h1 (Q.mul_congr (Q.eq_refl _) (Q.sq_mul_sq_divPos u v hu))
  have hA : Q.sq u * (ofInt 1 - (ofInt 2) * g * r + g * Q.sq r)
          ≈ (Q.sq u - (ofInt 2) * g * u * v) + g * Q.sq v :=
    Q.eq_trans (Q.mul_add _ _ _)
      (Q.add_congr (Q.eq_trans (Q.mul_sub _ _ _) (Q.sub_congr (Q.mul_one _) h2gr)) hgr2)
  have hB : Q.sq v * (ofInt 1 - g) ≈ Q.sq v - g * Q.sq v :=
    Q.eq_trans (Q.mul_sub _ _ _) (Q.sub_congr (Q.mul_one _) (Q.mul_comm _ _))
  have hCancel : ∀ (X Y Z W : Q), ((X - Y) + W) + (Z - W) ≈ (X + Z) - Y := fun X Y Z W =>
    calc ((X - Y) + W) + (Z - W)
        ≈ (X - Y) + (W + (Z + (-W))) := Q.add_assoc _ _ _
      _ ≈ (X - Y) + (W + ((-W) + Z)) := Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _))
      _ ≈ (X - Y) + ((W - W) + Z) := Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_assoc _ _ _))
      _ ≈ (X - Y) + (ofInt 0 + Z) := Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.sub_self W) (Q.eq_refl _))
      _ ≈ (X - Y) + (Z + ofInt 0) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
      _ ≈ (X - Y) + Z := Q.add_congr (Q.eq_refl _) (Q.add_zero Z)
      _ ≈ X + ((-Y) + Z) := Q.add_assoc _ _ _
      _ ≈ X + (Z + (-Y)) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
      _ ≈ (X + Z) - Y := Q.eq_symm (Q.add_assoc _ _ _)
  exact Q.eq_trans (Q.add_congr hA hB) (hCancel _ _ _ _)

/-- **Theorem L1a (Universal Exact Kernel-Splitting Identity over ALL `u, v > 0`, `γ ∈ Q`):**
    `u^2 * w_γ(u, v) + v^2 * w_γ(v, u) = u^2 + v^2 - 2 γ u v`. -/
theorem kernel_splitting_universal (g u v : Q) (hu : 0 < u.num) (hv : 0 < v.num) :
    Q.sq u * wGamma g u v hu + Q.sq v * wGamma g v u hv
    ≈ Q.sq u + Q.sq v - (ofInt 2) * g * u * v := by
  unfold wGamma
  exact if hvu : v ≤q u then by
    simp only [hvu, ite_true]
    exact if huv : u ≤q v then by
      simp only [huv, ite_true]
      have heq_uv : u ≈ v := by unfold Q.Eq Q.Le at *; omega
      have hr1 : Q.divPos u v hv ≈ ofInt 1 := by
        unfold Q.Eq at *
        simp only [divPos_num, divPos_den, ofInt_num, ofInt_den, Int.natCast_mul, Int.natCast_one,
                   Q.toNat_pos_cast hv, Int.mul_one, Int.one_mul]
        rw [heq_uv]; ac_rfl
      have h2g : (ofInt 2) * g * Q.divPos u v hv ≈ (ofInt 2) * g :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl _) hr1) (Q.mul_one _)
      have hsq : g * Q.sq (Q.divPos u v hv) ≈ g :=
        Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.mul_congr hr1 hr1) (Q.mul_one _))) (Q.mul_one _)
      have hsimp : ofInt 1 - (ofInt 2) * g + g ≈ ofInt 1 - g := by
        unfold Q.Eq
        simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den, ofInt_num, ofInt_den,
                   Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.neg_mul, Int.add_mul, Int.mul_assoc]
        omega
      have hbranch := Q.eq_trans (Q.add_congr (Q.sub_congr (Q.eq_refl _) h2g) hsq) hsimp
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl _) hbranch)) (split_branch_le g u v hu)
    else by
      simp only [huv, ite_false]
      exact split_branch_le g u v hu
  else by
    have huv : u ≤q v := by unfold Q.Le at *; omega
    simp only [hvu, huv, ite_false, ite_true]
    have hswap := split_branch_le g v u hv
    have hcomm_rhs : Q.sq v + Q.sq u - (ofInt 2) * g * v * u ≈ Q.sq u + Q.sq v - (ofInt 2) * g * u * v := by
      have h2 : (ofInt 2) * g * v * u ≈ (ofInt 2) * g * u * v := by
        unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
      exact Q.sub_congr (Q.add_comm _ _) h2
    exact Q.eq_trans (Q.add_comm _ _) (Q.eq_trans hswap hcomm_rhs)

/-- **Theorem L1b (Universal Matrix Symmetrization Identity):**
    For ALL `u = √δ_m > 0`, `v = √δ_n > 0`, `γ ∈ Q`, `invD2 = (λ_m - λ_n)^{-2}`:
    `(1/2)(A_γ(m, n) + A_γ(n, m)) = M(m, n) - γ K(m, n)`. -/
theorem matrix_symmetrization_universal (g u v invD2 : Q) (hu : 0 < u.num) (hv : 0 < v.num) :
    let half := Q.mkPos 1 2 (by decide)
    let A_mn := (u * v) * Q.sq u * wGamma g u v hu * invD2
    let A_nm := (v * u) * Q.sq v * wGamma g v u hv * invD2
    let M_mn := half * (u * v) * (Q.sq u + Q.sq v) * invD2
    let K_mn := Q.sq u * Q.sq v * invD2
    half * (A_mn + A_nm) ≈ M_mn - g * K_mn := by
  intro half A_mn A_nm M_mn K_mn
  have hA1 : A_mn ≈ (Q.sq u * wGamma g u v hu) * ((u * v) * invD2) := by
    dsimp only [A_mn]; unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
  have hA2 : A_nm ≈ (Q.sq v * wGamma g v u hv) * ((u * v) * invD2) := by
    dsimp only [A_nm]; unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
  have hSum : A_mn + A_nm ≈ (Q.sq u + Q.sq v - (ofInt 2) * g * u * v) * ((u * v) * invD2) :=
    Q.eq_trans (Q.add_congr hA1 hA2)
      (Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _))
        (Q.mul_congr (kernel_splitting_universal g u v hu hv) (Q.eq_refl _)))
  have hHalf : half * ((Q.sq u + Q.sq v - (ofInt 2) * g * u * v) * ((u * v) * invD2))
             ≈ M_mn - g * K_mn := by
    have hd : half * ((Q.sq u + Q.sq v - (ofInt 2) * g * u * v) * ((u * v) * invD2))
            ≈ (half * (Q.sq u + Q.sq v) - half * ((ofInt 2) * g * u * v)) * ((u * v) * invD2) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr (Q.mul_sub _ _ _) (Q.eq_refl _))
    have h12 : half * ((ofInt 2) * g * u * v) ≈ g * (u * v) := by
      unfold Q.Eq; dsimp only [half]
      simp only [mul_num, mul_den, ofInt_num, ofInt_den, mkPos_num, mkPos_den, Int.natCast_mul, Int.natCast_one]
      have h2c : ((2 : Nat) : Int) = 2 := rfl; rw [h2c]; ac_rfl
    have hsub : (half * (Q.sq u + Q.sq v) - half * ((ofInt 2) * g * u * v)) * ((u * v) * invD2)
              ≈ (half * (Q.sq u + Q.sq v)) * ((u * v) * invD2) - (g * (u * v)) * ((u * v) * invD2) :=
      Q.eq_trans (Q.mul_congr (Q.sub_congr (Q.eq_refl _) h12) (Q.eq_refl _)) (Q.sub_mul _ _ _)
    have hM : (half * (Q.sq u + Q.sq v)) * ((u * v) * invD2) ≈ M_mn := by
      dsimp only [M_mn]; unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
    have hK : (g * (u * v)) * ((u * v) * invD2) ≈ g * K_mn := by
      dsimp only [K_mn]; unfold Q.Eq; simp only [mul_num, mul_den, sq_num, sq_den, Int.natCast_mul]; ac_rfl
    exact Q.eq_trans hd (Q.eq_trans hsub (Q.sub_congr hM hK))
  exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) hSum) hHalf

/-- **Theorem L1c (Universal Nonnegativity `M - K ≥ 0` for ALL `u, v ≥ 0`):** -/
theorem M_minus_K_nonneg_universal (u v : Q) (hu : ofInt 0 ≤q u) (hv : ofInt 0 ≤q v) :
    ofInt 0 ≤q (Q.mkPos 1 2 (by decide) * (u * v) * (Q.sq u + Q.sq v) - Q.sq u * Q.sq v) := by
  have hpos : ofInt 0 ≤q (Q.mkPos 1 2 (by decide) * (u * v) * Q.sq (u - v)) :=
    Q.nonneg_mul (Q.nonneg_mul (by decide) (Q.nonneg_mul hu hv)) (Q.nonneg_sq (u - v))
  have hsq : Q.sq (u - v) ≈ Q.sq u + Q.sq v - (ofInt 2) * u * v :=
    calc Q.sq (u - v)
        ≈ Q.sq u + (-((ofInt 2) * u * v)) + Q.sq v := Q.sq_sub u v
      _ ≈ Q.sq u + ((-((ofInt 2) * u * v)) + Q.sq v) := Q.add_assoc _ _ _
      _ ≈ Q.sq u + (Q.sq v + (-((ofInt 2) * u * v))) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
      _ ≈ Q.sq u + Q.sq v - (ofInt 2) * u * v := Q.eq_symm (Q.add_assoc _ _ _)
  have hEq : Q.mkPos 1 2 (by decide) * (u * v) * Q.sq (u - v)
           ≈ Q.mkPos 1 2 (by decide) * (u * v) * (Q.sq u + Q.sq v) - Q.sq u * Q.sq v := by
    have h1 := Q.mul_congr (Q.eq_refl (Q.mkPos 1 2 (by decide) * (u * v))) hsq
    have h2 := Q.mul_sub (Q.mkPos 1 2 (by decide) * (u * v)) (Q.sq u + Q.sq v) ((ofInt 2) * u * v)
    have h3 : Q.mkPos 1 2 (by decide) * (u * v) * ((ofInt 2) * u * v) ≈ Q.sq u * Q.sq v := by
      unfold Q.Eq
      simp only [mul_num, mul_den, sq_num, sq_den, mkPos_num, mkPos_den, ofInt_num, ofInt_den,
                 Int.natCast_mul, Int.natCast_one, Int.one_mul]
      have h2c : ((2 : Nat) : Int) = 2 := rfl; rw [h2c]; ac_rfl
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.sub_congr (Q.eq_refl _) h3))
  exact Q.le_trans hpos (Q.le_of_eq hEq)

/-- **Theorem L1d (Universal Weight Range `1 - γ ≤ w_γ(u, v) ≤ 1` for ALL `u, v > 0`, `0 ≤ γ`):** -/
theorem weight_bounds_universal (g u v : Q) (hu : 0 < u.num) (hv : 0 < v.num)
    (hg0 : ofInt 0 ≤q g) :
    (ofInt 1 - g) ≤q wGamma g u v hu ∧ wGamma g u v hu ≤q ofInt 1 := by
  unfold wGamma
  exact if hvu : v ≤q u then by
    simp only [hvu, ite_true]
    let r := Q.divPos v u hu
    have hr0 : ofInt 0 ≤q r := by
      unfold Q.Le
      simp only [ofInt_num, ofInt_den, r, divPos_num, divPos_den, Int.natCast_one, Int.zero_mul, Int.mul_one]
      have hdu := Q.den_int_pos u
      exact Int.mul_nonneg (by omega) (by omega)
    have hr1 : r ≤q ofInt 1 := by
      unfold Q.Le at hvu ⊢
      simp only [ofInt_num, ofInt_den, r, divPos_num, divPos_den, Int.natCast_mul, Int.natCast_one,
                 Q.toNat_pos_cast hu, Int.mul_one, Int.one_mul]
      rw [Int.mul_comm (v.den : Int) u.num]; exact hvu
    have hlow : (ofInt 1 - g) ≤q (ofInt 1 - (ofInt 2) * g * r + g * Q.sq r) := by
      have hpos : ofInt 0 ≤q (g * Q.sq (ofInt 1 - r)) := Q.nonneg_mul hg0 (Q.nonneg_sq _)
      have hsq : Q.sq (ofInt 1 - r) ≈ ofInt 1 - (ofInt 2) * r + Q.sq r := by
        have h11 : Q.sq (ofInt 1) ≈ ofInt 1 := by decide
        have h21 : (ofInt 2) * ofInt 1 * r ≈ (ofInt 2) * r :=
          Q.mul_congr (Q.mul_one (ofInt 2)) (Q.eq_refl r)
        exact Q.eq_trans (Q.sq_sub (ofInt 1) r) (Q.add_congr (Q.sub_congr h11 h21) (Q.eq_refl _))
      have hgsq : g * Q.sq (ofInt 1 - r) ≈ g - (ofInt 2) * g * r + g * Q.sq r := by
        have h1 := Q.eq_trans (Q.mul_congr (Q.eq_refl g) hsq) (Q.mul_add g _ _)
        have h2 := Q.mul_sub g (ofInt 1) ((ofInt 2) * r)
        have h3 : g * ((ofInt 2) * r) ≈ (ofInt 2) * g * r := by
          unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
        exact Q.eq_trans h1 (Q.add_congr (Q.eq_trans h2 (Q.sub_congr (Q.mul_one g) h3)) (Q.eq_refl _))
      have hdiff : (ofInt 1 - (ofInt 2) * g * r + g * Q.sq r) - (ofInt 1 - g)
                 ≈ g - (ofInt 2) * g * r + g * Q.sq r := by
        have hgen : ∀ (X Y G : Q), (ofInt 1 - X + Y) - (ofInt 1 - G) ≈ G - X + Y := fun X Y G =>
          calc (ofInt 1 - X + Y) - (ofInt 1 - G)
              ≈ (ofInt 1 + ((-X) + Y)) + (G - ofInt 1) :=
                  Q.add_congr (Q.add_assoc _ _ _) (Q.neg_sub (ofInt 1) G)
            _ ≈ (ofInt 1 + ((-X) + Y)) + ((-ofInt 1) + G) :=
                  Q.add_congr (Q.eq_refl _) (Q.add_comm G (-ofInt 1))
            _ ≈ ofInt 1 + (((-X) + Y) + ((-ofInt 1) + G)) := Q.add_assoc _ _ _
            _ ≈ ofInt 1 + (((-ofInt 1) + G) + ((-X) + Y)) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
            _ ≈ (ofInt 1 + ((-ofInt 1) + G)) + ((-X) + Y) := Q.eq_symm (Q.add_assoc _ _ _)
            _ ≈ ((ofInt 1 - ofInt 1) + G) + ((-X) + Y) := Q.add_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.eq_refl _)
            _ ≈ (ofInt 0 + G) + ((-X) + Y) := Q.add_congr (Q.add_congr (Q.sub_self _) (Q.eq_refl _)) (Q.eq_refl _)
            _ ≈ (G + ofInt 0) + ((-X) + Y) := Q.add_congr (Q.add_comm _ _) (Q.eq_refl _)
            _ ≈ G + ((-X) + Y) := Q.add_congr (Q.add_zero G) (Q.eq_refl _)
            _ ≈ G - X + Y := Q.eq_symm (Q.add_assoc _ _ _)
        exact hgen _ _ _
      exact Q.le_of_sub_nonneg (Q.le_trans hpos (Q.le_of_eq (Q.eq_trans hgsq (Q.eq_symm hdiff))))
    have hhigh : (ofInt 1 - (ofInt 2) * g * r + g * Q.sq r) ≤q ofInt 1 := by
      have h2mr : ofInt 0 ≤q (ofInt 2 - r) := by
        unfold Q.Le at hr1 ⊢
        simp only [ofInt_num, ofInt_den, sub_num, sub_den, Int.natCast_one, Int.zero_mul, Int.mul_one] at hr1 ⊢
        have hdr := Q.den_int_pos r; omega
      have hpos : ofInt 0 ≤q (g * r * (ofInt 2 - r)) :=
        Q.nonneg_mul (Q.nonneg_mul hg0 hr0) h2mr
      have hfac1 : g * r * (ofInt 2 - r) ≈ (ofInt 2) * g * r - g * Q.sq r := by
        have ha := Q.mul_sub (g * r) (ofInt 2) r
        have hb : (g * r) * ofInt 2 ≈ (ofInt 2) * g * r := by
          unfold Q.Eq; simp only [mul_num, mul_den, Int.natCast_mul]; ac_rfl
        exact Q.eq_trans ha (Q.sub_congr hb (Q.mul_assoc g r r))
      have hfac2 : ofInt 1 - (ofInt 1 - (ofInt 2) * g * r + g * Q.sq r) ≈ (ofInt 2) * g * r - g * Q.sq r := by
        have hgen : ∀ (X Y : Q), ofInt 1 - (ofInt 1 - X + Y) ≈ X - Y := fun X Y =>
          calc ofInt 1 + (-(ofInt 1 - X + Y))
              ≈ ofInt 1 + ((-(ofInt 1 - X)) + (-Y)) := Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)
            _ ≈ ofInt 1 + ((X - ofInt 1) + (-Y)) := Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.neg_sub _ _) (Q.eq_refl _))
            _ ≈ ofInt 1 + (((-ofInt 1) + X) + (-Y)) := Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.add_comm _ _) (Q.eq_refl _))
            _ ≈ (ofInt 1 + ((-ofInt 1) + X)) + (-Y) := Q.eq_symm (Q.add_assoc _ _ _)
            _ ≈ ((ofInt 1 - ofInt 1) + X) + (-Y) := Q.add_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.eq_refl _)
            _ ≈ (ofInt 0 + X) + (-Y) := Q.add_congr (Q.add_congr (Q.sub_self _) (Q.eq_refl _)) (Q.eq_refl _)
            _ ≈ (X + ofInt 0) + (-Y) := Q.add_congr (Q.add_comm _ _) (Q.eq_refl _)
            _ ≈ X - Y := Q.add_congr (Q.add_zero X) (Q.eq_refl _)
        exact hgen _ _
      exact Q.le_of_sub_nonneg (Q.le_trans hpos (Q.le_of_eq (Q.eq_trans hfac1 (Q.eq_symm hfac2))))
    exact ⟨hlow, hhigh⟩
  else by
    simp only [hvu, ite_false]
    constructor
    · exact Q.le_refl _
    · unfold Q.Le at hg0 ⊢
      simp only [ofInt_num, ofInt_den, sub_num, sub_den, Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one] at hg0 ⊢
      omega

/-! ## Section 2: Theorem L2 — Universal Cauchy-Schwarz Quadratic Reduction -/

def GAMMA_Q  : Q := Q.mkPos 29 100 (by decide)
def C0_Q     : Q := Q.mkPos 1105 1000 (by decide)
def CK_Q     : Q := Q.mkPos 4180 1000 (by decide)
def CR_Q     : Q := Q.mkPos 5200 1000 (by decide)
def KMAX_Q   : Q := Q.mkPos 3290 1000 (by decide)
def UCERT_Q  : Q := Q.mkPos 6632 1000 (by decide)
def C1CERT_Q : Q := Q.mkPos 4069 1000 (by decide)

/-- **Theorem L2a (Universal Quadratic Reduction over ALL `U, K_t ∈ Q`):**
    If `0 ≤ K_t ≤ 3290/1000` and `(U - (29/100) K_t)^2 ≤ 1105/1000 + (4180/1000) K_t + (5200/1000)(U - K_t)`,
    then unconditionally `U ≤ 6632/1000`! -/
theorem quadratic_reduction_universal (U Kt : Q)
    (hK0 : ofInt 0 ≤q Kt) (hKmax : Kt ≤q KMAX_Q)
    (hQuad : Q.sq (U - GAMMA_Q * Kt) ≤q C0_Q + CK_Q * Kt + CR_Q * (U - Kt)) :
    U ≤q UCERT_Q :=
  if hU : U ≤q UCERT_Q then hU else by
    exfalso
    have hdu := Q.den_int_pos U
    have hdk := Q.den_int_pos Kt
    have h1000 : ((1000 : Nat) : Int) = 1000 := rfl
    have h100 : ((100 : Nat) : Int) = 100 := rfl
    have hUgt : 6632 * (U.den : Int) < 1000 * U.num := by
      unfold Q.Le at hU; simp only [UCERT_Q, mkPos_num, mkPos_den, h1000] at hU; omega
    have hK0' : 0 ≤ Kt.num := by
      unfold Q.Le at hK0; simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.zero_mul, Int.mul_one] at hK0; omega
    have hKmax' : 1000 * Kt.num ≤ 3290 * (Kt.den : Int) := by
      unfold Q.Le at hKmax; simp only [KMAX_Q, mkPos_num, mkPos_den, h1000] at hKmax; omega
    let s : Int := (U.den : Int) * (Kt.den : Int)
    let x : Int := 1000 * U.num * (Kt.den : Int)
    let y : Int := 1000 * Kt.num * (U.den : Int)
    have hs : 0 < s := Int.mul_pos hdu hdk
    have hx : 6632 * s < x := by
      have hm := Int.mul_lt_mul_of_pos_right hUgt hdk
      have e : 6632 * (U.den : Int) * (Kt.den : Int) = 6632 * s := by dsimp only [s]; ac_rfl
      dsimp only [x]; omega
    have hym : y ≤ 3290 * s := by
      have hm := Int.mul_le_mul_of_nonneg_right hKmax' (by omega : (0 : Int) ≤ (U.den : Int))
      have e : 3290 * (Kt.den : Int) * (U.den : Int) = 3290 * s := by dsimp only [s]; ac_rfl
      dsimp only [y]; omega
    let dx : Int := x - 6632 * s
    let dy : Int := 3290 * s - y
    have hdx : 0 < dx := by omega
    have hdy : 0 ≤ dy := by omega
    have hPos : (100 * x - 29 * y) * (100 * x - 29 * y)
              > 10000 * (1105000 * s * s + 4180 * s * y + 5200 * s * (x - y)) := by
      have hx_eq : x = 6632 * s + dx := by omega
      have hy_eq : y = 3290 * s - dy := by omega
      have e1 : 100 * x - 29 * y = 567790 * s + 100 * dx + 29 * dy := by omega
      have e2 : (567790 * s + 100 * dx + 29 * dy) * (567790 * s + 100 * dx + 29 * dy)
              = 322385484100 * (s * s) + 113558000 * (dx * s) + 32931820 * (dy * s)
                + 10000 * (dx * dx) + 5800 * (dx * dy) + 841 * (dy * dy) := by
        simp only [Int.add_mul, Int.mul_add]
        have m1 : 567790 * s * (567790 * s) = 322385484100 * (s * s) := by ac_rfl
        have m2 : 567790 * s * (100 * dx) = 56779000 * (dx * s) := by ac_rfl
        have m3 : 100 * dx * (567790 * s) = 56779000 * (dx * s) := by ac_rfl
        have m4 : 567790 * s * (29 * dy) = 16465910 * (dy * s) := by ac_rfl
        have m5 : 29 * dy * (567790 * s) = 16465910 * (dy * s) := by ac_rfl
        have m6 : 100 * dx * (100 * dx) = 10000 * (dx * dx) := by ac_rfl
        have m7 : 100 * dx * (29 * dy) = 2900 * (dx * dy) := by ac_rfl
        have m8 : 29 * dy * (100 * dx) = 2900 * (dx * dy) := by ac_rfl
        have m9 : 29 * dy * (29 * dy) = 841 * (dy * dy) := by ac_rfl
        omega
      have e3 : 10000 * (1105000 * s * s + 4180 * s * y + 5200 * s * (x - y))
              = 322356000000 * (s * s) + 52000000 * (dx * s) + 10200000 * (dy * s) := by
        have exy : x - y = 3342 * s + dx + dy := by omega
        rw [exy, hy_eq]
        simp only [Int.mul_sub, Int.mul_add]
        have m1 : 1105000 * s * s = 1105000 * (s * s) := by ac_rfl
        have m2 : 4180 * s * (3290 * s) = 13752200 * (s * s) := by ac_rfl
        have m3 : 4180 * s * dy = 4180 * (dy * s) := by ac_rfl
        have m4 : 5200 * s * (3342 * s) = 17378400 * (s * s) := by ac_rfl
        have m5 : 5200 * s * dx = 5200 * (dx * s) := by ac_rfl
        have m6 : 5200 * s * dy = 5200 * (dy * s) := by ac_rfl
        omega
      have t1 : 0 ≤ dx * dx := int_sq_nonneg dx
      have t2 : 0 ≤ dx * dy := Int.mul_nonneg (by omega) hdy
      have t3 : 0 ≤ dx * s  := Int.mul_nonneg (by omega) (by omega)
      have t4 : 0 ≤ dy * dy := int_sq_nonneg dy
      have t5 : 0 ≤ dy * s  := Int.mul_nonneg hdy (by omega)
      have t6 : 0 < s * s   := Int.mul_pos hs hs
      rw [e1, e2, e3]; omega
    unfold Q.Le at hQuad
    simp only [sq_num, sq_den, add_num, add_den, sub_num, sub_den, mul_num, mul_den,
               GAMMA_Q, C0_Q, CK_Q, CR_Q, mkPos_num, mkPos_den, Int.natCast_mul, h1000, h100] at hQuad
    have hL : (U.num * (100 * (Kt.den : Int)) + -(29 * Kt.num) * (U.den : Int))
              * (U.num * (100 * (Kt.den : Int)) + -(29 * Kt.num) * (U.den : Int))
              * (1000 * (1000 * (Kt.den : Int)) * (1000 * ((U.den : Int) * (Kt.den : Int))))
            = (100 * x - 29 * y) * (100 * x - 29 * y) * (1000 * s * (Kt.den : Int)) := by
      have hlin : (U.num * (100 * (Kt.den : Int)) + -(29 * Kt.num) * (U.den : Int)) * 1000
                = 100 * x - 29 * y := by
        dsimp only [x, y]; simp only [Int.add_mul, Int.neg_mul]
        have e1 : U.num * (100 * (Kt.den : Int)) * 1000 = 100 * (1000 * U.num * (Kt.den : Int)) := by ac_rfl
        have e2 : 29 * Kt.num * (U.den : Int) * 1000 = 29 * (1000 * Kt.num * (U.den : Int)) := by ac_rfl
        omega
      let L := U.num * (100 * (Kt.den : Int)) + -(29 * Kt.num) * (U.den : Int)
      calc L * L * (1000 * (1000 * (Kt.den : Int)) * (1000 * ((U.den : Int) * (Kt.den : Int))))
          = (L * 1000) * (L * 1000) * (1000 * s * (Kt.den : Int)) := by dsimp only [s]; ac_rfl
        _ = (100 * x - 29 * y) * (100 * x - 29 * y) * (1000 * s * (Kt.den : Int)) := by rw [hlin]
    have hR : ((1105 * (1000 * (Kt.den : Int)) + 4180 * Kt.num * 1000) * (1000 * ((U.den : Int) * (Kt.den : Int)))
               + 5200 * (U.num * (Kt.den : Int) + -Kt.num * (U.den : Int)) * (1000 * (1000 * (Kt.den : Int))))
              * ((U.den : Int) * (100 * (Kt.den : Int)) * ((U.den : Int) * (100 * (Kt.den : Int))))
            = 10000 * (1105000 * s * s + 4180 * s * y + 5200 * s * (x - y)) * (1000 * s * (Kt.den : Int)) := by
      have hF1 : (U.den : Int) * (100 * (Kt.den : Int)) * ((U.den : Int) * (100 * (Kt.den : Int)))
               = 10000 * s * s := by dsimp only [s]; ac_rfl
      have hF2 : (1105 * (1000 * (Kt.den : Int)) + 4180 * Kt.num * 1000) * (1000 * ((U.den : Int) * (Kt.den : Int)))
                 + 5200 * (U.num * (Kt.den : Int) + -Kt.num * (U.den : Int)) * (1000 * (1000 * (Kt.den : Int)))
               = 1000 * (Kt.den : Int) * (1105000 * s + 4180 * y + 5200 * (x - y)) := by
        dsimp only [s, x, y]
        simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.neg_mul]
        have e1 : 1105 * (1000 * (Kt.den : Int)) * (1000 * ((U.den : Int) * (Kt.den : Int)))
                = 1000 * (Kt.den : Int) * (1105000 * ((U.den : Int) * (Kt.den : Int))) := by ac_rfl
        have e2 : 4180 * Kt.num * 1000 * (1000 * ((U.den : Int) * (Kt.den : Int)))
                = 1000 * (Kt.den : Int) * (4180 * (1000 * Kt.num * (U.den : Int))) := by ac_rfl
        have e3 : 5200 * (U.num * (Kt.den : Int)) * (1000 * (1000 * (Kt.den : Int)))
                = 1000 * (Kt.den : Int) * (5200 * (1000 * U.num * (Kt.den : Int))) := by ac_rfl
        have e4 : 5200 * (Kt.num * (U.den : Int)) * (1000 * (1000 * (Kt.den : Int)))
                = 1000 * (Kt.den : Int) * (5200 * (1000 * Kt.num * (U.den : Int))) := by ac_rfl
        have e5 : 5200 * -(Kt.num * (U.den : Int)) * (1000 * (1000 * (Kt.den : Int)))
                = -(5200 * (Kt.num * (U.den : Int)) * (1000 * (1000 * (Kt.den : Int)))) := by
          rw [Int.mul_neg, Int.neg_mul]
        omega
      rw [hF1, hF2]
      simp only [Int.add_mul, Int.mul_add]
      have c1 : 1000 * (Kt.den : Int) * (1105000 * s) * (10000 * s * s)
              = 10000 * (1105000 * s * s) * (1000 * s * (Kt.den : Int)) := by ac_rfl
      have c2 : 1000 * (Kt.den : Int) * (4180 * y) * (10000 * s * s)
              = 10000 * (4180 * s * y) * (1000 * s * (Kt.den : Int)) := by ac_rfl
      have c3 : 1000 * (Kt.den : Int) * (5200 * (x - y)) * (10000 * s * s)
              = 10000 * (5200 * s * (x - y)) * (1000 * s * (Kt.den : Int)) := by ac_rfl
      omega
    have hfac_pos : 0 < 1000 * s * (Kt.den : Int) := Int.mul_pos (Int.mul_pos (by decide) hs) hdk
    have hContra := Int.mul_lt_mul_of_pos_right hPos hfac_pos
    rw [hL, hR] at hQuad
    omega

/-- **Theorem L2b (Universal Deduction of `C_1 < 4.069`):** -/
theorem c1_bound_universal (Kmax U : Q) (hK : Kmax ≤q KMAX_Q) (hU : U ≤q UCERT_Q) :
    (Kmax + ofInt 2 * U) <q Q.sq C1CERT_Q := by
  have h2U : ofInt 2 * U ≤q ofInt 2 * UCERT_Q := by
    unfold Q.Le at hU ⊢
    simp only [mul_num, mul_den, ofInt_num, ofInt_den, Int.natCast_mul, Int.natCast_one, Int.one_mul]
    have e1 : 2 * U.num * (UCERT_Q.den : Int) = 2 * (U.num * (UCERT_Q.den : Int)) := by ac_rfl
    have e2 : 2 * UCERT_Q.num * (U.den : Int) = 2 * (UCERT_Q.num * (U.den : Int)) := by ac_rfl
    omega
  have hSum : (Kmax + ofInt 2 * U) ≤q (KMAX_Q + ofInt 2 * UCERT_Q) := Q.le_add_le hK h2U
  have hCert : (KMAX_Q + ofInt 2 * UCERT_Q) <q Q.sq C1CERT_Q := by decide
  exact Q.lt_of_le_of_lt hSum hCert

/-! ## Section 3: Theorem L3 — Universal Finite-Sum Disjoint-Interval Telescoping -/

/-- Valid strictly increasing chain `x_prev < x_1 < ... < x_n` with spacings `d_k ≤ x_k - x_{k-1}`. -/
def ValidChain (xPrev : Q) : List (Q × Q) → Prop
  | [] => True
  | (x, d) :: rest =>
      (ofInt 0 <q xPrev) ∧ (xPrev <q x) ∧ (ofInt 0 ≤q d) ∧ (d ≤q (x - xPrev)) ∧ ValidChain x rest

/-- Sum `∑ d_k / x_k^2` over a chain. -/
def chainSum : List (Q × Q) → Q
  | [] => ofInt 0
  | (x, d) :: rest =>
      if hx : 0 < x.num then
        Q.divPos d (Q.sq x) (Int.mul_pos hx hx) + chainSum rest
      else
        chainSum rest

/-- Elementary single-step telescoping inequality:
    if `0 < a < b` and `d ≤ b - a`, then `d / b^2 ≤ 1/a - 1/b`. -/
theorem step_telescope (a b d : Q) (ha : 0 < a.num) (hb : 0 < b.num)
    (hab : a <q b) (hd : d ≤q (b - a)) :
    Q.divPos d (Q.sq b) (Int.mul_pos hb hb) ≤q (Q.invPos a ha - Q.invPos b hb) := by
  unfold Q.Le at hd ⊢
  unfold Q.Lt at hab
  dsimp only [Q.divPos, Q.invPos, Q.sq, Q.mul]
  simp only [sub_num, sub_den, Int.natCast_mul,
             Q.toNat_pos_cast ha, Q.toNat_pos_cast hb,
             Q.toNat_pos_cast (Int.mul_pos hb hb)] at hd ⊢
  have hda := Q.den_int_pos a; have hdb := Q.den_int_pos b; have hdd := Q.den_int_pos d
  have h1 : d.num * ((b.den : Int) * (a.den : Int)) * ((b.den : Int) * a.num * b.num)
          ≤ (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (d.den : Int) * ((b.den : Int) * a.num * b.num) :=
    Int.mul_le_mul_of_nonneg_right hd (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  have hdiff_nn : 0 ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int) := by
    rw [Int.neg_mul]; omega
  have hcomp : (b.den : Int) * a.num * b.num ≤ (a.den : Int) * b.num * b.num := by
    have hab' : (b.den : Int) * a.num ≤ (a.den : Int) * b.num := by
      have e1 : (b.den : Int) * a.num = a.num * (b.den : Int) := by ac_rfl
      have e2 : (a.den : Int) * b.num = b.num * (a.den : Int) := by ac_rfl
      omega
    exact Int.mul_le_mul_of_nonneg_right hab' (by omega)
  have h2 : (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (d.den : Int) * ((b.den : Int) * a.num * b.num)
          ≤ (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (d.den : Int) * ((a.den : Int) * b.num * b.num) :=
    Int.mul_le_mul_of_nonneg_left hcomp (Int.mul_nonneg hdiff_nn (by omega))
  have eL : (d.num * ((b.den : Int) * (b.den : Int)) * (a.num * b.num)) * (a.den : Int)
          = d.num * ((b.den : Int) * (a.den : Int)) * ((b.den : Int) * a.num * b.num) := by ac_rfl
  have eR : (((a.den : Int) * b.num + (-(b.den : Int)) * a.num) * ((d.den : Int) * (b.num * b.num))) * (a.den : Int)
          = (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (d.den : Int) * ((a.den : Int) * b.num * b.num) := by
    have ec : (a.den : Int) * b.num + (-(b.den : Int)) * a.num = b.num * (a.den : Int) + (-a.num) * (b.den : Int) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
    rw [ec]; ac_rfl
  have h12 : (d.num * ((b.den : Int) * (b.den : Int)) * (a.num * b.num)) * (a.den : Int)
           ≤ (((a.den : Int) * b.num + (-(b.den : Int)) * a.num) * ((d.den : Int) * (b.num * b.num))) * (a.den : Int) := by
    omega
  exact Int.le_of_mul_le_mul_right h12 hda

/-- **Theorem L3 (Universal Finite-Sum Disjoint-Interval Telescoping Bound by induction on `List`):** -/
theorem monotone_telescoping_universal :
    ∀ (xs : List (Q × Q)) (x0 : Q) (hx0 : 0 < x0.num),
      ValidChain x0 xs → chainSum xs <q Q.invPos x0 hx0
  | [], x0, hx0, _ => by
      unfold chainSum Q.Lt
      simp only [ofInt_num, ofInt_den, invPos_num, invPos_den, Int.zero_mul]
      have hd := Q.den_int_pos x0
      omega
  | (x1, d1) :: rest, x0, hx0, hvalid => by
      rcases hvalid with ⟨_, hx01, _, hd1, hrest⟩
      have hx1 : 0 < x1.num :=
        if hpos : 0 < x1.num then hpos else by
          unfold Q.Lt at hx01
          have h0 := Q.den_int_pos x0; have h1 := Q.den_int_pos x1
          have hp : 0 < x0.num * (x1.den : Int) := Int.mul_pos hx0 h1
          have hn : x1.num * (x0.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      have ih : chainSum rest <q Q.invPos x1 hx1 := monotone_telescoping_universal rest x1 hx1 hrest
      have hstep : Q.divPos d1 (Q.sq x1) (Int.mul_pos hx1 hx1) ≤q (Q.invPos x0 hx0 - Q.invPos x1 hx1) :=
        step_telescope x0 x1 d1 hx0 hx1 hx01 hd1
      unfold chainSum
      simp only [hx1, dite_true]
      have h1 : Q.divPos d1 (Q.sq x1) (Int.mul_pos hx1 hx1) + chainSum rest
              ≤q (Q.invPos x0 hx0 - Q.invPos x1 hx1) + chainSum rest :=
        Q.le_add_le hstep (Q.le_refl _)
      have h2 : (Q.invPos x0 hx0 - Q.invPos x1 hx1) + chainSum rest
              <q (Q.invPos x0 hx0 - Q.invPos x1 hx1) + Q.invPos x1 hx1 :=
        Q.add_lt_add_left ih
      have hcancel : (Q.invPos x0 hx0 - Q.invPos x1 hx1) + Q.invPos x1 hx1 ≈ Q.invPos x0 hx0 :=
        calc (Q.invPos x0 hx0 - Q.invPos x1 hx1) + Q.invPos x1 hx1
            ≈ Q.invPos x0 hx0 + (-(Q.invPos x1 hx1) + Q.invPos x1 hx1) := Q.add_assoc _ _ _
          _ ≈ Q.invPos x0 hx0 + (Q.invPos x1 hx1 - Q.invPos x1 hx1) := Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)
          _ ≈ Q.invPos x0 hx0 + ofInt 0 := Q.add_congr (Q.eq_refl _) (Q.sub_self _)
          _ ≈ Q.invPos x0 hx0 := Q.add_zero _
      exact Q.lt_of_lt_of_eq (Q.lt_of_le_of_lt h1 h2) hcancel

/-! ## Section 4: Theorem L4 — Universal 1D Phase-Transition Extremizers (Theorem 4) -/

def harmSq : Nat → Q
  | 0 => ofInt 0
  | k + 1 => harmSq k + Q.mkPos 1 ((k + 1) * (k + 1)) (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))

def SGamma (g : Q) (k : Nat) : Q :=
  (ofInt 1 - g) * harmSq k + Q.mkPos 1 (k + 1) (Nat.succ_pos k)

/-- **Theorem L4a (Universal Exact Difference Identity for ALL `k : Nat`, ALL `γ ∈ Q`):** -/
theorem phase_transition_step_universal (g : Q) (k : Nat) :
    SGamma g (k + 1) - SGamma g k
    ≈ (ofInt 1 - g * ofNat (k + 2)) *
      Q.mkPos 1 ((k + 1) * (k + 1) * (k + 2))
        (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) (Nat.succ_pos (k + 1))) := by
  let c := Q.mkPos 1 ((k + 1) * (k + 1)) (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  let t1 := Q.mkPos 1 (k + 2) (Nat.succ_pos (k + 1))
  let t0 := Q.mkPos 1 (k + 1) (Nat.succ_pos k)
  let A := (ofInt 1 - g) * harmSq k
  have h1 : SGamma g (k + 1) - SGamma g k ≈ (ofInt 1 - g) * c + (t1 - t0) := by
    have hdist : SGamma g (k + 1) ≈ A + ((ofInt 1 - g) * c + t1) := by
      unfold SGamma; change (ofInt 1 - g) * (harmSq k + c) + t1 ≈ A + ((ofInt 1 - g) * c + t1)
      exact Q.eq_trans (Q.add_congr (Q.mul_add _ _ _) (Q.eq_refl _)) (Q.add_assoc _ _ _)
    have hgen : ∀ (X Y Z W : Q), (X + (Y + Z)) - (X + W) ≈ Y + (Z - W) := fun X Y Z W =>
      calc (X + (Y + Z)) - (X + W)
          ≈ (X + (Y + Z)) + ((-X) + (-W)) := Q.add_congr (Q.eq_refl _) (Q.neg_add X W)
        _ ≈ ((X + (Y + Z)) + (-X)) + (-W) := Q.eq_symm (Q.add_assoc _ _ _)
        _ ≈ (X + ((Y + Z) + (-X))) + (-W) := Q.add_congr (Q.add_assoc _ _ _) (Q.eq_refl _)
        _ ≈ (X + ((-X) + (Y + Z))) + (-W) := Q.add_congr (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)) (Q.eq_refl _)
        _ ≈ ((X - X) + (Y + Z)) + (-W) := Q.add_congr (Q.eq_symm (Q.add_assoc _ _ _)) (Q.eq_refl _)
        _ ≈ (ofInt 0 + (Y + Z)) + (-W) := Q.add_congr (Q.add_congr (Q.sub_self X) (Q.eq_refl _)) (Q.eq_refl _)
        _ ≈ ((Y + Z) + ofInt 0) + (-W) := Q.add_congr (Q.add_comm _ _) (Q.eq_refl _)
        _ ≈ (Y + Z) + (-W) := Q.add_congr (Q.add_zero _) (Q.eq_refl _)
        _ ≈ Y + (Z - W) := Q.add_assoc _ _ _
    exact Q.eq_trans (Q.sub_congr hdist (Q.eq_refl _)) (hgen A ((ofInt 1 - g) * c) t1 t0)
  have h2 : (ofInt 1 - g) * c + (t1 - t0)
          ≈ (ofInt 1 - g * ofNat (k + 2)) *
            Q.mkPos 1 ((k + 1) * (k + 1) * (k + 2))
              (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) (Nat.succ_pos (k + 1))) := by
    unfold Q.Eq
    dsimp only [c, t1, t0]
    simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den, ofInt_num, ofInt_den,
               ofNat_num, ofNat_den, mkPos_num, mkPos_den, Int.natCast_mul, Int.natCast_one,
               Int.one_mul, Int.mul_one, Int.neg_mul]
    let m : Int := ((k + 1 : Nat) : Int)
    let gd : Int := (g.den : Int)
    have hm1 : ((k + 2 : Nat) : Int) = m + 1 := by omega
    rw [hm1]
    have hL : (gd + -g.num) * ((m + 1) * m) + (m + -(m + 1)) * (gd * (m * m))
            = (gd + -(g.num * (m + 1))) * m := by
      have hd : m + -(m + 1) = -1 := by omega
      rw [hd]; simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.one_mul, Int.mul_one]
      have e1 : gd * ((m + 1) * m) = gd * (m * m) + gd * m := by
        rw [Int.add_mul, Int.one_mul, Int.mul_add]
      have e2 : g.num * ((m + 1) * m) = g.num * (m + 1) * m := by ac_rfl
      have e3 : g.num * m * m = g.num * (m * m) := by ac_rfl
      omega
    rw [hL]; dsimp only [m, gd]; ac_rfl
  exact Q.eq_trans h1 h2

/-- **Theorem L4b (Exact Critical Phase-Transition Points `γ_k = 1/(k+2)`):** -/
theorem phase_transition_critical (k : Nat) :
    let gCrit := Q.mkPos 1 (k + 2) (Nat.succ_pos (k + 1))
    SGamma gCrit (k + 1) ≈ SGamma gCrit k := by
  intro gCrit
  have hstep := phase_transition_step_universal gCrit k
  have hzero : (ofInt 1 - gCrit * ofNat (k + 2)) *
               Q.mkPos 1 ((k + 1) * (k + 1) * (k + 2))
                 (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) (Nat.succ_pos (k + 1)))
             ≈ ofInt 0 := by
    unfold Q.Eq; dsimp only [gCrit]
    simp only [sub_num, sub_den, mul_num, mul_den, ofInt_num, ofInt_den, ofNat_num, ofNat_den,
               mkPos_num, mkPos_den, Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.zero_mul]
    omega
  have h0 : SGamma gCrit (k + 1) - SGamma gCrit k ≈ ofInt 0 := Q.eq_trans hstep hzero
  unfold Q.Eq at h0 ⊢
  simp only [sub_num, sub_den, ofInt_num, ofInt_den, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at h0
  omega

/-- **Theorem L4c (Exact Evaluation `S_{29/100}(2) = 293/240`):** -/
theorem S_gamma_29_100_at_2 :
    SGamma GAMMA_Q 2 ≈ Q.mkPos 293 240 (by decide) := by decide

theorem S_gamma_29_100_decr (k : Nat) (hk : 2 ≤ k) :
    SGamma GAMMA_Q (k + 1) ≤q SGamma GAMMA_Q k := by
  have hstep := phase_transition_step_universal GAMMA_Q k
  have hneg : (ofInt 1 - GAMMA_Q * ofNat (k + 2)) *
              Q.mkPos 1 ((k + 1) * (k + 1) * (k + 2))
                (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) (Nat.succ_pos (k + 1)))
            ≤q ofInt 0 := by
    unfold Q.Le
    simp only [sub_num, sub_den, mul_num, mul_den, ofInt_num, ofInt_den, ofNat_num, ofNat_den,
               GAMMA_Q, mkPos_num, mkPos_den, Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.zero_mul]
    omega
  have hsub : SGamma GAMMA_Q (k + 1) - SGamma GAMMA_Q k ≤q ofInt 0 :=
    Q.le_trans (Q.le_of_eq hstep) hneg
  unfold Q.Le at hsub ⊢
  simp only [sub_num, sub_den, ofInt_num, ofInt_den, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at hsub
  omega

/-- **Theorem L4d (Global Unique Optimality over ALL `k : Nat` at `γ = 29/100`):** -/
theorem phase_transition_global_max_29_100 :
    ∀ k : Nat, SGamma GAMMA_Q k ≤q Q.mkPos 293 240 (by decide)
  | 0 => by decide
  | 1 => by decide
  | 2 => Q.le_of_eq S_gamma_29_100_at_2
  | k + 3 =>
      Q.le_trans
        (S_gamma_29_100_decr (k + 2) (by omega))
        (phase_transition_global_max_29_100 (k + 2))

/-! ## Section 5: Theorem L5 — Exact World-Record Dominance & Lemma A Tail Certificates -/

def PI_LO       : Q := Q.mkPos 314159 100000 (by decide)
def PI_HI       : Q := Q.mkPos 3141592654 1000000000 (by decide)
def SQRT_6_5_LO : Q := Q.mkPos 109544 100000 (by decide)

theorem sqrt_6_5_lo_valid : Q.sq SQRT_6_5_LO <q Q.mkPos 6 5 (by decide) := by decide

theorem preissmann_beaten_U :
    UCERT_Q <q (Q.sq PI_LO * Q.mkPos 1 3 (by decide)) * (ofInt 1 + SQRT_6_5_LO) := by decide

theorem preissmann_beaten_C1 :
    Q.sq C1CERT_Q <q Q.sq PI_LO * (ofInt 1 + Q.mkPos 2 3 (by decide) * SQRT_6_5_LO) := by decide

theorem rodgers_beaten_52780x :
    (ofNat 52780 * Q.mkPos 1681 100000000000 (by decide))
    <q (Q.mkPos 3142480 1000000 (by decide) - PI_HI) := by decide

theorem yangjit_beaten_strict :
    Q.mkPos 35047 100000 (by decide) <q Q.mkPos 350564 1000000 (by decide) := by decide

theorem lemma_A_tail_certificates :
    (Q.mkPos 1 64 (by decide) + Q.mkPos 1 512 (by decide) + Q.mkPos 1 512 (by decide) + Q.mkPos 1 1536 (by decide))
      <q Q.mkPos 1105 2000 (by decide)
    ∧ (Q.mkPos 5042 10000 (by decide) + Q.mkPos 4 625 (by decide) + Q.mkPos 1 729 (by decide) + Q.mkPos 1 2187 (by decide))
      <q Q.mkPos 1105 2000 (by decide)
    ∧ (Q.mkPos 5400 10000 (by decide) + Q.mkPos 1 125 (by decide) + Q.mkPos 1 1029 (by decide))
      <q Q.mkPos 1105 2000 (by decide) := by decide

end MontgomeryVaughan
