module
public import Aeneas.Std.Scalar.Ops.Rem
public import Aeneas.Std.Scalar.Elab
public meta import Aeneas.Std.Scalar.Ops.Rem
public section

namespace Aeneas.Std

open Result Error Arith ScalarElab WP

/-!
# Checked Remainder: Definitions
-/

/- [core::num::{T}::checked_rem] -/
def core.num.checked_rem_UScalar {ty} (x y : UScalar ty) : Option (UScalar ty) :=
  Option.ofResult (UScalar.rem x y)

uscalar def «%S».checked_rem (x y : «%S») : Option «%S» := core.num.checked_rem_UScalar x y

/- [core::num::{T}::checked_rem] -/
def core.num.checked_rem_IScalar {ty} (x y : IScalar ty) : Option (IScalar ty) :=
  Option.ofResult (IScalar.rem x y)

iscalar def «%S».checked_rem (x y : «%S») : Option «%S» := core.num.checked_rem_IScalar x y

/-!
# Checked Remainder
-/

/-!
Unsigned checked remainder
-/
theorem core.num.checked_rem_UScalar_bv_spec {ty} (x y : UScalar ty) :
  match core.num.checked_rem_UScalar x y with
  | some z => y.val ≠ 0 ∧ z.val = x.val % y.val ∧ z.bv = x.bv % y.bv
  | none => y.val = 0 := by
  simp [checked_rem_UScalar, Option.ofResult, UScalar.rem]
  split_ifs
  . zify at *
    simp_all
  . rename_i hnz
    simp
    have hnz' : y.val ≠ 0 := by zify at *; simp_all
    have : x % y = x.rem y := by rfl
    have hz := UScalar.rem_bv_spec x hnz'
    simp [this, UScalar.rem, hnz] at hz
    simp [hz, hnz']

uscalar @[step_pure «%S».checked_rem x y]
theorem «%S».checked_rem_bv_spec (x y : «%S») :
  match «%S».checked_rem x y with
  | some z => y.val ≠ 0 ∧ z.val = x.val % y.val ∧ z.bv = x.bv % y.bv
  | none => y.val = 0 := by
  have := core.num.checked_rem_UScalar_bv_spec x y
  simp_all [«%S».checked_rem, «%S».bv]
  cases h: core.num.checked_rem_UScalar x y <;> simp_all

/-!
Signed checked rem
-/
theorem core.num.checked_rem_IScalar_bv_spec {ty} (x y : IScalar ty) :
  match core.num.checked_rem_IScalar x y with
  | some z => y.val ≠ 0 ∧ ¬ (x.val = IScalar.min ty ∧ y.val = -1) ∧
      z.val = Int.tmod x.val y.val ∧ z.bv = BitVec.srem x.bv y.bv
  | none => y.val = 0 ∨ (x.val = IScalar.min ty ∧ y.val = -1) := by
  by_cases hzero : y.val = 0
  · simp [checked_rem_IScalar, Option.ofResult, IScalar.rem, hzero]
  · by_cases hov : x.val = IScalar.min ty ∧ y.val = -1
    · simp [checked_rem_IScalar, Option.ofResult, IScalar.rem, hov]
    · have hz := @IScalar.rem_bv_spec _ x y hzero hov
      have : x % y = x.rem y := by rfl
      simp only [this, IScalar.rem, bne_iff_ne, ne_eq, hzero, not_false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, hov, spec_ok] at hz
      simp [checked_rem_IScalar, Option.ofResult, IScalar.rem, hzero, hov, hz]

iscalar @[step_pure «%S».checked_rem x y]
theorem «%S».checked_rem_bv_spec (x y : «%S») :
  match core.num.checked_rem_IScalar x y with
  | some z => y.val ≠ 0 ∧ ¬ (x.val = «%S».min ∧ y.val = -1) ∧
      z.val = Int.tmod x.val y.val ∧ z.bv = BitVec.srem x.bv y.bv
  | none => y.val = 0 ∨ (x.val = «%S».min ∧ y.val = -1) := by
  have := core.num.checked_rem_IScalar_bv_spec x y
  simp_all only [IScalar.min, «%S».bv, «%S».min, «%S».numBits]
  cases h: core.num.checked_rem_IScalar x y <;> simp_all

namespace Tests
  -- Rust's `checked_rem` returns `None` when the implied division overflows (`MIN % -1`),
  -- and `MIN % -1` itself panics; an ordinary remainder truncates towards zero
  #guard (I8.checked_rem (I8.ofInt (-128)) (I8.ofInt (-1))).isNone
  #guard (I16.checked_rem (I16.ofInt (-32768)) (I16.ofInt (-1))).isNone
  #guard (I32.checked_rem (I32.ofInt (-2147483648)) (I32.ofInt (-1))).isNone
  #guard (I64.checked_rem (I64.ofInt (-9223372036854775808)) (I64.ofInt (-1))).isNone
  #guard (I128.checked_rem (I128.ofInt (-170141183460469231731687303715884105728)) (I128.ofInt (-1))).isNone
  #guard (Isize.checked_rem ⟨BitVec.intMin _⟩ ⟨BitVec.allOnes _⟩).isNone
  #guard (IScalar.try_rem (I64.ofInt (-9223372036854775808)) (I64.ofInt (-1))).isNone
  #guard I8.checked_rem (I8.ofInt (-128)) (I8.ofInt 0) == none
  #guard I8.checked_rem (I8.ofInt (-128)) (I8.ofInt 1) == some (I8.ofInt 0)
  #guard I8.checked_rem (I8.ofInt 127) (I8.ofInt (-1)) == some (I8.ofInt 0)
  #guard I64.checked_rem (I64.ofInt (-7)) (I64.ofInt 2) == some (I64.ofInt (-1))
  #guard ((I64.ofInt (-7)) % (I64.ofInt 2)).reducesTo (I64.ofInt (-1))
end Tests

end Aeneas.Std
