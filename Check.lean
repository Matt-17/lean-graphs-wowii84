import FormalConjectures.WrittenOnTheWallII.GraphConjecture84
import Wowii84.Conj84

/-!
# Check against the upstream statement

`WrittenOnTheWallII.GraphConjecture84.conjecture84` is the unchanged statement from
google-deepmind/formal-conjectures, where it is still proved by `sorry`. The theorem below only
typechecks if `Conj84.conjecture84` has exactly the same type.
-/

theorem Wowii84.check.{u} :
    type_of% @WrittenOnTheWallII.GraphConjecture84.conjecture84.{u} :=
  @Conj84.conjecture84.{u}

#print axioms Wowii84.check
