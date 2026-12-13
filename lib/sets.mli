module S = Aux_set

module Coproduct_set (A : S.Algebra) (B : S.Algebra) :
  S.COPRODUCT with module A.T = A.T with module B.T = B.T

module PS_set $(A : Algebra.TYPE) $(C : Algebra.TYPE with type t = A.t expr)
    $(L : S.LIFT with type t = A.t) :
  S.PS with type A.T.t = A.t
