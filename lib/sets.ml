open Algebra
open Aux

module S = Aux_set
include S

module Coproduct_set (A : Algebra) (B : Algebra) =
struct
  module A = A
  module B = B
  type t' = Inl of A.T.t | Inr of B.T.t
  module T = struct
    module T = struct type t = t' end
    module Op = struct end
  end
  $let inl : A.T.t -> T.T.t = fun x -> Inl x
  $let inr : B.T.t -> T.T.t = fun y -> Inr y
  module Eva $(C : Algebra) =
  struct
    $let eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g x -> match x with Inl x -> f x | Inr y -> g y
  end
end

module Sets : PRES = struct
  module Free $(X : Setoid) =
  struct
    module Alg = struct
      module T = struct type t = X.t end
      module Op = struct end
    end
    $let var : X.t -> Alg.T.t = fun x -> x
  end

  module Bind $(X : Setoid) $(C : Algebra) =
  struct
    type tx = Free$(X).Alg.T.t
    $let (>>=) : tx -> (X.t -> C.T.t) -> C.T.t = fun xs f -> f xs
  end
end

module Split (M : TYPE) = struct module T = M module Op = M end

module PS_set $(A : TYPE) $(C : TYPE with type t = A.t expr)
    $(L : LIFT with type t = A.t) =
struct
  module SA = Split(A)
  module CX $(X : Setoid) = struct
    module Z = Sets.Free$(X)
    include Coproduct_set(SA)(Z.Alg)
  end
  module FE0 = Free_ext_from_coprod$(Sets)
  module FE1 = FE0$(SA)
  module FE = FE1$(CX)
  module SC = Split(C)
  module P1 = S.PS$(FE)
  module P2 = P1$(SC)
  module P = P2$(L)
  include P
end
