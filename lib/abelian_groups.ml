open Algebra
open Aux

module Aux' $(A : CMONOID) =
struct
  include A

  $let (<*>) : int -> A.t -> A.t = fun n a ->
    match n with
      n when n < 0 -> raise (Invalid_argument "passed a negative integer")
    | 0 -> A.zero
    | n -> let rec sum n acc =
           match n with
           | 1 -> acc
           | n -> sum (n - 1) (A.(<+>) acc a)
      in sum n a
end

module S = Aux_cgroup
include S

module Split $(M : CGROUP) = struct module T = M module Op = M end
module Join $(M : Algebra) = struct include M.T include M.Op end

module Abelian_groups =
struct
  module Free $(X : Setoid) =
  struct
    module XBag = Bag$(X)
    module Alg = struct
      module Op = struct
        type t = XBag.t
        $let zero : t = XBag.zero
        $let (<+>) : t -> t -> t = fun x y -> XBag.(<+>) x y
        $let inv : t -> t = fun x -> XBag.inv x
      end
      module T = Op
    end
    $let var : X.t -> Alg.T.t = fun x -> XBag.single x
  end

  module Bind $(X : Setoid) $(A : Algebra) =
  struct
    module XBag = Bag$(X)
    module JA = Join$(A)
    module AuxA = Aux'$(JA)
    $let (>>=) : Free$(X).Alg.T.t -> (X.t -> A.T.t) -> A.T.t =
      fun xs f ->
        XBag.fold
          (fun x n ys ->
             if n >= 0
             then AuxA.(ys <+> (n <*> (f x)))
             else AuxA.(ys <+> JA.inv ((-n) <*> (f x))))
          AuxA.zero
          xs
  end
end

module Coproduct_cgroup $(A : Algebra) $(B : Algebra) =
struct
  module CM_A = Commutative_monoids.Coproduct_cmonoid$(A)
  module Y = CM_A$(B)
  module T = struct
    module T = Y.T.T
    module Op = struct
      include Y.T.Op
      $let inv : T.t -> T.t = fun (a, b) -> (A.Op.inv a, B.Op.inv b)
    end
  end
  module A = A
  module B = B
  $let inl, inr = Y.(inl, inr)
  module Eva $(C : Algebra) = struct
    module Z = Y.Eva$(C)
    $let eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g x -> Z.eva f g x
  end
end

module PS_commutative_group $(A : CGROUP)
    $(C : CGROUP with type t = A.t expr)
    $(L : LIFT with type t = A.t) =
struct
  module SA = Split$(A)
  module CG_A = Coproduct_cgroup$(SA)
  module CX $(X : Setoid) = struct
    module Z = Abelian_groups.Free$(X)
    include CG_A$(Z.Alg)
  end
  module FE0 = Free_ext_from_coprod$(Abelian_groups)
  module FE1 = FE0$(SA)
  module FE = FE1$(CX)
  module SC = Split$(C)
  module P1 = S.PS$(FE)
  module P2 = P1$(SC)
  module P = P2$(L)
  include P
end
