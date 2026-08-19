open Algebra
open Aux

module Aux' [A : CMONOID] =
struct
  include A

  macro (<*>) : int -> A.t -> A.t = fun n a ->
    match n with
      n when n < 0 -> raise (Invalid_argument "passed a negative integer")
    | 0 -> A.zero ()
    | n -> let rec sum n acc =
           match n with
           | 1 -> acc
           | n -> sum (n - 1) (A.(<+>) acc a)
      in sum n a
end

module S = Aux_cgroup
include S

module Split [M : CGROUP] = struct module T = M module Op = M end
module Join [M : Algebra] = struct include M.T include M.Op end

module Abelian_groups =
struct
  module Free [X : Setoid] =
  struct
    module XBag = Bag[X]
    module Alg = struct
      module Op = struct
        type t = XBag.t
        macro zero : unit -> t = fun () -> XBag.zero ()
        macro (<+>) : t -> t -> t = fun x y -> XBag.(<+>) x y
        macro inv : t -> t = fun x -> XBag.inv x
      end
      module T = Op
    end
    macro var : X.t -> Alg.T.t = fun x -> XBag.single x

    module Bind [A : Algebra] =
    struct
      module JA = Join[A]
      module AuxA = Aux'[JA]
      macro (>>=) : Alg.T.t -> (X.t -> A.T.t) -> A.T.t =
        fun xs f ->
          XBag.fold
            (fun x n ys ->
               if n >= 0
               then JA.(<+>) ys (AuxA.(<*>) n (f x))
               else JA.(<+>) ys (JA.inv (AuxA.(<*>) (-n) (f x))))
            (JA.zero ())
            xs
    end
  end
end

module Coproduct_cgroup [A : Algebra] [B : Algebra] =
struct
  module CM_A = Commutative_monoids.Coproduct_cmonoid[A]
  module Y = CM_A[B]
  module T = struct
    module T = Y.T.T
    module Op = struct
      include Y.T.Op
      macro inv : T.t -> T.t = fun (a, b) -> (A.Op.inv a, B.Op.inv b)
    end
  end
  module A = A
  module B = B
  macro inl : A.T.t -> T.T.t = fun a -> Y.inl a
  macro inr : B.T.t -> T.T.t = fun b -> Y.inr b
  module Eva [C : Algebra] = struct
    module Z = Y.Eva[C]
    macro eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g x -> Z.eva f g x
  end
end

module Free_ext_cgroup [M : CGROUP] : Free_extension
  with module A.T = M =
struct
  module A = Split[M]

  module PS [X : Setoid] = struct
    module FX = Abelian_groups.Free[X]
    module CG_A = Coproduct_cgroup[A]
    module CX = CG_A[FX.Alg]
    module Alg = CX.T

    macro sta : A.T.t -> Alg.T.t = fun x -> CX.inl x
    macro var : X.t -> Alg.T.t = fun x -> CX.inr (FX.var x)

    module Eva [D : Algebra] = struct
      module CEva = CX.Eva[D]
      module FBind = FX.Bind[D]
      macro eva : (A.T.t -> D.T.t) -> (X.t -> D.T.t) -> Alg.T.t -> D.T.t =
        fun h e c -> CEva.eva h (fun xs -> FBind.(>>=) xs e) c
    end
  end
end

module PS_commutative_group [A : CGROUP]
    [C : CGROUP with type t = A.t expr]
    [L : LIFT with type t = A.t] =
struct
  module FE = Free_ext_cgroup[A]
  module SC = Split[C]
  module P1 = S.PS[FE]
  module P2 = P1[SC]
  module P = P2[L]
  include P
end
