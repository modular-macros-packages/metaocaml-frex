open Algebra
open Aux

module Aux' [A : CMONOID]
= struct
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

module S = Aux_cmonoid
include S

module Split [M : CMONOID] = struct module T = M module Op = M end
module Join [M : Algebra] = struct include M.T include M.Op end

module Commutative_monoids =
struct
  module Free [X : Setoid] =
  struct
    module XBag = Bag[X]

    module Alg = struct
      module T = struct type t = XBag.t end
      module Op = struct
        macro zero : unit -> T.t = fun () -> XBag.zero ()
        macro (<+>) : T.t -> T.t -> T.t = fun x y -> XBag.(<+>) x y
      end
    end

    macro var : X.t -> Alg.T.t = fun x -> XBag.single x

    module Bind [A : Algebra] =
    struct
      module JA = Join[A]
      module AuxA = Aux'[JA]
      macro (>>=) : Alg.T.t -> (X.t -> A.T.t) -> A.T.t =
        fun xs f ->
          XBag.fold
            (fun x n ys -> JA.(<+>) ys (AuxA.(<*>) n (f x)))
            (JA.zero ())
            xs
    end
  end
end

(** Coproduct of commutative monoids *)
module Coproduct_cmonoid [A : Algebra] [B : Algebra] =
struct
  module A = A
  module B = B
  module T = struct
    module T = struct type t = A.T.t * B.T.t end
    module Op = struct
      macro zero : unit -> T.t = fun () -> (A.Op.zero (), B.Op.zero ())
      macro (<+>) : T.t -> T.t -> T.t =
        fun (a, b) (a', b') -> (A.Op.(<+>) a a', B.Op.(<+>) b b')
    end
  end
  macro inl : A.T.t -> T.T.t = fun a -> (a, B.Op.zero ())
  macro inr : B.T.t -> T.T.t = fun b -> (A.Op.zero (), b)
  module Eva [C : Algebra] = struct
    macro eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g (a, b) -> C.Op.(<+>) (f a) (g b)
  end
end

module Free_ext_cmonoid [M : CMONOID] : Free_extension
  with module A.T = M =
struct
  module A = Split[M]

  module PS [X : Setoid] = struct
    module FX = Commutative_monoids.Free[X]
    module CM_A = Coproduct_cmonoid[A]
    module CX = CM_A[FX.Alg]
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

module PS_commutative_monoid [A : CMONOID]
    [C : CMONOID with type t = A.t expr]
    [L : LIFT with type t = A.t] =
struct
  module FE = Free_ext_cmonoid[A]
  module SC = Split[C]
  module P1 = S.PS[FE]
  module P2 = P1[SC]
  module P = P2[L]
  include P
end
