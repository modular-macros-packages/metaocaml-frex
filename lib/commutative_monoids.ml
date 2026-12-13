open Algebra
open Aux

module Aux' $(A : CMONOID)
= struct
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

module S = Aux_cmonoid
include S

module Split $(M : CMONOID) = struct module T = M module Op = M end
module Join $(M : Algebra) = struct include M.T include M.Op end

module Commutative_monoids =
struct
  module Free $(X : Setoid) =
  struct
    module XBag = Bag$(X)

    module Alg = struct
      module T = struct type t = XBag.t end
      module Op = struct
        $let zero : T.t = XBag.zero
        $let (<+>) : T.t -> T.t -> T.t = fun x y -> XBag.(<+>) x y
      end
    end

    $let var : X.t -> Alg.T.t = fun x -> XBag.single x
  end

  module Bind $(X : Setoid) $(A : Algebra) =
  struct
    module XBag = Bag$(X)
    module AuxA = Aux'$(Join$(A))
    $let (>>=) : Free$(X).Alg.T.t -> (X.t -> A.T.t) -> A.T.t =
      fun xs f ->
        XBag.fold
          (fun x n ys -> AuxA.(ys <+> (n <*> (f x))))
          AuxA.zero
          xs
  end
end

(** Coproduct of commutative monoids *)
module Coproduct_cmonoid $(A : Algebra) $(B : Algebra) =
struct
  module A = A
  module B = B
  module T = struct
    module T = struct type t = A.T.t * B.T.t end
    module Op = struct
      $let zero : T.t = (A.Op.zero, B.Op.zero)
      $let (<+>) : T.t -> T.t -> T.t =
        fun (a, b) (a', b') -> (A.Op.(a <+> a'), B.Op.(b <+> b'))
    end
  end
  $let inl : A.T.t -> T.T.t = fun a -> (a, B.Op.zero)
  $let inr : B.T.t -> T.T.t = fun b -> (A.Op.zero, b)
  module Eva $(C : Algebra) = struct
    $let eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g (a, b) -> C.Op.(f a <+> g b)
  end
end

module PS_commutative_monoid $(A : CMONOID)
    $(C : CMONOID with type t = A.t expr)
    $(L : LIFT with type t = A.t) =
  S.PS$(Free_ext_from_coprod$(Commutative_monoids)$(Split$(A))
         $(functor $(X : Setoid) ->
           struct
             module Z = Commutative_monoids.Free$(X)
             include Coproduct_cmonoid$(Split$(A))$(Z.Alg)
           end))
    $(Split$(C))
    $(L)
