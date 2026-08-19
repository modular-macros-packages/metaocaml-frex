open Algebra
open Aux

module S = Aux_monoid
include S

module Monoids : PRES =
struct
  module Free [X : Setoid] =
  struct
    module Alg = struct
      module T = struct type t = X.t list end
      module Op = struct
        macro unit : unit -> T.t = fun () -> []
        macro (<*>) : T.t -> T.t -> T.t = fun x y -> x @ y
      end
    end

    macro var : X.t -> Alg.T.t = fun x -> [x]

    module Bind [C : Algebra] =
    struct
      macro (>>=) : Alg.T.t -> (X.t -> C.T.t) -> C.T.t =
        fun xs f -> match xs with
        | [x] -> f x
        | xs -> List.fold_right (fun c acc -> C.Op.(<*>) c acc)
                  (List.map f xs) (C.Op.unit ())
    end
  end
end

module Split [M : MONOID] = struct module T = M module Op = M end

(* Singleton types *)
type a = A and b = B

type ('a, 'b, 'start) alt =
    Empty : ('a, 'b, _) alt
  | ConsA : 'a * ('a, 'b, b) alt -> ('a, 'b, a) alt
  | ConsB : 'b * ('a, 'b, a) alt -> ('a, 'b, b) alt

type ('a, 'b) monoid_coproduct =
  M : ('a, 'b, _) alt -> ('a, 'b) monoid_coproduct

(* Can probably be a lot more efficient if we use the representation
   in Prop 4 instead of the coproduct.

   Actually, perhaps not. We're happy to do lots of computation up
   front if it means that the generated code is efficient.

   The code below has some redudancy (see Prop. 3 in the note, or the
   big comment below): we're never checking that we're cancelling out
   the units.
*)
(** Coproduct of monoids *)
module Coproduct_monoid [A : Algebra] [B : Algebra] =
struct
  module A = A
  module B = B
  type t' = (A.T.t, B.T.t) monoid_coproduct

  macro consA : 'start. A.T.t -> (A.T.t, B.T.t, 'start) alt -> (A.T.t, B.T.t, a) alt =
    fun (type start) a (m : (A.T.t, B.T.t, start) alt) : (A.T.t, B.T.t, a) alt ->
      match m with
      | Empty -> ConsA (a, Empty)
      | ConsA (a', m) -> ConsA (A.Op.(<*>) a a', m)
      | ConsB _ as r -> ConsA (a, r)

  macro consB : 'start. B.T.t -> (A.T.t, B.T.t, 'start) alt -> (A.T.t, B.T.t, b) alt =
    fun (type start) b (m : (A.T.t, B.T.t, start) alt) : (A.T.t, B.T.t, b) alt ->
      match m with
      | Empty -> ConsB (b, Empty)
      | ConsA _ as r -> ConsB (b, r)
      | ConsB (b', m) -> ConsB (B.Op.(<*>) b b', m)

  macro rec mul : 'start 'start2.
    (A.T.t, B.T.t, 'start) alt -> (A.T.t, B.T.t, 'start2) alt -> t' =
    fun (type start start2)
        (l : (A.T.t, B.T.t, start) alt)
        (r : (A.T.t, B.T.t, start2) alt) : t' ->
            match l, r with
      | l, Empty -> M l
      | Empty, r -> M r
      | ConsA (a, m), r -> let M m' = mul m r in M (consA a m')
      | ConsB (b, m), r -> let M m' = mul m r in M (consB b m')
  module T = struct
    module T = struct type t = t' end
    module Op = struct
      macro (<*>) : t' -> t' -> t' = fun (M l) (M r) -> mul l r
      macro unit : unit -> t' = fun () -> M Empty
    end
  end
  macro inl : A.T.t -> t' = fun a -> M (ConsA (a, Empty))
  macro inr : B.T.t -> t' = fun b -> M (ConsB (b, Empty))
  module Eva [C : Algebra] = struct
    macro eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> t' -> C.T.t =
      fun f g (M c) ->
        let rec cot' : type start.(A.T.t, B.T.t, start) alt -> C.T.t = function
          | Empty -> C.Op.unit ()
          | ConsA (a, Empty) -> f a (* non-empty list optimization: drop the unit *)
          | ConsB (b, Empty) -> g b (* ditto *)
          | ConsA (a, m) -> C.Op.(<*>) (f a) (cot' m)
          | ConsB (b, m) -> C.Op.(<*>) (g b) (cot' m)
        in cot' c
  end
end

module Free_monoid(A: TYPE) :
  MONOID with type t = A.t list =
struct
  type t = A.t list
  macro unit : unit -> t = fun () -> []
  macro (<*>) : t -> t -> t = fun x y -> x @ y
end

module Free_ext_monoid [M : MONOID] : Free_extension
  with module A.T = M =
struct
  module A = Split[M]

  module PS [X : Setoid] = struct
    module FX = Monoids.Free[X]
    module CM_A = Coproduct_monoid[A]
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

module PS_monoid [A : MONOID] [C : MONOID with type t = A.t expr]
    [L : LIFT with type t = A.t] =
struct
  module FE = Free_ext_monoid[A]
  module SC = Split[C]
  module P1 = S.PS[FE]
  module P2 = P1[SC]
  module P = P2[L]
  include P
end
