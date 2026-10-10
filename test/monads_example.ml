open Aux
open Monads


module Lists = struct
  module Free $(X : Setoid) = struct
    type t = X.t list
    $let var : X.t -> t = fun x -> [x]
  end
  module Bind $(X : Setoid) $(Y : Setoid) = struct
    type tx = Free$(X).t
    type ty = Free$(Y).t
    $let (>>=) : tx -> (X.t -> ty) -> ty = fun xs f -> List.concat_map f xs
  end
end

module FL = Free$(Lists)
module A = FL$(Int)

module FE = struct
  module Algebra = A
  type sta = A.t
  module PS $(X : Setoid) = struct
    module Pres = Lists
    type t = (sta, X.t) Either.t list
    module Bind $(Y : Setoid) = struct
      type free = Lists.Free$(Y).t
      $let (>>=) : free -> (Y.t -> t) -> t = fun ys f -> List.concat_map f ys
    end
    $let sta : sta -> t = fun s -> [Either.Left s]
    $let var : X.t -> t = fun x -> [Either.Right x]
    module Eva $(C : ALGEBRA with module Pres = Lists) = struct
      module CB = C.Bind$(Int)
      $let eva : (sta -> C.t) -> (X.t -> C.t) -> t -> C.t = fun f g l ->
        let vals =
          List.map (function Either.Left s -> f s | Either.Right x -> g x) l in
        CB.(>>=) (List.init (List.length vals) Fun.id) (fun i -> List.nth vals i)
    end
  end
end

module D = struct
  module A = A
  module Lift $(X : Setoid) = struct
    type free = A.Pres.Free$(X).t
    $let lift : free -> (X.t -> A.t expr) -> A.t expr = fun xs f ->
      List.fold_right (fun x acc -> << $(f x) @ $acc >>) xs << [] >>
  end
end

module IntListLift = struct
  type t = A.t
  $let lift : t -> t expr = fun l -> Expr.list (List.map Expr.int l)
end

module P0 = PS_from_FREE_EXT$(FE)
module P1 = P0$(D)
module P = P1$(IntListLift)

module PB = P.Bind$(Two)
$let sta_then_dyn : int list expr -> int list expr = fun dyn ->
  P.cd (PB.(>>=) [true; false]
          (fun b -> if b then P.sta [1; 2] else P.dyn dyn))

let sta_only : int list = $(P.cd (P.sta [1; 2; 3]))
let dyn_only : int list -> int list = fun l -> $(P.cd (P.dyn << l >>))
let mixed : int list -> int list = fun l -> $(sta_then_dyn << l >>)

let () = begin
  assert (sta_only = [1; 2; 3]);
  assert (dyn_only [4; 5] = [4; 5]);
  assert (mixed [3; 4] = [1; 2; 3; 4]);
  print_endline "monads_example: all assertions passed"
end
