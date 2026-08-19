open Algebra
open Aux
open Commutative_rings

module Dot [A : S.Algebra] =
struct
  macro (<|*|>) : A.T.t list -> A.T.t list -> A.T.t = fun xs ys ->
    List.fold_right2
      (fun x y a -> A.Op.(<+>) (A.Op.(<*>) x y) a)
      xs ys (A.Op.zero ())
end

macro rec (--) : int -> int -> int list = fun a b ->
  if b < a
  then []
  else a :: ((a + 1) -- b)

module Int_lift = struct
  type t = int
  macro lift : t -> t expr = fun n -> Expr.int n
end

module P0 = PS_csr[Int]
module P1 = P0[Int_code]
module PS_Int = P1[Int_lift]

module D = Dot[PS_Int]

macro dot : unit -> int expr = fun () ->
  let xs = List.map (fun n -> PS_Int.sta n) (1 -- 10000) in
  PS_Int.cd (D.(<|*|>) xs xs)

let main =
  Printf.printf "%d\n" $(dot ())
