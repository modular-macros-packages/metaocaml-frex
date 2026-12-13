open Algebra
open Aux
open Commutative_rings

module Dot $(A : S.Algebra) =
struct
  $let (<|*|>) : A.T.t list -> A.T.t list -> A.T.t = fun xs ys ->
    A.Op.(
      List.fold_right2
        (fun x y a ->
           (x <*> y) <+> a
        )
        xs ys zero
    )
end

$let rec (--) : int -> int -> int list = fun a b ->
  if b < a
  then []
  else a :: ((a + 1) -- b)

module Int_lift = struct
  type t = int
  $let lift : t -> t expr = fun n -> Expr.int n
end

module PS_Int = PS_csr$(Int)$(Int_code)$(Int_lift)

$let helper : int list -> PS_Int.T.t list = PS_Int.(
           List.map
             sta
         )
$let xs : PS_Int.T.t list = helper (1 -- 10000)
$let ys : PS_Int.T.t list = xs

module D = Dot$(PS_Int)

let main =
  Printf.printf "%d\n" $(PS_Int.cd D.(xs <|*|> ys))
