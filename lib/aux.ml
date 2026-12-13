open Algebra


module type Setoid = sig
  include TYPE
  $val compare : t -> t -> int
end

(** Some setoids *)
type void = {elim_empty : 'a. 'a}
module Zero  = struct
  type t = void
  $let compare : t -> t -> int = fun _ _ -> 0
  $let whatever : 'a. void -> 'a = fun {elim_empty} -> elim_empty
end

module One = struct
  type t = unit
  $let compare : t -> t -> int = fun _ _ -> 0
end

module Two  = struct
  type t = bool
  $let compare : t -> t -> int = fun x y ->
    match x,y with
      false, false ->  0
    | false, true  -> -1
    | true , false ->  1
    | true , true  ->  0
end

module type PARTIALLY_STATIC =
sig
  (* These names are different from those currently used in the paper,
     but the interface is otherwise the same. *)
  type t
  type sta
  $val sta : sta -> t
  $val dyn : sta expr -> t
  $val cd : t -> sta expr
end

type 'a var = Var of 'a expr * int

$let var_counter : int ref = ref 0

$let var : 'a. 'a expr -> 'a var =
  fun x -> incr var_counter; Var (x, !var_counter)

$let cd_of_var : 'a. 'a var -> 'a expr =
  fun (Var (c, _)) -> c

module Var (A: sig type t end) : Setoid with type t = A.t var =
struct
  type t = A.t var
  $let compare : t -> t -> int =
    fun (Var (_, l)) (Var (_, r)) -> Stdlib.compare l r
end

(** Bags *)

$let mergefn : 'a 'k. ('a -> 'a -> 'a) -> 'k -> 'a option -> 'a option -> 'a option
  = fun (+) _ l r ->
  match l, r with
    None, None -> None
  | Some v, None
  | None, Some v -> Some v
  | Some l, Some r ->
    Some (l + r)

module Bag $(A: Setoid) :
sig
  type t
  $val zero : t
  $val (<+>) : t -> t -> t

  $val (<*>) : int -> t -> t
  $val single : A.t -> t
  $val inv : t -> t
  $val fold : 'a. (A.t -> int -> 'a -> 'a) -> 'a -> t -> 'a

  $val compare : t -> t -> int
end =
struct
    type t = (A.t * int) list

  $let zero : t = []
  $let single : A.t -> t = fun v -> [ (v, 1) ]

  $let (<+>) : t -> t -> t = fun l r ->
    let rec merge l r =
      match l, r with
      | [], t | t, [] -> t
      | (ka, na) :: la, (kb, nb) :: rb ->
        let c = A.compare ka kb in
        if c < 0 then (ka, na) :: merge la r
        else if c > 0 then (kb, nb) :: merge l rb
        else (ka, na + nb) :: merge la rb
    in
    merge l r

  $let fold : 'a. (A.t -> int -> 'a -> 'a) -> 'a -> t -> 'a =
    fun f empty t -> List.fold_left (fun acc (k, n) -> f k n acc) empty t

  $let inv : t -> t = fun t -> List.map (fun (k, n) -> (k, -n)) t

  $let (<*>) : int -> t -> t =
    fun n xs -> List.map (fun (k, m) -> (k, n * m)) xs

  $let compare : t -> t -> int = fun l r ->
    let rec go l r =
      match l, r with
      | [], [] -> 0
      | [], _ :: _ -> -1
      | _ :: _, [] -> 1
      | (ka, na) :: la, (kb, nb) :: rb ->
        let c = A.compare ka kb in
        if c <> 0 then c
        else
          let c = Stdlib.compare na nb in
          if c <> 0 then c else go la rb
    in
    go l r
end

module Int =
struct
  type t = int
  $let compare : t -> t -> int = fun x y -> Stdlib.compare x y

  $let (<+>) : t -> t -> t = fun x y -> x + y
  $let (<*>) : t -> t -> t = fun x y -> x * y

  $let neg : t -> t = fun x -> -x

  $let zero : t = 0
  $let unit : t = 1
end

module Code $(X : Setoid) : TYPE with type t = X.t expr =
struct
  type t = X.t expr
end

module Int_code =
struct
  type t = int expr
  $let (<+>) : t -> t -> t = fun x y -> << $x + $y >>
  $let (<*>) : t -> t -> t = fun x y -> << $x * $y >>
  $let zero : t = << 0 >>
  $let unit : t = << 1 >>
  $let neg : t -> t = fun x -> << - $x >>
end


module type LIFT = sig
  type t
  $val lift : t -> t expr
end

