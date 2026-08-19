open Algebra


module type Setoid = sig
  include TYPE
  macro compare : t -> t -> int
end

(** Some setoids *)
type void = {elim_empty : 'a. 'a}
module Zero  = struct
  type t = void
  macro compare : t -> t -> int = fun _ _ -> 0
  macro whatever : 'a. void -> 'a = fun {elim_empty} -> elim_empty
end

module One = struct
  type t = unit
  macro compare : t -> t -> int = fun _ _ -> 0
end

module Two  = struct
  type t = bool
  macro compare : t -> t -> int = fun x y ->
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
  macro sta : sta -> t
  macro dyn : sta expr -> t
  macro cd : t -> sta expr
end

type 'a var = Var of 'a expr * int

macro fresh_stamp : unit -> int = fun () ->
  match
    (Obj.magic
       (CamlinternalQuote.Identifier.rename
          (Obj.magic (CamlinternalLam.Ident.Local { name = "v"; stamp = 0 })))
     : CamlinternalLam.Ident.t)
  with
  | CamlinternalLam.Ident.Local { stamp; _ } -> stamp
  | _ -> assert false

macro var : 'a. 'a expr -> 'a var =
  fun x -> Var (x, fresh_stamp ())

macro cd_of_var : 'a. 'a var -> 'a expr =
  fun (Var (c, _)) -> c

module Var (A: sig type t end) : Setoid with type t = A.t var =
struct
  type t = A.t var
  macro compare : t -> t -> int =
    fun (Var (_, l)) (Var (_, r)) -> Stdlib.compare l r
end

(** Bags *)

macro mergefn : 'a 'k. ('a -> 'a -> 'a) -> 'k -> 'a option -> 'a option -> 'a option
  = fun (+) _ l r ->
  match l, r with
    None, None -> None
  | Some v, None
  | None, Some v -> Some v
  | Some l, Some r ->
    Some (l + r)

module Bag [A: Setoid] :
sig
  type t
  macro zero : unit -> t
  macro (<+>) : t -> t -> t

  macro (<*>) : int -> t -> t
  macro single : A.t -> t
  macro inv : t -> t
  macro fold : 'a. (A.t -> int -> 'a -> 'a) -> 'a -> t -> 'a

  macro compare : t -> t -> int
end =
struct
    type t = (A.t * int) list

  macro zero : unit -> t = fun () -> []
  macro single : A.t -> t = fun v -> [ (v, 1) ]

  macro (<+>) : t -> t -> t = fun l r ->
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

  macro fold : 'a. (A.t -> int -> 'a -> 'a) -> 'a -> t -> 'a =
    fun f empty t -> List.fold_left (fun acc (k, n) -> f k n acc) empty t

  macro inv : t -> t = fun t -> List.map (fun (k, n) -> (k, -n)) t

  macro (<*>) : int -> t -> t =
    fun n xs -> List.map (fun (k, m) -> (k, n * m)) xs

  macro compare : t -> t -> int = fun l r ->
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
  macro compare : t -> t -> int = fun x y -> Stdlib.compare x y

  macro (<+>) : t -> t -> t = fun x y -> x + y
  macro (<*>) : t -> t -> t = fun x y -> x * y

  macro neg : t -> t = fun x -> -x

  macro zero : unit -> t = fun () -> 0
  macro unit : unit -> t = fun () -> 1
end

module Code [X : Setoid] : TYPE with type t = X.t expr =
struct
  type t = X.t expr
end

module Int_code =
struct
  type t = int expr
  macro (<+>) : t -> t -> t = fun x y -> << $x + $y >>
  macro (<*>) : t -> t -> t = fun x y -> << $x * $y >>
  macro zero : unit -> t = fun () -> << 0 >>
  macro unit : unit -> t = fun () -> << 1 >>
  macro neg : t -> t = fun x -> << - $x >>
end


module type LIFT = sig
  type t
  macro lift : t -> t expr
end

