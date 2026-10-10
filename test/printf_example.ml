
(** A standard typed printf function based on CPS with an accumulator. *)
module Printf_unstaged :
sig
  type (_,_) t

  val lit : string -> ('a, 'a) t

  val (++) : ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t

  val int : ('a, int -> 'a) t
  val str : ('a, string -> 'a) t

  val sprintf : (string, 'a) t -> 'a
end =
struct
  type ('a,'r) t = (string -> 'a) -> (string -> 'r)

  let lit x = fun k -> fun s -> k (s ^ x)

  let (++) f1 f2 = fun k -> f1 (f2 k)

  let sprintf p = p (fun s -> s) ""

  let int' x = string_of_int x

  let str' x = x

  let (!%) to_str = fun k -> fun s -> fun x -> k (s ^ to_str x)

  let int x = !% int' x
  let str x = !% str' x
end

module Printf_staged :
sig
  type (_,_) t

  $val lit : string -> ('a, 'a) t

  $val (++) : ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t

  $val int : ('a, int expr -> 'a) t
  $val str : ('a, string expr -> 'a) t

  $val sprintf : (string expr, 'a) t -> 'a
end =
struct
  type ('a,'r) t = (string expr -> 'a) -> (string expr -> 'r)

  $let lit : 'a. string -> ('a, 'a) t =
    fun x -> fun k -> fun s -> k << $s ^ $(Expr.string x) >>

  $let (++) : 'a 'b 'c. ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t =
    fun f1 f2 -> fun k -> f1 (f2 k)

  $let sprintf : 'a. (string expr, 'a) t -> 'a =
    fun p -> p (fun s -> s) << "" >>

  $let int' : int expr -> string expr = fun x -> << string_of_int $x >>
  $let str' : string expr -> string expr = fun x -> x

  $let (!%) : 'a 'x. ('x -> string expr) -> ('a, 'x -> 'a) t =
    fun to_str -> fun k -> fun s -> fun x -> k << $s ^ $(to_str x) >>

  $let int : 'a. ('a, int expr -> 'a) t = fun k -> (!%) (fun x -> int' x) k
  $let str : 'a. ('a, string expr -> 'a) t = fun k -> (!%) (fun x -> str' x) k
end

module Printf_partially_static :
sig
  type (_,_) t

  $val lit : string -> ('a, 'a) t

  $val (++) : ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t

  $val int : ('a, int expr -> 'a) t
  $val str : ('a, string expr -> 'a) t

  $val sprintf : (string expr, 'a) t -> 'a
end =
struct
  module String_monoid : Algebra.MONOID with type t = string = struct
    type t = string
    $let unit : t = ""
    $let (<*>) : t -> t -> t = fun x y -> x ^ y
  end

  module String_code_monoid : Algebra.MONOID with type t = string expr = struct
    type t = string expr
    $let unit : t = << "" >>
    $let (<*>) : t -> t -> t = fun x y -> << $x ^ $y >>
  end

  module String_lift = struct
    type t = string
    $let lift : t -> t expr = fun s -> Expr.string s
  end

  module PS0 = Monoids.PS_monoid$(String_monoid)
  module PS1 = PS0$(String_code_monoid)
  module Ps_string = PS1$(String_lift)

  open Ps_string
  open Ps_string.Op

  type ('a,'r) t = (Ps_string.T.t -> 'a) -> (Ps_string.T.t -> 'r)

  $let lit : 'a. string -> ('a, 'a) t =
    fun x -> fun k -> fun s -> k (s <*> sta x)

  $let (++) : 'a 'b 'c. ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t =
    fun f1 f2 -> fun k -> f1 (f2 k)

  $let sprintf : 'a. (string expr, 'a) t -> 'a =
    fun p -> p (fun s -> cd s) unit

  $let int' : int expr -> Ps_string.T.t =
    fun x -> var (Aux.var << string_of_int $x >>)
  $let str' : string expr -> Ps_string.T.t =
    fun x -> var (Aux.var x)

  $let (!%) : 'a 'x. ('x -> Ps_string.T.t) -> ('a, 'x -> 'a) t =
    fun to_str -> fun k -> fun s -> fun x -> k (s <*> to_str x)

  $let int : 'a. ('a, int expr -> 'a) t = fun k -> (!%) (fun x -> int' x) k
  $let str : 'a. ('a, string expr -> 'a) t = fun k -> (!%) (fun x -> str' x) k
end


let unstaged_example : int -> int -> string =
  Printf_unstaged.(sprintf
                     (lit "(" ++ int ++ lit "," ++ int ++ lit ")"))

$let staged_example : int expr -> int expr -> string expr =
  Printf_staged.(sprintf
                     (lit "(" ++ int ++ lit "," ++ int ++ lit ")"))

$let partially_static_example : int expr -> int expr -> string expr =
  Printf_partially_static.(sprintf
                             (lit "(" ++ int ++ lit "," ++ int ++ lit ")"))

$let assoc_staged : (int -> int -> string) expr =
  << fun x y ->
    $(Printf_staged.(sprintf
                        ((int ++ lit "a") ++ (lit "b" ++ int)))
        <<x>> <<y>>) >>

$let assoc_ps : unit -> (int -> int -> string) expr = fun () ->
  << fun x y ->
    $(Printf_partially_static.(sprintf
                                  ((int ++ lit "a") ++ (lit "b" ++ int)))
        <<x>> <<y>>) >>

let staged_fn : int -> int -> string =
  $( << fun x y -> $(staged_example <<x>> <<y>>) >> )
let ps_fn : int -> int -> string =
  $( << fun x y -> $(partially_static_example <<x>> <<y>>) >> )

let () = begin
  (** All three implementations should produce identical behaviour *)
  assert (unstaged_example 3 4 = "(3,4)");
  assert (staged_fn 3 4 = "(3,4)");
  assert (ps_fn 3 4 = "(3,4)");

  assert ($( assoc_staged ) 3 4 = "3ab4");
  assert ($( assoc_ps () ) 3 4 = "3ab4");

  print_endline "printf_example: all assertions passed"
end
