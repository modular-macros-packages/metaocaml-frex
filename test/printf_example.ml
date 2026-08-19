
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

module Printf_staged =
struct
  type ('a,'r) t = (string expr -> 'a) -> (string expr -> 'r)

  macro lit : 'a. string -> ('a, 'a) t =
    fun x -> fun k -> fun s -> k << $s ^ $(Expr.string x) >>

  macro (++) : 'a 'b 'c. ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t =
    fun f1 f2 -> fun k -> f1 (f2 k)

  macro sprintf : 'a. (string expr, 'a) t -> 'a =
    fun p -> p (fun s -> s) << "" >>

  macro int' : int expr -> string expr = fun x -> << string_of_int $x >>
  macro str' : string expr -> string expr = fun x -> x

  macro (!%) : 'a 'x. ('x -> string expr) -> ('a, 'x -> 'a) t =
    fun to_str -> fun k -> fun s -> fun x -> k << $s ^ $(to_str x) >>

  macro int : 'a. ('a, int expr -> 'a) t = fun k -> (!%) (fun x -> int' x) k
  macro str : 'a. ('a, string expr -> 'a) t = fun k -> (!%) (fun x -> str' x) k
end

module Printf_partially_static =
struct
  module String_monoid = struct
    type t = string
    macro unit : unit -> t = fun () -> ""
    macro (<*>) : t -> t -> t = fun x y -> x ^ y
  end

  module String_code_monoid = struct
    type t = string expr
    macro unit : unit -> t = fun () -> << "" >>
    macro (<*>) : t -> t -> t = fun x y -> << $x ^ $y >>
  end

  module String_lift = struct
    type t = string
    macro lift : t -> t expr = fun s -> Expr.string s
  end

  module PS0 = Monoids.PS_monoid[String_monoid]
  module PS1 = PS0[String_code_monoid]
  module Ps_string = PS1[String_lift]

  type ('a,'r) t = (Ps_string.T.t -> 'a) -> (Ps_string.T.t -> 'r)

  macro lit : 'a. string -> ('a, 'a) t =
    fun x -> fun k -> fun s -> k (Ps_string.Op.(<*>) s (Ps_string.sta x))

  macro (++) : 'a 'b 'c. ('b, 'a) t -> ('c, 'b) t -> ('c, 'a) t =
    fun f1 f2 -> fun k -> f1 (f2 k)

  macro sprintf : 'a. (string expr, 'a) t -> 'a =
    fun p -> p (fun s -> Ps_string.cd s) (Ps_string.Op.unit ())

  macro int' : int expr -> Ps_string.T.t =
    fun x -> Ps_string.var (Aux.var << string_of_int $x >>)
  macro str' : string expr -> Ps_string.T.t =
    fun x -> Ps_string.var (Aux.var x)

  macro (!%) : 'a 'x. ('x -> Ps_string.T.t) -> ('a, 'x -> 'a) t =
    fun to_str -> fun k -> fun s -> fun x -> k (Ps_string.Op.(<*>) s (to_str x))

  macro int : 'a. ('a, int expr -> 'a) t = fun k -> (!%) (fun x -> int' x) k
  macro str : 'a. ('a, string expr -> 'a) t = fun k -> (!%) (fun x -> str' x) k
end


let unstaged_example : int -> int -> string =
  Printf_unstaged.(sprintf
                     (lit "(" ++ int ++ lit "," ++ int ++ lit ")"))

macro staged_example : int expr -> int expr -> string expr =
  fun x y ->
    let (++) = Printf_staged.(++)
    and lit = Printf_staged.lit in
    Printf_staged.sprintf
      (lit "(" ++ Printf_staged.int ++ lit "," ++ Printf_staged.int ++ lit ")")
      x y

macro partially_static_example : int expr -> int expr -> string expr =
  fun x y ->
    let (++) = Printf_partially_static.(++)
    and lit = Printf_partially_static.lit in
    Printf_partially_static.sprintf
      (lit "(" ++ Printf_partially_static.int
       ++ lit "," ++ Printf_partially_static.int ++ lit ")")
      x y

macro assoc_staged : unit -> (int -> int -> string) expr = fun () ->
  let (++) = Printf_staged.(++)
  and lit = Printf_staged.lit in
  << fun x y ->
    $(Printf_staged.sprintf
        ((Printf_staged.int ++ lit "a") ++ (lit "b" ++ Printf_staged.int))
        <<x>> <<y>>) >>

macro assoc_ps : unit -> (int -> int -> string) expr = fun () ->
  let (++) = Printf_partially_static.(++)
  and lit = Printf_partially_static.lit in
  << fun x y ->
    $(Printf_partially_static.sprintf
        ((Printf_partially_static.int ++ lit "a")
         ++ (lit "b" ++ Printf_partially_static.int))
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

  assert ($( assoc_staged () ) 3 4 = "3ab4");
  assert ($( assoc_ps () ) 3 4 = "3ab4");

  print_endline "printf_example: all assertions passed"
end
