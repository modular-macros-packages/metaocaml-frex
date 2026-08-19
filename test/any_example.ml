open Algebra

(** This example shows

    - how to combine different partially-static structures (monoids &
      commutative monoids)

    - that the cotuple operation is useful for partially-static data.
      (It's not really surprising that we need a destructor!  But this
       has been missed in previous work, and it's useful to see that
       the cotuple operation fits nicely.)  -
*)

(** Commutative monoid ⟨∧, ⊤⟩ ... *)
module Band : CMONOID with type t = bool =
struct type t = bool
       macro (<+>) : t -> t -> t = fun x y -> x && y
       macro zero : unit -> t = fun () -> true
 end
(** ... and the dynamic version ... *)
module Band_code : CMONOID with type t = bool expr =
struct type t = bool expr
       macro (<+>) : t -> t -> t = fun x y -> << $x && $y >>
       macro zero : unit -> t = fun () -> << true >>
end
module Bool_lift = struct
  type t = bool
  macro lift : t -> t expr = fun b -> Expr.bool b
end
(** ... and the partially-static version *)
module PB0 = Commutative_monoids.PS_commutative_monoid[Band]
module PB1 = PB0[Band_code]
module Ps_band = PB1[Bool_lift]

(** Commutative monoid ⟨∨, ⊥⟩ ... *)
module Bor : CMONOID with type t = bool =
struct type t = bool
       macro (<+>) : t -> t -> t = fun x y -> x || y
       macro zero : unit -> t = fun () -> false
end
(** ... and the dynamic version ... *)
module Bor_code : CMONOID with type t = bool expr =
struct type t = bool expr
       macro (<+>) : t -> t -> t = fun x y -> << $x || $y >>
       macro zero : unit -> t = fun () -> << false >>
end
(** ... and the partially-static version *)
module PR0 = Commutative_monoids.PS_commutative_monoid[Bor]
module PR1 = PR0[Bor_code]
module Ps_bor = PR1[Bool_lift]


(** Functor that forgets commutativity.  (This belongs elsewhere) *)
module Monoid_of_cmonoid [C : CMONOID] (* : MONOID with type t = C.t *) =
struct
  module T = struct type t = C.t end
  module Op = struct
    macro (<*>) : T.t -> T.t -> T.t = fun x y -> C.(<+>) x y
    macro unit : unit -> T.t = fun () -> C.zero ()
  end
end

(** Partially-static monoid for 'int list' *)
module IntListMonoid = Monoids.Free_monoid(struct type t = int end)
module IntListCodeMonoid =
struct
  type t = int list expr
  macro unit : unit -> t = fun () -> << [] >>
  macro (<*>) : t -> t -> t = fun x y -> << $x @ $y >>
end
module IntList_lift = struct
  type t = int list
  macro lift : t -> t expr = fun l -> Expr.list (List.map (fun n -> Expr.int n) l)
end
module PI0 = Monoids.PS_monoid[IntListMonoid]
module PI1 = PI0[IntListCodeMonoid]
module Ps_intlist = PI1[IntList_lift]

(** The cotuple module that eliminates to partially-static ⟨∧, ⊤⟩ *)
module Band_cm = struct type t = Ps_band.T.t include Ps_band.Op end
module MB = Monoid_of_cmonoid[Band_cm]
module C1 = Ps_intlist.Eva[MB]

(** Partially-static for-all function: both argument and result are
    partially static.  The function computes statically and dynamically with the
    respective portions of the input.

    However, note that this currently does too much work, since && isn't lazy.
    Perhaps we can use explicit laziness to make it more efficient.
*)
macro for_all_ps : (int -> bool) * ((int -> bool) expr) -> Ps_intlist.T.t -> Ps_band.T.t
  = fun (p, p') l ->
    C1.eva
      (fun sl -> Ps_band.sta (List.for_all p sl))
      (fun v -> Ps_band.var (Aux.var << List.for_all $p' $(Aux.cd_of_var v) >>))
      l

(** The cotuple module that eliminates to partially-static ⟨∨, ⊥⟩ *)
module Bor_cm = struct type t = Ps_bor.T.t include Ps_bor.Op end
module MR = Monoid_of_cmonoid[Bor_cm]
module C2 = Ps_intlist.Eva[MR]

(** Partially-static exists function: both argument and result are
    partially static.  The function computes statically and
    dynamically with the respective portions of the input.

    However, note that this currently does too much work, since || isn't lazy.
    Perhaps we can use explicit laziness to make it more efficient.
*)
macro exists_ps : (int -> bool) * ((int -> bool) expr) -> Ps_intlist.T.t -> Ps_bor.T.t
  = fun (p, p') l ->
    C2.eva
      (fun sl -> Ps_bor.sta (List.exists p sl))
      (fun v -> Ps_bor.var (Aux.var << List.exists $p' $(Aux.cd_of_var v) >>))
      l

macro check_all : unit -> bool expr = fun () ->
  let l = Ps_intlist.Op.(<*>) (Ps_intlist.sta [1;2;3])
            (Ps_intlist.var (Aux.var << [4;5] >>)) in
  Ps_band.cd (for_all_ps ((fun x -> x > 0), << fun x -> x > 0 >>) l)

macro check_any : unit -> bool expr = fun () ->
  let l = Ps_intlist.Op.(<*>) (Ps_intlist.sta [1;2;3])
            (Ps_intlist.var (Aux.var << [4;5] >>)) in
  Ps_bor.cd (exists_ps ((fun x -> x > 4), << fun x -> x > 4 >>) l)

let () = begin
  assert ($( check_all () ));
  assert ($( check_any () ));
  print_endline "any_example: all assertions passed"
end
