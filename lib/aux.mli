open Algebra

(* Note: Setoid = Map.OrderedType, with compare at generation time *)
module type Setoid = sig
  include TYPE
  $val compare : t -> t -> int
end

type _ var
$val var : 'a. 'a expr -> 'a var
$val cd_of_var : 'a. 'a var -> 'a expr

module Var (A: sig type t end) : Setoid with type t = A.t var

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
end

(* TODO: does this need to be exposed? *)
$val mergefn : 'a 'k. ('a -> 'a -> 'a) -> 'k -> 'a option -> 'a option -> 'a option

module Int :
sig
  type t = int
  include Setoid  with type t := t
  include MONOID  with type t := t
  include CMONOID with type t := t
  $val neg : t -> t
end

module Int_code :
sig
  type t = int expr
  include MONOID  with type t := t
  include CMONOID with type t := t
  $val neg : t -> t
end

type void = {elim_empty : 'a. 'a}

module Zero : sig
  include Setoid with type t = void
  $val whatever : 'a. void -> 'a
end
module One : Setoid with type t = unit
module Two : Setoid with type t = bool

module type LIFT = sig
  type t
  $val lift : t -> t expr
end

(* The former [Sig]/[Make] signature-polymorphic pair is gone (see
   aux.ml); per-flavour instances are the Aux_monoid, Aux_cmonoid,
   Aux_cgroup, Aux_cring and Aux_set units. *)
