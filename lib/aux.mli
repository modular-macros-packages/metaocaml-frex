open Algebra

(* Note: Setoid = Map.OrderedType, with compare at generation time *)
module type Setoid = sig
  include TYPE
  $gen compare : t -> t -> int
end

type _ var
$gen var : 'a. 'a expr -> 'a var
$gen cd_of_var : 'a. 'a var -> 'a expr

module Var (A: sig type t end) : Setoid with type t = A.t var

module Bag [A: Setoid] :
sig
  type t
  $gen zero : unit -> t
  $gen (<+>) : t -> t -> t

  $gen (<*>) : int -> t -> t
  $gen single : A.t -> t
  $gen inv : t -> t
  $gen fold : 'a. (A.t -> int -> 'a -> 'a) -> 'a -> t -> 'a

  $gen compare : t -> t -> int
end

(* TODO: does this need to be exposed? *)
$gen mergefn : 'a 'k. ('a -> 'a -> 'a) -> 'k -> 'a option -> 'a option -> 'a option

module Int :
sig
  type t = int
  include Setoid  with type t := t
  include MONOID  with type t := t
  include CMONOID with type t := t
  $gen neg : t -> t
end

module Int_code :
sig
  type t = int expr
  include MONOID  with type t := t
  include CMONOID with type t := t
  $gen neg : t -> t
end

type void = {elim_empty : 'a. 'a}

module Zero : sig
  include Setoid with type t = void
  $gen whatever : 'a. void -> 'a
end
module One : Setoid with type t = unit
module Two : Setoid with type t = bool

module type LIFT = sig
  type t
  $gen lift : t -> t expr
end

(* The former [Sig]/[Make] signature-polymorphic pair is gone (see
   aux.ml); per-flavour instances are the Aux_monoid, Aux_cmonoid,
   Aux_cgroup, Aux_cring and Aux_set units. *)
