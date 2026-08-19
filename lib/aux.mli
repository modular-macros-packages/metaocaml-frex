open Algebra

(* Note: Setoid = Map.OrderedType, with compare at generation time *)
module type Setoid = sig
  include TYPE
  macro compare : t -> t -> int
end

type _ var
macro var : 'a. 'a expr -> 'a var
macro cd_of_var : 'a. 'a var -> 'a expr

module Var (A: sig type t end) : Setoid with type t = A.t var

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
end

(* TODO: does this need to be exposed? *)
macro mergefn : 'a 'k. ('a -> 'a -> 'a) -> 'k -> 'a option -> 'a option -> 'a option

module Int :
sig
  type t = int
  include Setoid  with type t := t
  include MONOID  with type t := t
  include CMONOID with type t := t
  macro neg : t -> t
end

module Int_code :
sig
  type t = int expr
  include MONOID  with type t := t
  include CMONOID with type t := t
  macro neg : t -> t
end

type void = {elim_empty : 'a. 'a}

module Zero : sig
  include Setoid with type t = void
  macro whatever : 'a. void -> 'a
end
module One : Setoid with type t = unit
module Two : Setoid with type t = bool

module type LIFT = sig
  type t
  macro lift : t -> t expr
end

(* The former [Sig]/[Make] signature-polymorphic pair is gone (see
   aux.ml); per-flavour instances are the Aux_monoid, Aux_cmonoid,
   Aux_cgroup, Aux_cring and Aux_set units. *)
