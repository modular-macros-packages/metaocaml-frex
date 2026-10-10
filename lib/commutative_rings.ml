open Algebra
open Aux

(** In sufficiently complicated examples, maybe it's best to first
    implement the free extension? **)

(* auxiliary operations for commutative rings *)
module CR_aux $(A : CRING)
=
struct
  include A

  $let is_odd : int -> bool = fun n -> n mod 2 = 1

  $let rec (<^>) : A.t -> int -> A.t = fun a n ->
    match n with
      0 -> A.unit
    | 1 -> a
    | n when is_odd n ->
            A.(let x = (a <^> ((n-1)/2)) in (x <*> x) <*> a)
    | n (*otherwise*) -> A.(let x = (a <^> (n  /2)) in x <*> x)

  $let two : A.t = A.(unit <+> unit)

  (* ℕ is the initial commutative ring *)
  $let rec init : int -> A.t = fun n ->
    match n with
      0 -> A.zero
    | 1 -> A.unit
    | n when n < 0 -> raise (Invalid_argument "passed a negative integer")
    | n when is_odd n -> A.((two <*> (init ((n - 1)/2))) <+> unit)
    | n  ->
            A.(two <*> init (n / 2))
end

module S = Aux_cring

include S

(** Multinomials with coefficients in A *)
module Multinomial $(A : CRING) $(X : Setoid)
  : sig
    include CRING
    $val var : X.t -> t
    $val scalar : A.t -> t

    module Eva $(B : CRING) :
    sig
      $val eva : (A.t -> B.t) -> (X.t -> B.t) -> t -> B.t
    end
  end =
struct
  (** a₀ + a₁{x₁₁ᵉ¹ … xₙ₁ᵉⁿ} + a₂{x₁₂bᵉ¹ … xₙ₂ᵉⁿ} + … *)
  module BX = Bag$(X)

    type t = (BX.t * A.t) list

  $let zero : t = []
  $let unit : t = [ (BX.zero, A.unit) ]

  $let (<+>) : t -> t -> t = fun l r ->
    let rec merge l r =
      match l, r with
      | [], t | t, [] -> t
      | (ka, va) :: la, (kb, vb) :: rb ->
        let c = BX.compare ka kb in
        if c < 0 then (ka, va) :: merge la r
        else if c > 0 then (kb, vb) :: merge l rb
        else (ka, A.(<+>) va vb) :: merge la rb
    in
    merge l r

  $let neg : t -> t = fun m -> List.map (fun (k, v) -> (k, A.neg v)) m

  $let mul1 : A.t -> BX.t -> t -> t = fun a x m ->
    (* aⱼ{x₁ⱼᵉ¹ … xₙⱼᵉⁿ}
       (b₀ + b₁{x₁₁ᵉ¹ … xₙ₁ᵉⁿ} + b₂{x₁₂ᵉ¹ … xₙ₂ᵉⁿ} + … + bₘ{x₁ₘᵉ¹ … xₙₘᵉⁿ}) *)
    List.fold_left
      (fun sum (x', b) -> (<+>) [ (BX.(x <+> x'), A.(a <*> b)) ] sum)
      [] m

  (** Not as in the paper, for the moment; this just distributes. *)
  $let (<*>) : t -> t -> t = fun p q ->
    List.fold_left (fun sum (x, a) -> (<+>) (mul1 a x q) sum) [] p

  (*"scalar" multiplication *)
  $let (<.>) : A.t -> t -> t = fun a xs ->
    List.map (fun (k, a') -> (k, A.(a <*> a'))) xs

  $let var : X.t -> t = fun x -> [ (BX.(single x), A.unit) ]
  $let scalar : A.t -> t = fun a -> [ (BX.zero, a) ]

  (* Substitution *)
  module Eva $(B : CRING) =
  struct
    module BAux = CR_aux$(B)
    $let eva : (A.t -> B.t) -> (X.t -> B.t) -> t -> B.t =
      fun h e xss ->
        List.fold_left
          (fun sum (xs, a) ->
                          B.(<+>) sum
               (BX.fold
                  (fun x n prod -> BAux.(prod <*> ((e x) <^> n)))
                  (h a)
                  xs))
          B.zero
          xss
  end
end

module Split $(M : CRING) = struct module T = M module Op = M end
module Join $(M : Algebra) = struct include M.T include M.Op end

module MInt = Multinomial$(Int)

module Commutative_rings =
struct
  module Free $(X : Setoid) =
  struct
    module MX = MInt$(X)
    module Alg = struct
      module T = MX
      module Op = MX
    end
    $let var : X.t -> Alg.T.t = fun x -> MX.var x
  end

  module Bind $(X : Setoid) $(A : Algebra) =
  struct
    module MX = MInt$(X)
    module JA = Join$(A)
    module BindE = MX.Eva$(JA)
    module Y = CR_aux$(JA)
    $let (>>=) : Free$(X).Alg.T.t -> (X.t -> A.T.t) -> A.T.t =
      fun xss f -> BindE.eva (fun n -> Y.init n) f xss
  end
end

(** Multinomials with coefficients in ℕ *)
module Free_commutative_ring $(X : Setoid) = struct
  module M = MInt$(X)
  include M
end

module Coproduct_cring_free_cring $(A : Algebra) $(X : Setoid) =
struct
  module JA = Join$(A)
  module MA0 = Multinomial$(JA)
  module MA = MA0$(X)
  module MIX = MInt$(X)

  module T = struct
    module T = MA
    module Op = MA
  end

  $let twoA : A.T.t = A.Op.(unit <+> unit)

  (* The initial homomorphism from ℕ to A
     See CR_aux.init above
  *)
  $let rec a_of_n : int -> A.T.t = fun n ->
    match n with
    | 0 -> A.Op.zero
    | 1 -> A.Op.unit
    | n when n mod 2 = 1 -> A.Op.(unit <+> a_of_n (n - 1))
    | n -> A.Op.(twoA <*> a_of_n (n / 2))

  $let inl : A.T.t -> T.T.t = fun a -> MA.scalar a

  module IE = MIX.Eva$(MA)

    $let inr : MIX.t -> T.T.t = fun x ->
    IE.eva (fun n -> MA.scalar (a_of_n n)) (fun v -> MA.var v) x

  module A = A
  module B = struct
    module T = MIX
    module Op = MIX
  end

  module Eva $(C : Algebra) = struct
    module JC = Join$(C)
    module AE = MA.Eva$(JC)
        $let eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g m -> AE.eva (fun a -> f a) (fun x -> g (MIX.var x)) m
  end
end

module PS_csr $(A : CRING) $(C : CRING with type t = A.t expr)
    $(L : LIFT with type t = A.t) =
struct
  module SA = Split$(A)
  module CP_A = Coproduct_cring_free_cring$(SA)
  module CX $(X : Setoid) = struct
    include CP_A$(X)
  end
  module FE0 = Free_ext_from_coprod$(Commutative_rings)
  module FE1 = FE0$(SA)
  module FE = FE1$(CX)
  module SC = Split$(C)
  module P1 = S.PS$(FE)
  module P2 = P1$(SC)
  module P = P2$(L)
  include P
end
