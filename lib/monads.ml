open Aux


(** Does the following module type and functor result in inefficient
code? (I.e., will OCaml inline the definition of cd? **)

module type PRES =  (* Just a (relative) monad! *)
sig
  module Free $( X : Setoid )
    : sig
      type t
      $val var : X.t -> t
    end

  module Bind $( X : Setoid )
              $( Y : Setoid )
    : sig
      type tx = Free$(X).t
      type ty = Free$(Y).t

      $val (>>=) : tx -> (X.t -> ty) -> ty
    end
end

module type ALGEBRA =
sig
  module Pres : PRES
  type t

  open Pres

  module Bind $( X : Setoid )
    : sig
      type free = Free$(X).t

      $val (>>=) : free -> (X.t -> t) -> t
    end
end


module Free $(Pres : PRES) $(X : Setoid)
  : ALGEBRA with module Pres = Pres
             and type   t = Pres.Free$(X).t
= struct
  module Pres = Pres

  open Pres

  type t = Free$(X).t

  module Bind $( Y : Setoid )
  = struct
    type free = Free$(Y).t

        module YBind = Bind$(Y)
    module YXBind = YBind$(X)

    $let (>>=) : free -> (Y.t -> t) -> t = fun a f -> YXBind.(>>=) a f
  end
end

module type DEFER_DATA =
sig
  module A : ALGEBRA

  module Lift $( X : Setoid ) :
  sig
    type free = A.Pres.Free$(X).t

    $val lift : free -> (X.t -> A.t expr)
           -> A.t expr
  end
end

module Defer_algebra $(Defer : DEFER_DATA)
  : ALGEBRA with module Pres = Defer.A.Pres
             and type   t    = Defer.A.t expr
= struct
  module Pres = Defer.A.Pres
  type   t    = Defer.A.t expr

  module Bind $( X : Setoid )
  = struct
    type free = Pres.Free$(X).t

    module XLift = Defer.Lift$(X)

    $let (>>=) : free -> (X.t -> t) -> t = fun a f -> XLift.lift a f
  end
end


module type FREE_EXT =
sig
  module Algebra : ALGEBRA

  open Algebra.Pres

  type sta = Algebra.t

  module PS : $(X : Setoid) ->
    sig
      include  ALGEBRA with module Pres = Algebra.Pres


      $val  sta :  sta -> t
      $val  var :  X.t -> t

      module Eva $( C : ALGEBRA with module Pres = Pres ) :
      sig
        $val  eva : (sta -> C.t) -> (X.t -> C.t) -> t -> C.t
      end
    end
end


module PS_from_FREE_EXT $(Free_ext : FREE_EXT)
                        $(Defer    : DEFER_DATA with module A = Free_ext.Algebra)
                        $(L        : LIFT with type t = Free_ext.sta)
  = struct
      module V = Var(struct type t = Free_ext.Algebra.t end)

   module Code = Defer_algebra$(Defer)
   module PS  = Free_ext.PS$(V)

   include PS


   type sta = Free_ext.sta
   $let sta : sta -> t = fun x -> PS.sta x
   $let dyn : sta expr -> t = fun x -> PS.var (Aux.var x)

   module EvaCode = PS.Eva$(Code)
   $let cd : t -> sta expr = fun x ->
     EvaCode.eva
       (fun x -> L.lift x)
       (fun v -> Aux.cd_of_var v)
       x
end
