
open Algebra
open Aux

module type Algebra = sig
  module T : TYPE
  module Op : CMONOID with type t := T.t
end

module type PRES = sig
  module Free$(X : Setoid) : sig
    module Alg : Algebra
    $val var : X.t -> Alg.T.t
  end

  module Bind$(X : Setoid) $(C : Algebra) : sig
    $val (>>=) : Free$(X).Alg.T.t -> (X.t -> C.T.t) -> C.T.t
  end
end

module type Free_extension = sig
  module A : Algebra

  module PS$(X : Setoid) : sig
    module Alg : Algebra
    $val var : X.t -> Alg.T.t
    $val sta : A.T.t -> Alg.T.t

    module Eva $(C : Algebra) : sig
      $val eva : (A.T.t -> C.T.t) -> (X.t -> C.T.t) -> Alg.T.t -> C.T.t
    end
  end
end

module type COPRODUCT = sig
  module T : Algebra
  module A : Algebra
  module B : Algebra

  $val inl : A.T.t -> T.T.t
  $val inr : B.T.t -> T.T.t

  module Eva $(C: Algebra) : sig
    $val eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t
  end
end

module Free_ext_from_coprod $(Pres : PRES) $(A : Algebra)
    $(C : $(X : Setoid) -> COPRODUCT with module A.T = A.T
                                 and module B.T = Pres.Free$(X).Alg.T)
  : Free_extension with module A.T = A.T =
struct
  module A = A

  module PS $(X : Setoid) = struct
    module CX = C$(X)
    module Alg = CX.T
        module FX = Pres.Free$(X)

    $let sta : A.T.t -> Alg.T.t = fun x -> CX.inl x
    $let var : X.t -> Alg.T.t = fun x -> CX.inr (FX.var x)

    module Eva $(D : Algebra) = struct
      module CEva = CX.Eva$(D)
      module Bind0 = Pres.Bind$(X)
      module Bind = Bind0$(D)
      $let eva : (A.T.t -> D.T.t) -> (X.t -> D.T.t) -> Alg.T.t -> D.T.t =
        fun h e c -> CEva.eva h Bind.(fun xs -> xs >>= e) c
    end
  end
end

module type LIFT = Aux.LIFT

module type PS = sig
  module A : Algebra
  include Algebra
  $val var : A.T.t var -> T.t
  $val sta : A.T.t -> T.t
  $val cd : T.t -> A.T.t expr
  module Eva $(C : Algebra) :
  sig $val eva : (A.T.t -> C.T.t) -> (A.T.t var -> C.T.t) -> T.t -> C.T.t end
end

module PS$(Ext   : Free_extension)
         $(Defer : Algebra with type T.t = Ext.A.T.t expr)
         $(L     : LIFT with type t = Ext.A.T.t) = struct
  module A = Ext.A
  module PSV = Ext.PS$(Var(Ext.A.T))
  module Alg = PSV.Alg
  module T = Alg.T
  module Op = Alg.Op
  $let var : A.T.t var -> T.t = fun v -> PSV.var v
  $let sta : A.T.t -> T.t = fun a -> PSV.sta a
  module Eva $(C : Algebra) = struct
        module E = PSV.Eva$(C)
    $let eva : (A.T.t -> C.T.t) -> (A.T.t var -> C.T.t) -> T.t -> C.T.t =
      fun h e c -> E.eva h e c
  end
  module CdEva = PSV.Eva$(Defer)
    $let cd : T.t -> A.T.t expr = fun t ->
    CdEva.eva (fun a -> L.lift a) (fun v -> cd_of_var v) t
end
