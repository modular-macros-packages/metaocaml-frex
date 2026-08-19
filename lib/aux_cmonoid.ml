
open Algebra
open Aux

module type Algebra = sig
  module T : TYPE
  module Op : CMONOID with type t := T.t
end

module type PRES = sig
  module Free[X : Setoid] : sig
    module Alg : Algebra
    macro var : X.t -> Alg.T.t
    module Bind [C : Algebra] : sig
      macro (>>=) : Alg.T.t -> (X.t -> C.T.t) -> C.T.t
    end
  end
end

module type Free_extension = sig
  module A : Algebra

  module PS[X : Setoid] : sig
    module Alg : Algebra
    macro var : X.t -> Alg.T.t
    macro sta : A.T.t -> Alg.T.t

    module Eva [C : Algebra] : sig
      macro eva : (A.T.t -> C.T.t) -> (X.t -> C.T.t) -> Alg.T.t -> C.T.t
    end
  end
end

module type COPRODUCT = sig
  module T : Algebra
  module A : Algebra
  module B : Algebra

  macro inl : A.T.t -> T.T.t
  macro inr : B.T.t -> T.T.t

  module Eva [C: Algebra] : sig
    macro eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t
  end
end

module type LIFT = Aux.LIFT

module type PS = sig
  module A : Algebra
  include Algebra
  macro var : A.T.t var -> T.t
  macro sta : A.T.t -> T.t
  macro cd : T.t -> A.T.t expr
  module Eva [C : Algebra] :
  sig macro eva : (A.T.t -> C.T.t) -> (A.T.t var -> C.T.t) -> T.t -> C.T.t end
end

module PS[Ext   : Free_extension]
         [Defer : Algebra with type T.t = Ext.A.T.t expr]
         [L     : LIFT with type t = Ext.A.T.t] = struct
  module A = Ext.A
  module PSV = Ext.PS[Var(Ext.A.T)]
  module Alg = PSV.Alg
  module T = Alg.T
  module Op = Alg.Op
  macro var : A.T.t var -> T.t = fun v -> PSV.var v
  macro sta : A.T.t -> T.t = fun a -> PSV.sta a
  module Eva [C : Algebra] = struct
        module E = PSV.Eva[C]
    macro eva : (A.T.t -> C.T.t) -> (A.T.t var -> C.T.t) -> T.t -> C.T.t =
      fun h e c -> E.eva h e c
  end
  module CdEva = PSV.Eva[Defer]
    macro cd : T.t -> A.T.t expr = fun t ->
    CdEva.eva (fun a -> L.lift a) (fun v -> cd_of_var v) t
end
