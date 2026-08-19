open Algebra
open Aux

module S = Aux_set
include S

module Coproduct_set (A : Algebra) (B : Algebra) =
struct
  module A = A
  module B = B
  type t' = Inl of A.T.t | Inr of B.T.t
  module T = struct
    module T = struct type t = t' end
    module Op = struct end
  end
  macro inl : A.T.t -> T.T.t = fun x -> Inl x
  macro inr : B.T.t -> T.T.t = fun y -> Inr y
  module Eva [C : Algebra] =
  struct
    macro eva : (A.T.t -> C.T.t) -> (B.T.t -> C.T.t) -> T.T.t -> C.T.t =
      fun f g x -> match x with Inl x -> f x | Inr y -> g y
  end
end

module Sets : PRES = struct
  module Free [X : Setoid] =
  struct
    module Alg = struct
      module T = struct type t = X.t end
      module Op = struct end
    end
    macro var : X.t -> Alg.T.t = fun x -> x
    module Bind [C : Algebra] =
    struct
      macro (>>=) : Alg.T.t -> (X.t -> C.T.t) -> C.T.t = fun xs f -> f xs
    end
  end
end

module Split (M : TYPE) = struct module T = M module Op = M end

module Free_ext_set (A0 : TYPE) : Free_extension
  with module A.T = A0 =
struct
  module A = struct module T = A0 module Op = A0 end

  module PS [X : Setoid] = struct
    module FX = Sets.Free[X]
    module CX = Coproduct_set(A)(FX.Alg)
    module Alg = CX.T

    macro sta : A.T.t -> Alg.T.t = fun x -> CX.inl x
    macro var : X.t -> Alg.T.t = fun x -> CX.inr (FX.var x)

    module Eva [D : Algebra] = struct
      module CEva = CX.Eva[D]
      module FBind = FX.Bind[D]
      macro eva : (A.T.t -> D.T.t) -> (X.t -> D.T.t) -> Alg.T.t -> D.T.t =
        fun h e c -> CEva.eva h (fun xs -> FBind.(>>=) xs e) c
    end
  end
end

module PS_set [A : TYPE] [C : TYPE with type t = A.t expr]
    [L : LIFT with type t = A.t] =
struct
  module FE = Free_ext_set(A)
  module SC = Split(C)
  module P1 = S.PS[FE]
  module P2 = P1[SC]
  module P = P2[L]
  include P
end
