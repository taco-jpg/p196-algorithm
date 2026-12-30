import P196.Actual196SourceNineSeventhScalar

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (j i q w v u np nk nj ni nq nw nv nu : Nat)
    (P K J I Q W V U zp zk zj zi zq zw zv zu : Nat)
    (_hp : np < 2) (_hk : nk < 2) (_hj : nj < 2) (_hi : ni < 2)
    (_hq : nq < 2) (_hw : nw < 2) (_hv : nv < 2) (_hu : nu < 2)
    (_hPbound : P < 19) (_hKbound : K < 19)
    (_hJbound : J < 19) (_hIbound : I < 19)
    (_hQbound : Q < 19) (_hWbound : W < 19)
    (_hVbound : V < 19) (_hUbound : U < 19)
    (_hzp : zp < 2) (_hzk : zk < 2) (_hzj : zj < 2) (_hzi : zi < 2)
    (_hzq : zq < 2) (_hzw : zw < 2) (_hzv : zv < 2) (_hzu : zu < 2)
    (_hJ : j = 11+nk)
    (_hI : i = (j+1)%10+(j+nj)%10)
    (_hQ : q = (i+1)%10+(i+ni)%10)
    (_hW : w = q%10+4+(q+nq)/10)
    (_hV : v = w%10+6+(w+nw)/10)
    (_hU : u = v%10+(v+nv)%10)
    (_hVr : (v+nv)/10 = 1) (_hUr : (u+nu)/10 = 1)
    (_hPr7 : (P+zp)/10 = np)
    (_hKr7 : (K+zk)/10 = nk)
    (_hJr7 : (J+zj)/10 = nj)
    (_hIr7 : (I+zi)/10 = ni)
    (_hQr7 : (Q+zq)/10 = nq)
    (_hWr7 : (W+zw)/10 = nw)
    (_hVr7 : (V+zv)/10 = nv)
    (_hUr7 : (U+zu)/10 = nu)
    (_hPK7 : K = (P+1)%10+(15+np)%10)
    (_hKJ7 : J = K%10+(K+zk)%10)
    (_hJI7 : I = (J+1)%10+(J+zj)%10)
    (_hIQ7 : Q = I%10+(I+zi)%10)
    (_hQW7 : W = (Q+q/10)%10+(q+nq)%10)
    (_hWV7 : V = (W+w/10)%10+(w+nw)%10)
    (_hVU7 : U = (V+v/10)%10+(V+zv)%10),
    np = 1 ∧ P = 18 :=
  @Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar

#print axioms Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar

#check @Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar
