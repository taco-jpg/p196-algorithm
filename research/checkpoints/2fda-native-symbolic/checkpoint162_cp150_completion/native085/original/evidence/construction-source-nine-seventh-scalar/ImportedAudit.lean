import P196.Actual196SourceNineSeventhScalar

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (j i q w v u np nk nj ni nq nw nv nu : Nat)
    (P K J I Q W V U zp zk zj zi zq zw zv zu : Nat)
    (hp : np < 2) (hk : nk < 2) (hj : nj < 2) (hi : ni < 2)
    (hq : nq < 2) (hw : nw < 2) (hv : nv < 2) (hu : nu < 2)
    (hPbound : P < 19) (hKbound : K < 19)
    (hJbound : J < 19) (hIbound : I < 19)
    (hQbound : Q < 19) (hWbound : W < 19)
    (hVbound : V < 19) (hUbound : U < 19)
    (hzp : zp < 2) (hzk : zk < 2) (hzj : zj < 2) (hzi : zi < 2)
    (hzq : zq < 2) (hzw : zw < 2) (hzv : zv < 2) (hzu : zu < 2)
    (hJ : j = 11+nk)
    (hI : i = (j+1)%10+(j+nj)%10)
    (hQ : q = (i+1)%10+(i+ni)%10)
    (hW : w = q%10+4+(q+nq)/10)
    (hV : v = w%10+6+(w+nw)/10)
    (hU : u = v%10+(v+nv)%10)
    (hVr : (v+nv)/10 = 1) (hUr : (u+nu)/10 = 1)
    (hPr7 : (P+zp)/10 = np)
    (hKr7 : (K+zk)/10 = nk)
    (hJr7 : (J+zj)/10 = nj)
    (hIr7 : (I+zi)/10 = ni)
    (hQr7 : (Q+zq)/10 = nq)
    (hWr7 : (W+zw)/10 = nw)
    (hVr7 : (V+zv)/10 = nv)
    (hUr7 : (U+zu)/10 = nu)
    (hPK7 : K = (P+1)%10+(15+np)%10)
    (hKJ7 : J = K%10+(K+zk)%10)
    (hJI7 : I = (J+1)%10+(J+zj)%10)
    (hIQ7 : Q = I%10+(I+zi)%10)
    (hQW7 : W = (Q+q/10)%10+(q+nq)%10)
    (hWV7 : V = (W+w/10)%10+(w+nw)%10)
    (hVU7 : U = (V+v/10)%10+(V+zv)%10),
    np = 1 ∧ P = 18 :=
  @Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar

#print axioms Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar

#check @Actual196SourceNineSeventhScalar.source_nine_fifteen_seventh_scalar
