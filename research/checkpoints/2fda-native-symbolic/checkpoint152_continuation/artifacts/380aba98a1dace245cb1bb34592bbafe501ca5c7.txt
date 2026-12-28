"""Write finite-bit algebra proofs from the displayed equations, without search."""
from pathlib import Path
B=Path(__file__).resolve().parent
def arr(xs):return '['+','.join(str(x) for x in xs)+']'
def view(inp):return ['  obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,','    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=','    nongrowing_four_view '+' '.join(map(str,inp))+' s h']
def solve(inp,out,ports,start=0,end=4):
 lines=[];low=0
 for i,(x,y,u,v) in enumerate(zip('ABCD','pqrn',inp,out)):
  rev=0 if i==0 else ports[i-1]
  if start<=i<end:lines += [f'  change ({x}+{y})/10 = {rev} at hy{i}',f'  change {u} = ({x}+{low})%10 + ({x}+{y})%10 at hv{i}',f'  have hstage{i} : {x} = {v} ∧ {y} = {ports[i]} := by omega',f'  obtain ⟨rfl,rfl⟩ := hstage{i}']
  low=(v+low)//10
 return lines
def case(lines):return ['  · '+lines[0].lstrip()]+['  '+s for s in lines[1:]]
text=''
for name,v,wexpr,out_expr,form in [
 ('two_one_thirteen_nongrowing_shape',13,'9+z','[1,0,16,14]',lambda z:([2,1,13,9+z],[1,0,16,14],[0,1,1,z])),
 ('two_one_fourteen_nongrowing_shape',14,'12+z','[1,0,17,5+z]',lambda z:([2,1,14,12+z],[1,0,17,5+z],[0,1,0,1-z]))]:
 lines=[f'theorem {name}','    (z : Nat) (hz : z < 2) (s : List Nat)',f'    (h : NoOverflow [2,1,{v},{wexpr}] s 0 0) : s = {out_expr} := by','  have hz01 : z = 0 ∨ z = 1 := by omega','  rcases hz01 with rfl | rfl']
 for z in range(2):
  inp,out,ports=form(z)
  lines+=case(['  change NoOverflow '+arr(inp)+' s 0 0 at h','  change s = '+arr(out)]+view(inp)+solve(inp,out,ports)+['  exact hs'])
 text+='\n'.join(lines)+'\n\n'
lines=['theorem two_one_nine_nongrowing_cases','    (z : Nat) (hz : z < 2) (s : List Nat)','    (h : NoOverflow [2,1,9,12+z] s 0 0) :','    s = [1,0,9,16] ∨ s = [1,0,14,15+z] := by','  have hz01 : z = 0 ∨ z = 1 := by omega','  rcases hz01 with rfl | rfl']
for z in range(2):
 inp=[2,1,9,12+z]
 l=['  change NoOverflow '+arr(inp)+' s 0 0 at h']+view(inp)+solve(inp,[1,0,9,16],[0,1,1,z],end=2)
 l += ['  change (C+r)/10 = 1 at hy2','  change 9 = C%10+(C+r)%10 at hv2','  have hthird : r = 1 ∧ (C = 9 ∨ C = 14) := by omega','  obtain ⟨rfl,hthird⟩ := hthird','  rcases hthird with rfl | rfl']
 for c,d,n in [(9,16,z),(14,15+z,1-z)]:
  sub=solve(inp,[1,0,c,d],[0,1,1,n],start=3)
  sub+=['  exact Or.'+('inl' if c==9 else 'inr')+' hs']
  l+=case(sub)
 lines+=case(l)
text+='\n'.join(lines)+'\n\n'
(B/'scalars.lean.txt').write_text(text)
print('Scalar proof bytes:',len(text.encode()))
