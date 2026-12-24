"""Independent symbolic proof audit of an all-width five-addition X07 bridge.

The variable x denotes 10**n for arbitrary n>=0.  A run 9**(n+c)
means n+c copies of the DIGIT 9, with value 10**c*x-1; a zero run has
value zero.  Exact polynomial identities therefore prove all n, provided
the displayed run lengths are nonnegative.  No interpolation is used.
"""
import sympy as s
x=s.symbols('x')
# Each run is (digit, offset): the count is n+offset.
WORDS=[
 ['8',(9,2),'471',(0,2),'52'],
 ['114',(9,1),'4885',(0,1),'50'],
 ['165',(0,0),'53734',(9,0),'461'],
 ['32',(9,2),'747',(0,2),'22'],
 ['55',(0,2),'494',(9,2),'45'],
 ['10',(9,4),'89',(0,4)],
]

def value(parts):
 z=s.Integer(0)
 for p in parts:
  if isinstance(p,str):z=z*10**len(p)+int(p)
  else:
   digit,c=p;assert digit in (0,9) and c>=0
   z=z*10**c*x+(10**c*x-1 if digit==9 else 0)
 return s.expand(z)

def reversed_parts(parts):
 return [p[::-1] if isinstance(p,str) else p for p in parts[::-1]]

H=100000*x
QUOTIENTS=[90000*x-52,115000*x-50,165000*x+539,330000*x-22,550000*x+55]
EXPECTED=[(H-1)*q for q in QUOTIENTS]+[(10*H-1)*(110000*x)]
for j,w in enumerate(WORDS):
 a=value(w);r=value(reversed_parts(w))
 assert s.expand(a-EXPECTED[j])==0
 if j<5:assert s.expand(a+r-value(WORDS[j+1]))==0
 print(j,'N =',s.factor(a),'reverse =',s.factor(r))
print('PASS: exact polynomial identity for all six digit words and five reverse-add edges.')
print('No interpolation, finite-width extrapolation, or all-time orbit claim.')
