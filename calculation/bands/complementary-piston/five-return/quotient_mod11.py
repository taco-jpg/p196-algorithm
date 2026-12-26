"""Independent arithmetic checks for the scalar X07 mod-11 invariant.

These checks exercise the theorem; its all-width proof is in
reports/dynamics/repunit-quotients/all-time-scalar-mod11-invariant.md.  No P196 module is imported.
"""
from collections import Counter

def F(q):
 m=len(str(q))
 return q+int(str(10**m-q).zfill(m)[::-1])+1

def reverse(n):return int(str(n)[::-1])

def verify():
 count=Counter()
 for q in range(1,100000):
  m=len(str(q));H=10**m;p=q-1
  pm=int(str(p).zfill(m)[::-1])
  ff=F(q)
  assert pm%11==((-1)**(m-1)*p)%11
  assert ff==H+q-pm
  assert ff%11==(0 if m%2 else 2*q%11)
  if q%11==0:
   assert ff%11==0
   count['multiples_of_11']+=1
  count['all_positive_quotients']+=1
 # Actual whole-integer reverse-and-add on independent protected inputs.
 # q=2 mod9 and q=0 mod11 are precisely q=11 mod99.
 for q in range(11,1000000,99):
  h=len(str(q))+1;M=10**h-1;N=M*q
  NN=N+reverse(N);ff=F(q)
  assert NN==M*ff and ff<10**h and ff%11==0 and ff%9==2
  assert N!=reverse(N) and NN!=reverse(NN)
  count['whole_decimal_guarded_steps']+=1
 for h in range(5,1001):
  q=9*10**(h-1)-52
  assert q%11==(1 if h%2 else 5)
  assert q%9==2 and 0<q<10**h
  assert (11*10**(h-1))%11==0
  count['source_width_controls']+=1
 assert 17039==11*1549
 print(dict(count))
 print('PASS: padded reversal sign, F identity, mod11 invariant, actual guarded steps, and source residues.')

if __name__=='__main__':verify()
