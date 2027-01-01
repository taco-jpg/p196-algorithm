import sys
sys.set_int_max_str_digits(0)
def parse(l):
 a,_,c=l.split();q=[ord(z)-65 for z in a];c=int(c);full=q+([c] if c>=0 else [])+q[::-1];x=0
 for v in full:x=10*x+v
 return x
n=0
with open('integer_trace2.txt') as f:
 for a in f:
  b=next(f);x=parse(a);y=parse(b);s=str(x);assert s!=s[::-1];assert y==x+int(s[::-1]);n+=1
print(n,'independent integer transitions passed')
