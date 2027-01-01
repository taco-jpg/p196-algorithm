import sys
sys.set_int_max_str_digits(0)
def val(s,c):
 q=[ord(x)-65 for x in s];c=int(c);assert q and q[0]>0 and all(0<=x<=18 for x in q);assert c==-1 or 0<=c<=18 and c%2==0
 n=0
 for x in q+([] if c==-1 else [c])+q[::-1]:n=n*10+x
 return n
n=0
for line in open('alternate_integer_controls.txt'):
 a,c,b,d=line.split();x=val(a,c);y=val(b,d);r=int(str(x)[::-1]);assert x!=r and x+r==y;n+=1
print(n,'independent integer checks')
