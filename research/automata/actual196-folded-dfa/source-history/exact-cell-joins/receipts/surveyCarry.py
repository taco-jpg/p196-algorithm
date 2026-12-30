# Exploratory control, never a Lean proof input. All natural inputs 1..99999.
growth_hits = growth_hit_errors = 0
disagreements = disagreeing_rows = orientation_failures = simple_equalities = 0
def columns(d):
    return [x+y for x,y in zip(d,reversed(d))]
def normalize(q):
    c = [0]
    z = []
    for x in q:
        a,b=divmod(x+c[-1],10)
        c.append(a)
        z.append(b)
    if c[-1]:
        z.append(c[-1])
    return c,z
for m in range(1,100000):
    d=list(map(int,reversed(str(m))))
    c,e=normalize(columns(d))
    if not c[-1]:
        continue
    h,p=normalize(columns(e))
    k=len(d)
    if p==p[::-1]:
        growth_hits += 1
        growth_hit_errors += int(any(abs(e[i]-e[k-1-i])>1 or e[i]+e[i+1]>10 for i in range(k)))
    nz=0
    for i in range(k):
        if c[i+1]!=c[k-i]:
            disagreements += 1
            orientation_failures += int(h[i+1]!=c[k-i] or h[k-i]!=c[i+1])
            nz += 1-c[i+1]
    if nz:
        disagreeing_rows+=1
        simple_equalities+=int(sum(h)==nz)
print('growth followed by palindrome, violations of paired digit / adjacent sum bound:',growth_hits,growth_hit_errors)
print('disagreeing rows, oriented positions, failures, sum(h) equal to rising positions:',disagreeing_rows,disagreements,orientation_failures,simple_equalities)

