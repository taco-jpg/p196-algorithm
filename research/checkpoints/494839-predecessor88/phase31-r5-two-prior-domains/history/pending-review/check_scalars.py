import json
counts={}
bad=[]
def check(name,condition,witness):
    counts[name]=counts.get(name,0)+1
    if not condition:bad.append([name,witness])
for D in range(19):
    for h in range(2):
        U=D%10+(6+(D+h)//10)%10
        check("phase24_six_upper",U<=16,[D,h,U])
for Y in range(19):
    for f in range(2):
        Z=Y%10+(7+(Y+f)//10)%10
        check("phase22_seven_upper",Z<=17,[Y,f,Z])
for Z in range(18):
    for g in range(2):
        if (Z+g)//10!=1:continue
        D=(Z+1)%10+(Z+g)%10
        check("phase23_seventeen_upper",D<=16,[Z,g,D])
for D in range(17):
    for h in range(2):
        U=(D+1)%10+(15+(D+h)//10)%10
        check("phase24_fifteen_upper",U<=14,[D,h,U])
branches=[]
for L,S,H,V,domain in [(3,13,0,6,{11,13,14,15,16}),(7,17,1,15,{11,13,14})]:
    survivors=[]
    for Y in range(19):
        for f in range(2):
            Z=(Y+(L+1)//10)%10+(L+(Y+f)//10)%10
            for g in range(2):
                if (Z+g)//10!=H:continue
                D=(Z+S//10)%10+(Z+g)%10
                for h in range(2):
                    U=(D+(V+1)//10)%10+(V+(D+h)//10)%10
                    if U<11 or U==12:continue
                    check("correlated_branch",U in domain,[L,S,H,V,Y,f,Z,g,D,h,U])
                    survivors.append(U)
    branches.append({"prior":[L,S,H,V],"observed_U":sorted(set(survivors)),"formula_survivors":len(survivors)})
out={"status":"PASS_SCALAR_FORMULAS_ONLY" if not bad else "FAIL","counts":counts,"counterexamples":bad,"branches":branches,"compiler_executed":False,"cap_census_executed":False,"physical_existence_claimed":False}
print(json.dumps(out,indent=2))
assert not bad
