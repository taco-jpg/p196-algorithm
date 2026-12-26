#!/usr/bin/env python3
"""Independent source/API/data review only; no Lean, kernel checker, native, or ref operation."""
import argparse, hashlib, json, re
from pathlib import Path

def pin(s):
    b=s.encode("utf-8") if isinstance(s,str) else s
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def canon(s): return re.sub(r"\s+","",s)
def balanced_end(s,pos):
    pairs={"(":")","[":"]","{":"}"}
    stack=[pairs[s[pos]]]
    k=pos+1
    while k<len(s):
        c=s[k]
        if c in pairs: stack.append(pairs[c])
        elif c in ")]}":
            if not stack or c!=stack[-1]: raise ValueError("unbalanced term")
            stack.pop()
            if not stack:return k+1
        k+=1
    raise ValueError("unterminated term")
def decls(s):
    starts=list(re.finditer(r"^(?:(private) )?(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b",s,re.M))
    result={}
    for z,m in enumerate(starts):
        end=starts[z+1].start() if z+1<len(starts) else len(s)
        text=s[m.start():end]
        text=re.split(r"^end ",text,flags=re.M)[0].rstrip()+"\n"
        rest=s[m.end():end]
        depth=0; split=None
        for k in range(len(rest)-1):
            if rest[k] in "([{":depth+=1
            elif rest[k] in ")]}":depth-=1
            if depth==0 and rest[k:k+2]==":=":
                if m[2]=="def" or re.match(r":=\s*by\b",rest[k:]):
                    split=k;break
        if split is None: raise ValueError("no declaration boundary "+m[3])
        header=rest[:split].strip()
        body=rest[split+2:].strip()
        body=re.split(r"^end ",body,flags=re.M)[0].rstrip()
        result[m[3]]={"private":bool(m[1]),"kind":m[2],"header":header,"body":body,"text":text}
    return result
def binders(header):
    names=[];pos=0
    while True:
        while pos<len(header) and header[pos].isspace():pos+=1
        if pos>=len(header) or header[pos] not in "({[":break
        end=balanced_end(header,pos)
        inside=header[pos+1:end-1]
        left=inside.split(":",1)[0].strip()
        names+=left.split()
        pos=end
    while pos<len(header) and header[pos].isspace():pos+=1
    if header[pos:pos+1]!=":":raise ValueError("missing result colon")
    return names,header[:pos+1],header[pos+1:]
def read_term(s,pos):
    while pos<len(s) and s[pos].isspace():pos+=1
    if s[pos]=="(":
        end=balanced_end(s,pos)
        return s[pos:end],end
    m=re.match(r"[A-Za-z_][A-Za-z_0-9.]*|[0-9]+",s[pos:])
    if not m:raise ValueError("unsupported application term "+s[pos:pos+40])
    return m[0],pos+len(m[0])
def expand(s,definitions):
    order=[]
    pattern=re.compile(r"\b(?:"+"|".join(sorted(definitions,key=len,reverse=True))+r")\b")
    while True:
        m=pattern.search(s)
        if not m:break
        name=m[0]; params,body=definitions[name]; args=[];pos=m.end()
        for _ in params:
            a,pos=read_term(s,pos);args.append(a)
        substitutions={k:"("+v+")" for k,v in zip(params,args)}
        replaced=re.sub(r"\b(?:[A-Za-z_][A-Za-z_0-9]*)\b",lambda t:substitutions.get(t[0],t[0]),body)
        s=s[:m.start()]+"("+replaced+")"+s[pos:]
        if name not in order:order.append(name)
        if len(order)>64:raise ValueError("recursive expansion")
    return s,order

