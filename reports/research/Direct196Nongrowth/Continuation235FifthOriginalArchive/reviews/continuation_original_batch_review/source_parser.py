#!/usr/bin/env python3
"""Independent exact-source, API, mathematical and literal-audit review. DATA only."""
import argparse,hashlib,json,re,sys
from pathlib import Path
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+event)
sys.addaudithook(guard)
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def compact(s):return re.sub(r'\s+','',s)
def end_group(s,i):
 pairs={'(':')','[':']','{':'}'};stack=[]
 for j in range(i,len(s)):
  c=s[j]
  if c in pairs:stack.append(pairs[c])
  elif c in ')]}':
   assert stack and stack.pop()==c
   if not stack:return j+1
 raise AssertionError('unterminated group')
def declarations(s):
 ms=list(re.finditer(r'^(private )?(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b',s,re.M));result={}
 for q,m in enumerate(ms):
  t=s[m.start():ms[q+1].start() if q+1<len(ms) else len(s)];t=re.split(r'^end ',t,flags=re.M)[0].rstrip()+'\n';rest=t[m.end()-m.start():];depth=0;cut=None
  for i in range(len(rest)-1):
   if depth==0 and rest[i:i+2]==':=' and (m[2]=='def' or re.match(r':=\s*by\b',rest[i:])):cut=i;break
   if rest[i] in '([{':depth+=1
   elif rest[i] in ')]}':depth-=1
  assert cut is not None,m[3]
  result[m[3]]={'kind':m[2],'private':bool(m[1]),'header':rest[:cut].strip(),'body':rest[cut+2:].strip(),'text':t}
 return result
def binders(h):
 names=[];i=0
 while True:
  while i<len(h) and h[i].isspace():i+=1
  if i>=len(h) or h[i] not in '([{':break
  j=end_group(h,i);names.extend(h[i+1:j-1].split(':',1)[0].strip().split());i=j
 while i<len(h) and h[i].isspace():i+=1
 assert h[i]==':';return names,h[:i+1],h[i+1:]
def term(s,i):
 while s[i].isspace():i+=1
 if s[i]=='(':j=end_group(s,i);return s[i:j],j
 m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[i:]);assert m,s[i:i+80];return m[0],i+len(m[0])
def expand(h,defs):
 names=sorted(defs,key=len,reverse=True);pat=re.compile(r'\b(?:'+'|'.join(names)+r')\b');order=[];steps=0
 while True:
  m=pat.search(h)
  if not m:return h,order
  name=m[0];d=defs[name];i=m.end();args=[]
  for _ in d['parameters']:a,i=term(h,i);args.append(a)
  sub={k:'('+a+')' for k,a in zip(d['parameters'],args)}
  body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda z:sub.get(z[0],z[0]),d['body'])
  h=h[:m.start()]+'('+body+')'+h[i:];steps+=1;assert steps<1000
  if name not in order:order.append(name)
def split_top(s,symbol='∧'):
 out=[];depth=0;start=0
 for i,c in enumerate(s):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  if c==symbol and depth==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:].strip());return out
