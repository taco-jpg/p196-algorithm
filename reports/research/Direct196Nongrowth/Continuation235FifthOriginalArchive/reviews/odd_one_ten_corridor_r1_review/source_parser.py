#!/usr/bin/env python3
"""Independent whole-statement composition and observed-proof-delta review. DATA only."""
import argparse,hashlib,json,re,sys
from pathlib import Path
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(d):return {k:d[k] for k in ['bytes','sha256','git_blob']}
def compact(s):return re.sub(r'\s+','',s)
def group_end(s,i):
 pairs={'(':')','[':']','{':'}'};stack=[]
 for j in range(i,len(s)):
  if s[j] in pairs:stack.append(pairs[s[j]])
  elif s[j] in ')]}':
   assert stack and stack.pop()==s[j]
   if not stack:return j+1
 raise AssertionError('unbalanced group')
def declaration(s,name):
 m=re.search(r'^(private )?(theorem|def) '+re.escape(name)+r'\b',s,re.M);assert m,name
 nxt=re.search(r'^(?:private )?(?:theorem|def) |^#print axioms|^end ',s[m.end():],re.M);stop=m.end()+nxt.start() if nxt else len(s);text=s[m.start():stop].rstrip()+'\n';rest=text[m.end()-m.start():];depth=0
 for j in range(len(rest)-1):
  if depth==0 and rest[j:j+2]==':=' and (m[2]=='def' or re.match(r':=\s*by\b',rest[j:])):return {'header':rest[:j].strip(),'body':rest[j+2:].strip(),'text':text,'private':bool(m[1]),'kind':m[2]}
  if rest[j] in '([{':depth+=1
  elif rest[j] in ')]}':depth-=1
 raise AssertionError('declaration terminator '+name)
def binders(h):
 args=[];i=0
 while True:
  while i<len(h) and h[i].isspace():i+=1
  if i>=len(h) or h[i] not in '([{':break
  j=group_end(h,i);args.extend(h[i+1:j-1].split(':',1)[0].strip().split());i=j
 while h[i].isspace():i+=1
 assert h[i]==':';return args,h[:i+1],h[i+1:]
def term(s,i):
 while s[i].isspace():i+=1
 if s[i]=='(':j=group_end(s,i);return s[i:j],j
 m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[i:]);assert m;return m[0],i+len(m[0])
def subst(s,mp):
 return re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda z:mp.get(z[0],z[0]),s)
def semicolons(s):return re.sub(r'(\blet [A-Za-z][A-Za-z0-9_]* :=[^\n;]+)(\n)',r'\1;\2',s)
