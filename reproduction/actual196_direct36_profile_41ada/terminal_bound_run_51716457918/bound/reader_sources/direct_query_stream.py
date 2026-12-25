"""Bounded-memory JSON query verification; no solver imports."""
import gzip,hashlib,json
CHUNK_SIZE=65536
MAX_VALUE_BUFFER=1048576

class JSONStream:
 def __init__(self,f):
  self.f=f;self.b='';self.p=0;self.eof=False;self.h=hashlib.sha256();self.decoder=json.JSONDecoder()
 def fill(self):
  self.b=self.b[self.p:];self.p=0
  if len(self.b)>MAX_VALUE_BUFFER-CHUNK_SIZE:
   raise ValueError('Query JSON value exceeds the bounded parser buffer')
  raw=self.f.read(CHUNK_SIZE)
  if not raw:self.eof=True;return False
  self.h.update(raw);self.b+=raw.decode('ascii');return True
 def ws(self):
  while True:
   while self.p<len(self.b) and self.b[self.p].isspace():self.p+=1
   if self.p<len(self.b) or self.eof:return
   self.fill()
 def peek(self):
  self.ws();return self.b[self.p:self.p+1]
 def char(self,c):
  assert self.peek()==c,(c,self.b[self.p:self.p+30]);self.p+=1
 def value(self):
  self.ws()
  while True:
   try:v,q=self.decoder.raw_decode(self.b,self.p)
   except json.JSONDecodeError:
    if self.eof:raise
    self.fill();continue
   if q==len(self.b) and not self.eof:self.fill();continue
   self.p=q;return v
 def items(self):
  self.char('[')
  if self.peek()==']':self.char(']');return
  while True:
   yield self.value()
   if self.peek()==']':self.char(']');return
   self.char(',')

def scan_query(path,before_variables=0):
 if not __debug__:raise RuntimeError("Query validation requires enabled assertions")
 with gzip.open(path,'rb') as f:
  s=JSONStream(f);s.char('{');meta={};seen=set();clauses=0;top=before_variables;maxlit=0
  while True:
   key=s.value();assert type(key)is str and key not in seen;seen.add(key);s.char(':')
   if key=='clauses':
    for row in s.items():
     assert type(row)is list
     for lit in row:assert type(lit)is int and lit!=0;maxlit=max(maxlit,abs(lit))
     clauses+=1
   elif key=='variables':
    for row in s.items():
     top+=1;assert type(row)is list and len(row)==2 and type(row[0])is int and row[0]==top
   else:meta[key]=s.value()
   if s.peek()=='}':s.char('}');break
   s.char(',')
  assert not s.peek() and s.eof
  assert seen=={'clauses','variables','iteration','config_sha256','parent_sha256','total_clauses','total_variables'}
  assert maxlit<=top and meta['total_variables']==top
  return dict(meta,added_clause_count=clauses,query_sha256=s.h.hexdigest(),maximum_literal=maxlit)
