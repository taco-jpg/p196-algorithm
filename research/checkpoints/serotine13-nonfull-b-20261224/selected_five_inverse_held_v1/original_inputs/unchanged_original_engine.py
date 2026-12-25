"""Reviewed release required: bounded inverse-zero discovery, original836 table.
All larger inverses use saved suffix answers. No residue/finite-height claim.
"""
from pathlib import Path
from collections import defaultdict
from datetime import datetime,timezone
import argparse,fcntl,gzip,hashlib,importlib.util,json,os,resource,sqlite3,time
ROOT=Path(__file__).resolve().parent
PINS=ROOT/'pins.json';OUT=ROOT/'result';DBFILE=OUT/'backward_zero.sqlite3'
CLOCK=(0,1,0,0,1,0,0,0,1,1,0,0,0)
EMPTY=hashlib.sha256(b'').hexdigest()
def digest(data):return hashlib.sha256(data).hexdigest()
def file_hash(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for block in iter(lambda:f.read(1048576),b''):h.update(block)
 return h.hexdigest()
def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'))
def utc():return datetime.now(timezone.utc).isoformat()
def free_bytes():
 s=os.statvfs(ROOT);return s.f_bavail*s.f_frsize
def atomic_json(path,value):
 tmp=path.with_suffix(path.suffix+'.tmp')
 with tmp.open('w') as f:f.write(canonical(value)+'\n');f.flush();os.fsync(f.fileno())
 os.replace(tmp,path)
 fd=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
 try:os.fsync(fd)
 finally:os.close(fd)
def encode(s):
 h,lo,hi,d,started=s
 assert h in (0,1) and lo in (0,1) and hi in (0,1) and started is True
 assert d==-1 if h==0 else 0<=d<10
 return h|(lo<<1)|(hi<<2)|8|((d+1)<<4)
def decode(code):
 assert type(code) is int and 0<=code<256
 s=(code&1,(code>>1)&1,(code>>2)&1,(code>>4)-1,bool(code&8))
 assert encode(s)==code
 return s
def all_ports():
 return [(h,lo,hi,d,True) for h in (0,1) for lo in (0,1) for hi in (0,1)
         for d in ([-1] if h==0 else range(10))]
def validate_ports(ports):
 assert len(ports)==13 and tuple(decode(c)[0] for c in ports)==CLOCK
class Bound(Exception):pass
SCHEMA='''
CREATE TABLE meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
CREATE TABLE components(id INTEGER PRIMARY KEY,previous INTEGER NOT NULL,input INTEGER NOT NULL,answer TEXT NOT NULL);
CREATE TABLE queries(key BLOB PRIMARY KEY,n INTEGER NOT NULL,y INTEGER NOT NULL,complete INTEGER NOT NULL,
 child_index INTEGER NOT NULL,branch_index INTEGER NOT NULL,records INTEGER NOT NULL,chain TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE answers(key BLOB NOT NULL,idx INTEGER NOT NULL,a INTEGER NOT NULL,ports BLOB NOT NULL,
 child_index INTEGER NOT NULL,component_id INTEGER NOT NULL,component_position INTEGER NOT NULL,
 PRIMARY KEY(key,idx)) WITHOUT ROWID;
CREATE TABLE nodes(id INTEGER PRIMARY KEY,ports BLOB UNIQUE NOT NULL,root_id INTEGER NOT NULL,
 centre_digit INTEGER NOT NULL,centre_mask INTEGER NOT NULL,depth INTEGER NOT NULL,
 parent INTEGER,parent_answer INTEGER,parent_input INTEGER,complete INTEGER NOT NULL);
CREATE TABLE edges(id INTEGER PRIMARY KEY,previous INTEGER NOT NULL,current INTEGER NOT NULL,
 input INTEGER NOT NULL,answer_index INTEGER NOT NULL);
CREATE TABLE journal(seq INTEGER PRIMARY KEY,kind TEXT NOT NULL,payload TEXT NOT NULL,
 previous_hash TEXT NOT NULL,hash TEXT NOT NULL);
'''

class Search:
 def __init__(self,pins,resume):
  self.pins=pins;self.start=time.monotonic();self.started=utc()
  self.pin_hash=file_hash(PINS);self.primitive=Path(pins['primitive']['path'])
  self.seedfile=Path(pins['terminal_vectors']['path']);self.inverse=None
  self.window_component_calls=0;self.status='RUNNING'
  if resume:
   assert DBFILE.exists() and (OUT/'latest.json').exists(),'Unclean or absent checkpoint needs independent data review.'
   latest=json.loads((OUT/'latest.json').read_text())
   assert latest['database_sha256']==file_hash(DBFILE),'Database changed after the last complete window.'
   wal=Path(str(DBFILE)+'-wal');assert not wal.exists() or wal.stat().st_size==0
  else:
   assert not OUT.exists(),'Use --resume; never replace progress.'
   OUT.mkdir()
  self.db=sqlite3.connect(DBFILE,isolation_level=None);self.db.row_factory=sqlite3.Row
  for setting in ['journal_mode=WAL','synchronous=FULL','wal_autocheckpoint=128','cache_size=-8192','temp_store=FILE']:
   self.db.execute('PRAGMA '+setting)
  if not resume:
   self.db.executescript(SCHEMA)
   self.state={'seq':0,'head':EMPTY,'components':0,'seed_offset':0,'seed_last':None,
    'seed_complete':False,'roots':0,'nodes':0,'edges':0,'completed':0,'next_source':0,
    'active_source':None,'child_cursor':0,'cache_queries':0,'cache_complete':0,
    'cache_empty':0,'cache_records':0,'max_min_distance':0,'window':0,'window_active':False,
    'pins_sha256':self.pin_hash}
   self.begin();self.commit('initialized',{'source':pins['driver_sha256']})
  else:
   self.state=json.loads(self.db.execute("SELECT value FROM meta WHERE key='state'").fetchone()[0])
   assert self.state['pins_sha256']==self.pin_hash and not self.state['window_active']
   assert self.state['seq']==latest['journal_sequence'] and self.state['head']==latest['journal_head']
  self.begin();self.state['window']+=1;self.state['window_active']=True
  self.commit('window_started',{'utc':self.started,'pid':os.getpid(),'free_disk_bytes':free_bytes()})

 def check(self):
  if time.monotonic()-self.start>=self.pins['limits']['algorithm_seconds']:raise Bound('ALGORITHM_WALL_BOUND')
  if free_bytes()<self.pins['limits']['disk_reserve_bytes']:raise Bound('DISK_RESERVE_BOUND')
 def begin(self):self.db.execute('BEGIN IMMEDIATE')
 def commit(self,kind,payload):
  assert self.db.in_transaction
  sequence=self.state['seq']+1;previous=self.state['head']
  data=canonical({'payload':payload,'state_after':{k:v for k,v in self.state.items() if k not in ('seq','head')}})
  head=digest(bytes.fromhex(previous)+kind.encode()+data.encode())
  self.db.execute('INSERT INTO journal VALUES(?,?,?,?,?)',(sequence,kind,data,previous,head))
  self.state['seq']=sequence;self.state['head']=head
  self.db.execute("INSERT OR REPLACE INTO meta VALUES('state',?)",(canonical(self.state),))
  self.db.execute('COMMIT')

 def component_table(self):
  ports=all_ports();assert len(ports)==44
  if self.state['components']<836:
   spec=importlib.util.spec_from_file_location('p196_original_inverse_component',self.primitive)
   physical=importlib.util.module_from_spec(spec);spec.loader.exec_module(physical)
   for idx in range(self.state['components'],836):
    self.check();s=ports[idx//19];a=idx%19
    answer=physical.nexts(s,a);self.window_component_calls+=1
    for y,t in answer:assert 0<=y<=18 and decode(encode(t))==t
    record={'id':idx,'state':s,'input':a,'outputs':answer}
    self.begin();self.db.execute('INSERT INTO components VALUES(?,?,?,?)',(idx,encode(s),a,canonical(record)))
    self.state['components']=idx+1;self.commit('component_answer',record)
  assert self.state['components']==836
  inverse=defaultdict(list)
  for row in self.db.execute('SELECT * FROM components ORDER BY id'):
   record=json.loads(row['answer'])
   assert record['id']==row['id'] and encode(record['state'])==row['previous'] and record['input']==row['input']
   for position,(y,t) in enumerate(record['outputs']):
    inverse[encode(t),y].append((row['input'],row['previous'],row['id'],position))
  self.inverse=inverse

 def seed(self):
  if self.state['seed_complete']:return
  expected=self.pins['terminal_vectors']['records']
  with gzip.open(self.seedfile,'rb') as stream:
   stream.seek(14*self.state['seed_offset'])
   while self.state['seed_offset']<expected:
    self.check();count=min(256,expected-self.state['seed_offset']);raw=stream.read(14*count)
    assert len(raw)==14*count
    records=[raw[i:i+14] for i in range(0,len(raw),14)]
    previous=bytes.fromhex(self.state['seed_last']) if self.state['seed_last'] else None
    for record in records:
     assert previous is None or previous<record
     validate_ports(record[:13]);assert record[13]<10;previous=record
    if self.state['nodes']+len(records)>self.pins['limits']['nodes']:raise Bound('NODE_BOUND_DURING_SEED')
    self.begin();changes=[]
    for record in records:
     ports=record[:13];digit=record[13]
     old=self.db.execute('SELECT id,centre_mask FROM nodes WHERE ports=?',(ports,)).fetchone()
     if old is None:
      idx=self.state['nodes']
      self.db.execute('INSERT INTO nodes VALUES(?,?,?,?,?,?,?,?,?,?)',(idx,ports,idx,digit,1<<digit,0,None,None,None,0))
      self.state['nodes']+=1;self.state['roots']+=1;changes.append([idx,record.hex(),True])
     else:
      self.db.execute('UPDATE nodes SET centre_mask=? WHERE id=?',(old['centre_mask']|(1<<digit),old['id']))
      changes.append([old['id'],record.hex(),False])
     self.state['seed_offset']+=1;self.state['seed_last']=record.hex()
    self.commit('terminal_seed_records',{'records':changes})
   assert stream.read(1)==b''
  self.begin();self.state['seed_complete']=True
  self.commit('terminal_seeds_complete',{'original_records':expected,'distinct_port_roots':self.state['roots']})

 def query(self,key):
  return self.db.execute('SELECT * FROM queries WHERE key=?',(key,)).fetchone()

 def ensure_query(self,key):
  """Compute tail first, then inverseOne at the current letter; retain empties."""
  self.check();y=key[0];ports=key[1:];n=len(ports)
  q=self.query(key)
  if q is None:
   self.begin();self.db.execute('INSERT INTO queries VALUES(?,?,?,?,?,?,?,?)',(key,n,y,0,0,0,0,EMPTY))
   self.state['cache_queries']+=1;self.commit('cache_query_created',{'key':key.hex()});q=self.query(key)
  if q['complete']:return q
  if n==0:
   self.begin()
   self.db.execute('INSERT INTO answers VALUES(?,?,?,?,?,?,?)',(key,0,y,b'',-1,-1,-1))
   chain=digest(bytes.fromhex(EMPTY)+canonical([[y,'',-1,-1,-1]]).encode())
   self.db.execute('UPDATE queries SET complete=1,records=1,chain=? WHERE key=?',(chain,key))
   self.state['cache_records']+=1;self.state['cache_complete']+=1
   self.commit('cache_empty_suffix_identity',{'key':key.hex(),'input':y,'chain':chain})
   return self.query(key)
  child_key=key[:1]+ports[1:]
  child=self.ensure_query(child_key)
  assert child['complete'] and child['n']==n-1
  while True:
   self.check();q=self.query(key)
   if q['complete']:return q
   if q['child_index']==child['records']:
    assert q['branch_index']==0
    self.begin();self.db.execute('UPDATE queries SET complete=1 WHERE key=?',(key,))
    self.state['cache_complete']+=1
    if q['records']==0:self.state['cache_empty']+=1
    self.commit('cache_query_complete',{'key':key.hex(),'records':q['records'],'chain':q['chain']})
    return self.query(key)
   self.advance_query(key,ports,child_key,child,q)

 def advance_query(self,key,ports,child_key,child,q):
  child_index=q['child_index'];branch=q['branch_index'];records=[];work=0
  while child_index<child['records'] and len(records)<128 and work<256:
   row=self.db.execute('SELECT * FROM answers WHERE key=? AND idx=?',(child_key,child_index)).fetchone()
   assert row is not None and len(row['ports'])==len(ports)-1
   heads=self.inverse.get((ports[0],row['a']),[])
   assert 0<=branch<=len(heads)
   while branch<len(heads) and len(records)<128:
    a,previous,component,position=heads[branch]
    source=bytes([previous])+row['ports']
    records.append([a,source.hex(),child_index,component,position]);branch+=1;work+=1
   if branch==len(heads):child_index+=1;branch=0;work+=1
  assert records or child_index>q['child_index'] or branch>q['branch_index']
  chain=digest(bytes.fromhex(q['chain'])+canonical(records).encode())
  self.begin()
  for offset,(a,source,child_idx,component,position) in enumerate(records):
   self.db.execute('INSERT INTO answers VALUES(?,?,?,?,?,?,?)',
    (key,q['records']+offset,a,bytes.fromhex(source),child_idx,component,position))
  self.db.execute('UPDATE queries SET child_index=?,branch_index=?,records=?,chain=? WHERE key=?',
   (child_index,branch,q['records']+len(records),chain,key))
  self.state['cache_records']+=len(records)
  self.commit('cache_query_advanced',{'key':key.hex(),'first_record':q['records'],'records':records,
   'child_index':child_index,'branch_index':branch,'chain':chain})

 def graph(self):
  while True:
   self.check()
   if self.state['active_source'] is None:
    source=self.state['next_source']
    if source==self.state['nodes']:
     self.status='COMPLETE_BOUNDED_DOMAIN_BACKWARD_GRAPH';return
    self.begin();self.state['active_source']=source;self.state['child_cursor']=0
    self.commit('source_started',{'source':source})
   source=self.state['active_source']
   node=self.db.execute('SELECT * FROM nodes WHERE id=?',(source,)).fetchone()
   assert node is not None and not node['complete']
   key=bytes([0])+node['ports'];query=self.ensure_query(key)
   assert query['complete'] and query['n']==13 and query['y']==0
   if self.state['child_cursor']==query['records']:
    self.begin();self.db.execute('UPDATE nodes SET complete=1 WHERE id=?',(source,))
    self.state['completed']+=1;self.state['next_source']=source+1
    self.state['active_source']=None;self.state['child_cursor']=0
    self.commit('source_complete',{'source':source,'key':key.hex(),'answers':query['records']})
   else:self.advance_graph(node,key,query)

 def advance_graph(self,node,key,query):
  cursor=self.state['child_cursor'];new_nodes=[];new_ids={};edges=[];stop=None
  rows=self.db.execute('SELECT * FROM answers WHERE key=? AND idx>=? ORDER BY idx LIMIT 128',(key,cursor)).fetchall()
  assert rows
  for row in rows:
   assert row['idx']==cursor
   if self.state['edges']+len(edges)>=self.pins['limits']['edges']:
    stop='EDGE_BOUND';break
   ports=row['ports'];validate_ports(ports)
   old=self.db.execute('SELECT id FROM nodes WHERE ports=?',(ports,)).fetchone()
   previous=old['id'] if old is not None else new_ids.get(ports)
   if previous is None:
    if self.state['nodes']+len(new_nodes)>=self.pins['limits']['nodes']:
     stop='NODE_BOUND';break
    previous=self.state['nodes']+len(new_nodes);new_ids[ports]=previous
    new_nodes.append((previous,ports,node['root_id'],node['centre_digit'],0,node['depth']+1,
                      node['id'],row['idx'],row['a'],0))
   edges.append((self.state['edges']+len(edges),previous,node['id'],row['a'],row['idx']))
   cursor+=1
  if not edges:
   assert stop;raise Bound(stop)
  self.begin()
  self.db.executemany('INSERT INTO nodes VALUES(?,?,?,?,?,?,?,?,?,?)',new_nodes)
  self.db.executemany('INSERT INTO edges VALUES(?,?,?,?,?)',edges)
  self.state['nodes']+=len(new_nodes);self.state['edges']+=len(edges);self.state['child_cursor']=cursor
  if new_nodes:self.state['max_min_distance']=max(self.state['max_min_distance'],node['depth']+1)
  self.commit('source_advanced',{'source':node['id'],'key':key.hex(),'next_child':cursor,
   'new_nodes':[[x[0],x[1].hex(),*x[2:]] for x in new_nodes],'ordered_edges':edges})
  if stop:raise Bound(stop)

 def run(self):
  error=None
  try:
   self.component_table();self.seed();self.graph()
  except Bound as bound:self.status=str(bound)
  except BaseException as failure:
   self.status='ERROR_PRESERVED';error=failure
  finally:
   if self.db.in_transaction:self.db.execute('ROLLBACK')
   self.state=json.loads(self.db.execute("SELECT value FROM meta WHERE key='state'").fetchone()[0])
   self.begin();self.state['window_active']=False
   self.commit('window_finished',{'status':self.status,'utc':utc(),
    'window_original_nexts_calls':self.window_component_calls,
    'error':None if error is None else {'type':type(error).__name__,'message':str(error)}})
   counts={k:self.state[k] for k in ['components','seed_offset','roots','nodes','edges','completed',
    'cache_queries','cache_complete','cache_empty','cache_records','max_min_distance']}
   pending={'source':self.state['active_source'],'child_cursor':self.state['child_cursor'],
    'unfinished_suffix_queries':self.db.execute('SELECT COUNT(*) FROM queries WHERE complete=0').fetchone()[0]}
   self.db.execute('PRAGMA wal_checkpoint(TRUNCATE)');self.db.close()
   report={'schema':'p196-r137-backward-zero-window-v1','status':self.status,
    'window':self.state['window'],'started_at_utc':self.started,'finished_at_utc':utc(),
    'algorithm_seconds':time.monotonic()-self.start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    'counts':counts,'pending':pending,'pins_sha256':self.pin_hash,'driver_sha256':file_hash(Path(__file__)),
    'journal_sequence':self.state['seq'],'journal_head':self.state['head'],
    'database_sha256':file_hash(DBFILE),'database_bytes':DBFILE.stat().st_size,
    'window_original_nexts_calls':self.window_component_calls,'original_component_domain_size':836,
    'root_input_commit':self.pins['terminal_vectors']['commit'],
    'centre_scope':'An original terminal-centre witness is inherited through parent pointers; no residue constraint is asserted.',
    'depth_scope':'max_min_distance is an observed minimum distance to the terminal union, not a bound on all zero paths.',
    'native_processes':0,'ordinary_orbit_evaluations':0,'P196_resolved':False,
    'verification':'NUMERICAL_ONLY_PENDING_LEAN'}
   target=OUT/('window'+str(self.state['window']).zfill(4)+'.json')
   assert not target.exists();atomic_json(target,report)
   atomic_json(OUT/'latest.json',{'report':target.name,'report_sha256':file_hash(target),
    'database_sha256':report['database_sha256'],'journal_sequence':self.state['seq'],'journal_head':self.state['head']})
   print(canonical(report))
  if error is not None:raise error

def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--execute',action='store_true')
 parser.add_argument('--resume',action='store_true')
 args=parser.parse_args()
 if not args.execute:
  print('SOURCE_ONLY: no physical evaluation; an explicitly reviewed release is required.')
  return
 pins=json.loads(PINS.read_text())
 assert pins['preparation_hold'] is False,'Source preparation is held for root review.'
 assert pins['driver_sha256']==file_hash(Path(__file__))
 assert pins['terminal_vectors']['records']==125268
 for label in ['primitive','terminal_vectors']:
  assert file_hash(Path(pins[label]['path']))==pins[label]['sha256'],label
 assert pins['limits']=={'algorithm_seconds':20,'memory_bytes':536870912,'cpu_seconds':30,
   'nodes':250000,'edges':1000000,'launch_free_disk_bytes':104857600,'disk_reserve_bytes':33554432}
 assert free_bytes()>=pins['limits']['launch_free_disk_bytes'],'Fresh100MiB launch guard failed before any query.'
 resource.setrlimit(resource.RLIMIT_AS,(pins['limits']['memory_bytes'],pins['limits']['memory_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(pins['limits']['cpu_seconds'],pins['limits']['cpu_seconds']))
 with (ROOT/'execution.lock').open('a') as lock:
  fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
  search=Search(pins,args.resume);search.run()

if __name__=='__main__':main()
