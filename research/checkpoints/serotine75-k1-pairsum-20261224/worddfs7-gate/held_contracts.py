"""Pure frozen-packet checks. HELD never means execution-ready."""
from pathlib import Path
import hashlib,json,re
from dfs16_inputs import require_binding
from word40_final_inputs import need,MODULES
TARGET='P196.K1WindowRetention.WordDFS'
NAMESPACE='P196.K1WindowRetention.DFS'
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def norm(x):return re.sub(r'\s+','',x)
def inspect_packet(packet,c):
    packet=Path(packet);checks=[]
    def ck(name,value):need(value,name);checks.append(name)
    ck('one unchanged WordDFS target',len(c['targets'])==1 and c['targets'][0]['module']==TARGET)
    ck('exact fourteen dependency names',c['project_dependencies']==MODULES+['P196.K1WindowRetention.DFS'])
    ck('three target stages; no old native work',c['planned_native_stages']==['compile','replay','imported-audit'] and c['dependency_compilations']==c['dependency_replays']==0)
    ck('strict original flags and bounded resources',c['native_flags']==FLAGS and c['policy']['stage_wall_seconds']==30 and c['policy']['memory_bytes']==2*1024**3 and c['policy']['threads']==1 and c['whole_wall_seconds']==110)
    for n,want in c['controls'].items():ck('control '+n,sha(packet/n)==want)
    for n,want in c['frozen_inputs'].items():ck('frozen input '+n,sha(packet/n)==want)
    target=c['targets'][0];source=(packet/target['source_path']).read_text();audit=(packet/c['imported_audit']['source_path']).read_text()
    ck('exact producer imports',re.findall(r'(?m)^import\s+([\w.]+)\s*$',source)==target['imports'])
    ck('exact producer namespace',re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',source)==[NAMESPACE])
    ck('producer token policy',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source))
    expected=c['endpoints']
    ck('seven exact producer endpoints',[NAMESPACE+'.'+n for n in re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',source)]==expected and len(expected)==7)
    ck('seven full expected types',len(re.findall(r'(?m)^example\b',audit))==7)
    ck('audit imports target only',re.findall(r'(?m)^import\s+([\w.]+)\s*$',audit)==[TARGET])
    ck('seven axiom and full type commands',re.findall(r'(?m)^#print axioms\s+(\S+)',audit)==expected and re.findall(r'(?m)^#check @(\S+)',audit)==expected)
    inventory=json.loads((packet/'WordDFS_INDEPENDENT_REVIEW.json').read_text())
    ck('independent complete contract inventory',[e['endpoint'] for e in inventory['entries']]==expected)
    examples=list(re.finditer(r'(?m)^example\b',audit))
    for index,e in enumerate(inventory['entries']):
        name=e['endpoint'].split('.')[-1];m=re.search(r'(?m)^theorem\s+'+re.escape(name)+r'\b',source)
        ck('producer header '+name,m is not None)
        header=source[m.end():source.index(':=',m.end())]
        end=audit.index('#print axioms',examples[index].end())
        ah,term=audit[examples[index].end():end].strip().split(':=',1)
        ck('full header '+name,norm(header)==norm(e['producer_header'])==norm(ah))
        ck('explicit complete application '+name,norm(term)==norm(e['actual_audit_application']))
    require_binding(c);checks.append('genuine accepted DFS16 binding')
    blockers=[]
    if c.get('ready') is not True:blockers.append('MANIFEST_NOT_READY')
    if not re.fullmatch('[0-9a-f]{40}',str(c.get('parent_commit',''))):blockers.append('ROOT_FINAL_PARENT_PENDING')
    return {'status':'HELD_NOT_READY' if blockers else 'READY_FOR_ROOT_ACTIVATION_REVIEW','checks':checks,'check_count':len(checks),'execution_blockers':blockers,'native_processes_started':0,'network_calls':0}
