"""Independent source/API binding checks; no Lean proof action."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[4]
P=ROOT/'calculation/direct196_odd_overflow_5c8c/proof_extensions/B_fourth_fifth_compatibility'
checks=[]
def pin(p):
 d=p.read_bytes();return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()}
def check(n,v):
 checks.append({'name':n,'passed':bool(v)});assert v,n
refs={}
for e in json.loads((P/'manifest.json').read_text())['files']:
 p=P/e['path'];actual=pin(p);check('whole '+e['path'],all(actual[k]==e[k] for k in actual))
 if e['path'].startswith('reference/'):refs[e['git_blob']]=p.read_text()
foreign=json.loads((P/'foreign_interfaces.json').read_text())['interfaces']
for e in foreign:check('exact foreign header '+e['name'],e['source_header'] in refs[e['source_git_blob']])
s=(P/'BFourthFifthCompatibility.lean.txt').read_text();a=(P/'BFourthFifthCompatibility.full5.audit.lean.txt').read_text()
names=re.findall(r'^theorem (\w+)',s,re.M)
check('five public theorem exports',len(names)==5)
check('no new public definition',not re.search(r'^def ',s,re.M))
check('sole accepted provider import',re.findall(r'^import (\S+)',s,re.M)==['P196.Direct196Overflow.BFifthActual'])
check('no proof hole or new axiom',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s))
for name in names:
 fq='Direct196Overflow.BFourthFifthCompatibility.'+name
 check('complete audit '+name,a.count('#check ('+fq+' :')==1 and a.count('#print axioms '+fq+'\n')==1)
check('same e/f/g retained', 'exact ⟨hb11,e,f,g,he,hf,hg,hce,hcf,hcg,hpe,hpf,hpg,hwidth,hchoices⟩' in s)
report={'schema':'p196.fourth-fifth.root-source-review.v1','status':'SOURCE_API_REVIEW_ONLY_UNCOMPILED','source':pin(P/'BFourthFifthCompatibility.lean.txt'),'audit':pin(P/'BFourthFifthCompatibility.full5.audit.lean.txt'),'checks':checks,'passed':len(checks),'failed':0,'assessments':[
 'The scalar composition invokes the accepted three-case theorem once and removes only a=14 using the same a≤11.',
 'The remaining correlated cases retain all advertised low/high-port fields rather than independent coordinate alternatives.',
 'image_fourth_of_ports uses K-4 for the next high carry and the already fixed carry(K-3)=1; the upper bound yields9/10/11.',
 'The full growing emission retains extended(K-3)=0 and carry3=0, so the same image coefficient is q3 modulo10.',
 'same_actual_fourth_column_choices uses the supplied canonical f/g/u, their complete two successor maps and explicit G nongrowth.',
 'The fifth-source bound is applied to that supplied u at time t-4≥101 and width L-1≥5. It does not replace u.',
 'G nongrowth ports are derived from the same g prefix and the same F2=14, with next reflected index L-4.',
 'The generic late classifier selects u once, retains every original field and adds its same-source bound and the G3 alternatives.',
 'Its clock102 and width6 discharge the prior theorem clocks101 and width5 without caller-hidden assumptions.',
 'The actual B wrapper retains all ten original e/f/g fields and derives its clock/width needs from t≥105,m≥4,m+4≤L.',
 'All five full audit types were inspected against their full source statements; ZeroGapB owners are qualified in the audit.',
 'The source uses accepted original323 providers only. No pending FivePhysical/refinement or odd79 supplier is imported.',
 'This excludes the fixed G3=4 witness under late actual premises; it does not prove that either surviving branch occurs or decide P196.',
 'No compiler, native, original-evidence, table replay or acceptance action was performed in this review.'
 ],'findings':[],'review_script':pin(Path(__file__))}
out=Path(__file__).with_name('source_review.json');out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'passed':len(checks),'failed':0,'report':str(out),'pin':pin(out)}))
