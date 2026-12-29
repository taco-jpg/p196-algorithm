import os,subprocess,hashlib,re,pathlib
mods=['CofinalTrace', 'TailRefinement', 'CofinalNodeData', 'CofinalNodeChecks1', 'CofinalNodeChecks2A', 'CofinalNodeChecks2B', 'CofinalNodeChecks2', 'CofinalNodeChecks3A', 'CofinalNodeChecks3B', 'CofinalNodeChecks3', 'CofinalNodeChecks4A', 'FastLookup', 'FastNodeData', 'CofinalNodeChecks4B', 'CofinalNodeChecks4', 'CofinalNodeExact', 'CofinalRankData', 'CofinalRankChecks1A', 'CofinalRankChecks1B', 'CofinalRankChecks1C', 'CofinalRankChecks1', 'CofinalRankChecks2A', 'CofinalRankChecks2B', 'CofinalRankChecks2C', 'CofinalRankChecks2', 'CofinalRankChecks3A', 'CofinalRankChecks3B', 'CofinalRankChecks3C', 'CofinalRankChecks3', 'CofinalRankChecks4', 'CofinalRankChecks5', 'CofinalRankChecks6', 'CofinalRankChecks7', 'CofinalRankExact', 'PrefixCloneObstruction']
def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def run(cmd):
 print('COMMAND', ' '.join(cmd),flush=True)
 r=subprocess.run(['flock','-w','240',os.environ['LOCK'],'timeout','90s','nice','-n','5']+cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=350)
 print(r.stdout,flush=True)
 print('EXIT',r.returncode,flush=True)
 assert r.returncode==0
 assert not re.search(r'sorryAx|ofReduceBool|native_decide|admit',r.stdout)
 for record in re.findall(r'depends on axioms: \[([^\]]*)\]',r.stdout,re.S):
  assert all(x.strip() in ('propext','Quot.sound','Classical.choice') for x in record.split(','))
 return r.stdout

# Read only finished exact proof blocks and retained SHA256 identities.
def records(m,srcsha,objsha):
    compiled=False; replayed=False; audited=False
    for path in sorted(pathlib.Path('.').glob('verify-prefix*.log')):
        if path.name=='verify-prefix-fast-bundle.log':continue
        txt=path.read_text()
        for b in re.finditer(r'^'+re.escape(m)+r' SOURCE SHA256 '+srcsha+r'\n(.*?)(?=^\w+ SOURCE SHA256 |\Z)',txt,re.M|re.S):
            body=b.group(1)
            if m+' OBJECT SHA256 '+objsha not in body:continue
            compiled=True
            if re.search(r'^COMMAND .*lean4checker -v '+re.escape(m)+r'\n(?:(?!^COMMAND ).)*?^EXIT 0$',body,re.M|re.S):
                replayed=True
                if re.search(r'^AUDITED '+re.escape(m)+r' \d+$',body,re.M):audited=True
    return compiled,replayed,audited
pending=[]
for m in mods:
    src=pathlib.Path(m+'.lean');obj=pathlib.Path(m+'.olean')
    assert not re.search(r'\bsorry\b|\badmit\b|\bnative_decide\b',src.read_text())
    srcsha=sha(src);objsha=sha(obj) if obj.exists() else ''
    compiled,replayed,audited=records(m,srcsha,objsha)
    if audited:
        print('ALREADY AUDITED',m,srcsha,objsha,flush=True);continue
    print(m,'SOURCE SHA256',srcsha,flush=True)
    if not compiled:
        run([os.environ['LEAN'],'-j1','-DwarningAsError=true','-o',m+'.olean',str(src)])
        objsha=sha(obj)
    else:
        print('retaining same exact source-built object',flush=True)
    print(m,'OBJECT SHA256',objsha,flush=True)
    if not replayed:
        run([os.environ['CHECKER'],'-v',m])
        assert sha(obj)==objsha
    else:
        print('retained exact official replay success',flush=True)
    pending.append((m,srcsha,objsha))
# Retain exact imported endpoints in one fresh audit file; no skipped endpoint.
audit=pathlib.Path('AuditCofinalBundle.lean')
txt=''.join('import '+m+'\n' for m,s,o in pending)
counts={}
for m,s,o in pending:
    src=pathlib.Path(m+'.lean')
    assert sha(src)==s and sha(m+'.olean')==o
    ns=re.search(r'^namespace (\S+)',src.read_text(),re.M).group(1)+'.'
    names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
    counts[m]=len(names)
    for n in names:
        f=n if n.startswith('Agent104.') else ns+n
        txt+='#check '+f+'\n#print axioms '+f+'\n'
audit.write_text(txt)
if pending:
    print('FRESH IMPORT BUNDLE',len(pending),'modules',sum(counts.values()),'endpoints',flush=True)
    run([os.environ['LEAN'],'-j1','-DwarningAsError=true',str(audit)])
    for m,s,o in pending:
        assert sha(m+'.lean')==s and sha(m+'.olean')==o
        print('AUDITED',m,counts[m],flush=True)
