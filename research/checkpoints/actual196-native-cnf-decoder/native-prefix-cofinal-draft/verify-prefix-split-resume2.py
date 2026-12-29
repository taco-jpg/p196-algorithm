import os,subprocess,hashlib,re,pathlib
mods=['CofinalNodeChecks2A', 'CofinalNodeChecks2B', 'CofinalNodeChecks2', 'CofinalNodeChecks3A', 'CofinalNodeChecks3B', 'CofinalNodeChecks3', 'CofinalNodeChecks4A', 'CofinalNodeChecks4B', 'CofinalNodeChecks4', 'CofinalNodeExact', 'CofinalRankData', 'CofinalRankChecks1A', 'CofinalRankChecks1B', 'CofinalRankChecks1C', 'CofinalRankChecks1', 'CofinalRankChecks2A', 'CofinalRankChecks2B', 'CofinalRankChecks2C', 'CofinalRankChecks2', 'CofinalRankChecks3A', 'CofinalRankChecks3B', 'CofinalRankChecks3C', 'CofinalRankChecks3', 'CofinalRankChecks4', 'CofinalRankChecks5', 'CofinalRankChecks6', 'CofinalRankChecks7', 'CofinalRankExact', 'PrefixCloneObstruction']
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
prefix='Agent104.DFASafety.NativeCNF.Reverse.Renewal.'
for m in mods:
 src=pathlib.Path(m+'.lean')
 assert not re.search(r'\bsorry\b|\badmit\b|\bnative_decide\b',src.read_text())
 print(m,'SOURCE SHA256',sha(src),flush=True)
 run([os.environ['LEAN'],'-j1','-DwarningAsError=true','-o',m+'.olean',str(src)])
 o=sha(m+'.olean')
 print(m,'OBJECT SHA256',o,flush=True)
 run([os.environ['CHECKER'],'-v',m])
 assert sha(m+'.olean')==o
 names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
 audit=pathlib.Path('Audit'+m+'.lean')
 prefix=re.search(r'^namespace (\S+)',src.read_text(),re.M).group(1)+'.'
 audit.write_text('import '+m+'\n'+''.join('#check '+(n if n.startswith('Agent104.') else prefix+n)+'\n#print axioms '+(n if n.startswith('Agent104.') else prefix+n)+'\n' for n in names))
 run([os.environ['LEAN'],'-j1','-DwarningAsError=true',str(audit)])
 print('AUDITED',m,len(names),flush=True)
