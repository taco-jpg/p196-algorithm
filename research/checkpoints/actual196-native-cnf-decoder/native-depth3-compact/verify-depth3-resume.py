import os,subprocess,hashlib,re,pathlib
mods=['Head12Layer3RowData','Head12Layer3Rows','Head12Layer3MapData','Head12Layer3','Depth3CompactData','Depth3CompactChunks1','Depth3CompactChunks2','Depth3CompactChunks3','Depth3CompactExact','Depth3CompactResult','Depth3Minimal']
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
 if m!='Head12Layer3RowData':
  run([os.environ['LEAN'],'-j1','-DwarningAsError=true','-o',m+'.olean',str(src)])
  o=sha(m+'.olean')
  print(m,'OBJECT SHA256',o,flush=True)
  run([os.environ['CHECKER'],'-v',m])
  assert sha(m+'.olean')==o
 else:
  assert sha(src)=='f2ab0399fc2c269dc4ff842207716855a84689aea9112807a6b56d51667ac1f8'
  assert sha(m+'.olean')=='0d9dff2f26125db264ee37a105607790f5f7c10673bcba921e07e7a709854c35'
  print('retained exact prior compiled+replayed source/object',flush=True)
 names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
 audit=pathlib.Path('Audit'+m+'.lean')
 prefix='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data.'
 audit.write_text('import '+m+'\n'+''.join('#check '+(n if n.startswith('Agent104.') else prefix+n)+'\n#print axioms '+(n if n.startswith('Agent104.') else prefix+n)+'\n' for n in names))
 run([os.environ['LEAN'],'-j1','-DwarningAsError=true',str(audit)])
 print('AUDITED',m,len(names),flush=True)
