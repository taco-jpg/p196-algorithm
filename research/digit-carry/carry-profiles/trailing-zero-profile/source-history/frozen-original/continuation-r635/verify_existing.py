from pathlib import Path
import re,sys,json,hashlib,os
import build

attempt=int(os.environ.get('P196_ATTEMPT','110'))
for module in sys.argv[1:]:
    source=build.ROOT/'src'/Path(*module.split('.')).with_suffix('.lean')
    obj=build.ROOT/'obj'/Path(*module.split('.')).with_suffix('.olean')
    expected=[json.loads(x) for x in (build.ROOT/'objects.jsonl').read_text().splitlines() if json.loads(x)['module']==module][-1]
    assert hashlib.sha256(source.read_bytes()).hexdigest()==expected['source_sha256']
    assert hashlib.sha256(obj.read_bytes()).hexdigest()==expected['object_sha256']
    if build.run(module,'check',[str(build.CHECKER),'-v',module],attempt):sys.exit(1)
    names=re.findall(r'^theorem\s+(\w+)',source.read_text(),re.M)
    namespace=re.search(r'^namespace\s+(\S+)',source.read_text(),re.M).group(1)
    audit=build.ROOT/'src'/f'{module.replace(".","_")}Audit.lean'
    audit.write_text('import '+module+'\n'+''.join('#check '+namespace+'.'+n+'\n#print axioms '+namespace+'.'+n+'\n' for n in names))
    if build.run(module,'audit',[str(build.BIN/'lean'),'-j1','-DElab.async=false','-DwarningAsError=true',str(audit)],attempt):sys.exit(1)
