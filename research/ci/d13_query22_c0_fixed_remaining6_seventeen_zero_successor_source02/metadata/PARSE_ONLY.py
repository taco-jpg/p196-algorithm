import ast, hashlib, json, pathlib, re, subprocess
import yaml
root=pathlib.Path("/workspace/scratch/d13-packet-remaining6-native/native")
items=json.loads("[{\"key\":\"wrapper\",\"name\":\"restore_accepted398.py\",\"pin\":{\"path\":\"research/ci/d13_query22_c0_fixed_remaining6_seventeen_zero_successor_source02/restore_accepted398.py\",\"blob\":\"a49c7baefbbec60dffad63774537bc39edfb0eb2\",\"sha256\":\"268788042d3c04b6e347f064c558eb952e708bba91892523a2090ee2d933847f\",\"bytes\":42220}},{\"key\":\"gate\",\"name\":\"gate.py\",\"pin\":{\"path\":\"research/ci/d13_query22_c0_fixed_remaining6_seventeen_zero_successor_source02/gate.py\",\"blob\":\"63294bf12056b711e4acc52d7922ca624bc1cbff\",\"sha256\":\"018d4f4d61f201765bbd6fadf6cf60aea852884dad146413e94e18c0898a08ff\",\"bytes\":25710}},{\"key\":\"report\",\"name\":\"make_report.py\",\"pin\":{\"path\":\"research/ci/d13_query22_c0_fixed_remaining6_seventeen_zero_successor_source02/make_report.py\",\"blob\":\"b1d507c3378f5f34559922c9d0e95266a124565d\",\"sha256\":\"4d413d9531d1dde5f2b8fc9b6ca2ad2981ce2a495922071f0e315542a58bd1d9\",\"bytes\":5420}},{\"key\":\"publisher\",\"name\":\"publish_lane.py\",\"pin\":{\"path\":\"research/ci/d13_query22_c0_fixed_remaining6_seventeen_zero_successor_source02/publish_lane.py\",\"blob\":\"fee129ac301ede343b466f8e8b376f5ba959687a\",\"sha256\":\"1de5f811ef1ecfbd2a0e888e4d42cdd5617d2173a5830be547e7f0bb53f4580a\",\"bytes\":3569}},{\"key\":\"selected_hosted_helper\",\"name\":\"restore_selected_hosted_dual2.py\",\"pin\":{\"path\":\"research/ci/d13_query22_c0_fixed_remaining6_seventeen_zero_successor_source02/restore_selected_hosted_dual2.py\",\"blob\":\"cd0c46a83e32d1ceb96ff20e4d9773415da0ba1f\",\"sha256\":\"d9864c1d041e5bc314d039b0a6384b6e2424e22ff62aa97d066b258b14e397a1\",\"bytes\":28759}},{\"key\":\"workflow\",\"name\":\"workflow.yml\",\"pin\":{\"path\":\".github/workflows/research-d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-ci.yml\",\"blob\":\"787daa044fc7f54c7728070ffeb155533f513f1f\",\"sha256\":\"3d559cdf95fd84061ff249dfa1d93af272c0d24a07102f57cfcd19434f9a12b3\",\"bytes\":5329}}]")
rows=[]
for item in items:
    path=root/item['name']
    raw=path.read_bytes()
    pin=item['pin']
    got={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'blob':hashlib.sha1(('blob '+str(len(raw))+'\\0').encode()+raw).hexdigest()}
    # Git blob framing uses one NUL, not two textual characters.
    got['blob']=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()
    assert all(got[k]==pin[k] for k in got),(item['name'],got,pin)
    text=raw.decode('utf-8')
    if item['key']!='workflow':
        ast.parse(text,filename=str(path))
        rows.append({'key':item['key'],'pin':pin,'python_ast':'PASS'})
    else:
        doc=yaml.load(text,Loader=yaml.BaseLoader)
        assert doc['on']['push']['branches']==["research/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-ci"]
        shell=[]
        embedded=[]
        for job_name,job in doc['jobs'].items():
            for index,step in enumerate(job.get('steps',[])):
                if 'run' not in step: continue
                body=step['run']
                checked=subprocess.run(['bash','-n'],input=body,text=True,capture_output=True)
                assert checked.returncode==0,(job_name,index,checked.stderr)
                shell.append({'job':job_name,'step':index,'bash_n':'PASS','sha256':hashlib.sha256(body.encode()).hexdigest()})
                for match in re.finditer(r"python(?:3)? - <<'?([A-Za-z_][A-Za-z0-9_]*)'?\n",body):
                    marker=match.group(1)
                    rest=body[match.end():]
                    stop=re.search(r'^'+re.escape(marker)+r'\s*$',rest,re.M)
                    assert stop,(job_name,index,marker)
                    py=rest[:stop.start()]
                    ast.parse(py,filename='workflow embedded Python')
                    embedded.append({'job':job_name,'step':index,'marker':marker,'ast':'PASS','sha256':hashlib.sha256(py.encode()).hexdigest()})
        rows.append({'key':'workflow','pin':pin,'yaml':'PASS','exact_branch':'PASS','shell_blocks':shell,'embedded_python':embedded})
result={'schema':'p196.remaining6-parse-only.v1','status':'PASS','python_asts':5,'yaml_documents':1,'rows':rows,'control_bodies_executed':0,'compiler_calls':0,'helper_calls':0,'original_calls':0}
out=root/'SYNTAX_CHECKS.json'
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
