"""Render a metadata-bound successor of the exact reviewed321 adapter."""
from pathlib import Path
import ast, difflib, hashlib, json, re

HERE=Path(__file__).resolve().parent
OUT=HERE/'frozen'
BASE=HERE.parent/'accepted321_intake_preparation/publication149'
META=HERE.parent/'completion21_terminal_51691953119/original_metadata'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def load(p):return json.loads(p.read_bytes())
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_bytes()==b,str(p)
    else:p.write_bytes(b)
def main():
    before=(BASE/'intake_reuse321.py').read_bytes()
    assert sha(before)=='9221b9cbf8729836d95fca3cc69fe3fc882aaf6c6cf6483880200ffa12cd7594'
    config=load(OUT/'cohort_binding.json');core=load(OUT/'accepted328_core.json')
    tree=load(META/'published_controls/source_tree_binding.json');manifest=load(META/'evidence/target_manifest.json')
    peer=load(OUT/'supplemental_git_evidence/review.json');summary=load(HERE/'generated.json')
    s=before.decode();changes=[]
    def replace(a,b,count=None):
        nonlocal s
        n=s.count(a);assert n and (count is None or n==count),(a,n,count)
        s=s.replace(a,b);changes.append({'before':a,'after':b,'occurrences':n})
    numbers={311:321,321:328,19:24,39:54,10:7,20:13,117:110,767146:867259,114:149,
             1350:summary['prior_history_files'],139:summary['cohort_files'],330:345,238:266}
    rx=r'(?<![A-Za-z0-9_])(?:'+ '|'.join(map(str,numbers)) +r')(?![A-Za-z0-9_])'
    s=re.sub(rx,lambda m:str(numbers[int(m.group())]),s)
    changes.append({'operation':'simultaneous_numeric_literals','mapping':numbers})
    tokens={'CORE321':'CORE328','CORE311':'CORE321','core321':'core328','core311':'core321','BASE311':'BASE321','base311':'base321','prior311':'prior321',
            'intake_reuse321':'intake_reuse328','intake_reuse311':'intake_reuse321',
            'accepted321':'accepted328','accepted311':'accepted321','Accepted321':'Accepted328',
            'exact321':'exact328','exact311':'exact321','Exact321':'Exact328','EXACT321':'EXACT328','Original311':'Original321',
            'Original321':'Original328','original311':'original321','completion20':'completion21','completion19':'completion20'}
    rx='|'.join(re.escape(k) for k in sorted(tokens,key=len,reverse=True))
    s=re.sub(rx,lambda m:tokens[m.group()],s)
    changes.append({'operation':'simultaneous_identifiers_and_cohort_labels','mapping':tokens})
    old_ast=ast.parse(before)
    old_constants={n.targets[0].id:ast.literal_eval(n.value) for n in old_ast.body
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
    constants={'CONFIG_SHA':sha((OUT/'cohort_binding.json').read_bytes()),'CORE328_SHA':sha((OUT/'accepted328_core.json').read_bytes()),
               'BASE321_ADAPTER_SHA':sha(before),'GATE_SHA':core['original_gate_receipt_sha256'],
               'ARTIFACT_ID':config['artifact']['id'],'ARTIFACT_BYTES':config['artifact']['bytes'],'ARTIFACT_SHA':config['artifact']['sha256'],
               'ORIGINAL_BINDINGS_SHA':sha((OUT/'completion21_original_bindings.json').read_bytes()),
               'PARSER_RELATIVE':'prior321/'+old_constants['PARSER_RELATIVE'],'BUILDER_RELATIVE':'prior321/'+old_constants['BUILDER_RELATIVE']}
    for name,value in constants.items():
        pattern=r'^'+name+r' = .*$';matches=re.findall(pattern,s,re.M);assert len(matches)==1,name
        replace(matches[0],name+' = '+repr(value),1)
    replace('51685153463','51691953119',1);replace('159769800144','159792279434',1)
    replace('e020466119db6b97a89efcc9bdd3c910a321a038',config['source_commit'],1)
    replace('(24, 54, 7, 13, 4, 5)','(24, 54, 7, 13, 5, 12)',1)
    replace('ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS','ALL110_EXACT_ACTUAL_TREE_BINDINGS_PASS',1)
    replace('complete117','complete110',1)
    for old,key in [('2f4e128f14167f9cb686d6b14a7143e031fc1653','source_commit'),
                    ('e2d9c8324ee8d8296aa4d5e2c8f5ad35e9f91703','actual_tree'),
                    ('f0062724fe3ec4da66818c7462d2abb4d7f40f8e','sole_parent'),
                    ('b117e4a917ed12b417901bc8dd095ced069cff41','base_tree')]:replace(old,tree[key],1)
    replace('tree["accepted_direct_dependencies"] == 13','tree["accepted_direct_dependencies"] == 30',1)
    old_roots='''                "P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowCarryCases",
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion",
                "P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins"'''
    roots=sorted({r['module'] for r in manifest['targets']}-{d for r in manifest['targets'] for d in r['imports']})
    assert len(roots)==4
    replace(old_roots,',\n'.join('                '+json.dumps(r) for r in roots),1)
    replace('["completion20"]["new_original_passes"] == 13','["completion20"]["new_original_passes"] == 10',1)
    replace('["completion20"]["new_original_endpoint_audits"] == 25','["completion20"]["new_original_endpoint_audits"] == 20',1)
    replace('["completion20"]["previous_accepted_count"] == 298','["completion20"]["previous_accepted_count"] == 311',1)
    replace('== (321, 24, 54, 13)','== (321, 24, 54, 30)',1)
    replace('len(review["accepted_direct_dependencies"]) == 13','len(review["accepted_direct_dependencies"]) == 30',1)
    replace('42e7798bde0b7852ea0db2155545b9284b3e0d2a',peer['candidate_commit'],1)
    replace('len(CONFIG["supplemental_git_files"]) == 6','len(CONFIG["supplemental_git_files"]) == 13',1)
    replace('== (266, 110, 149, 321, 24, 54, 13)','== (266, 110, 149, 321, 24, 54, 30)',1)
    replace('"original_failed_targets_preserved":4, "original_blocked_targets_preserved":5','"original_failed_targets_preserved":5, "original_blocked_targets_preserved":12',1)
    replace('"supplemental_git_activation_files":5','"supplemental_git_activation_files":12',1)
    ast.parse(s)
    assert '"intake_reuse328.py":sha(__file__)' in s and '"intake_reuse321.py":sha(__file__)' not in s
    assert 'prior321/prior311/prior298/' in s
    put(OUT/'intake_reuse328.py',s.encode())
    put(HERE/'adapter_metadata_delta.diff',''.join(difflib.unified_diff(before.decode().splitlines(True),s.splitlines(True),fromfile='approved321_9221',tofile='pending328')).encode())
    put(HERE/'adapter_metadata_replacements.json',enc(changes))
    result={'schema':'p196-accepted328-adapter-render/v1','status':'SOURCE_RENDERED_NATIVE_AST_PARSED_NO_INTAKE','baseline_adapter_sha256':sha(before),'adapter_sha256':sha(s.encode()),'adapter_bytes':len(s.encode()),'config_sha256':constants['CONFIG_SHA'],'core_sha256':constants['CORE328_SHA'],'bindings_sha256':constants['ORIGINAL_BINDINGS_SHA'],'parser_relative':constants['PARSER_RELATIVE'],'builder_relative':constants['BUILDER_RELATIVE'],'prepare_calls':0,'read_intake_calls':0,'accepted_rows_calls':0,'compiler_calls':0,'checker_calls':0,'queries':0,'artifact_downloads':0}
    put(HERE/'rendered.json',enc(result));print(json.dumps(result,indent=2))
if __name__=='__main__':main()
