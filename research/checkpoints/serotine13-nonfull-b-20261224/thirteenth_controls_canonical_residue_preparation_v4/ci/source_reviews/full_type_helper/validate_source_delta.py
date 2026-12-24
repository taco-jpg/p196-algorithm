import ast, copy, hashlib, json, re
from datetime import datetime, timezone
from pathlib import Path
from types import SimpleNamespace

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = ROOT / 'p196_following_full_type_audit_helper'
GATE = ROOT / 'nonfull_b_thirteenth_controls_bool_api_v3/gate'
digest = lambda b: hashlib.sha256(b).hexdigest()
base = (OUT/'accepted_research.original.py').read_text()
candidate = (OUT/'accepted_research.py').read_text()
old_tree, new_tree = ast.parse(base), ast.parse(candidate)
old_class = next(n for n in old_tree.body if isinstance(n,ast.ClassDef))
new_class = next(n for n in new_tree.body if isinstance(n,ast.ClassDef))
old_methods = {n.name:n for n in old_class.body if isinstance(n,ast.FunctionDef)}
new_methods = {n.name:n for n in new_class.body if isinstance(n,ast.FunctionDef)}
assert set(new_methods)-set(old_methods) == {'check_original_full_type_audit'}

class RemoveOnlyNewBranch(ast.NodeTransformer):
    count = 0
    def visit_If(self,node):
        if ast.dump(node.test) == ast.dump(ast.parse("'full_type_audit' in row",mode='eval').body):
            self.count += 1
            assert len(node.body)==1 and isinstance(node.body[0],ast.Expr)
            call = node.body[0].value
            assert ast.dump(call)==ast.dump(ast.parse(
                'self.check_original_full_type_audit(row,target,audit)',mode='eval').body)
            return node.orelse
        return self.generic_visit(node)

remove = RemoveOnlyNewBranch()
normal = remove.visit(copy.deepcopy(new_methods['restore_accepted_research']))
assert remove.count == 1
assert ast.dump(normal)==ast.dump(old_methods['restore_accepted_research'])
assert ast.dump(new_methods['check_original_dependency_provenance']) == \
       ast.dump(old_methods['check_original_dependency_provenance'])

def require(condition,message):
    if not condition: raise ValueError(message)

ns = {'require':require,'digest':digest,'Path':Path,'re':re}
method = copy.deepcopy(new_methods['check_original_full_type_audit'])
exec(compile(ast.Module(body=[method],type_ignores=[]),'<source-only full-audit byte validator>','exec'),ns)
check = ns['check_original_full_type_audit']
pins = json.loads((GATE/'pins.json').read_text())
target = copy.deepcopy(pins['modules'][0])
audit_path = GATE/target['audit_file']
audit = audit_path.read_bytes()
assert len(audit)==target['audit_bytes'] and digest(audit)==target['audit_sha256']
reference = 'accepted_research_audits/'+audit_path.name
# This is only an audit-byte fixture. It has no object, status or native stage record.
binding = {'module':target['module'],'audited_endpoints':target['audited_endpoints'],
 'full_type_audit':{'schema':'original-full-type-audit-v1','file':reference,
   'bytes':len(audit),'sha256':digest(audit),'typed_examples':target['typed_examples']}}
context = SimpleNamespace(p={'prepared_files':{reference:digest(audit)}},
                          source_file=lambda _:audit_path)
check(context,binding,target,audit)
negative=[]
def rejects(label,ctx,row,old,raw):
    try: check(ctx,row,old,raw)
    except (ValueError,KeyError): negative.append(label)
    else: raise AssertionError('unexpected acceptance: '+label)

rejects('changed_original_audit_bytes',context,binding,target,audit+b' ')
t=copy.deepcopy(target);t['audit_sha256']='0'*64
rejects('changed_original_target_hash',context,binding,t,audit)
t=copy.deepcopy(target);t['audit_bytes']+=1
rejects('changed_original_target_byte_count',context,binding,t,audit)
c=SimpleNamespace(p={'prepared_files':{reference:'0'*64}},source_file=lambda _:audit_path)
rejects('changed_current_prepared_hash',c,binding,target,audit)
c=SimpleNamespace(p=context.p,source_file=lambda _:SimpleNamespace(read_bytes=lambda:audit+b' '))
rejects('different_current_frozen_file',c,binding,target,audit)
b=copy.deepcopy(binding);b['full_type_audit']['typed_examples']+=1
rejects('different_typed_example_count',context,b,target,audit)
t=copy.deepcopy(target);t['module']+='Other'
rejects('different_original_module',context,binding,t,audit)
b=copy.deepcopy(binding);b['audited_endpoints']=list(reversed(b['audited_endpoints']))
rejects('changed_endpoint_order',context,b,target,audit)
b=copy.deepcopy(binding);b['full_type_audit']['file']='../outside.lean.txt'
rejects('unfrozen_parent_path',context,b,target,audit)
b=copy.deepcopy(binding);b['full_type_audit']['unreviewed_extra']=True
rejects('unrecognized_binding_field',context,b,target,audit)
assert len(negative)==10

report={'schema':'p196-source-only-expanded-audit-helper-review-v1',
 'checked_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'SOURCE_AST_AND_BYTE_BINDING_CHECKS_PASSED_NO_NATIVE',
 'base_sha256':digest(base.encode()),'candidate_sha256':digest(candidate.encode()),
 'legacy_short_audit_branch_ast_identical':True,
 'all_original_stage_log_object_runtime_axiom_and_provenance_checks_ast_identical':True,
 'original_count_constants_unchanged':True,
 'fixture':{'kind':'PENDING_AUDIT_BYTES_ONLY_NOT_AN_ACCEPTANCE_ROW',
  'actual_file':str(audit_path),'bytes':len(audit),'sha256':digest(audit),
  'successful_native_acceptance_inferred':False},
 'negative_byte_binding_cases_rejected':negative,
 'native_processes':0,'accepted_object_records_created':0,
 'current_gate_or_pins_mutated':False}
(OUT/'source_delta_validation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'negative_cases':len(negative),
 'receipt_sha256':digest((OUT/'source_delta_validation.json').read_bytes())},indent=2))
