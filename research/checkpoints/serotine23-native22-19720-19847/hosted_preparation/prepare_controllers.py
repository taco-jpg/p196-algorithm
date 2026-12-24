#!/usr/bin/env python3
"""Derive separately reviewed hosted drivers with explicit exact deltas."""
import ast,hashlib,json
from common import *
def main():
 wrapper=(COMPLETE/'run_gate.py').read_text();controller=(BASE/'grouped/run_gate.py').read_text()
 assert hashlib.sha256(wrapper.encode()).hexdigest()==WRAPPER_SHA
 assert hashlib.sha256(controller.encode()).hexdigest()==CONTROLLER_SHA
 out=CONTROL/'controllers';out.mkdir(exist_ok=True);history=CONTROL/'history';history.mkdir(exist_ok=True)
 for name,raw in [('original_local_wrapper.py.txt',wrapper),('original_grouped_controller.py.txt',controller)]:
  p=history/name
  if p.exists():assert p.read_text()==raw
  else:p.write_text(raw)
 deltas=[]
 def replace(text,old,new,label):
  assert text.count(old)==1,(label,text.count(old));deltas.append({'label':label,'before':old,'after':new});return text.replace(old,new)
 marker='\ndef main():\n';assert controller.count(marker)==1
 hosted_controller=replace(controller.split(marker)[0],"'native_slot':permit,","'hosted_execution':permit,",'Execution evidence field')
 hosted_controller+="\nif __name__ == '__main__':\n    raise RuntimeError('Import-only hosted helper; fixed pipeline owns both targets')\n"
 cpath=out/'grouped_controller_hosted.py.txt';cpath.write_text(hosted_controller)
 hosted=replace(wrapper,'Requires accepted group113 and a native slot after012.','Requires actual accepted hosted group113 and genuine Actions identity.','Hosted coordination contract')
 hosted=replace(hosted,"CONTROLLER = GROUP / 'run_gate.py'","CONTROLLER = GROUP / 'run_gate_hosted.py'",'Separate hosted helper path')
 hosted=replace(hosted,"CONTROLLER_SHA = '"+CONTROLLER_SHA+"'","CONTROLLER_SHA = '"+sha(cpath)+"'",'Hosted helper pin')
 hosted=replace(hosted,"parser.add_argument('--permit-file', type=Path)","parser.add_argument('--execution-file', type=Path, required=True)",'Actions identity input')
 old="    mandatory = {str(Path(__file__).resolve()), str(CONTROLLER), str(ROOT / 'generation.json'),"
 new="""    hosted_control = ROOT / 'hosted_preparation'
    sys.path.insert(0, str(hosted_control))
    from hosted_identity import validate_identity, verify_hosted_inputs
    for pin in verify_hosted_inputs():
        watch(pin)
    mandatory = {str(ROOT / 'run_gate.py'), str(GROUP / 'run_gate.py'), str(ROOT / 'generation.json'),"""
 hosted=replace(hosted,old,new,'Original freeze retained plus hosted guards')
 start="    assert args.permit_file, 'A later active native-slot receipt is required'\n";end='    initial_permit = permit_now()\n'
 before=hosted[hosted.index(start):hosted.index(end)+len(end)]
 after="    def permit_now():\n        return validate_identity(args.execution_file, MODULE)\n    initial_permit = permit_now()\n"
 hosted=replace(hosted,before,after,'Actual Actions identity replaces shared lease validation')
 hosted=replace(hosted,"assert permit['taskId'] == initial_permit['taskId'], 'Native slot changed during this run'","assert permit == initial_permit, 'Hosted execution identity changed during this run'",'Stable actual Actions identity')
 hosted=hosted.replace("ROOT / 'preflight.json'","ROOT / 'hosted_preflight.json'")
 hosted=replace(hosted,"'requires_later_slot_after': 12","'requires_actual_hosted_execution': True",'Hosted preflight boundary')
 hosted=replace(hosted,"'scope': 'Reserved gate012 remains the separate113-action prerequisite. CompleteInterface needs its accepted object and a later slot.'","'scope': 'The first hosted group336 target must produce actual three-stage acceptance before CompleteInterface.'",'Actual ordered dependency boundary')
 hosted=replace(hosted,"'kind': 'complete_interface', 'saved_ids': row['saved_ids'],","'kind': 'complete_interface', 'saved_ids': row['saved_ids'],\n        'execution_backend': 'github_actions_isolated', 'hosted_execution': initial_permit,",'Accepted packet Actions provenance')
 ast.parse(hosted);ast.parse(hosted_controller)
 hpath=out/'complete_interface_hosted.py.txt';hpath.write_text(hosted)
 save(CONTROL/'controller_delta.json',{'schema':'p196-root23-hosted-controller-delta-v1','verification':'SOURCE_ONLY_NO_NATIVE','original_wrapper_sha256':WRAPPER_SHA,'original_controller_sha256':CONTROLLER_SHA,'derived_wrapper':info(hpath),'derived_controller':info(cpath),'deltas':deltas,'extra_changes':['Hosted preflight filename is separate','Generic helper main replaced with import-only rejection'],'strict_compile_replay_audit_helpers':'Unchanged except native_slot evidence key renamed hosted_execution','target_source_sha256':SOURCE_SHA,'group_source_sha256':LOCAL_SHA,'new_native_invocations':0})
 print(json.dumps({'hosted_wrapper_sha256':sha(hpath),'hosted_controller_sha256':sha(cpath),'status':'DERIVED_SOURCE_ONLY'}))
if __name__=='__main__':main()
