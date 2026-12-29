#!/usr/bin/env python3
"""One disabled R4 construction; exact inverse, no controller import or execution."""
import ast, hashlib, json
from pathlib import Path
R=Path(__file__).resolve().parent
OLD=R.parent/'continuation-checker-audit-r3-prepared-386'
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def main():
    assert not (R/'CONTROLLER.py').exists(),'construction already frozen'
    old=(OLD/'CONTROLLER.py').read_text(); oldplan=(OLD/'PLAN.json').read_text()
    assert pin(old.encode())['git_blob']=='99b644d6d36a89b5a67ed0f8a3b29c3ea1cebec4'
    assert pin(oldplan.encode())['git_blob']=='a411640de0029d3a81e60e90e800ad43dbfee989'
    s=old; edits=[]
    def edit(before,after,label):
        nonlocal s
        assert s.count(before)==1,(label,s.count(before))
        s=s.replace(before,after,1); edits.append(dict(label=label,before=before,after=after))
    edit('NS=1000000000\n','NS=1000000000\nSTOP_REQUESTED=None\n','recorded stop state')
    a=s.index('def managed_interrupt('); b=s.index('def audit_gate(',a)
    edit(s[a:b],(R/'NEW_SUPERVISION.py.txt').read_text(),'non-raising signal, bounded waits, retained-PGID cleanup')
    edit('def run(activation_path):\n','def run(activation_path):\n    global STOP_REQUESTED\n    STOP_REQUESTED=None\n','reset once before handler installation')
    a=s.index('        proc=None;code=None;error=None;timed=False;active=0;clean=0;clean_attempted=False;')
    b=s.index('        used+=active;clean_total+=clean',a)
    edit(s[a:b],(R/'NEW_STAGE_SUPERVISION.py.txt').read_text(),'unconditional stage-finally cleanup and bounded stop observation')
    edit('    for stage in plan["stages"]:\n','    for stage in plan["stages"]:\n        if STOP_REQUESTED is not None:\n            result["status"]="INTERRUPTED_BEFORE_NEXT_STAGE";break\n','stop before another stage')
    edit('        event.update({"end":utc(),','        if STOP_REQUESTED is not None and "CONTROLLER_STOP_REQUEST" not in violations:\n            violations.append("CONTROLLER_STOP_REQUEST")\n        event.update({"end":utc(),','retain stops arriving during post-exit accounting')
    edit('    if len(result["stages"])==2 and all(x["status"]=="PASS" for x in result["stages"]):result["status"]="CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT"',
         '    if STOP_REQUESTED is not None:result["status"]="INTERRUPTED_STOP_REQUEST"\n    elif len(result["stages"])==2 and all(x["status"]=="PASS" for x in result["stages"]):result["status"]="CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT"\n    result["stop_request_signal"]=STOP_REQUESTED',
         'no accepted continuation after an observed stop')
    a=s.index('    for stage in plan["stages"]:',s.index('def run('))
    b=s.index('    print(json.dumps({"status":result["status"],"result":pin(ROOT/"RESULT.json")})',a)
    oldblock=s[a:b]
    wrapped='    handlers={sig:signal.getsignal(sig) for sig in (signal.SIGINT,signal.SIGTERM)}\n    try:\n        for sig in handlers:signal.signal(sig,managed_interrupt)\n'+''.join('    '+line if line.strip() else line for line in oldblock.splitlines(keepends=True))
    wrapped+='    finally:\n        restore_errors=[]\n        for sig,old_handler in handlers.items():\n            try:signal.signal(sig,old_handler)\n            except BaseException as exc:restore_errors.append(repr(exc))\n        if restore_errors:\n            result["status"]="FAILED_SIGNAL_HANDLER_RESTORE"\n            result["handler_restore_errors"]=restore_errors\n            durable(ROOT/"RESULT.json",result)\n'
    edit(oldblock,wrapped,'handlers remain non-raising through final durable accounting')
    restored=s
    for e in reversed(edits):
        assert restored.count(e['after'])==1,e['label']
        restored=restored.replace(e['after'],e['before'],1)
    assert restored==old,'complete inverse'
    ast.parse(s)
    p=json.loads(oldplan); plan_old=json.loads(oldplan)
    p['controller']={'path':str(R/'CONTROLLER.py'),**pin(s.encode())}
    p['repair_history']=[*p.get('repair_history',[]),dict(revision='R4',parent_controller=pin(old.encode()),parent_plan=pin(oldplan.encode()),finding='e34087bca6524055305f76da37b4c1ec2333a02c',peer_complete='39fc7982ceb5c0980b49fc93d3d3c82c6142ba7f',scope='record-only signals, at-most50ms supervision waits, unconditional retained-PGID cleanup, handlers through accounting',native=0)]
    p['managed_signal_policy']='SIGINT/SIGTERM record one stop request without raising. Check before launch and during at-most50ms waits. Preserve request through unconditional cleanup and durable accounting. Restore original handlers after final accounting; no real signal test or activation in construction.'
    rawplan=json.dumps(p,indent=2,ensure_ascii=False)+'\n'
    expected=dict(plan_old);expected['controller']=p['controller'];expected['repair_history']=p['repair_history'];expected['managed_signal_policy']=p['managed_signal_policy']
    assert expected==p
    for key in ['ledger','stages','selected','runtime','fixtures','input','history','resources','additional_budget_ns','source_compile_allowed','provider_compile_or_replay_allowed','execution_enabled']:
        assert p[key]==plan_old[key],key
    hist=R/'history';hist.mkdir(exist_ok=True)
    (hist/'CONTROLLER.R3.py').write_text(old);(hist/'PLAN.R3.json').write_text(oldplan)
    input_data=dict(schema='direct386-MLow-R4-build-input-v1',parent_controller=dict(identity=pin(old.encode()),body=old),parent_plan=dict(identity=pin(oldplan.encode()),body=oldplan),supervision=(R/'NEW_SUPERVISION.py.txt').read_text(),stage_supervision=(R/'NEW_STAGE_SUPERVISION.py.txt').read_text(),finding='e34087bca6524055305f76da37b4c1ec2333a02c',peer_complete='39fc7982ceb5c0980b49fc93d3d3c82c6142ba7f',peer_binding='8dc5a8ba4ea2f5533f1cc6dfda26baad99383269',old78_and28_replayed=False)
    (R/'BUILD_INPUT.json').write_text(json.dumps(input_data,indent=2,ensure_ascii=False)+'\n')
    (R/'CONTROLLER.py').write_text(s);(R/'PLAN.json').write_text(rawplan);(R/'logs').mkdir(exist_ok=True)
    ledger=dict(schema='direct386-MLow-R4-exact-inverse-v1',parent_controller=pin(old.encode()),selected_controller=pin(s.encode()),parent_plan=pin(oldplan.encode()),selected_plan=pin(rawplan.encode()),operations=edits,whole_inverse=True,plan_changed_keys=['controller','repair_history','managed_signal_policy'],source_audit_object_ledger_unchanged=True)
    (R/'EXACT_CHANGE_LEDGER.json').write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
    report=dict(schema='direct386-MLow-R4-construction-v1',status='DISABLED_PENDING_FOCUSED_INDEPENDENT_REVIEW_ALLOCATION_ACTIVATION',source=pin(s.encode()),plan=pin(rawplan.encode()),edit_count=len(edits),complete_inverse=True,ast_parse=True,controller_imports=0,controller_prepare_calls=0,controller_run_calls=0,native_calls=0,old_comparison_replays=0)
    (R/'BUILD_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
if __name__=='__main__':main()
