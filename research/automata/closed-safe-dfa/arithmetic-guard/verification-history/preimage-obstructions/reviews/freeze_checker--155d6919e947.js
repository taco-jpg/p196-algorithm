function guard12Freeze(c,H,split){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=H.equal,iv=JSON.parse(c.freeze_inverse.raw),it=JSON.parse(c.interface.raw);
 for(const k of ["frozen_authority","frozen_controller","frozen_workflow","freeze_inverse"])ck("pin."+k,eq(H.textPin(c[k].raw),c[k].pin));
 ck("inverse.interface",eq(iv.interface,c.interface.pin));ck("inverse.five",iv.changes.length===5&&it.root_freeze.exact_assignment_count===5);
 for(const item of iv.subjects){const before=c[item.role],after=c["frozen_"+item.role];ck("inverse."+item.role+".before",item.before.text===before.raw&&eq(item.before.pin,before.pin));ck("inverse."+item.role+".after",item.after.text===after.raw&&eq(item.after.pin,after.pin));}
 const a=JSON.parse(c.authority.raw),fa=JSON.parse(c.frozen_authority.raw),expected=JSON.parse(c.authority.raw);
 expected.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expected.execution_authorized=true;ck("authority.only_two_fields",eq(expected,fa));
 const replaceOnce=(raw,before,after,label)=>{ck(label+".unique",raw.split(before).length===2);return raw.replace(before,after);};
 let ar=c.authority.raw;ar=replaceOnce(ar,'"status": "DISABLED_PENDING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',"authority.status");ar=replaceOnce(ar,'"execution_authorized": false','"execution_authorized": true',"authority.authorized");ck("authority.whole_forward",ar===c.frozen_authority.raw);
 let back=c.frozen_authority.raw;back=back.replace('"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','"status": "DISABLED_PENDING_ROOT_FREEZE"').replace('"execution_authorized": true','"execution_authorized": false');ck("authority.whole_reverse",back===c.authority.raw);
 let cr=c.controller.raw;cr=replaceOnce(cr,'PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',"controller.status");
 cr=replaceOnce(cr,"AUTHORITY_PIN="+JSON.stringify(c.authority.pin),"AUTHORITY_PIN="+JSON.stringify(c.frozen_authority.pin),"controller.authority");ck("controller.whole_forward",cr===c.frozen_controller.raw);
 back=c.frozen_controller.raw.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"').replace("AUTHORITY_PIN="+JSON.stringify(c.frozen_authority.pin),"AUTHORITY_PIN="+JSON.stringify(c.authority.pin));ck("controller.whole_reverse",back===c.controller.raw);
 let wr=replaceOnce(c.workflow.raw,"CONTROLLER_PIN="+JSON.stringify(c.controller.pin),"CONTROLLER_PIN="+JSON.stringify(c.frozen_controller.pin),"workflow.controller");ck("workflow.whole_forward",wr===c.frozen_workflow.raw);
 back=c.frozen_workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(c.frozen_controller.pin),"CONTROLLER_PIN="+JSON.stringify(c.controller.pin));ck("workflow.whole_reverse",back===c.workflow.raw);
 const bp=split(c.controller.raw),fp=split(c.frozen_controller.raw);ck("functions.all34",Object.keys(bp).length===34&&Object.keys(fp).length===34);for(const n of Object.keys(bp))ck("function."+n,bp[n]===fp[n]);
 const expectedChanges=[
  {artifact:"authority",path:["status"],before:a.status,after:expected.status},
  {artifact:"authority",path:["execution_authorized"],before:false,after:true},
  {artifact:"controller",assignment:"PLAN_STATUS",before:a.status,after:expected.status},
  {artifact:"controller",assignment:"AUTHORITY_PIN",before:c.authority.pin,after:c.frozen_authority.pin},
  {artifact:"workflow",assignment:"CONTROLLER_PIN",before:c.controller.pin,after:c.frozen_controller.pin}];
 ck("changes.exact",eq(iv.changes,expectedChanges));
 ck("manifest.unchanged",eq(fa.manifest,c.manifest.pin)&&c.frozen_controller.raw.includes("MANIFEST_PIN="+JSON.stringify(c.manifest.pin)));
 ck("selection.unchanged",eq(fa.selection,c.selection.pin));
 ck("scope.six",fa.counts.new_guard_sources===6&&fa.counts.new_guard_ordered_axioms===29&&fa.counts.new_public_types===36&&fa.prior_fresh_objects_copied===37);
 ck("workflow.path",c.frozen_workflow.raw.includes(it.activation_path)&&c.frozen_workflow.raw.includes('original-guard12-controller.py'));
 ck("workflow.guard",c.frozen_workflow.raw.includes('assert activation["controller"]==CONTROLLER_PIN')&&c.frozen_workflow.raw.includes('assert identity(raw)==CONTROLLER_PIN'));
 ck("workflow.safe_redirect",c.frozen_workflow.raw.includes('nxt.remove_header("Authorization")')&&c.frozen_workflow.raw.includes('if not newurl.startswith("https://"):'));
 ck("workflow.no_checkout",!c.frozen_workflow.raw.includes("actions/checkout"));
 return {schema:"P196_GUARD12_FIVE_FIELD_ROOT_FREEZE_INDEPENDENT_CHECKS_V1",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass),controller_execution:0};
}
