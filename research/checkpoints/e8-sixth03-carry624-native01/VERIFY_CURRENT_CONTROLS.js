function verifyCurrentNative(){const q="pg_sixth03_carry624_native01_",G=eval(load("RootGitObjectIntegrityUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource")),cfg=load(q+"config"),checks=[];
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});}
function inv(label,base,current,der){let t=base.text;for(const[gidx,g]of der.groups.entries()){let got=[],at=0;while((at=t.indexOf(g.from,at))>=0){got.push(at);at+=g.from.length;}check(label+" group "+gidx+" exact positions",eq(got,g.positions_utf16),{label:g.label,count:got.length});for(const p of got.slice().reverse())t=t.slice(0,p)+g.to+t.slice(p+g.from.length);check(label+" group "+gidx+" intermediate identity",eq(G.textPin(t),g.after),g.after);}check(label+" whole forward exact",t===current.text,current.pin);for(const g of der.groups.slice().reverse())for(const at of g.positions_utf16.slice().reverse()){const p=at+g.positions_utf16.filter(a=>a<at).length*(g.to.length-g.from.length);check(label+" reverse literal "+g.label+"@"+p,t.slice(p,p+g.to.length)===g.to,null);t=t.slice(0,p)+g.from+t.slice(p+g.to.length);}check(label+" whole inverse exact",t===base.text,base.pin);}
for(const[label,old,now,der]of[["wrapper","executed_wrapper","current_wrapper","wrapper_derivation"],["packer","packer","current_packer","packer_derivation"],["diagnostic","diagnostic","current_diagnostic","diagnostic_derivation"],["assembler","crop_assembler","current_assembler","assembler_derivation"],["transport","historical_restore","current_output_transport","transport_derivation"]])inv(label,load(q+old),load(q+now),load(q+der));
const plan=load(q+"current_outer")||{json:load(q+"outer_draft"),text:JSON.stringify(load(q+"outer_draft"),null,2)+"\n"},wf=load(q+"current_workflow")||load(q+"workflow_draft"),wd=load(q+"workflow_derivation")||load(q+"workflow_draft");
inv("workflow",load(q+"executed_workflow"),wf,wd);
for(const x of load(q+"function_api")){
 const sources={wrapper:["executed_wrapper","current_wrapper"],packer:["packer","current_packer"],assembler:["crop_assembler","current_assembler"],restore:["historical_restore","current_output_transport"],diagnostic:["diagnostic","current_diagnostic"]}[x.file];
 for(const[which,index]of[["baseline",0],["current",1]]){const a=x[which];check(x.file+"."+x.name+" "+which+" complete span",load(q+sources[index]).text.slice(a.start_utf16,a.end_utf16)===a.text&&eq(G.textPin(a.text),a.pin),a.pin);}
 check(x.file+"."+x.name+" unchanged flag",x.unchanged===(x.baseline.text===x.current.text),x.unchanged);
}
const p=plan.json,old=load(q+"executed_outer").json,fp=load(q+"frozen_plan").json,src=load(q+"source"),f=load(q+"freeze").json;
check("outer limits wholly unchanged",eq(p.limits,old.limits),p.limits);
check("runtime artifact wholly unchanged",eq(p.runtime_artifact,old.runtime_artifact),p.runtime_artifact);
for(const k of ["base_content_transport","download","installer","parts_reconstruction"])check("inherited helper descriptor "+k,eq(p.helpers[k],old.helpers[k]),p.helpers[k]);
for(const k of ["archive","manifest_sha256","parts_manifest","inventory"])check("base transport descriptor "+k,eq(p.intake_transport[k],old.intake_transport[k]),p.intake_transport[k]);
for(const k of ["base_commit","checker_sha256","checker_source_commit","compiler_sha256","controller_sha256","utility_sha256"])check("proof runtime identity "+k,eq(p.proof[k],old.proof[k]),p.proof[k]);
check("one target one endpoint",p.proof.target_count===1&&p.proof.endpoint_count===1&&eq(p.proof.endpoint_counts,[1])&&eq(p.proof.target_order,fp.target_order),p.proof.target_order);
check("native source exact local tuple",p.proof.source_commit===f.source_commit&&p.proof.source_tree===f.source_tree,{commit:f.source_commit,tree:f.source_tree});
check("native proof plan exact original",p.proof.plan_path===f.source_plan.path&&p.proof.plan_bytes===f.source_plan.bytes&&p.proof.plan_sha256===f.source_plan.sha256,f.source_plan);
check("actual c6b42 input validator required",p.proof.intake_sha256===load(q+"input_validator").pin.sha256&&fp.intake_sha256===p.proof.intake_sha256,load(q+"input_validator").pin);
check("matching7616 transport",p.helpers.content_transport.sha256===load(q+"current_output_transport").pin.sha256&&load(q+"current_output_transport").text.includes(load(q+"input_validator").pin.sha256),p.helpers.content_transport);
check("current packer current validator constant",load(q+"current_packer").text.includes('RESULT_INTAKE = "'+p.proof.intake_sha256+'"'),load(q+"current_packer").pin);
check("current input plan status exact",load(q+"current_wrapper").text.includes('"'+load(q+"current_input_plan").json.status+'"'),load(q+"current_input_plan").json.status);
check("exact same native prefix in gate package display",load(q+"current_wrapper").text.split("e8-native-fixed-carry624-").length-1===2&&load(q+"current_diagnostic").text.split("e8-native-fixed-carry624-").length-1===1,p.scope.native_prefix);
check("no accepted target scheduled",p.proof.target_order.every(n=>!Object.hasOwn(load(q+"current_map").json,n)),p.proof.target_order);
const timeouts=t=>[...t.matchAll(/timeout-minutes: (\d+)/g)].map(x=>Number(x[1]));
check("all workflow timeouts wholly unchanged",eq(timeouts(wf.text),timeouts(load(q+"executed_workflow").text)),timeouts(wf.text));
check("360min job359min step cap",timeouts(wf.text)[0]===360&&timeouts(wf.text).slice(1).reduce((a,b)=>a+b,0)===359,timeouts(wf.text));
for(const s of ["permissions:\n  contents: read\n  actions: read","cancel-in-progress: false","persist-credentials: false","sparse-checkout-cone-mode: false","PYTHONOPTIMIZE: '0'","LEAN_NUM_THREADS: '1'","proof_action_cpu_seconds","native_attempt_is_fresh"]){const a=s.includes(":")?wf.text.includes(s):JSON.stringify(p).includes(s);check("fixed guard "+s,a,s);}
check("first attempt environment guard",load(q+"current_wrapper").text.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&wf.text.includes("os.environ['GITHUB_RUN_ATTEMPT']=='1'"),true);
check("only current branch/workflow/control selector",wf.text.includes(cfg.branch)&&wf.text.includes(cfg.workflow_path)&&wf.text.includes(cfg.control_dir+"/**"),cfg);
check("workflow wrapper hash and bytes",wf.text.includes("'"+load(q+"current_wrapper").pin.sha256+"'")&&wf.text.includes("plan['wrapper']['bytes']=="+load(q+"current_wrapper").pin.bytes),load(q+"current_wrapper").pin);
check("workflow packer hash/bytes",wf.text.includes("'"+load(q+"current_packer").pin.sha256+"'")&&wf.text.includes("plan['helpers']['packer']['bytes']=="+load(q+"current_packer").pin.bytes),load(q+"current_packer").pin);
check("workflow outer plan hash exact",wf.text.includes(G.textPin(plan.text).sha256),G.textPin(plan.text));
const sparse=[...wf.text.matchAll(/^            \/(.+)$/gm)].map(x=>x[1]);check("98 unique sparse leaves",sparse.length===98&&new Set(sparse).size===98,sparse.length);
check("all runtime consumers exactly selected",eq(sparse.slice().sort(),load(q+"runtime_inventory").map(x=>x.path).sort()),sparse.length);
check("correct exact AfterTail623 prefix everywhere",!wf.text.includes("EightCarry08AfterCarry624Intake01")&&!load(q+"current_assembler").text.includes("EightCarry08AfterCarry624Intake01"),true);
check("source helpers untouched",p.scope.source_helper_invocations_by_author===0&&p.scope.compiler_invocations_by_author===0&&p.scope.checker_invocations_by_author===0,true);
return{schema:"e8-sixth03-native01-static-controls-checks-v1",checks:[...load(q+"source_static_checks"),...checks],check_count:load(q+"source_static_checks").length+checks.length,failures:checks.filter(x=>!x.pass),runtime_executed:false};}
