function checkBootstrap37(X,H){
 const rows=[];const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(label,a,b)=>rows.push({label,pass:canon(a)===canon(b)}),ok=(label,v)=>eq(label,!!v,true);
 for(const [k,v]of Object.entries(X.raw))eq("whole byte identity "+k,H.textPin(v),X.pins[k]);
 const i=JSON.parse(X.raw.interface),w=JSON.parse(X.raw.workflow_inverse),f=JSON.parse(X.raw.freeze),a=JSON.parse(X.raw.authority),t=JSON.parse(X.raw.template);
 const dw=X.raw.disabled_workflow,fw=X.raw.workflow,dc=X.raw.disabled_controller,fc=X.raw.controller;
 eq("interface disabled workflow",i.artifacts.workflow,X.pins.disabled_workflow);eq("interface disabled controller",i.artifacts.controller,X.pins.disabled_controller);
 eq("interface authorized freeze fields",i.root_freeze.only_five_fields,["authority.status","authority.execution_authorized","controller.PLAN_STATUS","controller.AUTHORITY_PIN","workflow.CONTROLLER_PIN"]);
 eq("whole parent workflow identity",H.textPin(w.whole_before_utf8),w.before);eq("whole disabled workflow inverse target",w.whole_after_utf8,dw);
 let s=w.whole_before_utf8;for(const r of w.regions){eq("forward region "+r.label,s.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);s=s.slice(0,r.start_utf16)+r.after+s.slice(r.start_utf16+r.before.length);}eq("workflow whole forward",s,dw);
 for(const r of [...w.regions].reverse()){eq("reverse region "+r.label,s.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);s=s.slice(0,r.start_utf16)+r.before+s.slice(r.start_utf16+r.after.length);}eq("workflow whole reverse",s,w.whole_before_utf8);
 for(const k of ["controller","authority","workflow"]){eq("freeze before "+k,f.whole_before[k],X.raw["disabled_"+k]);eq("freeze after "+k,f.whole_after[k],X.raw[k]);eq("freeze target identity "+k,f.frozen[k],X.pins[k]);}
 eq("exact five Root freeze edits",f.five_fields.length,5);
 const beforeA=JSON.parse(X.raw.disabled_authority);beforeA.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";beforeA.execution_authorized=true;eq("only two authority changes",beforeA,a);
 let c=dc;for(const r of f.five_fields.filter(x=>x.field.startsWith("controller."))){eq("unique controller freeze text "+r.field,c.split(r.before).length,2);c=c.replace(r.before,r.after);}eq("only two controller freeze changes",c,fc);
 const wr=f.five_fields.find(x=>x.field==="workflow.CONTROLLER_PIN");eq("only workflow controller-pin change",dw.replace(wr.before,wr.after),fw);
 eq("frozen explicit authority status",a.status,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("frozen explicit authorization",a.execution_authorized,true);
 for(const [label,text]of [
 ["main push","branches: [main]"],["one activation path","research/checkpoints/494839-original-guard37/ACTIVATE.json"],["attempt1 gate","if: github.run_attempt == 1"],["no cancellation","cancel-in-progress: false"],["permissions read","contents: read"],["Actions read","actions: read"],["HTTPS redirect","if not newurl.startswith(\"https://\")"],["strip redirect authorization",'nxt.remove_header("Authorization")'],["exact activation commit","ACTIVATION_PATH+\"?ref=\"+os.environ[\"GITHUB_SHA\"]"],["strict base64","validate=True"],["whole controller identity","assert identity(raw)==CONTROLLER_PIN"],["temp activation writer",'(root/"original-guard37-ACTIVATE.json").write_bytes(activation_raw)'],["temp controller writer",'(root/"original-guard37-controller.py").write_bytes(raw)'],["same temp execution",'python3 "$RUNNER_TEMP/original-guard37-controller.py"'],["always export","if: always()"],["exact evidence folder","p196-original-guard37-"],["missing artifacts error","if-no-files-found: error"]])ok(label,fw.includes(text));
 const block=s=>s.slice(s.indexOf("def activation_guard():"),s.indexOf("\ndef select_path(",s.indexOf("def activation_guard():")));
 eq("whole inherited activation guard",block(fc),block(X.raw.parent_controller).replaceAll("guard36","guard37"));
 for(const [label,text]of [["canonical controller path",'CHECKPOINT_ROOT+"/CONTROLLER.py"'],["sole activation parent",'[p["sha"] for p in commit["parents"]]==[stage]'],["sole activation file",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],["original run number",'run["run_number"]==a["workflow_run_number"]==1'],["manifest stage pin",'(CHECKPOINT_ROOT+"/MANIFEST.json",MANIFEST_PIN)'],["workflow stage pin",'(WORKFLOW_PATH,activation["workflow"])'],["temp activation reader",'"original-guard37-ACTIVATE.json"']])ok(label,fc.includes(text));
 eq("inert template",t.status,"DISABLED_TEMPLATE_NOT_ACTIVATION");eq("template stage absent",t.stage_commit,null);eq("template retry disabled",t.automatic_retry_allowed,false);
 for(const k of ["controller","authority","workflow"])eq("template remains disabled "+k,t[k],X.pins["disabled_"+k]);
 eq("manifest unchanged",f.unchanged.manifest,X.pins.manifest);eq("selection unchanged",f.unchanged.selection,X.pins.selection);
 return {schema:"P196_GUARD37_BOUNDED_BOOTSTRAP_INDEPENDENT_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{native:0,helper:0,source:0,endpoints:0,refs:0}};
}
