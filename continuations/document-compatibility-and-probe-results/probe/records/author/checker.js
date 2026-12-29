function review(I,H){
 const checks=[];function ck(name,v){checks.push({name,pass:!!v});}
 function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
 function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
 function pin(raw,p){return eq(H.pin(raw),p);}
 function apply(raw,stages){for(const s of stages){let at=0;while(at<=raw.length&&H.utf8(raw.slice(0,at)).length<s.offset_utf8)at++;if(H.utf8(raw.slice(0,at)).length!==s.offset_utf8||raw.slice(at,at+s.before.length)!==s.before)throw Error("exact span mismatch");raw=raw.slice(0,at)+s.after+raw.slice(at+s.before.length);}return raw;}
 const b=I.before,a=I.after,old="maintenance/subject-migration-infrastructure-probe301",next=old+"-r1";
 ck("seven complete pairs",I.pairs.length===7);
 for(const p of I.pairs){ck(p.role+" whole before",pin(p.before.complete_utf8,p.before.identity));ck(p.role+" whole after",pin(p.after.complete_utf8,p.after.identity));ck(p.role+" forward",apply(p.before.complete_utf8,p.forward.stages)===p.after.complete_utf8);ck(p.role+" inverse",apply(p.after.complete_utf8,p.inverse.stages)===p.before.complete_utf8);ck(p.role+" current selection",p.after.complete_utf8===a[p.role].raw&&eq(p.after.identity,a[p.role].pin));}
 for(const k of ["runner","publisher"]){ck(k+" only branch constant",b[k].raw.replace('BRANCH = "'+old+'"','BRANCH = "'+next+'"')===a[k].raw);ck(k+" single BRANCH declaration",(a[k].raw.match(/^BRANCH = /gm)||[]).length===1);}
 const m=JSON.parse(a.manifest.raw),mb=JSON.parse(b.manifest.raw),t=JSON.parse(a.templates.raw),tb=JSON.parse(b.templates.raw),c=JSON.parse(a.contract.raw),cb=JSON.parse(b.contract.raw),q=JSON.parse(a.recipe.raw),qb=JSON.parse(b.recipe.raw);
 ck("manifest exact branch",m.branch===next);ck("manifest parent",m.controller_parent==="1f1939907a2da3fd91bcda1b6eea56559753484d");
 for(const key of Object.keys(mb).filter(x=>!["branch","runner","publisher"].includes(x)))ck("manifest unchanged "+key,eq(m[key],mb[key]));
 for(const k of ["runner","publisher"])ck("manifest "+k+" pin",eq(m[k],a[k].pin));
 ck("subject bundle exact",eq(m.subjects,I.subjects.identity)&&pin(I.subjects.complete_utf8,I.subjects.identity));
 const subjects=JSON.parse(I.subjects.complete_utf8);ck("all32 source bodies",subjects.files.length===32);
 for(const r of subjects.files){ck("unchanged subject "+r.path,pin(r.complete_utf8,r.identity));ck("manifest subject "+r.path,m.subject_files.some(x=>x.path===r.path&&eq(x.identity,r.identity)&&x.mode===r.mode));}
 const steps=raw=>raw.split(/^      - name: /m).slice(1).map(s=>({id:(s.match(/^        id: (.+)$/m)||[])[1],body:s}));
 const oldSteps=steps(b.workflow.raw),newSteps=steps(a.workflow.raw);
 ck("same five step IDs",eq(oldSteps.map(s=>s.id),newSteps.map(s=>s.id))&&newSteps.length===5);
 const jobEnv=a.workflow.raw.slice(a.workflow.raw.indexOf("    env:\n"),a.workflow.raw.indexOf("    steps:\n"));
 ck("no runner expression at job env",!jobEnv.includes("runner.")&&!jobEnv.includes("P196_RUN_ROOT"));
 ck("old defect retained",b.workflow.raw.slice(b.workflow.raw.indexOf("    env:\n"),b.workflow.raw.indexOf("    steps:\n")).includes("P196_RUN_ROOT: ${{ runner.temp }}"));
 const envLine="          P196_RUN_ROOT: ${{ runner.temp }}/p196-infrastructure-probe-${{ github.run_id }}-1";
 ck("exact three step environment declarations",a.workflow.raw.split(envLine).length-1===3);
 for(const id of ["authorize","execute","publish"]){const step=newSteps.find(x=>x.id===id);ck(id+" step-specific RUN_ROOT",step&&step.body.includes("        env:\n"+envLine+"\n"));}
 for(let i=0;i<oldSteps.length;i++){const left=oldSteps[i].body.split("        run: |\n"),right=newSteps[i].body.split("        run: |\n");ck(oldSteps[i].id+" literal shell or action",left.length===right.length&&(left.length===1?oldSteps[i].body===newSteps[i].body:left[1]===right[1]));}
 ck("token only publisher",newSteps.filter(x=>x.body.includes("P196_GIT_TOKEN")).map(x=>x.id).join()==="publish");
 ck("first-create event preserved",a.workflow.raw.includes("on:\n  push:\n    branches: ["+next+"]"));
 ck("distinct concurrency",a.workflow.raw.includes("  group: subject-migration-infrastructure-probe301-r1\n"));
 for(const [env,k] of [["P196_MANIFEST_PIN","manifest"],["P196_RUNNER_PIN","runner"],["P196_PUBLISHER_PIN","publisher"]])ck("workflow exact "+env,a.workflow.raw.includes("      "+env+": '"+JSON.stringify(canon(a[k].pin))+"'\n"));
 for(const token of ["__ROOT_SOURCE_PIN_JSON__","__ROOT_INPUT_PIN_JSON__","__ROOT_AUTHORITY_PIN_JSON__"])ck("exact rendering token "+token,a.workflow.raw.split(token).length===2);
 for(const [path,v]of Object.entries(t.templates)){ck("template current manifest "+path,eq(v.manifest,a.manifest.pin));if(path!=="control/Root-SOURCE.json")ck("template branch "+path,v.branch===next);}
 ck("template workflow",eq(t.templates["control/Root-SOURCE.json"].workflow_template,a.workflow.pin));
 ck("template fresh controls null",t.templates["control/Root-SOURCE.json"].source_packet===null&&t.templates["control/Root-SOURCE.json"].independent_review===null&&t.templates["control/Root-INPUT.json"].source_control===null&&t.templates["control/Root-AUTHORITY.json"].source_control===null&&t.templates["control/Root-AUTHORITY.json"].input_control===null&&t.templates["control/Root-AUTHORITY.json"].issued_at===null&&t.templates["control/Root-AUTHORITY.json"].expires_at===null);
 ck("template actuals null",t.actual_controller===null&&t.actual_tree===null&&t.activation===null);
 for(const key of ["scope","exact_subject_domain","authority","materialization","phases","execution","output_contract","unchanged_acceptance_scope","forbidden","pending"])ck("contract unchanged "+key,eq(c[key],cb[key]));
 for(const [key,k]of [["selected_manifest","manifest"],["runner","runner"],["publisher","publisher"],["workflow_template","workflow"]])ck("contract selected "+key,eq(c[key],a[k].pin));
 ck("contract branch only",eq({...c.controller,branch:cb.controller.branch},cb.controller)&&c.controller.branch===next);
 for(const [key,k]of [["manifest","manifest"],["runtime_contract","contract"],["control_templates","templates"],["runner","runner"],["publisher","publisher"],["workflow_template","workflow"]])ck("recipe dependency "+key,eq(q.dependencies[key],a[k].pin));
 for(const [path,k]of [["control/run.py","runner"],["control/publish.py","publisher"],["control/manifest.json","manifest"]])ck("recipe layout "+path,eq(q.layout.find(x=>x.path===path).identity,a[k].pin));
 ck("recipe unchanged input layout",eq(q.layout.find(x=>x.path==="control/subjects.json"),qb.layout.find(x=>x.path==="control/subjects.json")));
 ck("recipe current first-create only",q.steps[5].action===qb.steps[5].action.replace(old,next));
 for(let i=0;i<q.steps.length;i++)if(i!==5)ck("recipe unchanged step "+(i+1),eq(q.steps[i],qb.steps[i]));
 ck("recipe actuals null",Object.values(q.unresolved).every(v=>v===null));
 ck("recipe argv unchanged",eq(q.actual_command_lines,qb.actual_command_lines));
 ck("actual failed workflow whole",pin(I.failed_workflow.raw,I.failed_workflow.pin));
 let inverse=I.failed_workflow.raw;for(const [name,token]of [["P196_SOURCE_PIN","__ROOT_SOURCE_PIN_JSON__"],["P196_INPUT_PIN","__ROOT_INPUT_PIN_JSON__"],["P196_AUTHORITY_PIN","__ROOT_AUTHORITY_PIN_JSON__"]]){const re=new RegExp("^      "+name+": '([^']+)'$","m"),match=inverse.match(re);if(!match)throw Error("failed workflow render token");inverse=inverse.replace(match[0],"      "+name+": '"+token+"'");}
 ck("failed actual full render inverse",inverse===b.workflow.raw);
 ck("failed run exact",I.failed_run.id===52458959055&&I.failed_run.run_attempt===1&&I.failed_run.head_sha==="d815dbd4098d95065a4a54397ec92548745fd027"&&I.failed_run.head_branch===old&&I.failed_run.event==="push"&&I.failed_run.status==="completed"&&I.failed_run.conclusion==="failure");
 ck("no observed jobs",Array.isArray(I.failed_jobs)&&I.failed_jobs.length===0);
 ck("no annotation invented",I.failure_qualification.provider_validation_annotation===null&&I.failure_qualification.sole_cause_established===false&&I.failure_qualification.Python_execution_claimed===false);
 return {schema:"p196.infrastructure-probe.r1.static-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),total:checks.length,actual_Python:null,actual_Actions_validation:null};
}