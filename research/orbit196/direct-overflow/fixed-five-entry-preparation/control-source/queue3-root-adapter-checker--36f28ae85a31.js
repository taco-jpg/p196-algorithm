return function review(I,H){
 const checks=[],ck=(name,b)=>checks.push({name,pass:!!b}),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),B=I.author.base,F=I.frozen,C=JSON.parse(F.config.body),G=JSON.parse(F.guard.body),S=JSON.parse(F.selection.body),M=JSON.parse(F.input_map.body),P=JSON.parse(I.author.metadata.provider_plan.body);
 const order=["d763f5fc1b6482235e14553f21e68b75fb62ddab","e2d2c53fad7ac81f1690fe213d918a6cb264dd76","41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0","c29fcf45f47990a4db0651b446ef437cec6319c7","00210b496b9558d6cdaabf160ea7ea06b955fde5"];
 ck("exact five fresh source order",eq(S.targets.map(x=>x.source.git_blob),order));
 ck("no target source was consumed",order.every(s=>!G.consumed_source_ids.includes(s)));
 ck("all original queue2 sources stay consumed",["ffb9d481a4a38ec010b4ca9f1a6ea017118062f0","46a77e061a42c14181f8bfd274cd1867e0cb42eb","a060844dafb2edd2fb85ed079c0d6a38896c7f85","a438961c93d4b40707a4db81402d78d895d1c56c","e8c50b0b492e8eb9828aad391840e3f7094bd819"].every(s=>G.consumed_source_ids.includes(s)));
 ck("873 consumed unchanged",G.consumed_count===873&&new Set(G.consumed_source_ids).size===873);
 for(let i=0;i<5;i++){const t=S.targets[i],o=B.targets[i];for(const[k,x]of [["source","source"],["full","full"],["imported","imported"],["source_plan","plan"],["source_peer","peer"]])ck("literal target"+i+" "+k,eq(t[k],o[x].pin));ck("independent target"+i,t.queue_dependencies.length===0);}
 ck("exact original85 provider rows",Object.entries(JSON.parse(B.OldProviderPlan.body).providers).every(([m,r])=>eq(P.providers[m],r)));
 ck("exact three original qualified rows",B.qualified.every(x=>eq(P.providers[JSON.parse(x.body).module],JSON.parse(x.body)))&&eq(B.qualified.map(x=>x.pin.git_blob).sort(),["f65ebd4ddf03d5a42c1533881bc376073e9dd720","5c73e5f45426b600beb8df0b03c3992eeb0ba51e","62df76b06da786842cf4010f39dd5f88829e695e"].sort()));
 ck("88 providers93nodes162edges",P.provider_count===88&&P.pending_provider_count===0&&P.node_count===93&&P.project_import_edges===162);
 ck("191 complete context files",M.initial_context_file_count===191&&M.initial_provider_count===88);
 ck("288 distinct staged paths",M.files.length===288&&new Set(M.files.map(x=>x.path)).size===288);
 ck("new Root authorization only",C.execution_authorized===true&&G.execution_authorized===true&&S.execution_authorized===true);
 for(const k of ["selection","guard","config","input_map"]){const v=JSON.parse(F[k].body),o=JSON.parse(I.author.metadata[k].body);v.status=o.status;if("execution_authorized"in o)v.execution_authorized=o.execution_authorized;if(k==="config"){v.selection.pin=o.selection.pin;v.fresh_authority.pin=o.fresh_authority.pin;const map=new Map(o.immutable_inputs.map(x=>[x.path,x]));v.immutable_inputs=v.immutable_inputs.map(x=>({...x,pin:map.get(x.path).pin}));}if(k==="input_map"){const map=new Map(o.files.map(x=>[x.path,x]));v.files=v.files.map(x=>({...x,pin:map.get(x.path).pin}));}ck("whole inverse freeze "+k,JSON.stringify(v,null,2)+"\n"===I.author.metadata[k].body);}
 ck("exact frozen config links",eq(C.selection.pin,F.selection.pin)&&eq(C.fresh_authority.pin,F.guard.pin));
 const byPath=new Map(M.files.map(x=>[x.path,x.pin]));ck("exact frozen map links",eq(byPath.get("CONFIG.local.json"),F.config.pin)&&eq(byPath.get(C.selection.path),F.selection.pin)&&eq(byPath.get(C.fresh_authority.path),F.guard.pin));
 ck("no automatic retry or providers",C.automatic_source_retry===false&&C.automatic_queue_retry===false&&C.queue_limits.provider_builds===0&&C.queue_limits.provider_replays===0);
 ck("original stage limits",eq(C.limits,JSON.parse(B.OldConfig.body).limits));
 ck("original queue budgets",eq(C.queue_limits,JSON.parse(B.OldConfig.body).queue_limits));
 ck("queued validator physically included",I.controls.runner.includes(I.controls.validator));
 ck("queued validator forbids object execution",I.controls.validator.includes('descriptor["provider_execution_permitted"] is False')&&I.controls.validator.includes('provider["authority"]["provider_replay_allowed"] is False'));
 ck("queued validator binds original gates",I.controls.validator.includes("POLICY.verify_completed_gate_rows(report,done,source,module)")&&I.controls.validator.includes('promotion["native_provider_calls"]==0')&&I.controls.validator.includes('object_pin==descriptor["object"]'));
 ck("queued validator binds exact custody",I.controls.validator.includes('provider==doc("qualified_row")')&&I.controls.validator.includes('custody["schema"]=="P196_QUEUE2_ORIGINAL_CUSTODY_ADOPTION_V1"'));
 ck("all18 queue tests retained",(I.controls.tests18.match(/^    def test_/gm)||[]).length===18);
 ck("real original positive validation retained",I.controls.tests18.includes("test_17_three_actual_original_queued_results_validate_without_execution"));
 ck("real original negative validation retained",I.controls.tests18.includes("test_18_queued_provider_rejects_pending_custody_changed_bytes_and_wrong_authority"));
 const invert=(body,edits)=>{let v=body;for(const e of [...edits].reverse())for(let i=e.positions.length-1;i>=0;i--){const pos=e.positions[i]+i*(e.after.length-e.before.length);if(v.slice(pos,pos+e.after.length)!==e.after)throw Error("offset:"+e.label);v=v.slice(0,pos)+e.before+v.slice(pos+e.after.length);}return v;};
 let runner=I.controls.runner;const rowDelta=I.deltas.rows.changes.find(x=>x.name==="runner"),re=rowDelta.exact_edit;ck("Root-row delta selected span",runner.slice(re.offset,re.offset+re.after.length)===re.after);runner=runner.slice(0,re.offset)+re.before+runner.slice(re.offset+re.after.length);ck("Root-row whole inverse",eq(H.pin(runner),rowDelta.original));
 for(const[k,v]of Object.entries(I.deltas.operative.components)){const text=k==="runner"?runner:I.controls[k==="tests"?"tests18":k];ck("whole original operative inverse "+k,eq(H.pin(invert(text,v.edits)),v.original));}
 for(const[k,v]of Object.entries({controller:I.deltas.hosted.controller,workflow:I.deltas.hosted.workflow,tests10:I.deltas.hosted.transport_tests}))ck("whole original hosted inverse "+k,eq(H.pin(invert(I.controls[k],v.edits)),v.original));
 return{schema:"P196_QUEUE3_ROOT_ADAPTER_COMPARISON_V1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0,provider_replays:0,python_tests:"NOT_RUN_MANDATORY_BEFORE_ORIGINAL_ARCHIVE"};
};
