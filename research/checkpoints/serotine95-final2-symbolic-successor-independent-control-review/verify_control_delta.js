function reviewFinal2SuccessorControl(input,U,G){
 const checks=[]; const add=(name,passed,evidence)=>checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob_sha1:G(U.utf8encode(s))});
 const B=input.before,F=input.after,D=input.delta,bs=JSON.parse(B["scope.json"].content),fs=JSON.parse(F["scope.json"].content),bm=JSON.parse(B["SOURCE_MANIFEST.json"].content),fm=JSON.parse(F["SOURCE_MANIFEST.json"].content);
 const old="22340fcea23f53d2efe387b361b00d1d3a0400fc",snap="7101373fb34f1b36919d46cfceb3ae35bf1a4f23";
 const bc=B["prepare_final2_physical_gate.py"].content,fc=F["prepare_final2_physical_gate.py"].content,bw=B["research-serotine95-final2-physical.yml.txt"].content,fw=F["research-serotine95-final2-physical.yml.txt"].content;
 for(const [side,files] of [["baseline",B],["final",F]])for(const [path,f]of Object.entries(files)){
  add(side+" Git identity "+path,pin(f.content).git_blob_sha1===f.sha,pin(f.content));
 }
 add("controller literal patch count",D.controller.patches.length===1);
 const pat=D.controller.patches[0];
 add("controller before literal exact",pat.before==='SOURCE_PACKET_COMMIT="'+old+'"');
 add("controller after literal exact",pat.after==='SOURCE_PACKET_COMMIT="'+snap+'"');
 add("controller old literal unique",bc.split(pat.before).length===2);
 add("controller new literal unique",fc.split(pat.after).length===2);
 add("controller full forward exact",bc.replace(pat.before,pat.after)===fc);
 add("controller full inverse exact",fc.replace(pat.after,pat.before)===bc);
 add("controller complete before pin",eq(pin(bc),D.controller.before));
 add("controller complete after pin",eq(pin(fc),D.controller.after));
 add("controller length preserved",pin(bc).bytes===76432&&pin(fc).bytes===76432);
 add("workflow full bytes unchanged",bw===fw);
 add("workflow no patches",D.workflow.patches.length===0);
 add("workflow declared pin",eq(pin(fw),{bytes:D.workflow.bytes,sha256:D.workflow.sha256,git_blob_sha1:D.workflow.git_blob_sha1}));
 function blocks(s,rx,end=s.length){const ms=[...s.matchAll(rx)];return ms.map((m,i)=>({name:m[1],body:s.slice(m.index,i+1<ms.length?ms[i+1].index:end)}));}
 const bb=blocks(bc,/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm),fb=blocks(fc,/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm);
 add("32 top-level blocks",bb.length===32&&fb.length===32);
 const blockBindings=[];
 for(let i=0;i<bb.length;i++){
  add("unchanged block "+bb[i].name,bb[i].name===fb[i]?.name&&bb[i].body===fb[i]?.body);
  const p=pin(bb[i].body);blockBindings.push({name:bb[i].name,...p});
  const claimed=D.protected_top_level_blocks.find(x=>x.name===bb[i].name);
  add("author protected block pin "+bb[i].name,claimed&&eq(p,{bytes:claimed.bytes,sha256:claimed.sha256,git_blob_sha1:claimed.git_blob_sha1}));
 }
 const bcClass=bb.find(x=>x.name==="NativeGate").body,fcClass=fb.find(x=>x.name==="NativeGate").body;
 const mb=blocks(bcClass,/^    def ([A-Za-z_]\w*)\(/gm),mf=blocks(fcClass,/^    def ([A-Za-z_]\w*)\(/gm);
 add("seven NativeGate methods",mb.length===7&&mf.length===7&&eq(mb.map(x=>x.name),D.native_methods));
 const methodBindings=[];
 for(let i=0;i<mb.length;i++){add("unchanged NativeGate."+mb[i].name,mb[i].name===mf[i]?.name&&mb[i].body===mf[i]?.body);methodBindings.push({name:mb[i].name,...pin(mb[i].body)});}
 const differences=(a,b,path=[])=>{
  if(eq(a,b))return [];
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){
   const out=[];for(const k of [...new Set([...Object.keys(a),...Object.keys(b)])]){
    if(!Object.hasOwn(a,k))out.push({op:"add",path:[...path,k],after:b[k]});
    else if(!Object.hasOwn(b,k))out.push({op:"remove",path:[...path,k],before:a[k]});
    else out.push(...differences(a[k],b[k],[...path,k]));
   }return out;
  }
  return[{op:"replace",path,before:a,after:b}];
 };
 function applyChanges(a,changes,inverse=false){
  const result=JSON.parse(JSON.stringify(a));
  for(const rec of inverse?[...changes].reverse():changes){
   const op=inverse?({add:"remove",remove:"add",replace:"replace"})[rec.op]:rec.op;
   const before=inverse?rec.after:rec.before,after=inverse?rec.before:rec.after;
   let parent=result;for(const k of rec.path.slice(0,-1))parent=parent[k];
   const key=rec.path[rec.path.length-1];
   if(op!=="add"&&!eq(parent[key],before))throw Error("JSON prior-value mismatch "+rec.path.join("."));
   if(op==="remove")delete parent[key];else parent[key]=after;
  }return result;
 }
 const jsonDeltas={};
 for(const [name,field,expected] of [["scope.json","scope",56],["SOURCE_MANIFEST.json","source_manifest",28]]){
  const a=JSON.parse(B[name].content),b=JSON.parse(F[name].content),dd=D[field],computed=differences(a,b);
  add(name+" exact semantic change count",computed.length===expected,{computed:computed.length,expected});
  add(name+" complete independent diff equals declared diff",eq(computed,dd.field_changes));
  add(name+" semantic forward exact",eq(applyChanges(a,dd.field_changes),b));
  add(name+" semantic inverse exact",eq(applyChanges(b,dd.field_changes,true),a));
  const p=dd.whole_text_patch,oldText=B[name].content,newText=F[name].content;
  add(name+" exact literal before window",oldText.slice(p.offset,p.offset+p.before.length)===p.before);
  add(name+" exact literal after window",newText.slice(p.offset,p.offset+p.after.length)===p.after);
  add(name+" whole-text forward exact",oldText.slice(0,p.offset)+p.after+oldText.slice(p.offset+p.before.length)===newText);
  add(name+" whole-text inverse exact",newText.slice(0,p.offset)+p.before+newText.slice(p.offset+p.after.length)===oldText);
  add(name+" baseline pin exact",eq(pin(oldText),dd.before));
  add(name+" final pin exact",eq(pin(newText),dd.after));
  jsonDeltas[field]={count:computed.length,field_changes:computed,whole_text_patch:p};
 }
 add("scope target manifest equality",eq(fs.targets,fm.targets));
 add("Small45 entire descriptor unchanged",eq(fs.targets[1],bs.targets[1])&&eq(fm.targets[1],bm.targets[1]));
 add("Small45 origin preserved",fs.targets[1].source_origin_commit==="0b550bd9eb6509339556c368e9730ca8b3efefeb");
 add("Small45 review origin preserved",fs.targets[1].review.commit==="d1234ee713d1150282c51694cd2b15b57e44c0af");
 add("FourEight actual repaired source origin",fs.targets[0].source_origin_commit==="e72cce08697773072fa054798ed5c130f5a609f2");
 add("FourEight actual independent source review origin",fs.targets[0].review.commit==="7e105b51ffbfdc1246f565c76f5e930ef2580f39");
 for(const [key,wanted]of Object.entries({new_module_count:2,new_endpoint_count:2,new_native_stage_count:6,old_module_count:7,old_builds:0,old_replays:0,new_tool_builds:0,new_trace_files:0,new_ledger_entries:0,original_dependency_native_calls:0,canonical_verifier_invoked:false})){
  add("scope "+key+" fixed",eq(fs[key],wanted)&&eq(bs[key],wanted));
 }
 for(const key of ["selected_old_modules","mode","source_compile_axiom_reports_required","alignment_intake_sha256","additional_intakes_sha256","original_two_intake_sha256","full_closure_sha256","final2_original_byte_intake","source_origin_rebinding","activation_branch","local_original_archive_blob_copies_complete","existing_four_archive_blob_copies_complete"])
  add("scope preserved "+key,eq(fs[key],bs[key]));
 add("scope remains UNFROZEN",fs.status==="UNFROZEN");
 for(const key of ["activation_base","root_control_review","native_acceptance","produced_objects"])add("scope "+key+" null",fs[key]===null);
 add("scope snapshot binding current",fs.source_commit===snap&&fs.source_snapshot_commit===snap);
 add("source reviews complete",fs.source_api_reviews_complete===true&&fs.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING");
 add("original accepted imports ready",fs.raw_original_alignment_acceptance_ready===true&&fs.raw_additional_acceptance_ready===true);
 add("prior source repair retained",eq(fs.previous_source_repair,bs.source_repair));
 add("prior source publication retained",eq(fs.previous_source_snapshot_publication,bs.source_snapshot_publication));
 add("prior manifest provenance retained",eq(fm.previous_repair_provenance,bm.repair_provenance));
 add("current failure original locator",eq(fs.source_repair.original_failure,input.genuineFailure));
 add("current failure same in manifest",eq(fm.repair_provenance.prior_native_failure,input.genuineFailure));
 const typeBindings=[];
 for(let i=0;i<fs.targets.length;i++){
  const t=fs.targets[i],source=input.targets[i].source.content,audit=input.targets[i].audit.content,review=JSON.parse(input.targets[i].review.content);
  const beforeTarget=bs.targets[i];
  for(const role of ["source","audit"]){
   const p=pin(input.targets[i][role].content);
   for(const k of ["bytes","sha256"])add("target"+i+" "+role+" "+k,p[k]===t[role+"_"+k]);
   add("target"+i+" "+role+" Git",p.git_blob_sha1===t[role+"_git_blob"]);
   const rp=review[role==="audit"?t.review.audit_field:role];
   for(const k of ["bytes","sha256"])add("target"+i+" review "+role+" "+k,rp[k]===t[role+"_"+k]);
   add("target"+i+" review "+role+" Git",rp.git_blob_sha1===t[role+"_git_blob"]);
   let reviewedPath=rp.path;
   if(reviewedPath?.startsWith("sources/"))reviewedPath=review.packet+"/"+reviewedPath;
   add("target"+i+" review "+role+" path",reviewedPath===t[role+"_origin_path"]);
  }
  add("target"+i+" review copy complete pin",eq(pin(input.targets[i].review.content),{bytes:t.review.bytes,sha256:t.review.sha256,git_blob_sha1:t.review.git_blob}));
  add("target"+i+" review module and endpoints",review.module===t.module&&eq(review.endpoints,t.endpoints));
  add("target"+i+" review source origin",review.reviewed_commit===t.source_origin_commit);
  add("target"+i+" source API status",review.status===t.review.status&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  add("target"+i+" imports exact",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.source_imports)&&eq(t.source_imports.filter(x=>x!=="Std"),t.imports));
  add("target"+i+" source axiom inventory",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
  add("target"+i+" single expanded audit",([...audit.matchAll(/^example\b/gm)]).length===1);
  add("target"+i+" audit axiom inventory",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
  add("target"+i+" audit imports only target",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
  const decl="theorem "+t.endpoints[0].split(".").pop()+"\n";
  const begin=source.indexOf(decl)+decl.length,stop=source.indexOf(" := by",begin),raw=source.slice(begin,stop);
  const ab=audit.indexOf("example\n")+8,ae=audit.indexOf(" :=",ab),araw=audit.slice(ab,ae);
  add("target"+i+" complete public type equals audit",source.includes(decl)&&stop>begin&&ae>ab&&raw.trim()===araw.trim());
  add("target"+i+" declared source type exact",t.public_source_type===decl+raw);
  add("target"+i+" public statement unchanged",t.public_source_type===beforeTarget.public_source_type);
  const call=audit.slice(audit.indexOf(" :=",ab)+3,audit.indexOf("\n#")).replace(/^ by\s*/,"").trim().replace(/^exact\s+/,"").split(/\s+/);
  add("target"+i+" audit complete ordered application",eq(call,[t.endpoints[0],"s","L","ha","hL","hclock","hheads","hthird","hterminal","hs3","hq3"]));
  if(i===0){
   add("FourEight existing review schema",t.review.format==="four-eight-physical-reviewed-commit"&&review.schema==="p196-independent-physical-source-api-review-v1");
   add("FourEight genuine full-read and blocker flags",review.source_full_read===true&&review.expanded_audit_full_read===true&&review.source_blockers.length===0&&review.source_blocker_count===0);
   add("FourEight full type digest framing",review.full_expanded_type.equal_to_imported_example===true&&review.full_expanded_type.bytes===U.utf8encode("\n"+raw).length&&review.full_expanded_type.sha256===U.sha256(U.utf8encode("\n"+raw)));
  }else{
   add("Small45 existing review schema",t.review.format==="expanded-reviewed-commit"&&review.schema==="p196-independent-source-api-review-v1");
   add("Small45 review audit equality flags",review.full_expanded_audit_matches_public_type_byte_for_byte===true&&review.checks_failed===0&&review.blockers.length===0);
   add("Small45 review full type equality",review.full_public_type.trim()===raw.trim());
  }
  typeBindings.push({module:t.module,endpoints:t.endpoints,source:pin(source),audit:pin(audit),review:pin(input.targets[i].review.content),full_public_type:raw,raw_type_pin:pin("\n"+raw),audit_arguments:call.slice(1)});
 }
 add("FourEight source equals independently reviewed original",input.targets[0].source.content===input.fourEightOriginal.source.content);
 add("FourEight audit equals independently reviewed original",input.targets[0].audit.content===input.fourEightOriginal.audit.content);
 add("FourEight review copied verbatim",input.targets[0].review.content===input.fourEightOriginal.review.content);
 add("Small45 source actual-origin readback",input.targets[1].source.content===input.small45Original.source.content);
 add("Small45 audit actual-origin readback",input.targets[1].audit.content===input.small45Original.audit.content);
 add("Small45 review actual-origin readback",input.targets[1].review.content===input.small45Original.review.content);
 add("manifest actual source-snapshot readback",F["SOURCE_MANIFEST.json"].content===input.snapshotManifest.content);
 const oldDir=new Map(input.oldDir.map(x=>[x.name,x])),newDir=new Map(input.newDir.map(x=>[x.name,x])),snapDir=new Map(input.snapshotDir.map(x=>[x.name,x]));
 const changedTop=new Set(["READINESS.json","SOURCE_MANIFEST.json","prepare_final2_physical_gate.py","scope.json","reviews","sources"]);
 for(const [name,entry]of oldDir)if(!changedTop.has(name)){
  const n=newDir.get(name);add("preserved packet entry "+name,n&&n.sha===entry.sha&&n.size===entry.size&&n.type===entry.type);
 }
 for(const name of ["SOURCE_MANIFEST.json","sources","reviews"]){add("source snapshot tree/file identity "+name,newDir.get(name)?.sha===snapDir.get(name)?.sha);}
 for(const entry of input.archiveBindings){
  const name=entry.path.split("/").pop(),a=newDir.get(name),b=oldDir.get(name);
  add("authentic unchanged archive metadata "+name,a&&b&&a.sha===entry.git_blob_sha1&&a.size===entry.bytes&&a.sha===b.sha&&a.size===b.size);
 }
 add("original descriptor subtrees exact",newDir.get("original_intake_descriptors")?.sha===oldDir.get("original_intake_descriptors")?.sha);
 for(const e of input.oldDescriptors){const f=input.newDescriptors.find(x=>x.name===e.name);add("unchanged descriptor "+e.name,f&&f.sha===e.sha&&f.size===e.size);}
 const graph=JSON.parse(B["DEPENDENCY_CLOSURE.json"].content);
 add("old seven closure exact",eq(graph.old_modules,fs.selected_old_modules)&&graph.old_modules.length===7);
 add("new two closure exact",eq(graph.new_modules,fs.targets.map(x=>x.module)));
 add("new endpoint closure exact",eq(graph.new_endpoints,fs.targets.flatMap(x=>x.endpoints)));
 add("closure source order exact",eq(graph.project_order,[...graph.old_modules,...graph.new_modules]));
 const seen=new Set(["Std"]);for(const module of graph.project_order){add("topological imports "+module,graph.edges[module].every(x=>seen.has(x)));seen.add(module);}
 for(const t of fs.targets)add("closure target imports "+t.module,eq(graph.edges[t.module],t.source_imports));
 const ad=JSON.parse(B["ADDITIONAL_INTAKES.json"].content);
 add("additional old modules order",eq(ad.modules.map(x=>x.expected.module),fs.selected_old_modules.slice(3)));
 for(const spec of ad.modules){add("restored additional imports "+spec.expected.module,eq(graph.edges[spec.expected.module],spec.expected.source_imports));}
 for(const [name,key]of [["ADDITIONAL_INTAKES.json","additional_intakes_sha256"],["ALIGNMENT_INTAKE.json","alignment_intake_sha256"],["DEPENDENCY_CLOSURE.json","full_closure_sha256"]])add("scope authentic original bytes hash "+name,pin(B[name].content).sha256===fs[key]);
 const snippets=[
 'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',
 'CAP=8*1024**3','BUDGET=1200','VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"',
 'assert len(os.sched_getaffinity(0))==1','remaining=BUDGET-(time.monotonic()-self.started)',
 'command=[self.checker,"-v",module]','assert after_object==before_object, "same-object replay/audit changed an object"',
 'assert len(self.receipts)==6 and len(self.accepted)==2','"old_source_object_files_unchanged":14',
 'assert scope["status"]=="FROZEN"','assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}',
 'assert git("diff","--exit-code",base,"--","lean","tools")==b""',
 'assert not list(CONTEXT.rglob("*.trace"))','assert not list(CONTEXT.rglob("kernel-replay-ok.json"))',
 'assert "LEAN4CHECKER" not in os.environ','assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"'
 ];
 for(const text of snippets)add("unchanged native guard "+text,bc.includes(text)&&fc.includes(text));
 add("workflow 1 CPU and unchanged 1200 second budget",fw.includes("ulimit -v 8388608")&&fw.includes("ulimit -t 1200")&&fw.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 add("workflow same owned activation branch",fw.includes("branches: [research/serotine95-mixed-prefix-20261224]"));
 add("workflow read-only permissions",fw.includes("permissions:\n  contents: read\n  actions: read"));
 add("no active Final2 workflow in preparation",!input.workflows.some(x=>x.name==="research-serotine95-final2-physical.yml"));
 add("only permitted Serotine95 metadata workflow present",input.workflows.filter(x=>x.name.startsWith("research-serotine95-")).every(x=>x.name==="research-serotine95-metadata.yml"));
 add("actual preparation descends baseline",input.compare.behind_by===0&&input.compare.merge_base_commit?.sha===input.baselineCommit);
 const actualPaths=input.compare.files.map(x=>({path:x.filename,status:x.status}));
 const expectedPaths=input.readback.exact_nine_path_diff.map(x=>({path:x.path,status:x.status})).concat([{path:input.prefix+"/SYMBOLIC_SUCCESSOR_PUBLICATION_READBACK.json",status:"added"}]);
 add("nine substantive paths plus publication receipt exact",eq(actualPaths.sort((a,b)=>a.path.localeCompare(b.path)),expectedPaths.sort((a,b)=>a.path.localeCompare(b.path))));
 add("no executable main or workflow diff",actualPaths.every(x=>x.path.startsWith(input.prefix+"/")));
 const ready=input.readiness;
 for(const key of ["activation_base","root_control_review","current_control_review","new_native_acceptance","new_objects","new_run","new_job"])add("readiness "+key+" null",ready[key]===null);
 add("readiness counts correct",ready.new_modules===2&&ready.new_endpoints===2&&ready.new_native_stages===6&&ready.old_modules===7&&ready.old_source_object_files===14);
 add("readiness source snapshot exact",ready.source_snapshot===snap);
 add("readiness no performance claim",ready.heartbeat_resolution_verified===false);
 add("metadata historical root retained",newDir.get("ROOT_CONTROL_REVIEW.json")?.sha===oldDir.get("ROOT_CONTROL_REVIEW.json")?.sha&&ready.historical_root_control_review.git_blob_sha1===oldDir.get("ROOT_CONTROL_REVIEW.json")?.sha);
 return {schema:"p196-final2-symbolic-successor-independent-static-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,protected_top_level_blocks:blockBindings,native_methods:methodBindings,json_deltas:jsonDeltas,type_bindings:typeBindings,actual_compare:input.compare};
}
