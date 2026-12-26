"use strict";
/* Independent data-only E17 R3 controller review.
   Call reviewE17R3Independent(transfer, proposal, reproduction, H, transportEvidence).
   H supplies exact UTF-8/SHA1/SHA256/Git-blob pins. No Python, Lean, native, network
   or ref mutation is performed by this program. */
function reviewE17R3Independent(T,P,R,H,E) {
 const checks=[],memo=new Map(),J=x=>JSON.stringify(x,null,2)+"\n";
 function pin(s){if(!memo.has(s))memo.set(s,H.pin(s));return memo.get(s);}
 const plainPin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 function C(name,pass,detail){checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});if(pass!==true)throw Error("Independent E17 R3 check: "+name);}
 function Q(name,a,b){C(name,same(a,b));}
 function F(map,path){if(!Object.hasOwn(map,path))throw Error("Missing exact file "+path);const v=map[path];return typeof v==="string"?v:v.content;}
 const I=R.inputs,B=JSON.parse(I.baseline_raw),BR=JSON.parse(I.baseline_controller_review_raw),
  S=JSON.parse(I.source_packet_raw),SR=JSON.parse(I.delta_review_raw),D=P.files;
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming",
  short="ElevenFiveFourMirroredSeventeenNineIncoming",target="targets/"+short+"/",
  oldPrefix="history/e17-r2-controller/",failurePrefix="history/e17-r2-original-51944433947/";
 C("transfer authority exact",same(pin(J(T)),{bytes:9991,sha256:"43bd5214f011131af4aad4f86ba6553e759d76e4160a73fef68cddca4954ab32",git_blob:"aa49f1b21201509650f0f52677423d97349667f5"}));
 Q("proposal complete raw reassembly identity",pin(J(P)),T.proposal.complete_pin);
 Q("reproduction complete raw reassembly identity",pin(J(R)),T.reproduction_inputs.complete_pin);
 C("both full identities remain computed only",T.proposal.full_git_blob_created===false&&T.reproduction_inputs.full_git_blob_created===false);
 C("twelve genuine bounded parts declared",T.proposal.parts.length===6&&T.reproduction_inputs.parts.length===6&&
  [...T.proposal.parts,...T.reproduction_inputs.parts].every(p=>p.created===true&&p.complete_readback_exact===true&&p.bytes<=1500000));
 for(const kind of ["proposal","reproduction_inputs"]){
  const ev=E.parts[kind];C("all six actual bounded readbacks: "+kind,ev.length===6);
  for(let i=0;i<6;i++)C("exact actual transfer part "+kind+" "+(i+1),same(plainPin(ev[i]),plainPin(T[kind].parts[i]))&&ev[i].full_readback===true);
 }
 Q("exact reviewed baseline raw identity",pin(I.baseline_raw),T.baseline);
 Q("exact Root baseline review raw identity",pin(I.baseline_controller_review_raw),P.baseline_controller_independent_review);
 Q("Root baseline report binds same complete proposal",BR.packet,pin(I.baseline_raw));
 C("Root baseline full1037 plus15 verdict retained",BR.status==="PASS_INDEPENDENT_COMPLETE_RETRY_CONTROLLER_REVIEW"&&
  BR.check_count===1037&&BR.checks.length===1037&&BR.checks.every(x=>x.pass===true)&&BR.all_checks_pass===true&&
  BR.findings_count===15&&BR.findings.length===15&&BR.correction_requests.length===0);
 C("baseline exact217 and current exact278 bodies",Object.keys(B.files).length===217&&Object.keys(D).length===278&&P.payload_file_count===278);
 const allPins={};
 for(const [path,f] of Object.entries(D)){
  C("safe payload path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.includes("\0")&&!path.split("/").some(x=>!x||x==="."||x===".."));
  const v=pin(f.content);allPins[path]=v;Q("payload raw bytes and all pins "+path,v,plainPin(f));
 }
 const manifestRaw=F(D,"payload_manifest.json"),M=JSON.parse(manifestRaw);
 Q("exact current manifest pin",pin(manifestRaw),P.manifest);
 Q("manifest transfer identity",P.manifest,T.manifest);
 const expectedMembers=Object.keys(D).filter(p=>p!=="payload_manifest.json").sort();
 Q("strict manifest membership exact277",Object.keys(M.files).sort(),expectedMembers);
 for(const name of expectedMembers)Q("strict manifest entry "+name,M.files[name],allPins[name]);
 Q("manifest source authority",M.source_packet,pin(I.source_packet_raw));
 Q("manifest current source-review authority",M.source_delta_review,pin(I.delta_review_raw));
 C("manifest remains nonexecuted",M.native_executions===0&&M.provider_original_acquisitions===0&&M.ref_mutations===0);
 const retention=JSON.parse(F(D,"BASELINE_RETENTION.json"));
 Q("baseline retention authorizes exact old packet",retention.baseline,pin(I.baseline_raw));
 C("retention covers all217 old paths",retention.original_file_count===217&&Object.keys(retention.files).length===217);
 const retained=[];
 for(const [path,old] of Object.entries(B.files)){
  const entry=retention.files[path],dest=entry.retained_path,body=F(D,dest);
  C("every baseline raw body survives "+path,body===old.content&&same(pin(body),plainPin(old))&&same(pin(body),plainPin(entry)));
  C("baseline retention path is current or exact history "+path,dest===path||dest===oldPrefix+path);
  retained.push({path,retained_path:dest,pin:pin(body)});
 }
 C("baseline independent report preserved verbatim",F(D,oldPrefix+"INDEPENDENT_CONTROLLER_REVIEW.json")===I.baseline_controller_review_raw);
 C("whole unchanged original failure history retained",Object.keys(B.files).filter(k=>k.startsWith("history/e17-original-51940486598/")).length===32);
 // Independent Git tree construction from exact leaf bytes.
 function gitTrees(pins){
  const records=new Map();const get=p=>{if(!records.has(p))records.set(p,{files:[],dirs:new Map()});return records.get(p);};get("");
  for(const [path,p] of Object.entries(pins)){
   const parts=path.split("/"),name=parts.pop(),dir=parts.join("/");get(dir).files.push({name,mode:"100644",type:"blob",sha:p.git_blob,size:p.bytes});
   for(let i=0;i<parts.length;i++){const up=parts.slice(0,i).join("/"),child=parts.slice(0,i+1).join("/");get(up).dirs.set(parts[i],child);get(child);}
  }
  const out={};const cmp=(a,b)=>{const aa=H.utf8(a.name+(a.type==="tree"?"/":"")),bb=H.utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;};
  for(const path of [...records.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){
   const n=records.get(path),entries=n.files.concat([...n.dirs].map(([name,sub])=>({name,mode:"40000",type:"tree",sha:out[sub].sha}))).sort(cmp);
   const chunks=entries.map(e=>{const prefix=H.utf8(e.mode+" "+e.name+"\0"),q=new Uint8Array(prefix.length+20);q.set(prefix);for(let i=0;i<20;i++)q[prefix.length+i]=parseInt(e.sha.slice(i*2,i*2+2),16);return q;});
   const length=chunks.reduce((a,x)=>a+x.length,0),head=H.utf8("tree "+length+"\0"),raw=new Uint8Array(head.length+length);raw.set(head);let at=head.length;for(const c of chunks){raw.set(c,at);at+=c.length;}
   out[path]={sha:H.sha1(raw),bytes:length,entries};
  }
  return {root:out[""].sha,trees:out};
 }
 const trees=gitTrees(allPins);
 C("independent complete278-file tree matches frozen e005",trees.root==="e00587114acd0787a003f214df4e523cb029a848"&&trees.root===P.computed_payload_tree&&trees.root===T.payload_tree);
 C("independent tree inventory exact87",Object.keys(trees.trees).length===87&&Object.keys(P.computed_trees).length===87);
 for(const [path,tr] of Object.entries(trees.trees))Q("complete nested Git tree "+(path||"/"),tr,P.computed_trees[path]);
 const scope={new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2};
 Q("authorized exact scope",P.scope,scope);Q("prior exact scope preserved",B.scope,scope);Q("transfer exact scope",T.scope,scope);
 C("same assigned repository/path/branch/workflow",["repository","directory","branch","workflow_path","driver","preparer"].every(k=>P[k]===B[k]));
 C("required primary is actualR2 failure custody",P.required_primary_parent==="c564fb1a6421a38458389f75999a7eb38b91c5a8");
 Q("required additional custody ancestor",P.proposed_additional_commit_parents,["9ede711ab49022776f3e741e1684490542206ee6"]);
 C("expected existing failed branch head remains cc49",P.expected_existing_branch_head==="cc49db774255cb4c03688f5c28c845a69a65e079");
 C("candidate and independent verdict not fabricated",P.candidate===null&&P.independent_controller_review===null&&P.independent_controller_review_required===true);
 for(const k of ["branch_created","new_workflow_revision_installed","activated","host_executed","python_ast_executed","generated_controller_executed"])C("inactive flag "+k,P[k]===false);
 for(const k of ["native_executions","old_native_executions","provider_proof_archives_acquired","provider_log_acquisitions"])C("no execution or original acquisition "+k,P[k]===0);
 C("Root retains activation and intake",P.activation_and_original_custody_owner==="/root");
 C("review must remain outside strict payload",P.strict_payload_note.includes("outside the strict payload directory"));

 const recipe=JSON.parse(F(D,"CONTROLLER_DERIVATION.json")),recipes=recipe.recipes;
 Q("recipe baseline pin",recipe.baseline,pin(I.baseline_raw));
 C("exact six executable substitutions",recipes.length===6&&recipe.native_controller_recipe_count===6&&recipe.simulation_recipe_count===0);
 const paths=[...new Set(recipes.map(x=>x.path))];
 Q("only driver and preparer change in executable recipes",paths,[P.driver,P.preparer]);
 for(const path of paths){
  let body=F(B.files,path);const steps=recipes.filter(x=>x.path===path);
  for(const [i,r] of steps.entries()){
   Q("recipe input pin "+path+" "+i,pin(body),r.input);
   C("unique forward literal "+path+" "+i,r.count===1&&body.split(r.before).length===2);
   body=body.replace(r.before,r.after);Q("recipe output pin "+path+" "+i,pin(body),r.output);
  }
  C("complete exact forward executable "+path,body===F(D,path));
  for(const [i,r] of steps.slice().reverse().entries()){
   C("unique inverse literal "+path+" "+i,body.split(r.after).length===2);body=body.replace(r.after,r.before);
  }
  C("complete exact executable inverse "+path,body===F(B.files,path));
 }
 const authority=P.source_authorities[module],oldAuthority=B.source_authorities[module];
 for(const [i,path] of [P.driver,P.preparer].entries()){
  const steps=recipes.filter(x=>x.path===path);
  C("source literal update only "+path,steps[0].before===oldAuthority.source_packet.git_blob&&steps[0].after===authority.source_packet.git_blob);
  C("review literal update only "+path,steps[1].before===oldAuthority.independent_delta_review.git_blob&&steps[1].after===authority.independent_delta_review.git_blob);
 }
 C("current guard replacement is literal separately retained text",recipes[4].after===I.current_review_guards&&F(D,"reproduction/current_review_guards.py.txt")===I.current_review_guards);
 C("metadata guard uniquely binds R3 plus priorR2",recipes[5].after.includes("EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R3_DELTA")&&recipes[5].after.includes("prior_r2_source=pin(prior_source),prior_r2_delta_review=pin(prior_review_raw)"));
 function funcs(s){
  const matches=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  return Object.fromEntries(matches.map((m,i)=>[m[1],s.slice(m.index,matches[i+1]?.index??s.length)]));
 }
 const driver=F(D,P.driver),preparer=F(D,P.preparer),oldDriver=F(B.files,P.driver),oldPrep=F(B.files,P.preparer);
 const df=funcs(driver),odf=funcs(oldDriver),pf=funcs(preparer),opf=funcs(oldPrep),functionPins=[];
 Q("driver function names unchanged",Object.keys(df),Object.keys(odf));
 Q("preparer function names unchanged",Object.keys(pf),Object.keys(opf));
 for(const [name,body] of Object.entries(odf)){C("entire unchanged driver function "+name,df[name]===body);functionPins.push({path:P.driver,name,pin:pin(body)});}
 for(const [name,body] of Object.entries(opf).filter(([name])=>name!=="main")){C("entire unchanged preparer helper "+name,pf[name]===body);functionPins.push({path:P.preparer,name,pin:pin(body)});}
 C("exact thirteen inherited complete functions",functionPins.length===13);
 const immutableControls=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","export_console_evidence.py","workflow.template.yml","save_job_outcomes.py","reproduce_preparation.js"];
 for(const path of immutableControls)C("whole protected control unchanged "+path,F(D,path)===F(B.files,path));
 const engine=F(D,"successor_gate.py"),engineFns=funcs(engine),runStage=engineFns.run_stage.trimEnd()+"\n";
 const begin='            records.append(h.run_stage("compile"',end='            axioms = h.parse_axioms';
 const native=driver.slice(driver.indexOf(begin),driver.indexOf(end,driver.indexOf(begin)));
 Q("actual three-call native block exact686",pin(native),P.preserved_native.native_stage_block);
 C("native block byte/hash boundary",pin(native).bytes===686&&pin(native).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5");
 Q("whole2118 run_stage exact",pin(runStage),P.preserved_native.run_stage);
 C("helper exact2118 and a247",pin(runStage).bytes===2118&&pin(runStage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
 Q("whole29007 engine exact",pin(engine),P.preserved_native.successor_gate);
 Q("all preserved runtime/native records unchanged",P.preserved_native,B.preserved_native);
 Q("fixed runtime caps retained",P.preserved_native.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,threads:1,warningAsError:true,source_maxHeartbeats:4000000});
 C("stage order compile then same-object replay then audit",
  native.indexOf('h.run_stage("compile"')<native.indexOf('h.run_stage("replay"')&&native.indexOf('h.run_stage("replay"')<native.indexOf('h.run_stage("audit"')&&
  native.includes('"-DwarningAsError=true", "-j1"')&&native.includes("snapshots[str(obj)] = object_hash"));
 C("unchanged exact-three native and same object guards",driver.includes('result["native_processes"] == 3')&&driver.includes("h.NATIVE_PROCESSES == 3")&&driver.includes('h.require(digest(obj) == object_hash, "Target object changed between proof stages")'));
 C("unchanged prepare-only and no-old-proof guards",driver.includes('control["dependency_compilations"] == control["dependency_replays"] == 0')&&preparer.includes("require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')"));
 const spec=JSON.parse(F(D,"input.json")),oldSpec=JSON.parse(F(B.files,"input.json")),row=spec.modules[0],oldRow=oldSpec.modules[0],
  metadata=JSON.parse(F(D,target+"ENDPOINTS.json")),oldMeta=JSON.parse(F(B.files,target+"ENDPOINTS.json"));
 Q("exact input section set",Object.keys(spec),Object.keys(oldSpec));
 for(const key of Object.keys(oldSpec).filter(k=>!["modules","source_origins"].includes(k)))Q("unchanged complete input section "+key,spec[key],oldSpec[key]);
 C("one exact target in input",spec.modules.length===1&&row.module===module&&row.endpoints.length===1&&row.type_examples.length===1);
 Q("exact module field set",Object.keys(row),Object.keys(oldRow));
 for(const key of Object.keys(oldRow).filter(k=>!["source_bytes","source_sha256","source_origin"].includes(k)))Q("unchanged complete module field "+key,row[key],oldRow[key]);
 Q("scope in input and manifest",spec.scope,P.scope);Q("manifest scope unchanged",M.scope,P.scope);
 Q("Foundation is the sole external import",row.imports,["P196.Foundations.LychrelDigitSums"]);
 Q("Foundation is the sole accepted dependency",Object.keys(spec.dependencies),["P196.Foundations.LychrelDigitSums"]);
 const source=F(D,"sources/"+short+".lean.txt"),audit=F(D,row.audit_path),sourcePin=pin(source),auditPin=pin(audit);
 C("source literal imports only Foundation",(source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
 Q("exact current Root source packet",pin(I.source_packet_raw),authority.source_packet);
 Q("exact current independent review",pin(I.delta_review_raw),authority.independent_delta_review);
 C("target source packet retained exactly",F(D,target+"SOURCE_PACKET.json")===I.source_packet_raw&&F(S.files,short+".lean.txt")===source);
 C("target source review retained exactly",F(D,target+"support_source_review.json")===I.delta_review_raw);
 C("source row exact16201 identity",sourcePin.bytes===16201&&sourcePin.sha256==="67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc"&&row.source_bytes===sourcePin.bytes&&row.source_sha256===sourcePin.sha256);
 C("audit exact3630 remains byte-identical",audit===F(S.files,"ImportedAudit.lean.txt")&&audit===F(B.files,row.audit_path)&&auditPin.bytes===3630&&auditPin.sha256==="065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4");
 for(const [path,f] of Object.entries(S.files))Q("current source packet member pin "+path,pin(f.content),plainPin(f));
 const priorSource=F(S.files,"context/R2_SOURCE.lean.txt"),priorReviewRaw=F(S.files,"context/R2_SOURCE_REVIEW.json"),
  oldReview=JSON.parse(priorReviewRaw),originalPacketRaw=F(S.files,"context/ORIGINAL_SOURCE_PACKET.json"),
  originalPacket=JSON.parse(originalPacketRaw),originalReviewRaw=F(S.files,"context/ORIGINAL_FULL_SOURCE_REVIEW.json"),
  originalReview=JSON.parse(originalReviewRaw),repair=JSON.parse(F(S.files,"SOURCE_REPAIR.json"));
 C("current independent full126 plus12 review active",
  SR.status==="PASS_INDEPENDENT_SOURCE_DELTA_API_MATH_REVIEW_NATIVE_PENDING"&&SR.check_count===126&&SR.checks.length===126&&SR.all_checks_pass===true&&SR.checks.every(x=>x.pass===true)&&SR.finding_count===12&&SR.findings.length===12);
 C("independent current source-review authors correct",SR.reviewer==="/root/support_witness_lean"&&SR.source_author==="/root");
 Q("current review exact source",SR.source,sourcePin);Q("current review exact audit",SR.audit,auditPin);Q("current review exact packet",SR.packet,pin(I.source_packet_raw));
 Q("current review exact module/endpoints",[SR.module,SR.endpoints],[module,row.endpoints]);
 C("priorR2 source and review equal actual baseline",priorSource===F(B.files,"sources/"+short+".lean.txt")&&priorReviewRaw===F(B.files,target+"support_source_review.json"));
 C("prior74 plus8 complete review retained",oldReview.check_count===74&&oldReview.checks.length===74&&oldReview.checks.every(x=>x.pass===true)&&oldReview.finding_count===8&&oldReview.findings.length===8);
 C("original210 plus17 complete full review retained",originalReview.check_count===210&&originalReview.checks.length===210&&originalReview.checks.every(x=>x.pass===true)&&originalReview.mathematical_finding_count===17&&originalReview.findings.length===17&&originalReview.source_correction_requested===false);
 C("exact original full review remains active packet material",F(D,target+"original_full_source_review.json")===originalReviewRaw&&F(B.files,target+"original_full_source_review.json")===originalReviewRaw);
 Q("original full-review immutable binding",pin(originalReviewRaw),authority.original_full_source_review);
 Q("priorR2 review immutable binding",pin(priorReviewRaw),authority.prior_r2_delta_review);
 C("all original/current audits identical",F(originalPacket.files,"ImportedAudit.lean.txt")===audit&&SR.full_audit===audit&&originalReview.full_audit===audit&&oldReview.full_audit===audit);
 C("current public type and whole expanded example identical to original",SR.full_endpoint_type===originalReview.full_endpoint_type&&SR.full_expanded_example===originalReview.full_expanded_example);
 const before=F(S.files,"private/scalar_mirrored_seven_rows.before.lean.txt"),after=F(S.files,"private/scalar_mirrored_seven_rows.after.lean.txt");
 C("source change is one exact private proof with full inverse",repair.declaration==="scalar_mirrored_seven_rows"&&repair.count===1&&repair.before===before&&repair.after===after&&priorSource.split(before).length===2&&priorSource.replace(before,after)===source&&source.split(after).length===2&&source.replace(after,before)===priorSource);
 C("private scalar header identical",before.split(" := by")[0]===after.split(" := by")[0]);
 C("public source/audit/limits flags exact",repair.public_statement_changed===false&&repair.public_proof_changed===false&&repair.full_audit_changed===false&&repair.limits_unchanged===true);
 Q("reviewed before proof pin",SR.delta.before_pin,pin(before));Q("reviewed after proof pin",SR.delta.after_pin,pin(after));
 C("exact2286-byte private-proof delta",sourcePin.bytes-pin(priorSource).bytes===2286&&SR.delta.whole_source_byte_delta===2286);
 C("exact new source is unexecuted in independent source review",["host_probes","native","old_native","provider_original_reads","ref_mutations","new_assignment_search"].every(k=>SR.execution[k]===0));
 for(const key of Object.keys(oldMeta).filter(k=>!["source","metadata_origin"].includes(k)))Q("unchanged full metadata field "+key,metadata[key],oldMeta[key]);
 Q("metadata new source pin",metadata.source,sourcePin);Q("metadata unchanged audit pin",metadata.audit,auditPin);
 Q("full literal type example is same current/original review",row.type_examples,[SR.full_expanded_example]);
 Q("metadata full example is same input",metadata.type_examples,row.type_examples);
 const expandedAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 C("native expected_audit renderer exact",expandedAudit===audit);
 C("trimEnd/two-LF audit renderer also exact",row.audit_header+row.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("")===audit);
 C("complete full1 example and exact print count",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&row.audit_layout==="batched"&&same(row.endpoints,row.audit_print_names));
 const origin=row.source_origin;
 Q("same origin in module and source map",origin,spec.source_origins[module]);
 for(const [prefix,raw] of [["packet",I.source_packet_raw],["review",I.delta_review_raw]]){const z=pin(raw);C("exact immutable "+prefix+" origin",origin[prefix+"_blob"]===z.git_blob&&origin[prefix+"_bytes"]===z.bytes&&origin[prefix+"_sha256"]===z.sha256);}
 C("current and all historical source authorities retained",origin.source_blob===sourcePin.git_blob&&origin.audit_blob===auditPin.git_blob&&origin.prior_r2_source_blob===pin(priorSource).git_blob&&origin.prior_r2_delta_review_blob===pin(priorReviewRaw).git_blob&&origin.original_packet_blob===pin(originalPacketRaw).git_blob&&origin.original_full_review_blob===pin(originalReviewRaw).git_blob&&origin.source_owner_commit===null&&row.original_source_commit===null);
 Q("metadata origin exact complete authority map",metadata.metadata_origin,{
  kind:"EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R3_DELTA",
  source_packet:pin(I.source_packet_raw),independent_source_review:pin(I.delta_review_raw),original_source_packet:pin(originalPacketRaw),
  original_full_source_review:pin(originalReviewRaw),prior_r2_source:pin(priorSource),prior_r2_delta_review:pin(priorReviewRaw),
  full_example_field:"full_expanded_example",full_audit_field:"full_audit"
 });
 C("new guard contains whole-source reversal and private-header check",preparer.includes("source.decode().replace(after,before,1)==prior_source.decode()")&&preparer.includes("before.split(' := by',1)[0]==after.split(' := by',1)[0]"));
 C("new guard actively demands126/12 and prior74/8",preparer.includes("review['check_count']==126")&&preparer.includes("review['finding_count']==12")&&preparer.includes("prior_review['check_count']==74")&&preparer.includes("prior_review['finding_count']==8"));
 C("original210/17 guard remains active",preparer.includes("original_review['check_count']==210")&&preparer.includes("original_review['mathematical_finding_count']==17"));
 C("guard validates exact full examples and audits",preparer.includes("review['full_audit']==original_review['full_audit']==audit.decode()")&&preparer.includes("metadata['type_examples']==[review['full_expanded_example']]==[original_review['full_expanded_example']]"));
 C("obsolete41-byte insertion criterion excluded from current review guard",!I.current_review_guards.includes("added_bytes']==41")&&!I.current_review_guards.includes("Exact sole unfolding insertion"));
 C("source remains on unchanged four-million heartbeat cap",source.includes("set_option maxHeartbeats 4000000"));

 const failures=I.failure_files,FM=JSON.parse(F(failures,"MANIFEST.json")),FR=JSON.parse(F(failures,"FAILURE.json")),
  stem="original/r91-mirrored-seventeen-nine-incoming-";
 C("full32 R2 failure files and31 manifest members retained",Object.keys(failures).length===32&&Object.keys(FM.files).length===31&&FM.exact_original_members===24);
 for(const [name,f] of Object.entries(failures)){
  Q("original R2 file pin "+name,pin(f.content),plainPin(f));
  C("original R2 file verbatim in payload "+name,F(D,failurePrefix+name)===f.content);
 }
 for(const [name,fp] of Object.entries(FM.files))Q("R2 custody manifest membership "+name,pin(F(failures,name)),fp);
 C("R2 exact original candidate/run/job/attempt",FM.candidate==="cc49db774255cb4c03688f5c28c845a69a65e079"&&FM.run===51944433947&&FM.job===160602121003&&FM.attempt===1);
 Q("R2 provider intake remains closed LOG1 archive0",FM.original_intake,{log:1,archive:0,status:"CLOSED"});
 C("R2 no accepted target",FM.accepted_modules_added===0&&FR.accepted_group_count_unchanged===173);
 C("R2 seven missing original members remain explicit",Object.keys(FM.explicit_absent_members).length===7&&Object.values(FM.explicit_absent_members).every(x=>x.status==="ABSENT"));
 C("R2 root55 and decoder258 preserved",FR.checks_passed===55&&FR.checks.length===55&&FR.checks.every(x=>x.passed===true)&&FR.decoder_checks===258&&FM.decoder_checks===258);
 const cp=stem+"run/modules/00-"+short+"/evidence/compile.json",lp=stem+"run/modules/00-"+short+"/evidence/compile.log",
  compile=JSON.parse(F(failures,cp)),log=F(failures,lp);
 Q("original exact compile receipt equals custody report",compile,FR.compile);
 C("original compile failure binds exact failed source and unchanged audit",
  compile.status==="FAIL"&&compile.exit_code===1&&compile.source_sha256===pin(priorSource).sha256&&compile.audit_source_sha256===auditPin.sha256&&compile.log_sha256===pin(log).sha256&&log.includes("maximum number of heartbeats"));
 Q("actual original limits preserved",compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200});
 C("original strict one-thread command retained",compile.LEAN_NUM_THREADS==="1"&&compile.command[1]==="-DwarningAsError=true"&&compile.command[2]==="-j1");
 C("source packet original failure log exact",F(S.files,"context/R2_COMPILE.log")===log);
 Q("source packet failure manifest exact JSON",JSON.parse(F(S.files,"context/R2_FAILURE_MANIFEST.json")),FM);
 Q("source packet original failure report exact JSON",JSON.parse(F(S.files,"context/R2_FAILURE.json")),FR);
 const r2Result=JSON.parse(F(failures,stem+"run/result.json"));
 C("R2 actual result native1 accepted0",r2Result.status==="FAILED"&&r2Result.native_processes===1&&r2Result.accepted_modules.length===0);
 const originalPrefix="history/e17-original-51940486598/",firstM=JSON.parse(F(D,originalPrefix+"MANIFEST.json")),
  firstF=JSON.parse(F(D,originalPrefix+"FAILURE.json"));
 C("first failure remains separate actual run",firstM.run===51940486598&&firstM.job===160589671444&&firstM.attempt===1&&firstM.candidate==="dc3228a793e6d297925c73be0557c37d8326ec10");
 C("first failure remains closed and seven members absent",firstM.original_intake.log===1&&firstM.original_intake.archive===0&&firstM.original_intake.status==="CLOSED"&&Object.keys(firstM.explicit_absent_members).length===7);
 for(const [name,fp] of Object.entries(firstM.files))Q("first failure custody pin "+name,pin(F(D,originalPrefix+name)),fp);
 Q("both source-failure records kept in proposal",P.preserved_original_failure.prior_failure,B.preserved_original_failure);
 C("current failure record correct actual parent and native absence",P.preserved_original_failure.commit===P.required_primary_parent&&P.preserved_original_failure.run===51944433947&&P.preserved_original_failure.file_count===32&&P.preserved_original_failure.explicit_absent_members===7);
 const originalControl=F(failures,stem+"prepare/packet/control.json"),originalCopy=F(failures,stem+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"),
  foundation=JSON.parse(F(D,"FOUNDATION_ORIGIN.json"));
 C("actual prepared baseline equals frozen prior control",originalControl===B.expected_prepared_control.content&&originalControl===F(D,oldPrefix+"EXPECTED_PREPARED_CONTROL.json"));
 Q("actual prepared baseline pin",pin(originalControl),P.baseline_actual_prepared_control);
 Q("actual Foundation copy pin",pin(originalCopy),P.baseline_actual_foundation_copy);
 C("actual Foundation origin unchanged",F(failures,stem+"prepare/packet/provenance/FOUNDATION_ORIGIN.json")===F(D,"FOUNDATION_ORIGIN.json"));
 Q("Foundation dependency identity matches retained actual origin",foundation.accepted_identity,spec.dependencies["P196.Foundations.LychrelDigitSums"]);
 C("Foundation is reused from exact original accepted carrier",foundation.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&foundation.root_acceptance_checkpoint==="1db26a67b36cd7574f89e80ca87987c8748c6426");
 for(const [suffix,key] of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
  const descriptor=foundation.material[suffix];
  C("actual Foundation descriptor "+suffix,descriptor.commit===foundation.carrier&&descriptor.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix)&&descriptor.sha256===foundation.accepted_identity[key]&&/^[0-9a-f]{40}$/.test(descriptor.git_blob));
 }
 function stageProjection(files,input,label){
  const staged={},known={};function add(path,body){C("unique independent staged path "+label+" "+path,!Object.hasOwn(staged,path));const q=typeof body==="string"?pin(body):body;staged[path]={bytes:q.bytes,sha256:q.sha256};if(typeof body==="string")known[path]=body;}
  for(const path of [P.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])add(path,F(files,path));
  for(const row of input.modules){
   const n=row.module.split(".").pop(),prefix="targets/"+n+"/";
   add("work/"+row.module.replaceAll(".","/")+".lean",F(files,"sources/"+n+".lean.txt"));
   add(row.audit_path,F(files,row.audit_path));
   for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"])add("provenance/"+prefix+name,F(files,prefix+name));
  }
  const origin=JSON.parse(F(files,"FOUNDATION_ORIGIN.json")),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){const z=origin.material[suffix];add("work/P196/Foundations/LychrelDigitSums"+suffix,z);copied.push({suffix,bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob});}
  for(const name of ["input.json","FOUNDATION_ORIGIN.json"])add("provenance/"+name,F(files,name));
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=J(receipt);add("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const control={schema:"p196-r91-mirrored-seventeen-nine-incoming-control-v1",status:input.status,
   modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,
   runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,
   files:Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]))};
  return {control,raw:J(control),copyRaw:receiptRaw,staged,known};
 }
 const oldProjection=stageProjection(B.files,oldSpec,"R2"),projection=stageProjection(D,spec,"R3");
 C("independent prior simulation equals actual original raw control",oldProjection.raw===originalControl);
 C("independent prior and current copy receipts equal original bytes",oldProjection.copyRaw===originalCopy&&projection.copyRaw===originalCopy);
 Q("new copy receipt still exact original",pin(projection.copyRaw),P.expected_foundation_copy_receipt);
 C("frozen expected copy receipt exact",F(D,"EXPECTED_FOUNDATION_COPY_RECEIPT.json")===originalCopy);
 C("independent current preparation exact raw11223",projection.raw===P.expected_prepared_control.content&&projection.raw===F(D,"EXPECTED_PREPARED_CONTROL.json"));
 Q("current preparation pin exact transfer",pin(projection.raw),T.prepared_control);
 C("current preparation exact59bb scope",pin(projection.raw).bytes===11223&&pin(projection.raw).sha256==="59bb49ac98f7de2fc28699c587f6750b18a4944d6841f97bdbecf72a08a0d6b9"&&Object.keys(projection.staged).length===16);
 const changedPrepared=Object.keys(projection.staged).filter(k=>!same(projection.staged[k],oldProjection.staged[k])).sort();
 const expectedChanged=[P.driver,"provenance/input.json","provenance/"+target+"ENDPOINTS.json","provenance/"+target+"SOURCE_PACKET.json","provenance/"+target+"support_source_review.json","work/"+module.replaceAll(".","/")+".lean"].sort();
 Q("only six staged identities change",changedPrepared,expectedChanged);
 for(const path of Object.keys(projection.staged).filter(k=>!expectedChanged.includes(k)))Q("all other prepared identities unchanged "+path,projection.staged[path],oldProjection.staged[path]);

 const template=F(D,"workflow.template.yml"),workflow=template.replace("__PAYLOAD_MANIFEST_SHA256__",P.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",pin(projection.raw).sha256);
 C("exact unchanged workflow template render",workflow===P.workflow.content);
 Q("rendered workflow immutable pin",pin(workflow),T.workflow);
 C("rendered workflow changes only one manifest and three control literals",
  workflow.replace(P.manifest.sha256,B.manifest.sha256).replaceAll(pin(projection.raw).sha256,B.expected_prepared_control.sha256)===B.workflow.content&&
  template.split("__PAYLOAD_MANIFEST_SHA256__").length===2&&template.split("__PREPARED_CONTROL_SHA256__").length===4);
 C("workflow preserves fixed cap and serialized job",workflow.includes("timeout-minutes: 210")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("permissions:\n  contents: read\n  actions: read"));
 C("workflow exact pinned actions and runtime authority unchanged",
  workflow.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&
  workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&
  workflow.includes("actions/artifacts/17786433755/zip"));
 C("no unresolved workflow binding placeholders",!workflow.includes("__PAYLOAD_MANIFEST_SHA256__")&&!workflow.includes("__PREPARED_CONTROL_SHA256__"));
 C("source-only author harness correction explicit",R.author_harness_correction.kind==="author-verifier-only"&&R.author_harness_correction.before==="failure.checks.every(x=>x.pass===true)"&&R.author_harness_correction.after==="failure.checks.every(x=>x.passed===true)"&&R.author_harness_correction.executable_controller_changed===false&&R.author_harness_correction.native_executed===false);
 Q("complete author harness failure history preserved",JSON.parse(F(D,"AUTHOR_HARNESS_HISTORY.json")).records,R.author_harness_history);
 for(const [name,raw] of [["builder",R.builder_program],["verifier",R.verifier_program],["freezer",R.freezer_program],["tree",R.tree_program],["hash",R.hash_program]])
  C("pure data-only saved "+name+" program",!/\btools\s*\.|fetch\s*\(|spawn_agent\s*\(|exec_command\s*\(/.test(raw));
 const utf8=H.utf8,sha1=H.sha1;
 const authorTrees=eval(R.tree_program+"\n;computeGitTrees");
 const authorCode=eval(R.builder_program+"\n"+R.verifier_program+"\n"+R.freezer_program+"\n;({buildE17R3,verifyE17R3,finalizeE17R3})");
 const programs={builder:R.builder_program,verifier:R.verifier_program,freezer:R.freezer_program,guards:I.current_review_guards,node:R.node_program,hash:R.hash_program,tree:R.tree_program,reproduction_pin:pin(J(R))},
  toolsH={pinText:pin,computeGitTrees:authorTrees};
 const rebuilt=authorCode.buildE17R3(toolsH,I,programs),author=authorCode.verifyE17R3(toolsH,I,rebuilt),
  frozen=authorCode.finalizeE17R3(toolsH,I,rebuilt,author,programs,R.author_harness_history,R.author_harness_correction);
 C("saved author program data-only rerun724 passes",author.checks_passed===724&&author.checks.length===724&&author.checks.every(x=>x.pass===true));
 C("saved freezer data-only rerun282 passes",frozen.freeze.check_count===282&&frozen.freeze.checks.every(x=>x.pass===true));
 C("entire authored proposal reproduces byte-for-byte",frozen.raw===J(P));
 Q("full proposal reproduction pin",frozen.pin,T.proposal.complete_pin);
 C("separate independent tree agrees with author rerun",trees.root===frozen.proposal.computed_payload_tree);
 const findings=[
  "All278 payload files,277 strict-manifest entries and87 complete Git trees independently reproduce the frozen e005 root from exact leaf bytes.",
  "All217 old R2 payload bodies survive at their current path or exact history/e17-r2-controller path; no previous failure, review or raw control is overwritten.",
  "Exactly six reversible executable changes occur: source/review authority literals in driver and preparer, the current independent-delta guard block and metadata authority guard.",
  "All four driver functions and nine preparer helpers remain byte-identical. The preparer main differs only through the documented guard changes; the driver main is unchanged.",
  "The actual686-byte three-stage call span and full2118-byte run_stage helper are distinct, exact retained spans; whole engine/runtime hydrator/source policy are unchanged.",
  "Current R3 source16,201 and unchanged full1 audit3,630 are bound to the independent126+12 review. Original210+17 and prior74+8 reviews remain active separately checked authorities.",
  "The exact one private scalar-proof replacement reverses to the failed R2 source; private statement, public type/proof, complete audit and limits remain unchanged. Source mathematics is not independently re-proved by this controller review.",
  "All33 public arguments and the complete seven-row conditional output remain in the exact original expanded example. Both native and trimEnd/two-LF renderers reproduce the same audit.",
  "Only the accepted Foundation source/object/trace descriptors are copied. Old compilation and replay stay zero; the exact accepted Foundation identity and original copy receipt remain unchanged.",
  "The independent preparation projection reproduces the original R2 raw control before producing the current11223/59bb control; only six staged file identities change.",
  "Both complete32-file original failures remain separate, with seven explicit absent members each. R2 is actual run51944433947, compile failure after heartbeat exhaustion, native1/accepted0; no object/replay/audit is inferred.",
  "The required primary remains c564 actual failure custody, additional custody9ede, expected existing branch headcc49. These are reviewed inactive requirements, not fresh remote ref observations.",
  "The whole workflow template is unchanged; the rendered workflow changes only the manifest literal and three expected-control literals. Resource and workflow caps remain unchanged.",
  "Current independent-review/activation metadata must be archived outside the strict payload directory, preserving frozen membership.",
  "The saved author builder/verifier/freezer reproduce the complete8,248,905-byte proposal exactly using JavaScript only, after the separate independent checks.",
  "The author-only passed/pass harness correction and original failed harness text are preserved. It changed no controller, source, runtime or source-review guard.",
  "The complete proposal and reproduction identities are computed-only full blobs; all twelve genuine bounded part objects and their exact reassembly remain the transfer authority.",
  "Root retains candidate publication, fresh ref guards, activation and sole original intake. This review performs no Python/AST, native, old proof, provider-original or ref operation.",
  "No improved runtime or new source acceptance is claimed. The repaired source must pass its new strict compile, same-object replay and complete audit in the separately authorized original run."
 ];
 return {schema:"p196-e17-r3-independent-controller-review-v1",status:"PASS_INDEPENDENT_COMPLETE_RETRY_CONTROLLER_REVIEW",
  reviewer:"/root/direct196_frontier",delegated_by:"/root",controller_author:"/root/verification_route",
  packet:T.proposal.complete_pin,packet_full_blob_created:false,transfer:pin(J(T)),baseline:pin(I.baseline_raw),
  baseline_independent_review:pin(I.baseline_controller_review_raw),source_packet:pin(I.source_packet_raw),
  source_delta_review:pin(I.delta_review_raw),original_full_source_review:pin(originalReviewRaw),prior_r2_delta_review:pin(priorReviewRaw),
  module,endpoints:row.endpoints,scope,source:sourcePin,audit:auditPin,directory:P.directory,branch:P.branch,workflow_path:P.workflow_path,
  workflow:pin(workflow),manifest:pin(manifestRaw),prepared_control:pin(projection.raw),foundation_copy_receipt:pin(projection.copyRaw),
  payload_file_count:278,payload_tree:trees.root,tree_count:87,payload_file_pins:allPins,baseline_retention:retained,
  recipes,functions:functionPins,native_stage_block:pin(native),run_stage:pin(runStage),protected_controls:immutableControls.map(path=>({path,pin:pin(F(D,path))})),
  required_primary_parent:P.required_primary_parent,proposed_additional_commit_parents:P.proposed_additional_commit_parents,expected_existing_branch_head:P.expected_existing_branch_head,
  current_source_native_executions:0,source_arithmetic_rereviewed:false,source_repairs_requested:[],controller_repairs_requested:[],
  original_failures:{r2:P.preserved_original_failure,first:P.preserved_original_failure.prior_failure},
  original_source_failure_record:compile,current_preparation_changed_files:changedPrepared,
  check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,
  author_reproduction:{checks:author.checks_passed,freeze_checks:frozen.freeze.check_count,complete_packet_exact:true},
  transport_evidence:E,execution:{javascript_data_review:true,pure_author_reproduction:true,generated_python:false,python_ast:false,host:false,lean:0,checker:0,old_native:0,new_native:0,provider_original_acquisition:0,ref_mutation:0},
  candidate_binding_performed:false,limitations:["Static inactive-controller review only.","No current source native acceptance or runtime improvement is inferred.","Fresh parent/ref checks, immutable candidate binding and activation remain Root-owned.","Original failure evidence was reused from exact immutable custody; no provider original was reacquired."]
 };
}
