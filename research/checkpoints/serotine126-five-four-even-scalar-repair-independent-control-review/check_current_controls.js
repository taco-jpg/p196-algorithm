function reviewCurrentFive(I,H,PY,D,checkSources,reconstruct){
const checks=[],C=(id,ok,evidence=null)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
const pin=(t,p)=>["bytes","sha256","git_blob"].every(k=>H(t)[k]===p[k]);
const F=I.files,B=I.baseline,core=I.identity.core,gate=I.identity.gate,scope=JSON.parse(F["scope.json"]),contract=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]);
const rel=p=>p.slice(gate.length+1),json=p=>JSON.parse(F[p]);
for(const r of I.core_bindings)C("current full file "+r.path,pin(F[r.path],r.pin)&&r.binding.commit===core&&r.binding.entry.sha===r.pin.git_blob);
C("complete 116-file current inventory",Object.keys(F).length===116&&I.core_bindings.length===116);
for(const r of I.baseline_bindings)C("prior immutable baseline "+r.path,pin(B[r.path],r.pin)&&r.binding.entry.sha===r.pin.git_blob);
C("actual current core tree",I.meta.core.sha===core&&I.meta.core.tree.sha===I.identity.core_tree);
C("actual core parent vector",eq(I.meta.core.parents.map(x=>x.sha),I.identity.core_parents));
const modules=["FourElevenEvenThirdIncomingProfile","TwoFiveUpperEvenIncomingProfile","TwoSixteenElevenObstruction","Actual196WidthPositiveClock","ElevenThreeNineIncomingProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x);
C("exact fixed ordered five modules",eq(scope.targets.map(x=>x.module),modules));
C("fixed five/full5/fifteen/old6 counts",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===6);
C("unfrozen current scope",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.activation_base===null);
const rows=scope.targets.map(t=>({role:t.module.split(".").pop(),source:F[rel(t.source_path)],audit:F[rel(t.audit_path)],report:JSON.parse(F[t.original_source_review.local_file]),report_text:F[t.original_source_review.local_file],report_pin:t.original_source_review,expected_imports:t.imports,expected_source_commit:t.source_origin_commit}));
const source=checkSources(rows,H);checks.push(...source.checks.map(x=>({...x,evidence:null})));
const locators=Object.fromEntries(rows.map(x=>[x.role,{commit:x.report_pin.commit,path:x.report_pin.path}]));
const expected=reconstruct(rows,source.extracted,locators,JSON.parse(B["PROJECT_CLOSURE.json"]),gate,H);
C("independent descriptor reconstruction",expected.target_descriptor_sha256===I.identity.descriptor&&eq(expected.targets,scope.targets));
C("independent full type inventory",expected.inventory_text===F["FULL_TYPE_INVENTORY.json"]);
C("independent project closure",expected.project_text===F["PROJECT_CLOSURE.json"]);
C("all complete full types unchanged",F["FULL_TYPE_INVENTORY.json"]===B["FULL_TYPE_INVENTORY.json"]);
C("whole project closure unchanged",F["PROJECT_CLOSURE.json"]===B["PROJECT_CLOSURE.json"]);

const oldScope=JSON.parse(B["scope.json"]);
C("other four exact target descriptors",eq(scope.targets.slice(1),oldScope.targets.slice(1)));
for(let i=1;i<5;i++)for(const key of ["source_path","audit_path"])C("unchanged target"+(i+1)+" "+key,F[rel(scope.targets[i][key])]===B[rel(oldScope.targets[i][key])]);
const repair=json("SOURCE_PROOF_REPAIR_BINDINGS.json"),before=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],after=rows[0].source,frame=repair.private_body_frame;
const fBefore=frame.before??frame.old,fAfter=frame.after??frame.new;
C("whole source before/after",repair.complete_source_before===before&&repair.complete_source_after===after);
C("unique private repair frame",before.split(fBefore).length===2&&after.split(fAfter).length===2);
C("source repair full forward inverse",before.replace(fBefore,fAfter)===after&&after.replace(fAfter,fBefore)===before);
const bd=D(before),ad=D(after);
C("all seventeen full headers unchanged",bd.length===17&&ad.length===17&&eq(bd.map(x=>[x.name,x.raw_type]),ad.map(x=>[x.name,x.raw_type])));
C("only named private proof changed",eq(ad.filter(x=>bd.find(y=>y.name===x.name)?.text!==x.text).map(x=>x.name),["growing_four_even_third"]));
C("public proof byte-identical",eq(bd.filter(x=>!x.private).map(x=>x.text),ad.filter(x=>!x.private).map(x=>x.text)));
C("whole target1 audit unchanged",rows[0].audit===B["sources/ImportedAudit1.lean.txt"]);
C("measured proof expansion bytes",H(after).bytes-H(before).bytes===284);
C("current corrected source pair",scope.targets[0].source_origin_commit===I.identity.current_pair&&scope.targets[0].audit_origin_commit===I.identity.current_pair);
C("current genuine source review origin",scope.targets[0].original_source_review.commit===I.identity.current_source_peer);
for(const b of I.source_origins)C("actual origin "+b.module+" "+b.role,b.binding.entry.sha===b.expected_git&&b.binding.commit===b.origin_commit);
const delta=json("CONTROL_DELTA.json"),code=F["prepare_affine_nine_consumers_gate.py"],oldCode=B["prepare_affine_nine_consumers_gate.py"],patch=delta.controller.patches[0];
C("one controller zero workflow patches",delta.controller.patches.length===1&&delta.workflow.patches.length===0);
C("exact descriptor constant replacement",patch.before==='TARGET_DESCRIPTOR_SHA="8a744f99fafc45ddd16b13325634f4b99ae7f8360663ea86304f4b40143eb303"'&&patch.after==='TARGET_DESCRIPTOR_SHA="'+I.identity.descriptor+'"');
C("whole controller forward inverse",oldCode.split(patch.before).length===2&&code.split(patch.after).length===2&&oldCode.replace(patch.before,patch.after)===code&&code.replace(patch.after,patch.before)===oldCode);
C("complete controller frames",delta.controller.complete_before===oldCode&&delta.controller.complete_after===code&&pin(oldCode,delta.controller.before)&&pin(code,delta.controller.after));
const wf="research-serotine95-affine-nine-consumers.yml.txt";
C("whole workflow unchanged",F[wf]===B[wf]&&delta.workflow.complete_before===B[wf]&&delta.workflow.complete_after===F[wf]);

const br=PY(oldCode),ar=PY(code),fb=json("FUNCTION_BINDINGS.json").controller;
C("thirty-five exact region identities",br.length===35&&ar.length===35&&eq(br.map(x=>[x.name,x.kind]),ar.map(x=>[x.name,x.kind])));
for(let i=0;i<ar.length;i++)C("unchanged runtime region "+ar[i].name,ar[i].body===br[i].body&&fb.regions[i].name===ar[i].name&&pin(br[i].body,fb.regions[i].before)&&pin(ar[i].body,fb.regions[i].after)&&fb.regions[i].unchanged===true);
C("thirty-two whole callables and two closures",ar.filter(x=>x.kind==="def"&&x.name.split(".").length<3).length===32&&ar.filter(x=>x.name.split(".").length===3).length===2);
for(const path of ["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","INTAKE.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"])C("unchanged original custody "+path,F[path]===B[path]);
const project=json("PROJECT_CLOSURE.json"),grafts=json("ORIGINAL_GIT_BINDINGS.json").grafts,base=json("BASELINE_BINDINGS.json"),excluded=base.actual_accepted_exclusions;
C("six existing original modules",project.old_module_count===6&&project.old_modules.length===6);
C("111 metadata-bound original grafts",grafts.length===111&&I.old_grafts.length===111&&I.old_grafts.every(x=>x.binding.entry.sha===x.expected.git_blob&&x.payload_read===false));
C("unchanged original-member subtree",I.meta.gate.tree.some(x=>x.path==="original-members"&&x.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"));
C("fifty-five measured exclusions",excluded.length===55&&eq(excluded,json("NATIVE_ATTEMPT_LINEAGE.json").known_accepted_targets_excluded));
const excludedNames=excluded.map(x=>typeof x==="string"?x:x.module);
C("no accepted module selected again",modules.every(x=>!excludedNames.includes(x)));
C("no new original intake selected",json("READINESS.json").original_intake_required===false&&json("READINESS.json").old_original_imports===6);
const failure=JSON.parse(I.saved_failure.find(x=>x.key==="ORIGINAL_RESULT.json").content);
C("actual failed attempt result",failure.checks_passed===97&&failure.checks_failed===0&&failure.accepted_module_count===0);
C("first failed and four unattempted",eq(failure.partition.failed,[modules[0]])&&eq(failure.partition.unattempted,modules.slice(1))&&failure.partition.accepted.length===0);
C("failed source was never credited",json("NATIVE_ATTEMPT_LINEAGE.json").prior.accepted_module_count===0&&base.acceptance_count_is_measured_not_predicted===true);
for(const [role,q]of Object.entries(contract.roles))C("current native review role "+role,pin(F[rel(q.path)],q));
C("exact eight native review roles",eq(Object.keys(contract.roles).sort(),["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer"].sort()));
C("native report contract schema/status",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
C("native report fixed counts and descriptor",contract.new_module_count===5&&contract.new_endpoint_count===5&&contract.new_native_stages===15&&contract.old_module_count===6&&contract.target_descriptor_sha256===I.identity.descriptor);
C("current report bindings remain unset in source core",contract.reviewed_commit===null&&contract.source_snapshot===null&&contract.blockers.length===0);

const commits=I.meta.commits;
function reaches(start,target){const seen=new Set(),todo=[start];while(todo.length){const x=todo.pop();if(x===target)return true;if(seen.has(x))continue;seen.add(x);const m=commits[x];if(m)todo.push(...m.parents.map(y=>y.sha));}return false;}
for(const r of I.ancestry)C("actual ancestry "+r.requested.sha,r.actual.sha===r.requested.sha&&r.actual.tree.sha===r.requested.tree&&eq(r.actual.parents.map(x=>x.sha),r.requested.parents));
C("inactive measured retirement is an ancestor",reaches(core,I.identity.inactive_base));
for(const t of scope.targets)for(const sha of [t.source_origin_commit,t.audit_origin_commit,t.original_source_review.commit])C("selected actual ancestor "+t.module+" "+sha,reaches(core,sha));
for(const sha of json("REACHABILITY_REQUIREMENTS.json").required_current_source_review_finals)C("actual current source final ancestor "+sha,reaches(core,sha));
for(const frame of json("METADATA_DELTA.json").frames){const origin=I.metadata_frame_origins.find(x=>x.path===frame.path);C("complete metadata frame "+frame.path,frame.complete_after===F[frame.path]&&pin(frame.complete_before,frame.before_pin)&&pin(frame.complete_after,frame.after_pin)&&origin.binding.entry.sha===H(frame.complete_before).git_blob);}
C("twelve complete core metadata frames",json("METADATA_DELTA.json").frames.length===12);
const dif=I.tree_deltas;
C("actual core delta seventy-two adds sixteen changes",dif.core.files.length===88&&dif.core.files.filter(x=>x.status==="added").length===72&&dif.core.files.filter(x=>x.status==="modified").length===16&&dif.core.files.every(x=>x.path.startsWith(gate+"/")));
C("actual sole-core binding parent",I.meta.binding.sha===I.identity.binding&&eq(I.meta.binding.parents.map(x=>x.sha),[core]));
C("actual sole-binding final parent",I.meta.final.sha===I.identity.final&&eq(I.meta.final.parents.map(x=>x.sha),[I.identity.binding])&&I.meta.final.tree.sha===I.identity.final_tree);
const records=I.documentary,docs=Object.fromEntries(records.filter(x=>x.version==="binding").map(x=>[x.path,x.text]));
for(const r of records)C("complete documentary version "+r.version+"/"+r.path,pin(r.text,r.pin)&&r.binding.entry.sha===r.pin.git_blob);
const fd=JSON.parse(docs["FINAL_BINDING_DELTA.json"]),changes=[];
function leaf(a,b,path=[]){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){return[...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>leaf(a[k],b[k],path.concat(k)));}return[{path,before:a,after:b}];}
for(const fr of fd.frames){C("full final-binding frame "+fr.path,fr.complete_before===F[fr.path]&&fr.complete_after===docs[fr.path]&&pin(fr.complete_before,fr.before_pin)&&pin(fr.complete_after,fr.after_pin));changes.push(...leaf(JSON.parse(fr.complete_before),JSON.parse(fr.complete_after)).map(x=>({file:fr.path,...x})));}
C("four frames six null-to-core leaves",fd.frames.length===4&&changes.length===6&&changes.every(x=>x.before===null&&x.after===core));
const orderedLeaves=xs=>[...xs].sort((a,b)=>(a.file+"/"+a.path.join("/")).localeCompare(b.file+"/"+b.path.join("/")));
C("actual recorded binding leaves",eq(orderedLeaves(changes),orderedLeaves(fd.changed_json_leaves)));
C("binding changes exactly prescribed six documents",eq(dif.binding.files.map(x=>rel(x.path)).sort(),["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"].sort())&&dif.binding.files.every(x=>x.status==="modified"));
C("final is only receipt replacement",dif.final.files.length===1&&rel(dif.final.files[0].path)==="PUBLICATION_READBACK.json"&&dif.final.files[0].status==="modified");

const receipt=JSON.parse(records.find(x=>x.version==="final").text),coreReceipt=JSON.parse(docs["CORE_READBACK_RECEIPT.json"]),finalContract=JSON.parse(docs["CONTROL_REVIEW_CONTRACT.json"]),finalScope=JSON.parse(docs["scope.json"]);
C("binding contract names exact source core",finalContract.reviewed_commit===core&&finalContract.source_snapshot===core&&fd.required_reviewed_commit===core&&fd.source_snapshot===core);
C("final native roles unchanged",eq(finalContract.roles,contract.roles)&&finalContract.target_descriptor_sha256===I.identity.descriptor);
C("unfrozen final scope and no assumed approval",finalScope.status==="UNFROZEN"&&finalScope.source_commit===core&&finalScope.root_control_review===null&&finalScope.independent_control_review===null&&finalScope.activation_base===null);
C("complete 116-row author readback inventory",coreReceipt.complete_readbacks.length===116&&coreReceipt.complete_readbacks.every(x=>x.commit===core&&x.read_completely===true&&pin(F[rel(x.path)],x)&&x.actual_entry.sha===x.git_blob));
for(const old of I.inherited){C("actual inherited receipt "+old.path,pin(old.text,old.pin)&&old.binding.entry.sha===old.pin.git_blob);}
for(const old of fd.inherited_receipt_replacements){const actual=I.inherited.find(x=>x.path===old.path);C("full inherited replacement "+old.path,old.complete_before===actual.text&&pin(old.complete_before,old.before_pin)&&eq(old,coreReceipt.inherited_receipt_replacements.find(x=>x.path===old.path)));}
const oldReceipt=I.inherited.find(x=>x.path==="PUBLICATION_READBACK.json");
C("complete historical publication receipt retained",F[rel(receipt.prior_publication_receipt.complete_preserved_copy)]===oldReceipt.text&&pin(oldReceipt.text,receipt.prior_publication_receipt));
C("final author read counts",receipt.complete_core_reads===116&&receipt.complete_binding_reads===6&&receipt.total_pre_receipt_complete_versions===122);
C("author checks reproduced separately",I.author_reproduction.checks_passed===382&&I.author_reproduction.checks_failed===0&&I.author_generated.all_exact===true&&I.author_generated.generated===78);
C("all 26 input parts authenticated",I.author_input_parts===26&&I.author_input_pin.bytes===3732962);
C("fifty-five exclusions have explicit module names",excludedNames.every(x=>typeof x==="string"&&x.startsWith("P196."))&&new Set(excludedNames).size===55);
C("no review native/original/binary/ref actions",Object.values(I.authority).every(x=>x===0));
return{schema:"p196-independent-current-five-control-checks-v1",reviewed_commit:core,status:checks.every(x=>x.status==="PASS")?"CURRENT_CONTROL_CHECKS_PASS":"CURRENT_CONTROL_CHECKS_FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL"),source_contract_result:source,independent_descriptor:expected.target_descriptor_sha256,independent_full_type_inventory:expected.inventory,independent_project_closure:expected.project,source_proof_reexecution:false,production_controller_execution:false,native_acceptance:false};
}

