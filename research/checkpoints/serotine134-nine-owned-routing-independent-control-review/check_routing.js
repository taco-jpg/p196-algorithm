
function reviewRoutingCore(B,C,E,A,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),P=n=>JSON.parse(C[n]),Q=n=>JSON.parse(B[n]);
 const old=E.old_branch,next=E.new_branch,core=A.core.sha,meta=A.core,git=A.core_git,contract=P("CONTROL_REVIEW_CONTRACT.json");
 ck("actual current core and requested sole parent",core==="fae998114ae56f7db8bc41434d632c34dec585dd"&&git.sha===core&&git.tree.sha==="7a794257ad90bf4347a6d47835d26da55584ce7b"&&eq(git.parents.map(x=>x.sha),[E.base]));
 ck("actual inactive baseline identity",A.base.sha===E.base&&A.base.tree.sha==="9dce08541a5574906eb87e1ce1a5a66272b7d5c1");
 ck("exact23 documentary/runtime paths only",meta.files.length===23&&meta.files.filter(x=>x.status==="added").length===10&&meta.files.filter(x=>x.status==="modified").length===13&&meta.files.every(x=>x.filename.startsWith(E.prefix+"/")));
 const normalized=x=>x.filter(e=>e.type==="blob").map(({path,mode,type,sha,size})=>({path,mode,type,sha,size})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("author baseline path inventory matches actual whole tree",eq(normalized(E.base_gate_entries),normalized(A.base_entries)));
 ck("all103 immutable baseline texts available",Object.keys(B).length===103&&E.baseline_text_references.length===103);
 for(const r of E.baseline_text_references){const x=A.base_entries.find(x=>x.path===r.relative_path);ck("baseline exact body and path "+r.relative_path,r.commit===E.base&&r.path===E.prefix+"/"+r.relative_path&&samePin(H(B[r.relative_path]),r)&&x?.sha===r.git_blob&&x?.size===r.bytes);}
 const manifest=P("CURRENT_FILE_PINS.json");
 ck("all113 complete current core texts",Object.keys(C).length===113&&manifest.files.length===112);
 for(const f of manifest.files){const n=f.path.slice(E.prefix.length+1),x=A.core_entries.find(x=>x.path===n);ck("current full text and tree "+n,f.path===E.prefix+"/"+n&&samePin(H(C[n]),f)&&x?.sha===f.git_blob&&x?.size===f.bytes);}
 ck("current manifest itself exact to actual tree",A.core_entries.find(x=>x.path==="CURRENT_FILE_PINS.json")?.sha===H(C["CURRENT_FILE_PINS.json"]).git_blob);
 const route=[["prepare_nine_union91_gate.py",'BRANCH="'+old+'"','BRANCH="'+next+'"'],["scope.json",'"activation_branch": "'+old+'"','"activation_branch": "'+next+'"'],["research-serotine134-nine-source-union91.yml.txt","branches: ["+old+"]","branches: ["+next+"]"]];
 const D=P("CONTROL_DELTA.json");
 ck("three complete routing frames",D.behavioral_change_count===3&&D.frames.length===3);
 for(const[n,beforeToken,afterToken]of route){const f=D.frames.find(f=>f.path===E.prefix+"/"+n);ck("independent whole forward/inverse "+n,B[n].split(beforeToken).length===2&&C[n].split(afterToken).length===2&&B[n].replace(beforeToken,afterToken)===C[n]&&C[n].replace(afterToken,beforeToken)===B[n]);ck("published full frame pins "+n,f?.before===B[n]&&f?.after===C[n]&&samePin(f.before_pin,H(B[n]))&&samePin(f.after_pin,H(C[n]))&&f.before_token===beforeToken&&f.after_token===afterToken);}
 const oldScope=Q("scope.json"),scope=P("scope.json");ck("only activation_branch JSON leaf changes",eq({...scope,activation_branch:oldScope.activation_branch},oldScope)&&scope.activation_branch===next);
 ck("exact authorized owned branch",next==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&old==="research/serotine134-nine-source-union91-native-20261224");
 ck("fresh owned ref remained retired snapshot",A.owned_ref.ref==="refs/heads/"+next&&A.owned_ref.object.sha===E.expected_owned_head&&E.expected_owned_head==="6717ac211722e0d960cf8058c2b521c9c7338982");
 ck("source core has no installed NINE or ONE native workflow",A.workflow_scope.no_installed_nine===true&&A.workflow_scope.no_installed_root_native===true&&A.workflow_scope.matching_owned_workflows.length===1&&A.workflow_scope.matching_owned_workflows[0].path==="research-serotine95-metadata.yml");
 ck("current core has no .github delta",meta.files.every(x=>!x.filename.startsWith(".github/")));
 function blocks(text){const lines=text.split(/(?<=\n)/),out={},starts=[];let offset=0;for(const line of lines){if(line.startsWith("def ")||line.startsWith("class ")){const name=line.slice(line.startsWith("def ")?4:6).split(/[(:]/)[0];starts.push({name,offset});}offset+=line.length;}for(let i=0;i<starts.length;i++)out[starts[i].name]=text.slice(starts[i].offset,starts[i+1]?.offset??text.length);return out;}
 const oldBlocks=blocks(B[route[0][0]]),newBlocks=blocks(C[route[0][0]]),F=P("FUNCTION_BINDINGS.json");
 ck("same27 complete top-level callable regions",eq(Object.keys(oldBlocks),Object.keys(newBlocks))&&Object.keys(oldBlocks).length===27);
 for(const n of Object.keys(oldBlocks))ck("whole inherited callable "+n,oldBlocks[n]===newBlocks[n]&&F.old_callables.some(f=>f.name===n&&f.unchanged&&samePin(f.baseline,H(oldBlocks[n]))&&samePin(f.current,H(newBlocks[n]))));
 ck("whole strict NativeGate class inherited exactly",oldBlocks.NativeGate===newBlocks.NativeGate&&F.strict_stage_body_equal===true);


 const preserved=["restore_union91.py","original_provider.py","restore_original_members.py","PROVIDER_UNION.json","FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","RECEIVING_BINDING.json","RECEIVED_1912.json","RECEIVER_EXPECTED_PLAN.json","NATIVE_1912_EXPECTED.json","CARRIER85_MANIFEST.json","CARRIER85_INVENTORY.json","CARRIER85_NATIVE_ACCEPTANCES.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","minimal-dependency-closure.json"];
 for(const n of preserved)ck("entire inherited runtime/provider input "+n,C[n]===B[n]);
 const stableSources=Object.keys(B).filter(n=>n.startsWith("sources/")),stableReviews=Object.keys(B).filter(n=>n.startsWith("reviews/"));
 ck("exact18 source/audit files and9 genuine reports",stableSources.length===18&&stableReviews.length===9);
 for(const n of [...stableSources,...stableReviews])ck("complete source/API document unchanged "+n,C[n]===B[n]);
 const originalContract=Q("CONTROL_REVIEW_CONTRACT.json");
 ck("same17 runtime role names",Object.keys(contract.roles).length===17&&eq(Object.keys(contract.roles),Object.keys(originalContract.roles)));
 for(const [role,p]of Object.entries(contract.roles)){const n=p.path.slice(E.prefix.length+1);ck("current exact role "+role,p.path===originalContract.roles[role].path&&samePin(H(C[n]),p));if(!["controller","workflow"].includes(role))ck("inherited unchanged role "+role,eq(p,originalContract.roles[role]));}
 for(const role of ["root","independent"]){
  const evidence=A.historical_controls[role],report=JSON.parse(evidence.body);
  ck("actual historical full report "+role,samePin(H(evidence.body),evidence.pin)&&evidence.origin.commit===E.historical_controls.find(x=>x.role===role).commit);
  ck("historical approval binds old source "+role,report.reviewed_commit===E.old_core&&report.schema===contract.required_report_schema&&report.status===contract.required_status&&report.checks_failed===0&&report.checks_passed===(role==="root"?586:1515));
  for(const [name,p]of Object.entries(originalContract.roles))ck("historical role exact baseline "+role+"/"+name,report[name].path===p.path&&samePin(report[name],p)&&samePin(H(B[p.path.slice(E.prefix.length+1)]),p));
 }
 ck("fresh approval is not borrowed from historical reports",P("ROUTING_SUPERSESSION.json").historical_controls.every(x=>x.current_routing_approval===false)&&contract.current_approval===false);
 for(const [field,value]of Object.entries({new_module_count:9,new_endpoint_count:9,old_module_count:91,new_native_stages:27,provider_union_count:91,legacy_module_count:6,legacy_graft_count:111,old_builds:0,old_replays:0,new_tool_builds:0,new_trace_files:0,new_ledger_entries:0,receiver_original_requests_in_this_gate:0}))ck("fixed current scope "+field,scope[field]===value);
 ck("all target order and descriptors exactly preserved",eq(scope.targets,oldScope.targets)&&scope.targets.length===9);
 ck("all full endpoint identities exactly preserved",scope.targets.flatMap(t=>t.endpoints).length===9&&eq(scope.targets.map(t=>t.endpoints),oldScope.targets.map(t=>t.endpoints)));
 ck("all111 legacy graft identities preserved without payload reads",eq(manifest.legacy_grafts,Q("CURRENT_FILE_PINS.json").legacy_grafts)&&manifest.legacy_grafts.length===111&&manifest.legacy_grafts.every(g=>{const p=g.path.startsWith(E.prefix+"/")?g.path.slice(E.prefix.length+1):g.path,e=A.core_entries.find(x=>x.path===p);return e?.sha===g.git_blob&&e?.size===g.bytes;}));
 ck("91 provider union count and complete body exact",P("PROVIDER_UNION.json").providers.length===91&&C["PROVIDER_UNION.json"]===B["PROVIDER_UNION.json"]);
 ck("verified1912 ready descriptor unchanged",P("RECEIVED_1912.json").status==="VERIFIED"&&C["RECEIVED_1912.json"]===B["RECEIVED_1912.json"]);
 ck("only5 scope freeze fields retained",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("prepared scope cannot execute",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("both fresh current reviews required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true);
 for(const token of ['scope["activation_branch"]==BRANCH','os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH','review["reviewed_commit"]==scope["source_commit"]','git("rev-parse",scope["source_commit"]+":"+tracked)','assert len(reviewers)==len(set(reviewers))==2','assert scope["status"]=="FROZEN"'])ck("unchanged exact runtime routing/approval guard "+token,C[route[0][0]].includes(token));
 for(const text of ["fetch-depth: 2","contents: read","actions: read",'LEAN_NUM_THREADS: "1"',"ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200","if: always()"])ck("unchanged workflow boundary "+text,C[route[2][0]].includes(text));
 ck("workflow paths and concurrency remain NINE",C[route[2][0]].includes("group: p196-serotine134-nine-source-union91")&&C[route[2][0]].includes(E.prefix+"/prepare_nine_union91_gate.py"));
 ck("whole author returned runner476/0 and23 outputs",A.author_reproduction.checks_passed===476&&A.author_reproduction.checks_failed===0&&A.author_reproduction.generated_core_files_exact===23&&A.author_reproduction.baseline_input_files_exact===103);
 ck("original NINE authorship and new routing independence disclosed",A.participation.original_nine_author==="R134"&&A.participation.routing_author==="Incoming"&&A.participation.routing_source_authorship===false&&A.participation.old_broad_review_rerun===false);
 ck("current review performs no native or payload operation",Object.values(A.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-nine-routing-independent-current-checks-v1",status:failed.length?"BLOCKED":"CURRENT_ROUTING_SOURCE_PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,reviewed_commit:core,behavioral_changes:3,unchanged_controller_regions:Object.keys(oldBlocks),historical_root_checks:586,historical_independent_checks:1515,current_author_checks_separate:476,source_audit_changes:0,source_scope:[9,9,91,27],native_executed:false};
}
