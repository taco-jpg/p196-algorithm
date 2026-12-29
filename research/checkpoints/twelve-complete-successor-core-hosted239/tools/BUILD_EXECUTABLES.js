function build239Executables(B,I,L,H){
 const P=H.fingerprint,C={packet:"research/checkpoints/twelve-complete-successor-core-hosted239",workflow:".github/workflows/p196-twelve-complete-successor-core.yml",rootdir:"p196-twelve-complete-successor-core-hosted",result_schema:"p196-twelve-complete-successor-native239-result-v1",pass_status:"PASS_TWELVE_COMPLETE_SUCCESSOR_CORE",grant_status:"ROOT_APPROVED_TWELVE_COMPLETE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"};
 const module="OneEightLow111TwelveCompleteSuccessor",src=P(I.source),aud=P(I.audit),peer=P(I.source_peer_main),imports=I.source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
 const commandLines=raw=>raw.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 const queryRows=(raw,namespace)=>commandLines(raw).map(l=>l.startsWith("#check ")?["check",namespace+"."+l.slice(7)]:["axioms",namespace+"."+l.slice(14)]);
 const targets=[{module,source_origin_handoff:P(I.source_descriptor).git_blob_sha1,source_review_blob:peer.git_blob_sha1,source_review_scope:"Genuine Uniform148 current comparisons/21 assessments on unchanged original17 source/full17 literal,2+2 outputs. Historical failed/pending supplier observations remain exact; current accepted231repair02,232,238repair02 are separately whole-bound. No source suite repeated. Native239 remains pending.",source_pin:[src.bytes,src.sha256],source_git_sha1:src.git_blob_sha1,source_imports:imports,source_commands:commandLines(I.source),source_queries:queryRows(I.source,"P196.Research."+module),audit_pin:[aud.bytes,aud.sha256],audit_git_sha1:aud.git_blob_sha1,audit_imports:[module],audit_commands:commandLines(I.audit),audit_queries:queryRows(I.audit,"P196.Research."+module+"Audit"),literal_declarations:1,source_review_publication_status:"GENUINE_UNIFORM148_21_SOURCE_ONLY_ACTUAL_SUPPLIERS_BOUND_NATIVE239_PENDING",source_review_publication:"a387c04dc6701bd358304748fd6d324dedb8f6bf",source_review_path:"research/checkpoints/twelve-complete-successor-source239",source_peer_descriptor:P(I.source_peer_descriptor).git_blob_sha1,source_peer_readback:P(I.source_peer_readback).git_blob_sha1,source_peer_member_index:P(I.source_peer_index).git_blob_sha1}];
 let runner=B["HOSTED_RUNNER.py"],workflow=B["HOSTED_WORKFLOW.yml.txt"];const rg=[],wg=[];
 const replace=(kind,label,before,after,count=1)=>{let raw=kind==="runner"?runner:workflow;if(before===after||raw.split(before).length-1!==count)throw Error("Exact replacement "+label);raw=raw.split(before).join(after);(kind==="runner"?rg:wg).push({label,before,after,count});if(kind==="runner")runner=raw;else workflow=raw;};
 const line=(raw,prefix)=>{const a=raw.split("\n").filter(l=>l.startsWith(prefix));if(a.length!==1)throw Error("Unique line "+prefix);return a[0];};
 replace("runner","current sole239 scope",runner.split("\n")[1],'"""Sole239 complete Q12 successor with39 exact accepted providers; no provider replay, repository build, ref write, or credential use."""');
 replace("runner","fresh packet",line(runner,"PACKET = "),'PACKET = "'+C.packet+'"');
 replace("runner","55 admitted identity body",line(runner,"PHYSICAL_CUSTODY = "),"PHYSICAL_CUSTODY = ("+L.identityPin.bytes+', "'+L.identityPin.sha256+'")');
 replace("runner","55 identity Git pin",line(runner,"PHYSICAL_CUSTODY_GIT = "),'PHYSICAL_CUSTODY_GIT = "'+L.identityPin.git_blob_sha1+'"');
 replace("runner","minimal selected39 union",line(runner,"SELECTED_PROVIDERS = "),"SELECTED_PROVIDERS = "+JSON.stringify(L.selected));
 replace("runner","sole239 full query target",line(runner,"TARGETS = "),"TARGETS = "+JSON.stringify(targets));
 for(const[label,before,after]of [
 ["historical55 count",'    require(len(recorded) == 52 and len({row["module"] for row in recorded}) == 52,','    require(len(recorded) == 55 and len({row["module"] for row in recorded}) == 55,'],
 ["selected39 count",'    require(len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36 and','    require(len(SELECTED_PROVIDERS) == 39 and len(set(SELECTED_PROVIDERS)) == 39 and'],
 ["carrier39 count",'    require(len(carriers) == 36 and len({row["module"] for row in carriers}) == 36 and','    require(len(carriers) == 39 and len({row["module"] for row in carriers}) == 39 and'],
 ["restore39 count",'        require(len(self.provider_paths) == 36, "Selected accepted providers did not all restore")','        require(len(self.provider_paths) == 39, "Selected accepted providers did not all restore")'],
 ["final39 count",'                    len(self.report["restored_accepted_objects"]) == 36)','                    len(self.report["restored_accepted_objects"]) == 39)'],
 ["authority39 count",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36,','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 39,'],
 ["identity55 filename","control/ACCEPTED_OBJECT_IDENTITIES_52.json","control/ACCEPTED_OBJECT_IDENTITIES_55.json"],
 ["result scope","p196-twelve-middle-successor-native238repair02-result-v1",C.result_schema],
 ["success label","PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR02_CORE",C.pass_status],
 ["fresh grant label","ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR02_CORE_ACCEPTED_OBJECTS_ONLY",C.grant_status]])replace("runner",label,before,after);
 const oldPin=P(B["HOSTED_RUNNER.py"]),newPin=P(runner),oldIdentity=JSON.parse(B["INPUT_BINDINGS.json"]).pins.identity52;
 for(const[label,before,after,count]of [
 ["workflow display","name: P196 sole twelve middle successor repair02 with admitted228 reuse","name: P196 sole complete Q12 successor with admitted231 232 238 reuse",1],
 ["packet activation and fetch","research/checkpoints/twelve-middle-successor-core-hosted238-repair02",C.packet,2],
 ["fresh concurrency","p196-twelve-middle-successor-repair02-core-single-root-custody","p196-twelve-complete-successor-core-single-root-custody",1],
 ["step label","Verify the exact activated runner and the sole repair02 twelve middle successor core","Verify the exact activated runner and the sole complete Q12 successor core",1],
 ["owned output root","p196-twelve-middle-successor-repair02-core-hosted",C.rootdir,2],
 ["runner whole SHA",oldPin.sha256,newPin.sha256,2],
 ["workflow self-binding",".github/workflows/p196-twelve-middle-successor-repair02-core.yml",C.workflow,1],
 ["mandatory artifact","p196-twelve-middle-successor-repair02-core-native-","p196-twelve-complete-successor-core-native-",1],
 ["identity55 bootstrap file","ACCEPTED_OBJECT_IDENTITIES_52.json","ACCEPTED_OBJECT_IDENTITIES_55.json",2],
 ["identity55 bootstrap whole binding",'assert len(custody)=='+oldIdentity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldIdentity.sha256+'"','assert len(custody)=='+L.identityPin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+L.identityPin.sha256+'"',1]])replace("workflow",label,before,after,count);
 return{C,targets,runner,workflow,runner_groups:rg,workflow_groups:wg};
}
