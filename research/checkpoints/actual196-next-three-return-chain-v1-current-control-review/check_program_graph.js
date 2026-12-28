
function checkPrograms(F,baselineController,baselineUnion,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),C=JSON.parse(F["scope.json"]),P=JSON.parse(F["PROJECT_CLOSURE.json"]),U=JSON.parse(F["PROVIDER_UNION124.json"]),D=JSON.parse(F["PROGRAM_DELTA.json"]),CD=JSON.parse(F["CONTROL_DELTA.json"]),code=F["prepare_next_history_gate.py"],M=JSON.parse(F["CORE_MANIFEST.json"]);
 const names=["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier","P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"];
 ck("105 complete source files",M.file_count===105&&Object.keys(M.files).length===105);
 for(const [n,p]of Object.entries(M.files))ck("whole current pin "+n,same(H(F[n]),p));
 const oldPrograms={};
 for(const e of D.programs){let s=F[e.file];ck("current program pin "+e.file,same(H(s),e.after));for(const f of [...e.frames].reverse()){ck("inverse frame "+e.file+"/"+f.id,s.split(f.after).length-1===f.count);s=s.split(f.after).join(f.before);}
 oldPrograms[e.file]=s;ck("whole program inverse "+e.file,same(H(s),e.before));let t=s;for(const f of e.frames){ck("forward frame "+e.file+"/"+f.id,t.split(f.before).length-1===f.count);t=t.split(f.before).join(f.after);}ck("whole program forward "+e.file,t===F[e.file]);}
 ck("exact23/2/2/4 program frames",same(D.programs.map(x=>x.frames.length),[23,2,2,4]));
 ck("whole actual61ca controller",oldPrograms["prepare_next_history_gate.py"]===baselineController);
 const oldMetadata={};for(const e of CD.metadata_pairs){ck("current metadata pin "+e.file,same(H(F[e.file]),e.after));oldMetadata[e.file]=reverseMetadata(F[e.file],e,ck);ck("whole metadata inverse "+e.file,same(H(oldMetadata[e.file]),e.before));}
 ck("five metadata pairs",CD.metadata_pairs.length===5);
 const before=receiverBlocks(baselineController),after=receiverBlocks(code),bm=methods(before.NativeGate),am=methods(after.NativeGate);
 ck("28 top-level boundaries",Object.keys(after).length===28&&same(Object.keys(before),Object.keys(after)));
 ck("7 method boundaries",Object.keys(am).length===7&&same(Object.keys(bm),Object.keys(am)));
 ck("four changed callable bodies",same(Object.keys(after).filter(n=>before[n]!==after[n]),["load_scope","bind_control_review","preflight","NativeGate"]));
 ck("only native execute changes",same(Object.keys(am).filter(n=>bm[n]!==am[n]),["execute"]));
 for(const n of Object.keys(after))ck("callable literal or exact delta "+n,before[n]===after[n]||["load_scope","bind_control_review","preflight","NativeGate"].includes(n));
 for(const n of Object.keys(am))ck("method literal or exact delta "+n,bm[n]===am[n]||n==="execute");
 ck("literal complete prepare49954",before.prepare===after.prepare&&H(after.prepare).bytes===49954);
 ck("literal strict stage5290",bm.stage===am.stage&&H(am.stage).bytes===5290&&H(am.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");

 const oldPins=pythonJSON(baselineController,"INPUT_PINS"),pins=pythonJSON(code,"INPUT_PINS"),changed=Object.keys(pins).filter(n=>!same(pins[n],oldPins[n]));
 ck("69 identical input names",Object.keys(pins).length===69&&same(Object.keys(pins).sort(),Object.keys(oldPins).sort()));
 ck("exact7 changed inputs",same(changed.sort(),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","git_origin_cache.py","source_review_contract.py"].sort()));
 for(const [n,p]of Object.entries(pins))ck("runtime input complete pin "+n,same(H(F[n]),p));
 const roles=pythonJSON(after.bind_control_review,"expected");ck("72 complete runtime roles",Object.keys(roles).length===72&&Object.values(roles).every(n=>typeof F[n]==="string"));
 ck("exact new source packet",pythonJSON(code,"SOURCE_PACKET")==="research/checkpoints/actual196-next-three-nongrowing-return-chain-native-preparation");
 ck("exact3 module constant",same(pythonJSON(code,"EXPECTED_MODULES"),names)&&same(C.targets.map(x=>x.module),names));
 ck("exact14 endpoint constant",same(pythonJSON(code,"EXPECTED_ENDPOINTS"),C.targets.flatMap(x=>x.endpoints))&&C.targets.flatMap(x=>x.endpoints).length===14);
 ck("canonical target hash",H(canonical(C.targets)).sha256===pythonJSON(code,"TARGET_DESCRIPTOR_SHA"));
 ck("fixed3/14/124/9 scope",C.new_module_count===3&&C.new_endpoint_count===14&&C.old_module_count===124&&C.new_native_stages===9&&C.provider_union_count===124);
 ck("unarmed current scope",C.source_commit===null&&C.activation_base===null&&C.root_control_review===null&&C.independent_control_review===null&&C.status==="PREPARED_CURRENT_CONTROLS_PENDING");
 ck("literal five freeze fields",/^FREEZE_FIELDS=\{"status","source_commit","activation_base","root_control_review","independent_control_review"\}$/m.test(code));
 ck("complete124 provider union literal",F["PROVIDER_UNION124.json"]===baselineUnion&&U.providers.length===124&&U.provider_count===124&&U.source_object_files===248);
 ck("127 nodes244 edges",P.project_order.length===127&&Object.keys(P.project_edges).length===127&&Object.values(P.project_edges).reduce((n,a)=>n+a.length,0)===244);
 ck("exact seven-field projection and filtered graph",projectDataValid(P,U,C.targets));
 for(const n of [...P.old_modules,...P.new_modules]){const deps=n.imports.filter(x=>x.startsWith("P196."));ck("complete node adjacency "+n.module,same(P.project_edges[n.module],deps));ck("ordered dependencies "+n.module,deps.every(d=>P.project_order.indexOf(d)>=0&&P.project_order.indexOf(d)<P.project_order.indexOf(n.module)));}
 for(const n of ["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Foundations.LychrelDigitSums"]){ck("empty project-only Std row "+n,same(P.project_edges[n],[]));const bad=structuredClonePortable(P);bad.project_edges[n]=["Std"];ck("reject former Std defect "+n,!projectDataValid(bad,U,C.targets));}
 const bad=structuredClonePortable(P);bad.old_modules[122].source.git_blob=null;ck("reject stale Task16 projection",!projectDataValid(bad,U,C.targets));
 ck("Task33 excluded and no missing closure",!P.project_order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction")&&same(P.unselected_dependencies,[])&&P.native_reexecution_of_old===0);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-v1-next3-independent-program-graph-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,oldPrograms,oldMetadata,roles,inputs:pins};
}
