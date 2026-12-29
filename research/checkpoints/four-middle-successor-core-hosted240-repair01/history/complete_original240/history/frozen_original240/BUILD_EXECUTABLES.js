function buildNative240Executables(B,H){
 const C={scope:"240",packet:"research/checkpoints/four-middle-successor-core-hosted240",workflow:".github/workflows/p196-four-middle-successor-core.yml",rootdir:"p196-four-middle-successor-core-hosted",result_schema:"p196-four-middle-successor-native240-result-v1",pass_status:"PASS_FOUR_MIDDLE_SUCCESSOR_CORE",grant_status:"ROOT_APPROVED_FOUR_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"};
 const line=B.runner.split("\n").find(s=>s.startsWith("TARGETS = ")),targets=JSON.parse(line.slice(10)),t=targets[0],sp=H.fingerprint(B.source),ap=H.fingerprint(B.audit);
 t.module="OneEightLow111FourMiddleSuccessor";t.source_origin_handoff="5ccc7e68f572f4b1f8624dea6c331f69c7b8a467";t.source_origin_publication="fd8261d51826324529fab0a7ff0f9c116a626602";
 t.source_review_blob="223b4ca84ff0630f10cc5031952c532fe0f76d2e";t.source_peer_descriptor="ecda86a2bb17805e9f3a148f15790c653bca24f3";t.source_peer_readback="ef1966b2344e878253719f3b8e54457431a50753";t.source_peer_carrier="ae64f6862718b5ff74c5cfb6a54da1f520783bfd";t.source_review_publication="a387c04dc6701bd358304748fd6d324dedb8f6bf";
 t.source_review_scope="Genuine Audit205 current comparisons/18 proof-interface assessments PASS for unchanged Root-authored Q4 middle source and full18/17 literals. Current CP corroborates these exact pins. Cap authored only this adapter. No source suite rerun or native acceptance; current controls review and fresh Root797 authority remain required.";
 t.source_pin=[sp.bytes,sp.sha256];t.source_git_sha1=sp.git_blob_sha1;t.audit_pin=[ap.bytes,ap.sha256];t.audit_git_sha1=ap.git_blob_sha1;
 for(const kind of["source","audit"]){const s=B[kind],namespace=[...s.matchAll(/^namespace\s+(\S+)/gm)][0][1];t[kind+"_commands"]=s.split("\n").filter(l=>l.trimStart().startsWith("#"));t[kind+"_queries"]=t[kind+"_commands"].map(l=>l.startsWith("#check ")?["check",namespace+"."+l.slice(7)]:["axioms",namespace+"."+l.slice(14)]);t[kind+"_imports"]=[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);}
 t.source_review_publication_status="GENUINE_INDEPENDENT_AUDIT_SOURCE_RECEIPT_WHOLE_BOUND_NATIVE_PENDING";
 const rg=[
 {label:"current sole240 docstring",before:'"""Sole238 twelve-middle successor with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',after:'"""Sole240 four-middle successor with36 exact accepted providers; no provider replay, repository build, ref write, or credential use."""'},
 {label:"distinct240 operative packet",before:'PACKET = "research/checkpoints/twelve-middle-successor-core-hosted238"',after:"PACKET = "+JSON.stringify(C.packet)},
 {label:"exact current target/source/audit/query/provenance",before:line,after:"TARGETS = "+JSON.stringify(targets)},
 {label:"native240 result schema",before:'"p196-twelve-middle-successor-native238-result-v1"',after:JSON.stringify(C.result_schema)},
 {label:"native240 pass label",before:'"PASS_TWELVE_MIDDLE_SUCCESSOR_CORE"',after:JSON.stringify(C.pass_status)},
 {label:"native240 fresh approval label",before:'"ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"',after:JSON.stringify(C.grant_status)}];
 const apply=(s,gs)=>{for(const g of gs){if(s.split(g.before).length-1!==(g.count||1))throw new Error(g.label);s=s.split(g.before).join(g.after);}return s;};
 const runner=apply(B.runner,rg),rp=H.fingerprint(runner);
 const wg=[
 {label:"current workflow display name",before:"name: P196 sole twelve middle successor with admitted228 reuse",after:"name: P196 sole four middle successor with admitted228 reuse"},
 {label:"distinct240 packet paths",before:"research/checkpoints/twelve-middle-successor-core-hosted238",after:C.packet,count:2},
 {label:"distinct240 concurrency",before:"p196-twelve-middle-successor-core-single-root-custody",after:"p196-four-middle-successor-core-single-root-custody"},
 {label:"current step label",before:"Verify the exact activated runner and the sole twelve middle successor core",after:"Verify the exact activated runner and the sole four middle successor core"},
 {label:"fresh240 owned output root",before:"p196-twelve-middle-successor-core-hosted",after:C.rootdir,count:2},
 {label:"exact240 runner hashes",before:H.fingerprint(B.runner).sha256,after:rp.sha256,count:2},
 {label:"current240 workflow self-binding",before:".github/workflows/p196-twelve-middle-successor-core.yml",after:C.workflow},
 {label:"distinct240 mandatory artifact",before:"p196-twelve-middle-successor-core-native-",after:"p196-four-middle-successor-core-native-"}];
 return{C,targets,runner,workflow:apply(B.workflow,wg),runnerGroups:rg,workflowGroups:wg};
}
