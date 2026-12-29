function buildRepairExecutables(B,H) {
 const C={packet:"research/checkpoints/twelve-middle-successor-core-hosted238-repair01",workflow:".github/workflows/p196-twelve-middle-successor-repair01-core.yml",rootdir:"p196-twelve-middle-successor-repair01-core-hosted",result_schema:"p196-twelve-middle-successor-native238repair01-result-v1",pass_status:"PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE",grant_status:"ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY"};
 const originalTargetLine=B.runner.split("\n").find(s=>s.startsWith("TARGETS = ")),targets=JSON.parse(originalTargetLine.slice(10)),t=targets[0],sp=H.fingerprint(B.source);
 t.source_origin_handoff="bb6bc6b950117c7d20c815944249f9ce8068ad0b";
 t.prior_source_peer_descriptor=t.source_peer_descriptor;delete t.source_peer_descriptor;
 t.prior_source_peer_readback=t.source_peer_readback;delete t.source_peer_readback;
 t.prior_source_peer_carrier=t.source_peer_carrier;delete t.source_peer_carrier;
 t.prior_source_review_blob=t.source_review_blob;t.source_review_blob="cc20062a465d4591f805a45854f5a47014182e54";
 t.source_review_publication="b528f9d7fd90955cb1be6576fc5e1b62ef90c03f";
 t.source_review_path="research/checkpoints/twelve-middle-successor-source238-repair01/independent_review/INDEPENDENT_SOURCE_REVIEW.json";
 t.source_review_scope="Genuine Root120 current comparisons/15 assessments PASS for the exact ten-helper proof-only repair. Prior Uniform254/22 source authority is retained without rerun. All19 original headers, other18 bodies, full18/17 literals and4+4 outputs remain exact. No native or performance claim; current controls review and fresh Root797 authority remain required.";
 t.source_pin=[sp.bytes,sp.sha256];t.source_git_sha1=sp.git_blob_sha1;t.source_review_publication_status="GENUINE_ROOT_CURRENT_SOURCE_REPAIR_RECEIPT_WHOLE_BOUND_NATIVE_PENDING";
 const runnerGroups=[
 {label:"repair scope docstring",before:'"""Sole238 twelve-middle successor with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',after:'"""Sole238repair01 twelve-middle successor with36 exact accepted providers; no provider replay, repository build, ref write, or credential use."""'},
 {label:"distinct operative packet",before:'PACKET = "research/checkpoints/twelve-middle-successor-core-hosted238"',after:"PACKET = "+JSON.stringify(C.packet)},
 {label:"exact repaired target and composite source provenance",before:originalTargetLine,after:"TARGETS = "+JSON.stringify(targets)},
 {label:"distinct native report schema",before:'"p196-twelve-middle-successor-native238-result-v1"',after:JSON.stringify(C.result_schema)},
 {label:"distinct successful result label",before:'"PASS_TWELVE_MIDDLE_SUCCESSOR_CORE"',after:JSON.stringify(C.pass_status)},
 {label:"fresh repair-specific grant status",before:'"ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"',after:JSON.stringify(C.grant_status)}];
 const apply=(s,gs)=>{for(const g of gs){if(s.split(g.before).length-1!==(g.count||1))throw new Error(g.label);s=s.split(g.before).join(g.after);}return s;};
 const runner=apply(B.runner,runnerGroups),rp=H.fingerprint(runner);
 const workflowGroups=[
 {label:"workflow display name",before:"name: P196 sole twelve middle successor with admitted228 reuse",after:"name: P196 sole twelve middle successor repair01 with admitted228 reuse"},
 {label:"distinct packet activation and fetch root",before:"research/checkpoints/twelve-middle-successor-core-hosted238",after:C.packet,count:2},
 {label:"distinct repair concurrency scope",before:"p196-twelve-middle-successor-core-single-root-custody",after:"p196-twelve-middle-successor-repair01-core-single-root-custody"},
 {label:"repair step label",before:"Verify the exact activated runner and the sole twelve middle successor core",after:"Verify the exact activated runner and the sole repaired twelve middle successor core"},
 {label:"fresh owned output root",before:"p196-twelve-middle-successor-core-hosted",after:C.rootdir,count:2},
 {label:"exact repaired runner SHA in bootstrap and grant",before:H.fingerprint(B.runner).sha256,after:rp.sha256,count:2},
 {label:"distinct workflow self-binding",before:".github/workflows/p196-twelve-middle-successor-core.yml",after:C.workflow},
 {label:"distinct mandatory artifact scope",before:"p196-twelve-middle-successor-core-native-",after:"p196-twelve-middle-successor-repair01-core-native-"}];
 return{C,targets,runner,workflow:apply(B.workflow,workflowGroups),runnerGroups,workflowGroups};
}
