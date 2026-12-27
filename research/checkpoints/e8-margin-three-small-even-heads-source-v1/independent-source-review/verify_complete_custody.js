function verifyHead46Custody(I,H,G){
const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
const M=I.manifest.json,C=I.custody.json,P=I.packet.json,A=I.author.json,W=I.whole.json;
ck("candidate:binding",C.candidate.commit===I.config.candidate&&C.candidate.tree===I.config.tree&&C.candidate.sole_parent===I.config.parent&&W.candidate===I.config.candidate&&W.tree===I.config.tree);
ck("manifest:52-complete-primary",M.payload_count===52&&M.payloads.length===52&&I.readbacks.length===52&&M.payload_bytes===2224589);
ck("manifest:unique-paths",new Set(M.payloads.map(x=>x.path)).size===52);
ck("manifest:byte-sum",M.payloads.reduce((s,x)=>s+x.bytes,0)===M.payload_bytes&&C.payload_bytes===M.payload_bytes&&C.payload_count===52);
for(const x of M.payloads){const r=I.readbacks.find(y=>y.path===x.path);ck("primary-readback:"+x.path,!!r&&r.full_readback&&eq(pin(x),pin(r)));}
const expected=[...P.files.map(x=>({path:P.checkpoint_path+"/"+x.path,...x.pin})),{path:P.checkpoint_path+"/SOURCE_PACKET.json",...I.packet.pin}];
ck("manifest:all-candidate-payloads",expected.length===48&&expected.every(x=>M.payloads.some(y=>y.path===x.path&&eq(pin(y),pin(x)))));
ck("manifest:closure-only-extras",M.payloads.filter(x=>!expected.some(y=>y.path===x.path)).length===4&&M.payloads.filter(x=>!expected.some(y=>y.path===x.path)).every(x=>x.role==="CLOSURE_EVIDENCE"));
for(const [key,artifact]of [["source_packet",I.packet],["source",I.source],["api",I.api],["dependencies",I.dependencies],["author",I.author],["whole_tree",I.whole],["manifest",I.manifest]])ck("custody-pin:"+key,eq(C[key],artifact.pin));
ck("author-checks-qualified",C.static_check_count===1167&&C.whole_check_count===377&&W.check_count===377&&C.source_compiled===false&&C.native_result===null&&C.runtime_input_admission===null);
ck("whole:48-additions",W.addition_count===48&&W.changed_canonical_node_count===11&&W.overwrite_count===0&&W.deletion_count===0);
for(const r of I.authority_readbacks.json.records){const actual=I.authorities[r.pin.git_blob];ck("external-authority:"+r.role,!!actual&&eq(actual.pin,r.pin));}
ck("extra-core-accepted-source",I.frame_core.pin.sha256===I.dependencies.json.original622_records["P196.PeriodicCapGluing.Core"].source_sha256);
ck("extra-adapter-accepted-source",I.frame_adapter.pin.sha256===I.dependencies.json.original622_records["P196.N76LiteralBridge.Adapter"].source_sha256);
ck("frame-target-left-preserves-length",I.frame_core.text.includes("targetLeft := List.replicate f.targetLeft.length vPrev"));
ck("frame6-exact-accepted-table-alias",I.frame_adapter.text.includes("theorem frame6_eq : tableFrame 6 = f6 := rfl"));
ck("frame7-exact-accepted-table-alias",I.frame_adapter.text.includes("theorem frame7_eq : tableFrame 7 = f7 := rfl"));
return{schema:"p196.head46-independent-complete-custody-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length};
}
