"use strict";
const EXPECTED={"source":{"bytes":10453,"sha256":"1374d15196d25683e0d501ead78ed6946471b5042fae225e61c7209e225fba6a","git_blob":"0735ae17a66678a6197d6785a92257eed89e3bf2"},"PUBLIC_FINAL":{"bytes":7286,"sha256":"b46f257523589451028747e36208c9abad1b83ae718effc24a7b9e5b09d64848","git_blob":"043913d6c8dd45d207eb577995cc343385080fb9"},"FULL_FINAL":{"bytes":505122,"sha256":"6f1ff1c0c999da8ecbf5c7aa0f7a7b59110a8f4abffd43a5c521fde64a4157c6","git_blob":"267751f6ae14efde82dabed0bb8f9ff9e84d8fe6"},"api":{"bytes":141996,"sha256":"f9332ad998f8e4da69325345a24af7263e2a44e8769b5987171ea2cd0988fc73","git_blob":"24be9662548ed9f4b174a0584248f9842e0f0a4c"},"publicAudit":{"bytes":7224,"sha256":"2810ec1cfb0fece1041571cde15e6072358e4c6e8beed41fc9b4916b527a1d83","git_blob":"52d365fe8a6fc8032347ccc34e749f74f1135cb7"},"fullAudit":{"bytes":505060,"sha256":"73d304b31f2913978a820e08edc6fc4a872a13375971e76b02980f8cf32b00fd","git_blob":"89f743c90958235c073b18dad696a9964f7a8de9"},"AUTHOR_CHECKER":{"bytes":19221,"sha256":"28828f380acde2cf39dc8761401d469c2d8e5d4c1860f09c4c4afefac159d2c5","git_blob":"7263045907b93ddc3a1e028b279412d0b9af5f25"},"AUTHOR_CHECKS":{"bytes":521355,"sha256":"b1e6f8a371e56a7fde381b3c35250cb2ef3f9d2f884bf780b5948f41115ba76e","git_blob":"c2a9f0e7dbb8da39a673d93929bd74c7f15f0e8b"},"AUTHOR_INPUTS":{"bytes":6206,"sha256":"5104146e8af5f5c97bb13edd482ac4f16310247c2f3835c346cc32c5ce3615f2","git_blob":"0b6f8ca5ba5930208369b059f9da4b22301df79b"},"NAMESPACE_FINDING":{"bytes":13720,"sha256":"bcd4b5d937edb341bffa1f5fbdd4798f62d3b6ced1c5f92c36b5ad5103fddcce","git_blob":"31074c81b1e7790df8e9fdf9bfd77e29c55cd58b"},"HASH":{"bytes":2743,"sha256":"3d4b3c2f9dcf8e39375f5f6e9fc75fe61bf18a5ad2165a69b6017a0fb1d04a70","git_blob":"58836c0d968a29d2422532fc3d87d75da94588c2"},"SCANNER":{"bytes":2683,"sha256":"b78d0a27ab7ad70600158ee4e354a97082ddd84514196a687be9cfe0dfe78409","git_blob":"85caf0517ff51de4975e84d5772ea6df4ff6b7af"},"AUDIT_PARSER":{"bytes":2352,"sha256":"8785015dfe81a0e887323550d4aa8c0f6f5286b58110016b8fe94de11bc086b4","git_blob":"ee957a31dab15c6531688033c4309525b19ccf26"},"NS_API":{"bytes":144029,"sha256":"9a75c0a7ac76efae6091609ac2966f9060a430c4f288e526c5a8ec0246533acf","git_blob":"8dffb9f7902ce6983b0f80ce2e82e32598a882c3"},"NS_INVERSE":{"bytes":2165,"sha256":"124d1f99cf51844038e40d6eefe576aafafa36d0b81f63b50feeabd4f8019d61","git_blob":"cacf5f9960cbfd831ccbe5f599439408f0486c06"},"NS_CHECKER":{"bytes":12243,"sha256":"84a4219b44d1b64c18e186063ccaeb4e100047379b382331e313ec78f640e68f","git_blob":"c5ea5770f63433355f3e14971b4793e127166c13"},"NS_CHECKS":{"bytes":10876,"sha256":"eb36cedb0b777b6703dc0de7ebe0249daab780c4b0f101f0fe303cabce2baf27","git_blob":"0b86045db12c2536b5a0481c0f0b7a9f86ef2b52"},"NS_INPUTS":{"bytes":8877,"sha256":"dc550607dae0a2aefd63245a4db4314badda69e4c7843948a7c03df35115deaa","git_blob":"ce4fea583e9b6885671fbb1f8632fa209c62a2c5"},"NS_COMPLETE":{"bytes":199263,"sha256":"d4bb724d19a6504e3dd6ee78b690938bb5c5007aca29a016a74d00f7234ae1f9","git_blob":"0d8ec221a660c4f230d066a3699d2e8999acb01d"},"NS_RECEIPT":{"bytes":4392,"sha256":"851f1548013cda270de0823fa440d98124f72171c98bb0fe55b5ac09f24ba891","git_blob":"5b718bf273944e24d7f27034a0e51d3b4f1e422e"},"NS_EDITS":{"bytes":1964,"sha256":"c15bcdbc6df157321e9a07c2a5cb5177904b6651bdb755a4ed26691bf5a24b3f","git_blob":"8db9387e427df90fdf157a8b08bb64f9472e3874"},"ZERO_PEER_COMPLETE":{"bytes":304882,"sha256":"53b8615dc17821181b56af3e16a29276e80f1ad17c6bfb7d857137ca7090fb2d","git_blob":"9962bd413bd7e44fa0938aa7e25e86b8db1fe117"}};
const H=Function(I.HASH)(),P=Function(I.AUDIT_PARSER)(),S=Function(I.SCANNER)();
const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const add=(id,pass)=>checks.push({id,pass:!!pass});
for(const [k,id] of Object.entries(EXPECTED))add("input."+k,eq(H.ident(I[k]),id));
const a=JSON.parse(I.NS_API),old=JSON.parse(I.api),v=JSON.parse(I.NS_INVERSE),c=JSON.parse(I.NS_COMPLETE),r=JSON.parse(I.NS_RECEIPT);
for(const k of ["public","private","used_imported_contracts","parent_joins","copied_private_declarations","primitive_requests","counts","inherited_full_audits","scope","execution","direct_imports"])add("API.literal."+k,eq(a[k],old[k]));
add("API.previous_correction_literal",eq(a.previous_correction,old.correction));
add("API.selected_source",eq(a.selected.source,H.ident(I.source)));
add("API.selected_public",eq(a.selected.public_audit,H.ident(I.PUBLIC_FINAL)));
add("API.selected_full",eq(a.selected.full_audit,H.ident(I.FULL_FINAL)));
for(const d of S.scan(I.source)){
 const x=[...a.public,...a.private].find(x=>x.name===d.name);
 add("API.current_source."+d.name,!!x&&x.declaration===d.declaration&&x.offset===d.offset&&x.owner===a.selected.source.git_blob);
}
const bodies={public:[I.publicAudit,I.PUBLIC_FINAL],full:[I.fullAudit,I.FULL_FINAL]};
add("inverse.two_spans",v.edits.length===2);
for(const x of v.edits){
 const [before,after]=bodies[x.name],e=x.edit,z=x.inverse;
 add("inverse."+x.name+".before_identity",eq(H.ident(before),x.before));
 add("inverse."+x.name+".after_identity",eq(H.ident(after),x.after));
 add("inverse."+x.name+".only_open",e.insert==="open Direct196Nongrowth.TwoEntryTenSelectedCutClassification\n\n"&&e.delete==="");
 add("inverse."+x.name+".forward",before.slice(0,e.offset_utf16)+e.insert+before.slice(e.offset_utf16)===after);
 add("inverse."+x.name+".reverse",after.slice(0,z.offset_utf16)+after.slice(z.offset_utf16+z.delete.length)===before&&z.delete===e.insert&&z.insert==="");
 const A=P.blocks(before),B=P.blocks(after);
 add("inverse."+x.name+".all_assertions_literal",A.length===B.length&&A.every((x,k)=>x.block===B[k].block&&x.query===B[k].query));
 add("inverse."+x.name+".namespace_precedes_all_own",B.filter(b=>b.query.startsWith("Direct196Nongrowth.TwoEntryTenSelectedCutClassification.")).every(b=>b.opens.includes("Direct196Nongrowth.TwoEntryTenSelectedCutClassification")));
}
add("custody.receipt_complete",eq(r.complete,H.ident(I.NS_COMPLETE)));
add("custody.seven_members",c.members.length===7);
for(const m of c.members)add("custody."+m.path,eq(H.ident(m.body),m.identity));
const refBodies={"SOURCE.lean.txt":I.source,"PUBLIC.lean.txt":I.PUBLIC_FINAL,"FULL.lean.txt":I.FULL_FINAL,"PEER_FINDING.json":I.NAMESPACE_FINDING,"NAMESPACE_EDITS.json":I.NS_EDITS};
add("custody.five_whole_references",c.whole_read_references.length===5);
for(const ref of c.whole_read_references)add("reference."+ref.path,eq(H.ident(refBodies[ref.path]),ref.identity));
const O={source:I.source,api:I.NS_API,inverse:I.NS_INVERSE,publicAudit:I.PUBLIC_FINAL,fullAudit:I.FULL_FINAL,priorAPI:I.api,priorPublic:I.publicAudit,priorFull:I.fullAudit,priorChecker:I.AUTHOR_CHECKER,priorChecks:I.AUTHOR_CHECKS,finding:I.NAMESPACE_FINDING};
const manifest=JSON.parse(I.NS_INPUTS);
for(const x of manifest.overlay)add("author_overlay_input."+x.key,eq(H.ident(O[x.key]),x.identity));
const B={};
for(const x of manifest.baseline){B[x.key]=I[x.key];add("author_baseline_input."+x.key,eq(H.ident(I[x.key]),x.identity));}
const reproduced=Function("I","B",I.NS_CHECKER)(O,B);
add("author_overlay.reproduced100",reproduced.total===100&&reproduced.passed===100&&reproduced.failed===0);
add("author_overlay.byte_exact",JSON.stringify(reproduced,null,2)+"\n"===I.NS_CHECKS);
add("author_baseline.reproduced4115",reproduced.baseline.checks===4115&&reproduced.baseline.passed===4115&&reproduced.baseline.byte_identical);
const peer=JSON.parse(I.ZERO_PEER_COMPLETE);
add("zero_peer.selected_same_source",peer.selected.source.git_blob==="45a7aada810b9bd07645d967bbfbff56f4ec96a8");
add("zero_peer.separate_reviewer",JSON.parse(peer.members.find(x=>x.path==="review/DECISION.json").body).reviewer==="390 /root/fence_binding_review");
add("zero_peer.source_only",peer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
for(const m of peer.members)add("zero_peer.member."+m.path,eq(H.ident(m.body),m.identity));
const failed=checks.filter(x=>!x.pass);
return{schema:"P196_CLASSIFIER_OVERLAY_INDEPENDENT_CHECKS_V1",status:failed.length?"FINDING":"PASS_SOURCE_API_ONLY_UNCOMPILED",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,execution:{cloud_js_source_data:true,native:0,host:0,provider:0,ref:0,enumeration:0}};
