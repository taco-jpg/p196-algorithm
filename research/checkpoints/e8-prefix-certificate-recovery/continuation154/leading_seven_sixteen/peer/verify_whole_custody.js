function verifyLeading716Custody(input,bodies,G,verifyWhole) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error("FAIL "+id);};
 const pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
 function get(p){const t=bodies[p.git_blob];c("ordinary body present "+p.git_blob,typeof t==="string");c("ordinary full identity "+p.git_blob,eq(G.textPin(t),pin(p)));return t;}
 const j=p=>JSON.parse(get(p));
 const s=input.subject,p=j(input.packet),w=j(input.author_whole),m=j(input.author_manifest),cu=j(input.author_custody),h=j(input.author_handoff),pub=j(input.author_publication);
 const intent=j(input.candidate_intent),ci=j(input.author_closure_intent),fresh=j(input.fresh_bindings),runtime=j(input.runtime_checkout),canonical=j(input.author_canonical_inputs);
 c("fixed candidate identity",fresh.candidate.sha===s.candidate&&fresh.candidate.tree.sha===s.tree);
 c("fixed ROOT152 identity",fresh.fixed_parent.sha===s.parent.commit&&fresh.fixed_parent.tree.sha===s.parent.tree);
 c("executed Prefix baseline identity",fresh.executed_baseline.sha==="0da2ba0ee4fefeb58f41a12787e152ebfe59115c"&&fresh.executed_baseline.tree.sha==="b1c2075f8f1c6540916e0b5929d589f18e3ce497");
 const norm=xs=>xs.map(x=>({path:x.path,mode:x.mode||"100644",type:x.type||"blob",sha:x.sha||x.pin.git_blob})).sort((a,b)=>a.path.localeCompare(b.path));
 const additions=[...p.pre_packet_additions,...p.metadata_additions,{path:p.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:input.packet.git_blob}];
 c("packet complete additions",eq(norm(additions),norm(intent.entries)));
 c("whole complete additions",eq(norm(w.additions),norm(intent.entries)));
 c("handoff complete additions",eq(norm(h.complete_candidate_additions),norm(intent.entries)));
 c("55 additive entries",intent.entries.length===55&&intent.entries.filter(x=>x.type==="blob").length===54&&intent.entries.filter(x=>x.type==="tree").length===1);
 c("14 complete changed nodes",intent.nodes.length===14);
 for(const n of intent.nodes){if(n.base_sha){const t=fresh.trees[n.base_sha];c("fresh base present "+n.path,!!t);c("fresh base canonical "+n.path,G.treeHash(t.tree)===n.base_sha);c("fresh base equals intent "+n.path,eq(norm(t.tree),norm(n.base_entries)));}}
 const candidate=verifyWhole(intent,{fixed_parent:s.parent.commit,trees:fresh.trees},fresh.candidate,G,runtime.paths.map(x=>x.path));
 for(const x of runtime.paths){const r=fresh.candidate_runtime[x.path];c("runtime mode/type "+x.path,!!r&&r.mode===x.mode&&r.type===x.type);c("runtime exact Git pin "+x.path,r.sha===x.pin.git_blob);c("runtime exact byte length "+x.path,r.size===x.pin.bytes);}
 c("87 runtime paths",runtime.paths.length===87&&Object.keys(fresh.candidate_runtime).length===87);
 c("78 inherited paths",runtime.paths.filter(x=>x.origin==="UNCHANGED_EXACT_ROOT152_LEAF").length===78);
 c("9 current controls or aliases",runtime.paths.filter(x=>x.origin==="NEW_EXACT_CONTROL_OR_ALIAS").length===9);
 for(const x of canonical.executed_baseline.paths){const r=fresh.baseline_runtime[x.path];c("executed baseline complete leaf "+x.path,!!r&&r.mode===x.entry.mode&&r.type===x.entry.type&&r.sha===x.entry.sha);c("executed baseline byte length "+x.path,r.size===x.entry.size);}
 c("executed baseline complete 87 paths",Object.keys(fresh.baseline_runtime).length===87&&canonical.executed_baseline.paths.length===87);
 c("source graft exact metadata",intent.entries.some(x=>x.path==="reports/research/EightSevenSixteenCrop623Source01/52214056762"&&x.type==="tree"&&x.sha==="c2e1a91d287a3efb61bb456dc238f48237f5a00e"));
 c("opaque source alias exact metadata",intent.entries.some(x=>x.path==="research/ci/e8_seven_sixteen_crop623_native01_v1/assets/seven_sixteen_crop623_source.bundle"&&x.sha==="61e443c92009bc46fa2339ab50e3ba38eb5f14e2"));
 for(const z of [m,cu,h]){c("current candidate in metadata "+z.schema,z.candidate.commit===s.candidate&&z.candidate.tree===s.tree&&z.candidate.sole_parent===s.parent.commit);c("current packet in metadata "+z.schema,z.packet.git_blob===input.packet.git_blob);}
 c("71 ordinary author payloads",m.payload_count===71&&m.payloads.length===71);
 c("complete author payload bytes",m.total_payload_bytes===15640702&&m.payloads.reduce((n,x)=>n+x.pin.bytes,0)===15640702);
 c("unique author payload keys",new Set(m.payloads.map(x=>x.key)).size===71);
 for(const x of m.payloads){c("ordinary-only author payload "+x.key,x.ordinary_utf8===true);get(x.pin);}
 c("13 closure additions",ci.entries.length===13&&eq(norm(ci.entries),norm(pub.additions))&&eq(norm(ci.entries),norm(h.complete_closure_additions)));
 c("closure only permitted prefix",ci.entries.every(x=>x.path.startsWith(p.checkpoint+"/closure/")&&x.type==="blob"&&x.mode==="100644"));
 c("closure sole candidate parent",fresh.author_detached.parents.length===1&&fresh.author_detached.parents[0].sha===s.candidate);
 c("closure exact commit and tree",fresh.author_detached.sha===s.author_detached&&fresh.author_detached.tree.sha===s.author_detached_tree);
 const closure=verifyWhole(ci,{fixed_parent:s.candidate,trees:fresh.trees},fresh.author_detached,G,[]);
 for(const x of pub.additions){get(x.pin);}
 c("source remains uncompiled",cu.compiled===false&&cu.native_result===null&&h.actual_native_result===null);
 c("peer did not fetch original or opaque bodies",fresh.actions.original_reads===0&&fresh.actions.opaque_body_reads===0&&fresh.actions.local_source_commit_tree_reads===0);
 c("no proof or ref execution",fresh.actions.compiler_calls===0&&fresh.actions.proof_replay_calls===0&&fresh.actions.ref_mutations===0);
 return {schema:"p196.e8-leading716-native01.independent-whole-custody-checks.v1",status:"PASS",pass_count:checks.length+candidate.pass_count+closure.pass_count,fail_count:0,candidate_check_count:candidate.pass_count,author_closure_check_count:closure.pass_count,interface_custody_check_count:checks.length,checks,candidate_checks:candidate.checks,author_closure_checks:closure.checks,source_status:"UNCOMPILED",activation_owner:"root",actions:fresh.actions};
}
