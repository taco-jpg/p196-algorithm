function verifyMarginThreeClosure(I,H,G){
 const checks=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const M=I.manifest.json,C=I.custody.json,P=I.packet.json,W=I.whole.json,A=I.api.json,S=I.source.text,cfg=I.config;
 ck("subject:exact-candidate-and-parent",C.candidate===cfg.candidate&&C.tree===cfg.tree&&C.sole_parent===cfg.parent&&P.sole_parent===cfg.parent&&P.parent_tree===cfg.parent_tree);
 ck("manifest:exact-33-primary",M.payload_count===33&&M.payloads.length===33&&I.readbacks.length===33&&M.payload_bytes===1543055);
 ck("manifest:exact-byte-sum",M.payloads.reduce((s,x)=>s+x.pin.bytes,0)===1543055&&C.payload_bytes===1543055);
 ck("manifest:unique-primary-roles",new Set(M.payloads.map(x=>x.role)).size===33);
 for(const p of M.payloads){const r=I.readbacks.find(x=>x.role===p.role),a=I.artifacts[p.pin.git_blob];ck("complete-primary:"+p.role,!!r&&r.full_readback&&eq(r.pin,p.pin)&&!!a&&eq(G.textPin(a.text),p.pin));}
 const expected=[...P.ordinary_payloads,{role:"packet",path:P.checkpoint+"/SOURCE_PACKET.json",additional_paths:[],pin:I.packet.pin}];
 ck("manifest:all-31-primary-candidate-roles",expected.length===31&&expected.every(x=>M.payloads.some(p=>p.role===x.role&&eq(p.pin,x.pin))));
 ck("manifest:two-closure-only-payloads",M.payloads.filter(x=>!expected.some(y=>y.role===x.role)).map(x=>x.role).sort().join(",")==="author,whole");
 ck("manifest:complete-physical-candidate-mapping",eq(M.complete_candidate_additions,expected)&&eq(W.files,expected));
 ck("candidate:33-additive-leaves",expected.reduce((s,x)=>s+1+x.additional_paths.length,0)===33&&W.addition_count===33&&W.changed_node_count===10);
 for(const[key,a]of [["packet",I.packet],["author",I.author],["whole",I.whole],["full_inventory",I.manifest]])ck("custody-pin:"+key,eq(C[key],a.pin));
 ck("custody:foundation-source-and-api",eq(C.sources[0],I.source.pin)&&eq(C.apis[0],I.api.pin)&&eq(C.dependencies[0],I.dependencies.pin));
 ck("custody:truthful-uncompiled",C.native_acceptance===null&&C.runtime_input_map===null&&C.status.includes("UNCOMPILED"));
 ck("private-hazard:no-foreign-PrefixTrace",!S.includes("PrefixTrace")&&!/\.(?:left_low|low|high|step)\b/.test(S));
 ck("private-hazard:all-own-private-aliases-are-theorems",A.private_aliases.every(x=>x.supplier.kind==="theorem"&&x.supplier.private===true));
 ck("private-hazard:clamp-projection-is-conjunction",A.complete_supplier_declarations.find(x=>x.name==="returning_phase_six_zero_first_cap").header.includes("=0 ∧")&&S.includes("have first7 : A 7 8=10 := clamp.2.1"));
 ck("private-hazard:end-pair-is-conjunction",S.includes("have end_pair : L 7 12=0 ∧ H 7 13=0"));
 ck("private-hazard:frame-field-uses-accepted-interface",I.local.text.includes(".lowIn")&&I.local.text.includes(".highIn")&&S.includes("(rightFrameAt 7).lowIn")&&S.includes("(rightFrameAt 7).highIn"));
 for(const m of I.membership){for(const map of m.maps){const r=I.maps[map.name];ck("accepted-map-membership:"+m.module+":"+map.name,!!r&&!!r.json[m.module]===map.present);}}
 ck("accepted-map-membership:no-shared-map-proven",Object.keys(I.maps).every(name=>!I.membership.every(x=>x.maps.find(y=>y.name===name).present)));
 return{schema:"p196.margin-three-seam-ports-independent-custody-and-field-hazard-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,scope:"Exact author custody, concrete foreign-private-field hazard, retained accepted-map membership. No compiler or map construction."};
}
