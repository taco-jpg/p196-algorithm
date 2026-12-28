function(rows,K,h,packet,api,D,oldApi,oldReview,src,oldSrc,H,G){
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}),checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const get=role=>load(K[role]),txt=role=>load(K[role]+"Text");
 for(const r of rows){const p=G.textPin(load(r.key+"Text"));check("full payload git "+r.role,p.git_blob===r.pin.git_blob);check("full payload digest "+r.role,p.sha256===r.pin.sha256&&p.bytes===r.pin.bytes);}
 const from="  by_contra hn\n",to="  apply Classical.byContradiction\n  intro hn\n";
 check("one actual unsupported command",oldSrc.split(from).length===2);
 check("exact one-region forward repair",oldSrc.replace(from,to)===src);
 check("exact one-region reverse repair",src.replace(to,from)===oldSrc);
 check("exact30byte delta",G.textPin(src).bytes-G.textPin(oldSrc).bytes===30);
 check("current source exact",eq(G.textPin(src),pin(h.source))&&eq(pin(api.source),pin(h.source))&&eq(pin(D.source),pin(h.source)));
 check("old source exact",eq(G.textPin(oldSrc),pin(h.exact_change.old_source)));
 check("saved strict failure exact",txt("strict_log").includes("236:3: error: unknown tactic")&&get("failed_target").status==="failed"&&get("failed_target").stage==="strict_compile");
 check("no endpoint split credit",h.observed_failure.split_endpoint_credit===false&&h.observed_failure.source01_module_accepted===false);
 check("no known unsupported command remains",!/^\s*by_contra\b/m.test(src));
 check("no introduced trust hole",!/^\s*(?:axiom|sorry|admit)\b/m.test(src));
 check("unchanged imports",eq(api.imports,oldApi.imports));check("unchanged options",eq(api.options,oldApi.options));check("unchanged actual index contract",eq(api.actual_index_contract,oldApi.actual_index_contract));
 check("17 complete own declarations",api.own_declarations.length===17&&oldApi.own_declarations.length===17);let changed=0;
 for(const d of api.own_declarations){const old=oldApi.own_declarations.find(x=>x.name===d.name);check("own full span "+d.name,src.slice(d.start_utf16,d.end_utf16)===d.text&&eq(G.textPin(d.text),d.pin));check("own full header "+d.name,src.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin));check("own type and visibility unchanged "+d.name,!!old&&old.header===d.header&&old.kind===d.kind&&old.private===d.private);if(old&&old.text!==d.text){changed++;check("only repaired private helper changed "+d.name,d.name==="ten_thirteen_seventh_lower"&&old.text.replace(from,to)===d.text);}else check("unchanged whole declaration "+d.name,!!old&&old.text===d.text);}
 check("exactly one declaration changed",changed===1);
 check("55 complete provider spans",api.supplier_spans.length===55);const bySha=new Map(rows.map(r=>[r.pin.git_blob,r.key]));
 for(const d of api.supplier_spans){const t=load(bySha.get(d.source.git_blob)+"Text"),old=oldApi.supplier_spans.find(x=>x.provider_key===d.provider_key&&x.name===d.name);check("supplier complete coordinates "+d.provider_key+"."+d.name,typeof t==="string"&&t.slice(d.start_utf16,d.end_utf16)===d.text&&t.slice(d.start_utf16,d.type_end_utf16)===d.header);check("supplier two full digests "+d.provider_key+"."+d.name,eq(G.textPin(d.text),d.pin)&&eq(G.textPin(d.header),d.header_pin));check("supplier span wholly unchanged "+d.provider_key+"."+d.name,eq(d,old));}
 check("9 complete source providers",api.complete_provider_sources.length===9&&eq(api.complete_provider_sources,oldApi.complete_provider_sources));
 for(const p of api.complete_provider_sources)check("provider source exact "+p.key,eq(G.textPin(load(bySha.get(p.pin.git_blob)+"Text")),pin(p.pin)));
 const aliases=api.complete_private_macro_bindings,oldAliases=oldApi.complete_private_macro_bindings;check("15 complete private bindings",aliases.length===15&&oldAliases.length===15);
 for(const b of aliases){const old=oldAliases.find(x=>x.macro===b.macro&&x.macro_provider===b.macro_provider),cur=JSON.parse(JSON.stringify(b));if(cur.macro_provider==="new_source"){check("private binding current source "+b.macro,eq(pin(cur.macro_source),pin(h.source)));cur.macro_source=old?.macro_source;}check("private provider binding unchanged "+b.macro,eq(cur,old));}
 check("2 exact endpoint statements",api.public_endpoints.length===2&&h.public_endpoints.length===2);
 for(const ep of api.public_endpoints){const old=oldApi.public_endpoints.find(x=>x.name===ep.name);check("endpoint exact header "+ep.name,!!old&&ep.header===old.header&&src.slice(ep.start_utf16,ep.type_end_utf16)===ep.header);check("endpoint unchanged whole body "+ep.name,!!old&&src.slice(ep.start_utf16,ep.end_utf16)===oldSrc.slice(old.start_utf16,old.end_utf16));check("endpoint same positive return and supplied suffix "+ep.name,ep.header.includes("ReturningRightCaps (304*k) R")&&ep.header.includes("(hk : 0<k)")&&ep.header.includes("7≤(R 0).length")&&["capCell k R 9 4=6","capCell k R 9 3=10","capCell k R 9 2=10","capCell k R 9 1=6"].every(x=>ep.header.includes(x)));}
 const M=get("actual625_map"),Q=get("required105"),root=get("actual625_root");
 check("actual admitted input625",Object.keys(M).length===625&&root.status==="ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03");
 check("exact current map receipt plan authority",eq(h.accepted_input.map,G.textPin(txt("actual625_map")))&&eq(h.accepted_input.receipt,G.textPin(txt("actual625_receipt")))&&eq(h.accepted_input.plan,G.textPin(txt("actual625_plan"))));
 check("complete105 order",Object.keys(Q.records).length===105&&Q.ordered_required_modules.length===105&&eq(Q.ordered_required_modules,D.ordered_required_modules)&&new Set(D.ordered_required_modules).size===105);
 check("current105 full object",eq(D.complete_required105_records,Q.records));
 for(const[name,record]of Object.entries(Q.records))check("exact actual625 supplier "+name,eq(record,M[name]));
 for(const[name,record]of Object.entries(D.complete_required104_records))check("historical104 unchanged "+name,eq(record,Q.records[name]));
 check("logical106 including target",D.logical_counts.total===106&&D.required_project_dependency_count===105);
 check("only accepted Sixth direct provider",D.accepted_supplement.module==="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"&&D.accepted_supplement.source.git_blob==="b304c3c54993e8542698863a5a7d742bd8d02435"&&D.accepted_supplement.object.git_blob==="8456bfaf47a1ecaf390c5fb7b4373cbaa79ae490");
 check("prior2156 source review reused as source review only",oldReview.status==="PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&oldReview.check_count===2156&&oldReview.failed===0);
 check("no new compiler runtime original or ref actions",Object.values(h.actions).every(x=>x===0)&&h.current_source_compiled===false&&h.actual_source02_freeze===null);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"E8_SEVENTH_SOURCE02_ROOT_INDEPENDENT_CHECKS_V1",status:failures.length?"FAIL":"PASS_SOURCE02_UNCOMPILED",checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,own_headers:17,unchanged_declarations:16,unchanged_public_bodies:2,provider_spans:55,complete_providers:9,private_bindings:15,actual_input_records:625,required_records:105,historical_source_review_reused:2156,accepted_proofs_replayed:0,compiled:false,P196_status:"UNDECIDED"};
}