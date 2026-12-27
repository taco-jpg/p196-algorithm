(function rootSourceCheck(input,U){
"use strict";
const checks=[];const ok=(name,yes)=>{checks.push({name,pass:!!yes});if(!yes)throw new Error(name);};
const eq=(a,b)=>U.equalLosslessValues(a,b);const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const s=input.scope,a=input.api,inv=input.inverse,b=input.inactive;
ok("scope2_full2_arguments28_stages6",s.counts.fresh_modules===2&&s.counts.new_full_endpoints===2&&s.counts.explicit_arguments===28&&s.counts.native_stages===6);
ok("epochs_1_2_to_1_6_to_3_8",s.counts.retained_parent_objects===1&&s.counts.retained_parent_context_files===2&&s.counts.initial_context_objects===1&&s.counts.initial_context_files===6&&s.counts.final_context_objects===3&&s.counts.final_context_files===8);
ok("prior_zero",eq(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
ok("caps1200",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
ok("native_sources_only",s.targets.every(t=>t.source_native_acceptance===null&&t.prior_native_attempts===0));
ok("api_counts",eq(a.counts,s.counts));
ok("raw49_distinct",a.output.native_raw_members.length===49&&new Set(a.output.native_raw_members).size===49);
ok("separate_binding_copy2",eq(a.output.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
ok("copy30",s.foundation_copy_contract.required_fields.length===30&&new Set(s.foundation_copy_contract.required_fields).size===30);
ok("native_input3",eq(a.direct_input_files,["foundation-context/P196/Foundations/LychrelDigitSums.lean","foundation-context/P196/Foundations/LychrelDigitSums.olean","foundation-copy.original.json"]));
for(const k of a.binding.current_null_fields)ok("inactive_null_"+k,b[k]===null);
ok("native16GiB_inherited_outer_separately_bounded",s.limits.carrier_max_bytes===17179869184);
for(let n=0;n<2;n++){
const t=s.targets[n],d=input.targets[n],st=t.full_statements[0];
U.assertIdentity(id(d.source),norm(t.source),"source"+n);ok("source_identity"+n,true);
U.assertIdentity(id(d.audit),norm(t.audit),"audit"+n);ok("audit_identity"+n,true);
ok("only_foundation_import"+n,eq(t.imports,["P196.Foundations.LychrelDigitSums"])&&eq([...d.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports));
ok("full14_header_and_call"+n,t.full_statements.length===1&&st.explicit_arguments===14&&st.argument_names.length===14&&d.source.includes(st.public_header+" := by")&&d.audit.includes(st.full_block));
ok("short_print_query_exact_namespace"+n,eq([...d.source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_query_tokens)&&d.source.includes("namespace "+t.module)&&t.source_query_namespace===t.module);
ok("no_escapes"+n,!/\b(?:sorry|admit)\b/.test(d.source+d.audit)&&!/^\s*(?:axiom|unsafe)\b/m.test(d.source+d.audit));
ok("original_metadata_literal"+n,input.original_metadata.targets[n].source.git_blob===t.source.git_blob&&input.original_metadata.targets[n].audit.git_blob===t.audit.git_blob&&eq(input.original_metadata.targets[n].full_statements,t.full_statements));
}
ok("inverse_counts",inv.pairs.length===23&&Object.keys(inv.pool).length===39&&inv.offset_units==="ECMASCRIPT_UTF16_CODE_UNITS");
for(const [sha,p]of Object.entries(inv.pool)){const got=id(p.body);U.assertIdentity(got,norm(p.record),sha);ok("pool_"+sha,got.computed_git_blob===sha);}
const body=r=>r===null?"":inv.pool[r].body;let stages=0,positions=0;
for(const p of inv.pairs){let ref=p.before_ref;for(const st of p.stages){ok("chain_"+p.path+"_"+stages,st.before_ref===ref);const bef=body(st.before_ref),aft=body(st.after_ref);let f=bef,r=aft;let lastB=-1,lastA=-1;
for(const pos of st.positions){ok("ordered_offsets_"+positions,pos.before_offset>=lastB&&pos.after_offset>=lastA);lastB=pos.before_offset+pos.removed.length;lastA=pos.after_offset+pos.inserted.length;positions++;}
for(const pos of [...st.positions].reverse()){ok("forward_site_"+stages+"_"+pos.before_offset,f.slice(pos.before_offset,pos.before_offset+pos.removed.length)===pos.removed);f=f.slice(0,pos.before_offset)+pos.inserted+f.slice(pos.before_offset+pos.removed.length);ok("reverse_site_"+stages+"_"+pos.after_offset,r.slice(pos.after_offset,pos.after_offset+pos.inserted.length)===pos.inserted);r=r.slice(0,pos.after_offset)+pos.removed+r.slice(pos.after_offset+pos.inserted.length);}
ok("roundtrip_"+stages,f===aft&&r===bef);ref=st.after_ref;stages++;}
ok("pair_final_"+p.path,ref===p.after_ref);}
ok("full_inverse33_98",stages===33&&positions===98);
return {schema:"p196-root179-high-ray28-native-independent-source-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_UNRUN",checks,check_count:checks.length,targets:s.targets.map(t=>({module:t.module,endpoints:t.endpoints,source:norm(t.source),audit:norm(t.audit),full_statements:t.full_statements})),counts:s.counts,prior_native_costs:s.prior_native_costs,native_group_caps:s.native_group_caps,inverse_counts:{pairs:23,stages,positions,pool:39},actual_execution:null,native_calls:0,actual_reader_calls:0,decoder_calls:0,author_gate_reruns:0,qualification:"Independent byte/source scope and complete inverse review; not Lean compilation or kernel admission."};
})
