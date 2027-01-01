function buildCausalContinuationCore(input,identityOf){
 const base=input.base_controller,mixed=input.mixed_controller,cfg=input.config;let out=base;const spans=[];
 const defs=s=>{const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return a.map((x,i)=>({name:x[1],start:x.index,end:i+1<a.length?a[i+1].index:s.length}));};
 const fn=(s,n)=>{const d=defs(s).find(v=>v.name===n);if(!d)throw Error("Missing function "+n);return s.slice(d.start,d.end);};
 function replace(label,before,after,expected=1){const count=out.split(before).length-1;if(count!==expected)throw Error(label+" occurrence "+count);out=out.split(before).join(after);spans.push({label,before,after,occurrences:count,before_identity:identityOf(before),after_identity:identityOf(after)});}
 replace("fresh cohort namespace",input.old_scope.stem,cfg.scope.stem,3);
 replace("claim marker",input.old_scope.claim_marker,cfg.scope.claim_marker,1);
 const header=out.slice(0,out.indexOf("\nimport base64"));
 replace("cohort documentation",header,'#!/usr/bin/env python3\n"""One fresh causal repair and three unchanged original zero-entry continuations.\nTwelve exact copied prerequisites and every original source file remain unchanged.\nRoot alone freezes and activates; all current claims are create-only and all selected parent objects require SAME-RUN FULL PASS.\n"""');
 const sourceLine=out.match(/^TARGET_SOURCES = .*$/m)[0];
 replace("four exact selected source identities",sourceLine,"TARGET_SOURCES = ("+cfg.scope.selected_source_ids.map(x=>JSON.stringify(x)).join(", ")+")");
 const spec=out.match(/TARGET_SPECS = json\.loads\(r'''[\s\S]*?'''\)/)[0];
 replace("target specifications",spec,"TARGET_SPECS = json.loads(r'''"+JSON.stringify(cfg.specs,null,2)+"''')");
 const excluded=out.match(/^EXCLUDED_PRIOR_SOURCES = .*$/m)[0];
 replace("consumed predecessor exclusion",excluded,"EXCLUDED_PRIOR_SOURCES = ("+cfg.excluded.map(x=>JSON.stringify(x)).join(", ")+")");
 replace("current admission opening delimiter",'ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"',"ROOT_ADMISSION_BEGIN = "+JSON.stringify(cfg.root_admission_begin));
 replace("current admission closing delimiter",'ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"',"ROOT_ADMISSION_END = "+JSON.stringify(cfg.root_admission_end));
 const globals='CONTINUED_SOURCES = ('+cfg.scope.selected_source_ids.slice(1).map(x=>JSON.stringify(x)).join(", ")+')\nCONTINUATION_PREFIX = '+JSON.stringify(cfg.policy.continuation_entry_prefix)+'\nZERO_ENTRY_AUTHORITIES = {}\nZERO_ENTRY_CONTROLLER_BYTES = None\nZERO_ENTRY_POLICY = json.loads(r'+ "'''"+JSON.stringify(cfg.policy,null,2)+"''')\n\n\n";
 replace("continuation policy constants","def ident(data):",globals+"def ident(data):");
 for(const name of ["check_target","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original"])
   replace("literal executed mixed function "+name,fn(out,name),fn(mixed,name));
 for(const name of ["api","preflight","main"])replace("scope adaptation "+name,fn(out,name),cfg[name]);
 const helpers=["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"].map(n=>fn(mixed,n)).join("");
 if(!input.zero_helper.startsWith("def validate_zero_entry_evidence():"))throw Error("Wrong delegated helper");
 replace("original evidence validator and four literal process guards","def validate_legacy_copy_catalog():",input.zero_helper+helpers+"def validate_legacy_copy_catalog():");
 let inverse=out;for(const s of spans.slice().reverse()){if(inverse.split(s.after).length-1!==s.occurrences)throw Error("Inverse count "+s.label);inverse=inverse.split(s.after).join(s.before);}
 if(inverse!==base)throw Error("Inverse reconstruction differs");
 const decls=defs(base).map(d=>{const b=base.slice(d.start,d.end),n=fn(out,d.name);return {name:d.name,status:b===n?"LITERAL":"ADAPTED",before:identityOf(b),after:identityOf(n)};});
 return {code:out,delta:{schema:"CAUSAL_FOUR_CONTINUATION_CONTROLLER_EXACT_DELTA_V1",base:identityOf(base),mixed_process_basis:identityOf(mixed),selected:identityOf(out),spans,declarations:decls,added_declarations:defs(out).filter(d=>!decls.some(x=>x.name===d.name)).map(d=>({name:d.name,identity:identityOf(out.slice(d.start,d.end))})),inverse_exact:true}};
}