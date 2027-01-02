function buildCount3InverseFibreController(input, identityOf) {
 const {base,base_identity,base_catalog,config,rows}=input;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(!eq(identityOf(base),base_identity)||rows.length!==2)throw Error("Exact base/two-source input required");
 if(rows[0].source_identity.git_blob!=="d5aa2fbf5ee81716b538f9458dbfbfc3e457a5a1"||rows[0].expected_audit_count!==5)throw Error("Count3 slot differs");
 if(!eq(rows[0].imports,["P196.OriginalCountObserver.CarryParityFactor"])||!eq(rows[1].imports,["Std"]))throw Error("Only the fixed independent project/Std source roles are permitted");
 if(rows.some((r,i)=>r.full_topological_sequence!==i+1||r.original_catalog_sequence!==null||r.predecessor!==null))throw Error("Fresh independent order differs");
 const stages=[];let text=base;
 const replace=(label,before,after)=>{const at=text.indexOf(before);if(at<0||text.indexOf(before,at+1)>=0)throw Error("Nonunique delta "+label);stages.push({index:stages.length+1,label,offset_characters:at,before,after,before_identity:identityOf(before),after_identity:identityOf(after)});text=text.slice(0,at)+after+text.slice(at+before.length);};
 const oldSlug="original196-image449-two-source-minimal3-artifact-only",oldMarker="ORIGINAL196_IMAGE449_TWO_SOURCE_MINIMAL3_ARTIFACT_ONLY_HOSTED_RESERVED";
 const doc=base.match(/^#![^\n]*\n"""[\s\S]*?"""\n/)[0];
 replace("scope-documentation",doc,'#!/usr/bin/env python3\n"""Two independent fresh original196 sources: the exact count3 obstruction and generic inverse-fibre theorem.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates original source bindings.\nThe exact Foundation/Defs plus accepted carry-factor copied context is inherited without replay.\nCount3 imports the accepted carry factor; the inverse-fibre source imports only Std.\nHistorical legacy provider qualifications and every original-authority guard remain literal.\n"""\n');
 replace("static-prefix",'PREFIX = "research/checkpoints/'+oldSlug+'"','PREFIX = "'+config.prefix+'"');
 replace("temporary-namespace",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldSlug+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+config.slug+'-" + RUN)');
 replace("owned-claim-marker",'CLAIM_MARKER = "'+oldMarker+'"','CLAIM_MARKER = "'+config.claim_marker+'"');
 const targetLine=base.match(/^TARGET_SOURCES = .+$/m)[0];
 replace("exact-fresh-source-order",targetLine,"TARGET_SOURCES = ("+rows.map(r=>JSON.stringify(r.source_identity.git_blob)).join(", ")+")");
 const excludedLine=base.match(/^EXCLUDED_PRIOR_SOURCES = .+$/m)[0],prior=Array.from(excludedLine.matchAll(/"([0-9a-f]{40})"/g),m=>m[1]);
 const excluded=[...prior,...base_catalog.sources.map(r=>r.source_identity.git_blob).filter(x=>!prior.includes(x))];
 if(rows.some(r=>excluded.includes(r.source_identity.git_blob)))throw Error("Selected source already protected");
 replace("protect-previous-selection",excludedLine,"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(x=>JSON.stringify(x)).join(", ")+")");
 const oldSpecs=base.match(/TARGET_SPECS = json\.loads\(r'''[\s\S]*?'''\)/)[0];
 const specs=rows.map(r=>({module:r.module,source:r.source_identity,imports:r.imports,audits:r.exact_ordered_audit_names,type_checks:r.imported_type_check_names,verification_scope:r.verification_scope,proof_claim:r.proof_claim,predecessor:null}));
 replace("exact-target-contracts",oldSpecs,"TARGET_SPECS = json.loads(r'''"+JSON.stringify(specs,null,2)+"''')");
 const entries=Array.from(base.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm),m=>({name:m[1],at:m.index}));
 const defs=Object.fromEntries(entries.map((e,i)=>[e.name,base.slice(e.at,entries[i+1]?.at||base.length)]));
 let pre=defs.preflight;
 const replacements=[
 ['FRESH_IMAGE449_QUOTIENT_AND_DIRECT_OBSTRUCTION_EXACT_LEGACY_TWO_PLUS_ACCEPTED_FACTOR_NO_REPLAY',config.disposition],
 ['Exact independent Image449 quotient and direct obstruction catalog','Exact independent count3 and inverse-fibre source catalog'],
 ['Exactly the two fresh reviewed Image449 sources are selected','Exactly the two fresh reviewed count3 and inverse-fibre sources are selected'],
 ['CATALOG["audit_vector"] != [3,5]','CATALOG["audit_vector"] != ['+rows.map(r=>r.expected_audit_count).join(",")+']'],
 ['"targets": 2, "inline_audits": 8, "imported_audits": 8,','"targets": 2, "inline_audits": '+rows.reduce((n,r)=>n+r.expected_audit_count,0)+', "imported_audits": '+rows.reduce((n,r)=>n+r.expected_imported_audit_count,0)+',']
 ];
 for(const [a,b]of replacements){if(pre.indexOf(a)<0||pre.indexOf(a)!==pre.lastIndexOf(a))throw Error("Preflight scope span differs");pre=pre.replace(a,b);}
 replace("preflight-scope-contract-only",defs.preflight,pre);
 replace("artifact-namespace-only",defs.upload_package,defs.upload_package.replaceAll(oldSlug,config.slug));
 if(text.includes(oldSlug)||text.includes(oldMarker))throw Error("Old live namespace retained");
 let reverse=text;for(const s of stages.slice().reverse()){if(reverse.slice(s.offset_characters,s.offset_characters+s.after.length)!==s.after)throw Error("Inverse position differs");reverse=reverse.slice(0,s.offset_characters)+s.before+reverse.slice(s.offset_characters+s.after.length);}
 if(reverse!==base)throw Error("Whole inverse differs");
 const newEntries=Array.from(text.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm),m=>({name:m[1],at:m.index}));
 const currentDefs=Object.fromEntries(newEntries.map((e,i)=>[e.name,text.slice(e.at,newEntries[i+1]?.at||text.length)]));
 const changed=Object.keys(defs).filter(k=>defs[k]!==currentDefs[k]),literal=Object.keys(defs).filter(k=>defs[k]===currentDefs[k]);
 if(!eq(changed,["preflight","upload_package"])||newEntries.length!==entries.length||literal.length!==63)throw Error("Unexpected declaration delta");
 return {controller:text,identity:identityOf(text),excluded,specs,delta:{schema:"ORIGINAL196_COUNT3_INVERSE_FIBRE_EXACT_CONTROLLER_DELTA_V1",status:"INERT_SCOPE_ONLY_UNCHANGED_NATIVE_GUARDS",base:base_identity,current:identityOf(text),span_count:stages.length,spans:stages,forward_inverse_exact:true,declarations:{base:entries.length,current:newEntries.length,literal:literal.length,adapted:changed,added:[],removed:[]},provider_literals_unchanged:true,limits_unchanged:true,original_authority_guards_unchanged:true,source_entry_actions:0,native_actions:0}};
}