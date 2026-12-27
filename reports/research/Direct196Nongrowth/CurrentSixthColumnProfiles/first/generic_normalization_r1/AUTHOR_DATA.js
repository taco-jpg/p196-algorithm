const checks=[];
const check=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
const P=JSON.parse(INPUT.historical_packet_text),R=INPUT.repair,C=INPUT.current;
const text=n=>P.files[n].content,oldSource=text("FirstOlderForkSixthColumn.lean.txt"),oldAudit=text("ImportedAudit.lean.txt"),oldInput=JSON.parse(text("INPUTS.json"));
check("historical90d7_packet_exact",eq(pin(INPUT.historical_packet_text),R.historical_packet)&&pin(INPUT.historical_packet_text).git_blob==="90d7ad651332248aa663b02780d47d99f9903a5d");
check("old_source_0a99_exact",pin(oldSource).git_blob==="0a99b9a92a272d49c28f85a40defef5a748a6c49"&&eq(pin(oldSource),R.historical_source));
check("old_independent132_review_pin",pin(INPUT.prior_independent_review_text).git_blob==="ff228d49e9f00bf539d182fe21184f7f0fb96ba2");
const peer=JSON.parse(INPUT.prior_independent_review_text);
check("old_independent132_20_exact",peer.passed===132&&peer.failed===0&&peer.findings_count===20);
check("old_peer_binds_same_source",eq(peer.source,pin(oldSource)));
check("new_source_pin",eq(pin(C.source),R.new_source)&&eq(pin(C.source),C.metadata.source));
check("full2_audit_byte_identical",C.audit===oldAudit&&pin(C.audit).git_blob==="c7dbbb159db6dc3981f9d14e0412328bde15bcc9");
check("sixteen_exact_sites",R.sites.length===16);
let forward=oldSource,inverse=C.source;
for(const e of R.sites){
 check("unique_original_"+e.name,forward.split(e.original).length===2);
 forward=forward.replace(e.original,e.replacement);
 check("unique_replacement_"+e.name,inverse.split(e.replacement).length===2);
 inverse=inverse.replace(e.replacement,e.original);
 check("immediate_change_only_"+e.name,e.replacement===e.original+"\n"+e.inserted&&e.inserted.startsWith("  change ")&&!e.inserted.includes("simp"));
 const a=e.original.match(/^  have (\w+) := column_equation (\w+) (\d+)$/),b=e.original.match(/^  have (\w+) := back_column_equation (\w+) (\w+) (\d+) /);
 let expected;
 if(a){const n=Number(a[3]);expected="  change output "+a[2]+" "+n+" + 10 * carry "+a[2]+" "+(n+1)+" = "+a[2]+" "+n+" + carry "+a[2]+" "+n+" at "+a[1];}
 else if(b){const n=Number(b[4]);expected="  change backOutput "+b[2]+" "+b[3]+" "+n+" + 10 * backCarry "+b[2]+" "+b[3]+" "+n+" = "+b[2]+" "+n+" + backCarry "+b[2]+" "+b[3]+" "+(n+1)+" at "+b[1];}
 check("literal_full_instantiated_equation_"+e.name,e.inserted===expected&&[3,4,5].includes(e.index));
}
check("whole_forward_exact",forward===C.source);
check("whole_inverse_exact",inverse===oldSource);
check("only1119bytes_inserted",pin(C.source).bytes-pin(oldSource).bytes===1119&&R.source_delta_bytes===1119);
check("sixteen_change_commands_inserted",(C.source.match(/^  change /gm)||[]).length===(oldSource.match(/^  change /gm)||[]).length+16);
const foundation=oldInput.context["P196/Foundations/LychrelDigitSums.lean"].text;
check("exact_accepted_Foundation_pin",pin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const primitive1="theorem column_equation (q : Nat → Nat) (i : Nat) :\n    output q i + 10 * carry q (i + 1) = q i + carry q i";
const primitive2="theorem back_column_equation (q : Nat → Nat) (L i : Nat)\n    (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) :\n    backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)";
check("exact_column_API",foundation.includes(primitive1));
check("exact_reflected_API",foundation.includes(primitive2));
check("constant_successor_values",[3,4,5].every(i=>i+1==={3:4,4:5,5:6}[i]));
check("nine_low_and_seven_reflected_equations",R.sites.filter(e=>e.kind==="column_equation").length===9&&R.sites.filter(e=>e.kind==="back_column_equation").length===7);
check("whole_headers_unchanged",eq(C.construction.headers,oldInput.construction.headers));
check("prelude_private_helper_unchanged",C.construction.prelude===oldInput.construction.prelude);
check("suffix_unchanged",C.construction.suffix===oldInput.construction.suffix);
const rebuilt=C.construction.prelude+C.construction.headers.map((h,i)=>h+C.construction.proofs[i]).join("\n")+C.construction.suffix;
check("updated_constructor_exact",rebuilt===C.source);
for(let i=0;i<2;i++){
 let proof=C.construction.proofs[i];
 for(const e of R.sites)if(proof.includes(e.replacement))proof=proof.replace(e.replacement,e.original);
 check("proof"+i+"_entire_inverse",proof===oldInput.construction.proofs[i]);
 check("public_header"+i+"_literal",C.source.includes(C.construction.headers[i]+" := by")||C.source.includes(C.construction.headers[i]+C.construction.proofs[i]));
}
const oldMeta=JSON.parse(text("ENDPOINTS.json"));
check("full_endpoint_metadata_unchanged",eq(C.metadata.endpoints,oldMeta.endpoints));
check("full2_14_12_scope_retained",C.metadata.endpoint_count===2&&eq(C.metadata.endpoints.map(e=>e.argument_count),[14,12]));
check("imports_exact_Foundation_only",eq([...C.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
check("strict_options_exact",eq([...C.source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...oldSource.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
check("no_resource_or_type_change",C.construction.headers.every((h,i)=>h===oldInput.construction.headers[i])&&C.metadata.native_runs===0);
check("no_holes_new_axioms_or_native_shortcuts",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(C.source));
check("original69_author_report_preserved_not_rerun",JSON.parse(text("AUTHOR_DATA_REPORT.json")).check_count===69);
check("no_source_native_failure_claim",R.native_failure===false&&R.native_runs===0);
check("no_new_prefix_or_model_search",!INPUT.new_prefix_search&&!INPUT.new_model_search);
check("no_host_native_provider_ref",INPUT.host===0&&INPUT.native===0&&INPUT.provider_originals===0&&INPUT.refs===0);
return {schema:"first-fork-normalization-author-delta-v1",status:"PASS_PREVENTIVE_SOURCE_DELTA_ONLY",check_count:checks.length,checks,source:R.new_source,audit:R.audit_unchanged,historical_packet:R.historical_packet,prior_peer_review:R.prior_independent_review,full_endpoints:2,arguments:[14,12],exact_sites:16,source_bytes_added:1119,source_status:"SOURCE_ONLY_UNCOMPILED",qualification:"The16 explicit change statements expose the exact specialized equation indices. This is not a native failure diagnosis or a claim of successful compilation. Original69 data and prior132+20 review are retained without repeating their arithmetic exploration.",new_scalar_search:0,new_model_search:0,host:0,native:0,provider_originals:0,refs:0};
