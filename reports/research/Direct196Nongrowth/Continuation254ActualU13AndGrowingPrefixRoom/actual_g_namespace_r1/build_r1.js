function buildCanonicalGScopeR1(baselineRaw,programText,reproduceText) {
const base=JSON.parse(baselineRaw),by=Object.fromEntries(base.files.map(x=>[x.path,x.content]));
const {pin,declarations,args}=eval(by["data_utils.js"]),json=x=>JSON.stringify(x,null,2)+"\n",checks=[];
function check(id,ok,detail){const x={id,status:ok?"PASS":"FAIL"};if(detail!==undefined)x.detail=detail;checks.push(x);if(!ok)throw Error(id);}
check("original_packet_exact",pin(baselineRaw).git_blob==="8fc742d72dc324a5064dfd7389eed31b180b9a75"&&pin(baselineRaw).sha256==="9207b858fe2ab6d21ce588c69220eb23b8ec25356e7e7dd99a22c40bea811501");
for(const f of base.files)check("original_member:"+f.path,pin(f.content).bytes===f.bytes&&pin(f.content).sha256===f.sha256&&pin(f.content).git_blob===f.git_blob);
const sourcePath="ElevenSixFourteenActualNongrowingSevenNineTenPreimage.lean.txt",auditPath="ImportedAudit.lean.txt";
const oldSource=by[sourcePath],oldAudit=by[auditPath],oldLine="open DecimalPrefixObstruction SevenColumnProjection\n",newLine=oldLine+"open DecimalZeroGap\n";
check("scope_absent_in_original",!oldSource.includes("open DecimalZeroGap")&&!oldAudit.includes("open DecimalZeroGap"));
check("one_insertion_site_each",oldSource.split(oldLine).length===2&&oldAudit.split(oldLine).length===2);
const source=oldSource.replace(oldLine,newLine),audit=oldAudit.replace(oldLine,newLine);
check("source_exact_inverse",source.replace(newLine,oldLine)===oldSource);
check("audit_exact_inverse",audit.replace(newLine,oldLine)===oldAudit);
check("twenty_bytes_each",pin(source).bytes===pin(oldSource).bytes+20&&pin(audit).bytes===pin(oldAudit).bytes+20);
const name="actual196_eleven_six_nongrowing_seven_nine_ten_preimage",module=base.module;
const before=declarations(oldSource),after=declarations(source);
check("same_public_inventory",JSON.stringify(Object.keys(before))===JSON.stringify(Object.keys(after)));
for(const k of Object.keys(before))check("declaration_body_and_type:"+k,before[k].text===after[k].text);
check("all16_public_arguments",args(after[name].header,name).length===16);
check("same_complete_header",before[name].header===after[name].header);
check("same_complete_proof",before[name].body===after[name].body);
check("both_scopes_present",source.includes("open DecimalZeroGap\n")&&audit.includes("open DecimalZeroGap\n"));
check("bare_backCarry_fields_preserved",(oldSource.match(/\bbackCarry\b/g)||[]).length===4&&(source.match(/\bbackCarry\b/g)||[]).length===4&&(oldAudit.match(/\bbackCarry\b/g)||[]).length===4&&(audit.match(/\bbackCarry\b/g)||[]).length===4);
check("literal_audit_header_unchanged",audit.includes(after[name].header.replace("theorem "+name,"example")+" := by"));
check("same_axiom_suffix",audit.split("#print axioms ")[1]===oldAudit.split("#print axioms ")[1]);
const input=JSON.parse(by["BUILD_INPUTS.json"]),parent=JSON.parse(input.parent_r1_packet),parentInput=JSON.parse(parent.files.find(x=>x.path==="INPUTS.json").content),foundation=parentInput.files["context/Foundation.lean.txt"].content;
const declaration="def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)";
check("Foundation_declaration_exact",foundation.includes(declaration));
const at=foundation.indexOf(declaration),scope=foundation.lastIndexOf("namespace DecimalZeroGap",at),end=foundation.indexOf("\nend DecimalZeroGap",scope);
check("Foundation_lexical_namespace",scope>=0&&scope<at&&end>at);
check("Foundation_pin",pin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const meta=JSON.parse(by["ENDPOINTS.json"]),oldMeta=JSON.parse(by["ENDPOINTS.json"]);
meta.source=pin(source);meta.audit=pin(audit);
check("metadata_public_endpoints_unchanged",JSON.stringify(meta.endpoints)===JSON.stringify(oldMeta.endpoints));
check("scope_only_metadata_pins",JSON.stringify({...meta,source:oldMeta.source,audit:oldMeta.audit})===JSON.stringify(oldMeta));
const repair={schema:"p196-actualG-lexical-scope-r1-v1",status:"SOURCE_ONLY_NATIVE_UNRUN",reason:"Root's original actual16 parent compile exposed unknown backCarry; Direct confirmed the same static issue in both frozen G texts. No native failure is claimed for this G module.",original_packet:pin(baselineRaw),original_source:pin(oldSource),original_audit:pin(oldAudit),current_source:pin(source),current_audit:pin(audit),edits:[{path:sourcePath,old:oldLine,new:newLine},{path:auditPath,old:oldLine,new:newLine}],full_inverse:true,source_headers_changed:false,source_proofs_changed:false,full16_audit_statement_changed:false,foundation:pin(foundation),qualified_declaration:"DecimalZeroGap.backCarry",literal_declaration:declaration,upstream_parent_fix:"Root owns the separate actual16 parent scope repair; its public API is unchanged. Exact successor native gate remains separate.",native:0,provider_originals:0,refs:0};
const findings=[
"Exactly one20-byte lexical open is added to source 和 one to audit.",
"Removing those lines reproduces the entire original texts byte-for-byte.",
"The complete16 hypothesis/conclusion, proof 和 all6 G rows/eight carries are unchanged.",
"The literal full audit statement, exact16 application 和 axiom suffix are unchanged.",
"Foundation defines backCarry inside DecimalZeroGap; imports alone do not export that lexical open.",
"Original8fc packet 和 its historical author95+12 evidence are preserved completely, without relabeling the old scope as valid.",
"This R1 is source-only. No G native failure, new proof execution, provider acquisition or ref action is claimed."
];
const report={schema:"p196-actualG-scope-r1-author-delta-v1",status:"PASS_EXACT_SCOPE_DELTA_NATIVE_UNRUN",original_packet:pin(baselineRaw),program:pin(programText),module,source:pin(source),audit:pin(audit),full_endpoint_count:1,argument_count:16,checks,check_count:checks.length,findings,finding_count:findings.length,native:0};
const out={[sourcePath]:source,[auditPath]:audit,"ENDPOINTS.json":json(meta),"REPAIR.json":json(repair),"AUTHOR_DELTA_CHECKS.json":json(report),"history/OriginalSourcePacket.json":baselineRaw,"build_r1.js":programText,"reproduce_r1.mjs":reproduceText};
const files=Object.entries(out).map(([path,content])=>({path,...pin(content),content}));
const packet={schema:"p196-actualG-scope-r1-source-packet-v1",status:"SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING",author:"verification_route",module,source:pin(source),audit:pin(audit),full_endpoint_count:1,argument_count:16,original_packet:pin(baselineRaw),repair,author_report:pin(out["AUTHOR_DELTA_CHECKS.json"]),files,native:0,provider_originals:0,refs:0};
return {packet,packet_raw:json(packet),files:out,report};
}
