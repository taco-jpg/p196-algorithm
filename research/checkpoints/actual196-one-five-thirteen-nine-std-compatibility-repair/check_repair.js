function explicitHeaderArguments(raw){
 let i=0,out=[];
 while(i<raw.length){
  while(/\s/.test(raw[i]??"")&&i<raw.length)i++;
  if(raw[i]===":")break;
  const open=raw[i],close=open==="("?")":open==="{"?"}":null;
  if(!close)throw Error("Unexpected theorem binder "+raw.slice(i,i+30));
  const start=++i;let depth=1;
  while(i<raw.length&&depth){if(raw[i]===open)depth++;if(raw[i]===close)depth--;i++;}
  if(depth)throw Error("Unclosed theorem binder");
  const block=raw.slice(start,i-1),colon=block.indexOf(":");if(colon<0)throw Error("Untyped theorem binder");
  if(open==="(")out.push(...block.slice(0,colon).trim().split(/\s+/));
 }
 return out;
}
function buildInventoryNode(spec,H){
 const S=spec.source_text,A=spec.audit_text,P=spec.api_text?JSON.parse(spec.api_text):null,G=spec.review_text?JSON.parse(spec.review_text):null;
 const module=(S.match(/^namespace ([^\n]+)/m)||[])[1];if(!module||module!==spec.module)throw Error("module "+spec.module);
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const lookup=(o,k,fq,i)=>Array.isArray(o?.[k])?o[k][i]:o?.[k]?.[fq];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},args={},counts={};
 const pubs=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)],audits=[...A.matchAll(/^example([\s\S]*?):=/gm)];
 add("public/audit endpoint count",pubs.length===audits.length&&pubs.length>0);
 for(let j=0;j<pubs.length;j++){
  const m=pubs[j],fq=module+"."+m[1],start=m.index+m[0].length,proof=S.indexOf(":= by",start);
  if(proof<0)throw Error("source proof delimiter "+fq);
  const raw=S.slice(start,proof),ar=audits[j]?.[1];
  rawPublic[fq]=raw;rawExpanded[fq]=ar;fullPublic[fq]=raw.trim();fullExpanded[fq]=ar?.trim();
  add(fq+" complete source/audit type",raw===ar);
  const provider=lookup(P,"argument_order",fq,j)?P:lookup(G,"argument_order",fq,j)?G:null;
  if(!provider)throw Error("caller authority "+fq);
  const ao=lookup(provider,"argument_order",fq,j);args[fq]=typeof ao==="string"?ao.trim().split(/\s+/):ao;counts[fq]=lookup(provider,"explicit_argument_counts",fq,j);
  add(fq+" complete caller count",Array.isArray(args[fq])&&args[fq].length===counts[fq]);
  const sourceArgs=explicitHeaderArguments(raw);
  add(fq+" exact source explicit arguments",JSON.stringify(sourceArgs)===JSON.stringify(args[fq]));
  const auditEnd=audits[j].index+audits[j][0].length,nextAudit=audits[j+1]?.index??A.length;
  const auditApplication=A.slice(auditEnd,nextAudit).trim().split(/\n\s*\n|^\s*#|^end\b/m)[0].trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ");
  add(fq+" actual complete audit application",auditApplication===fq+" "+args[fq].join(" "));

  const maps=lookup(G,"raw_public_types",fq,j)?G:lookup(P,"raw_public_types",fq,j)?P:null;
  if(maps){add(fq+" supplied raw public map",lookup(maps,"raw_public_types",fq,j)===raw);add(fq+" supplied raw expanded map",lookup(maps,"raw_expanded_types",fq,j)===ar);add(fq+" supplied full maps",lookup(maps,"full_public_types",fq,j).trim()===raw.trim()&&lookup(maps,"full_expanded_types",fq,j).trim()===ar.trim());}
 }
 const sh=H(S),ah=H(A);
 for(const [kind,hash,origin]of[["source",sh,spec.source],["audit",ah,spec.audit]])add(kind+" complete expected pin",(!origin.bytes||origin.bytes===hash.bytes)&&(!origin.git_blob||origin.git_blob===hash.git_blob)&&(!origin.sha256||origin.sha256===hash.sha256));
 add("source cannot bypass proof",!(/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S)));
 if(G){add("held review standard source-only status",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);add("held review binds current source",G.source.git_blob===sh.git_blob&&G.source.sha256===sh.sha256);add("held review binds current audit",G.audit.git_blob===ah.git_blob&&G.audit.sha256===ah.sha256);}
 const direct_imports=S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 const review=G?{...spec.review,hash:H(spec.review_text),schema:G.schema,status:G.status,checks_passed:G.checks_passed,checks_failed:G.checks_failed,findings:G.findings_count??G.mathematical_findings_count??G.mathematical_findings?.length??null,full_module_scope:true,native_acceptance:false,review_reexecuted_here:false}:null;
 return{node:{module,task:spec.task??null,role:spec.role??"TRANSITIVE_UNACCEPTED_IMPORT",source:{...spec.source,...sh},audit:{...spec.audit,...ah},api_document:spec.api?{...spec.api,hash:H(spec.api_text)}:null,author_final:spec.author_final??null,source_status:"SOURCE_ONLY_UNCOMPILED",native_acceptance:false,direct_imports,endpoints:Object.keys(rawPublic),full_type_count:pubs.length,explicit_imported_types:audits.length,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,full_public_types:fullPublic,full_expanded_types:fullExpanded,argument_order:args,explicit_argument_counts:counts,raw_public_type_pins:Object.fromEntries(Object.entries(rawPublic).map(([k,v])=>[k,H(v)])),review,review_gap:review?null:(spec.review_gap??"No held whole-module genuine source/API review"),limitations:spec.limitations??[]},checks};
}

function extractDecl(src,name){const re=/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm;const all=[...src.matchAll(re)],i=all.findIndex(m=>m[1]===name);if(i<0)throw Error("missing "+name);let out=src.slice(all[i].index,i+1<all.length?all[i+1].index:src.indexOf("\nend ",all[i].index));out=out.replace(/\n\/--(?:(?!\/--)[\s\S])*?-\/\s*$/,"\n");return out.trimEnd()+"\n\n";}

function checkTask42Compatibility(input,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=input.source,B=input.original.source,A=input.audit,P=input.api;
 const current=buildInventoryNode({module:input.module,source_text:S,audit_text:A,api_text:JSON.stringify(P),source:input.source_hash,audit:input.audit_hash},H);
 checks.push(...current.checks);
 test("Actual current core",input.source_commit==="1b0d188edbf6a724f2689e5874ebd00dd5b2b655");
 test("Original actual source core",input.original.source_origin.commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f");
 test("Preserved Task43 ancestor",input.actual_source_binding.sole_parent===input.preserved_task43_core&&input.preserved_task43_core==="b21da7e0675c9cfe3cbb675f3dfe22622711fa0d");
 test("Original source complete pin",H(B).bytes===input.original.source_origin.bytes&&H(B).git_blob===input.original.source_origin.git_blob&&H(B).sha256===input.original.source_origin.sha256);
 test("Complete original audit literal",A===input.original.audit&&H(A).bytes===8711&&H(A).git_blob==="253288e7a594be4dd34fd1dcdebd87744ef1b3ca");
 test("Current source exact expected pin",H(S).bytes===51698&&H(S).git_blob==="f75ca49d75d69db53c1c6bd57e4c9fdde6d614c6");
 test("Exactly12 prescribed reversible frames",input.frames.length===12&&input.frames.filter(f=>f.kind==="explicit_decidable_cases").length===11);
 const props={156:"carry p L = 0",181:"carry p L = 0",248:"carry p L = 0",458:"a = 0",511:"carry p L = 0",750:"s = 0",872:"8 ≤ W",984:"a = 0",992:"b = 1",1001:"c = 1",1015:"9 ≤ W"};
 let rebuilt=B;
 for(const f of [...input.frames].reverse()){
   test("Exact original frame "+f.old_line,rebuilt.slice(f.offset_utf16,f.offset_utf16+f.before.length)===f.before);
   rebuilt=rebuilt.slice(0,f.offset_utf16)+f.after+rebuilt.slice(f.offset_utf16+f.before.length);
   if(f.kind==="explicit_decidable_cases"){
     const lines=f.before.trimEnd().split("\n"),m=lines[0].match(/^(\s*)by_contra (\S+)$/),indent=m[1],binder=m[2];
     const expected=indent+"by_cases "+binder+" : "+props[f.old_line]+"\n"+indent+"· exact "+binder+"\n"+indent+"· apply False.elim\n"+lines.slice(1).map(l=>l.trim()?"  "+l:l).join("\n")+"\n";
     test("Same proposition and unchanged contradiction body "+f.old_line,f.proposition===props[f.old_line]&&f.binder===binder&&f.after===expected);
   }else test("Only confirmed closed-goal decide removed",f.old_line===1012&&f.before==="    rw [hp39,hl3,hb1]\n    decide\n"&&f.after==="    rw [hp39,hl3,hb1]\n");
 }
 test("Forward frames reproduce complete source",rebuilt===S);
 let inverse=S;for(const f of [...input.frames].reverse()){test("Exact current inverse frame "+f.old_line,inverse.slice(f.current_offset_utf16,f.current_offset_utf16+f.after.length)===f.after);inverse=inverse.slice(0,f.current_offset_utf16)+f.before+inverse.slice(f.current_offset_utf16+f.after.length);}
 test("Inverse restores complete original source",inverse===B);
 test("Unavailable tactic pattern removed",!/\bby_contra\b/.test(S));
 test("No standalone closed-goal decide remains",!/^\s+decide\s*$/m.test(S));
 test("No proof bypass or unsupported NormNum introduced",!/\b(sorry|admit|axiom|native_decide|norm_num)\b/.test(S));
 test("Imports and options literal",eq(S.match(/^(?:import|set_option) .+$/gm),B.match(/^(?:import|set_option) .+$/gm)));
 test("Qualified axiom commands literal",eq(S.match(/^#print axioms .+$/gm),B.match(/^#print axioms .+$/gm)));
 for(const key of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])test("Whole invariant map "+key,eq(P[key],input.original.api[key]));
 const names=[...B.matchAll(/^(?:private )?(?:theorem|def|abbrev) (\S+)/gm)].map(m=>m[1]);
 test("Whole declaration inventory literal",names.length===50&&eq(names,[...S.matchAll(/^(?:private )?(?:theorem|def|abbrev) (\S+)/gm)].map(m=>m[1])));
 const changed=[];
 for(const n of names){
   const old=extractDecl(B,n),cur=extractDecl(S,n);
   const header=s=>{const at=s.indexOf(":= by");return s.slice(0,at>=0?at:s.indexOf(":="));};
   const row=input.declarations.find(x=>x.name===n);
   test("Whole declaration comparison "+n,header(old)===header(cur)&&row.header_unchanged===true&&row.whole_unchanged===(old===cur)&&eq(H(old),row.before)&&eq(H(cur),row.after));
   if(old!==cur)changed.push(n);
 }
 test("Exactly eight changed declarations",eq(changed,["five_two_forces_nongrowing","two_eleven_small_third_forces_nongrowing","ten_four_eighteen_forces_nongrowing","incoming_ten_four_thirteen_eighteen_prefix","ten_four_nine_zero_forces_nongrowing","incoming_five_two_nine_zero_profile","one_five_thirteen_nine_width_eight","actual196_one_five_thirteen_nine_incoming"]));
 test("Forty-two whole declarations unchanged",input.declarations.filter(x=>x.whole_unchanged).length===42);
 const pubs=[...B.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]);
 test("Seven whole public proofs unchanged",pubs.filter(n=>extractDecl(B,n)===extractDecl(S,n)).length===7);
 test("Complete original return proof unchanged",extractDecl(B,"actual196_one_five_thirteen_nine_return_frontier")===extractDecl(S,"actual196_one_five_thirteen_nine_return_frontier"));
 for(const h of input.original_helpers){
   const row=input.current_donor_status.find(x=>x.name===h.name),old=extractDecl(B,h.name),cur=extractDecl(S,h.name);
   test("Qualified copied-donor provenance "+h.name,old===h.text&&eq(H(old),h.hash)&&eq(H(old),row.original_body)&&eq(H(cur),row.current_body)&&row.literal_current===(old===cur));
 }
 test("Exactly25 literal and3 modified donor bodies",input.current_donor_status.filter(x=>x.literal_current).length===25&&input.current_donor_status.filter(x=>!x.literal_current).length===3);
 test("Exactly8 whole actual core readbacks",input.actual_source_binding.files.length===8&&input.actual_source_binding.files.every(f=>f.ref===input.source_commit&&f.complete===true));
 test("No old arithmetic or donor-suite replay",input.scope.old_author_suite_executions===0&&input.scope.old_arithmetic_suite_executions===0&&input.scope.donor_suite_executions===0);
 test("No native/original/ref/workflow action",input.scope.lean_processes===0&&input.scope.original_requests===0&&input.scope.opaque_body_reads===0&&input.scope.ref_mutations===0&&input.scope.workflow_actions===0);
 test("Genuine and native remain pending",input.scope.source_api_genuine===false&&input.scope.native_acceptance===false);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-task42-std-compatibility-author-checks-v1",status:failures.length?"FAIL":"SOURCE_COMPATIBILITY_AUTHOR_PASS_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,source_commit:input.source_commit,source:input.source_hash,audit:input.audit_hash,full_endpoint_count:8,source_api_genuine:false,native_acceptance:false,arithmetic_or_donor_suites_replayed:0,lean_processes:0,original_requests:0};
}
