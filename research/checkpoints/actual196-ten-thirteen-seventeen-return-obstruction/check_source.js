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

function checkComposition(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const r=buildInventoryNode({module:I.module,source_text:I.source,audit_text:I.audit,api_text:JSON.stringify(I.api),source:I.api.source,audit:I.api.audit},H);
 checks.push(...r.checks);
 const imports=["P196.Actual196NongrowthAdjacency.TenThirteenSeventeenIncoming","P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"];
 add("two exact direct imports",eq(r.node.direct_imports,imports));
 add("no copied private proof or enumeration",!/^private (theorem|def|abbrev) /m.test(I.source)&&I.scope.new_inverse_proofs===0&&I.scope.scalar_computations===0);
 const tuple=I.source.match(/obtain ⟨([\s\S]*?)⟩ :=/);
 add("all33 same-history tuple binders",!!tuple&&eq(tuple[1].split(",").map(s=>s.trim()),I.tuple_order)&&I.tuple_order.length===33);
 add("exact11-caller parent invocation",I.source.includes("TenThirteenSeventeenIncoming.actual196_ten_thirteen_seventeen_one_or_ten_three_step_frontier\n      k W c d hcanon hW hc h0 h1 h2 h3"));
 add("exact9-caller terminal on same r",I.source.includes("OneSixFourteenEightReturnObstruction.actual196_one_six_fourteen_eight_impossible\n    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr3"));
 add("same prefix projection",I.source.includes("have hr := hpreR\n  simp only [List.cons.injEq,and_true] at hr"));
 const S=new Map(I.suppliers.map(s=>[s.module,s]));
 for(const s of I.suppliers){
  add("complete source "+s.module,pin(H(s.source_text),s.source));
  add("complete audit "+s.module,pin(H(s.audit_text),s.audit));
  add("complete held genuine "+s.module,pin(H(s.review_text),s.review.hash));
  const G=JSON.parse(s.review_text);
  add("genuine exact source/API scope "+s.module,G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false&&G.source.git_blob===s.source.git_blob&&G.audit.git_blob===s.audit.git_blob);
  add("actual direct import text "+s.module,eq(s.source_text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),s.direct_imports));
 }
 const P=S.get(imports[0]).complete_interface,T=S.get(imports[1]).complete_interface;
 const p=P.raw_public_types[P.endpoints[0]],t=T.raw_public_types[T.endpoints[3]];
 add("whole2461 parent type and exact terminal row",H(p).bytes===2461&&p.includes("Canonical (orbit 196 (((k-1)-1)-1)) r W")&&p.endsWith("columnSum r W 3 = 8 "));
 add("whole218 terminal type",H(t).bytes===218&&t.includes("(hW : 5 ≤ W)")&&t.endsWith(": False "));
 add("parent and terminal explicit caller counts",P.argument_order[P.endpoints[0]].length===11&&T.argument_order[T.endpoints[3]].length===9);
 const C=I.import_closure,accepted=new Set(C.accepted_provider_metadata.map(p=>p.module)),index=new Map(C.unaccepted_supplier_order.map((m,i)=>[m,i]));
 add("exact six source suppliers",S.size===6&&index.size===6&&[...S.keys()].every(m=>index.has(m)));
 add("only accepted Foundation and Prefix",accepted.size===2&&accepted.has("P196.Foundations.LychrelDigitSums")&&accepted.has("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"));
 for(const s of I.suppliers)add("topological imports "+s.module,s.direct_imports.every(m=>accepted.has(m)||(index.has(m)&&index.get(m)<index.get(s.module))));
 add("minimal7 modules19 endpoints",C.with_candidate_module_count===7&&C.with_candidate_endpoint_count===19&&C.supplier_endpoint_count===18&&I.suppliers.reduce((a,s)=>a+s.complete_interface.full_type_count,0)===18&&eq(C.with_candidate_order,[...C.unaccepted_supplier_order,I.module]));
 add("source-only and frozen gate unchanged",I.scope.source_api_genuine===false&&I.scope.native_acceptance===false&&I.scope.current_three_target_gate_modified===false);
 return{schema:"p196-composition-author-source-check-v1",status:checks.every(c=>c.pass)?"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,full_type_count:1,explicit_imported_types:1,argument_counts:[11],same_history_tuple_entries:33,source_api_genuine:false,lean_compilation_performed:false,native_acceptance:false,checks};
}
