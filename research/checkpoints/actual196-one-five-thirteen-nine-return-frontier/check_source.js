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
function checkTask42(input,H){
 const tests=[],test=(name,pass)=>tests.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),M=input.module,S=input.source,A=input.audit;
 const out=buildInventoryNode({module:M,source_text:S,audit_text:A,api_text:JSON.stringify(input.api),source:{commit:input.source_commit,path:input.checkpoint_prefix+"/sources/OneFiveThirteenNineReturnFrontier.lean.txt",...input.source_hash},audit:{commit:input.source_commit,path:input.checkpoint_prefix+"/sources/ImportedAudit.lean.txt",...input.audit_hash}},H);tests.push(...out.checks);
 const node=out.node,refs=input.ordinary_references;
 test("Exact current source core",input.source_commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f"&&input.source_metadata.commit.sha===input.source_commit&&input.source_metadata.commit.tree.sha===input.source_tree);
 test("Actual sole partial source parent",input.source_metadata.commit.parents.length===1&&input.source_metadata.commit.parents[0].sha===input.first_stage.commit&&input.first_stage.commit==="a49ee5770e0f82073594c633241adc0faa259c48");
 test("Eight public endpoints and exact callers",Object.keys(node.raw_public_types).length===8&&eq(Object.values(node.explicit_argument_counts),[7,8,7,8,9,9,9,9]));
 test("Exact complete type byte lengths",eq(Object.values(node.raw_public_types).map(x=>H(x).bytes),[198,212,181,197,222,223,1073,3981]));
 for(const r of refs)test("Complete ordinary input "+r.ref+":"+r.path,r.complete===true&&eq(H(r.content),r.hash));
 test("Exactly12 complete ordinary references",refs.length===12);
 for(const h of input.helpers){
  const r=refs.find(x=>x.ref===h.source.commit&&x.path===h.source.path);
  test("Literal full donor "+h.name,!!r&&extractDecl(r.content,h.name)===h.text&&extractDecl(S,h.name)===h.text&&eq(H(h.text),h.hash)&&eq(r.hash,h.source_hash));
 }
 test("Exactly28 literal helper declarations",input.helpers.length===28&&new Set(input.helpers.map(x=>x.name)).size===28);
 for(const n of input.first_stage.public_names){test("Unchanged partial declaration "+n,extractDecl(input.first_stage.source,n)===extractDecl(S,n));test("Unchanged partial full type "+n,input.first_stage.api.raw_public_types[M+"."+n]===node.raw_public_types[M+"."+n]);}
 test("Four initial complete public proofs retained",input.first_stage.public_names.length===4&&eq(H(input.first_stage.source),input.first_stage.source_hash)&&eq(H(input.first_stage.audit),input.first_stage.audit_hash));
 for(const[rShort,count]of [["NongrowingReturnObstructions",86],["FiveTwoNineReturnFrontier",65],["OneSixFifteenReturnFrontier",161],["TenFourEightOneReturnFrontier",192]]){
  const src=refs.find(x=>x.module?.endsWith("."+rShort)&&x.role==="source"),rr=refs.find(x=>x.module?.endsWith("."+rShort)&&x.role==="review"),r=JSON.parse(rr.content);
  test("Separate genuine supplier "+rShort,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_passed===count&&r.checks_failed===0&&r.native_acceptance===false&&r.source.commit===src.ref&&r.source.path===src.path&&r.source.git_blob===src.hash.git_blob);
 }
 const d=input.direct_type_bindings,dr=refs.find(x=>x.ref===d.source.commit&&x.path===d.source.path),da=refs.find(x=>x.ref===d.audit.commit&&x.path===d.audit.path),review=JSON.parse(refs.find(x=>x.module===d.supplier_module&&x.role==="review").content);
 const supplier=buildInventoryNode({module:d.supplier_module,source_text:dr.content,audit_text:da.content,api_text:JSON.stringify(review),source:d.source,audit:d.audit},H);tests.push(...supplier.checks.map(c=>({name:"Direct Task26 interface: "+c.name,pass:c.pass})));
 test("Complete1906-byte11-caller Task26 interface",supplier.node.raw_public_types[d.supplier_endpoint]===d.raw_type&&H(d.raw_type).bytes===1906&&eq(supplier.node.argument_order[d.supplier_endpoint],d.callers)&&d.callers.length===11);
 const ext=input.type_extension,pr=node.raw_public_types[ext.parent_endpoint],cr=node.raw_public_types[ext.child_endpoint];
 test("Whole1073-byte parent binding",pr===ext.parent_raw_type&&H(pr).bytes===1073);
 test("Whole3981-byte child binding",cr===ext.child_raw_type&&H(cr).bytes===3981);
 test("Exact2908-byte reversible insertion",pr.slice(0,-ext.parent_trailing_separator.length)+ext.appended_text===cr&&cr.slice(0,-ext.appended_text.length)+ext.parent_trailing_separator===pr&&H(cr).bytes-H(pr).bytes===2908);
 const conclusion=d.raw_type.slice(d.raw_type.indexOf("0 < k ∧ (k-1) < k ∧")).trimEnd();
 test("Entire Task26 conclusion retained",conclusion===ext.supplier_full_conclusion&&ext.supplier_raw_type===d.raw_type);
 const subst=ext.simultaneous_capture_avoiding_substitution,shifted=conclusion.replace(/\b(?:k|W|v|d|p|s|q)\b/g,n=>subst[n]);
 test("Capture-avoiding complete supplier transport",shifted===ext.supplier_shifted_full_conclusion&&cr.includes(shifted));
 test("All seven substitutions explicit",eq(subst,{k:"((k-1)-1)",W:"(W-1)",v:"0",d:"q",p:"r",s:"s",q:"z"}));
 test("Same s selector retains original wrapped alternative",cr.includes("s = 0 ∧ 0 = 1")&&cr.trimEnd().endsWith("∧ s = 1)")&&S.includes("hhighR,hcases,hs1"));
 const final=extractDecl(S,"actual196_one_five_thirteen_nine_return_frontier");
 test("Actual Task26 eleven-argument application",final.includes("FiveTwoNineReturnFrontier.actual196_five_two_nine_return_frontier\n      ((k-1)-1) (W-1) 0 q hcanQ (by omega) (by decide)")&&final.includes("hq.1 hq.2.1 hq.2.2.1"));
 test("Same middle q and complete original payload returned",final.includes("by omega,q,hcanQ,haQ,hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ")&&final.includes("hkQ,hstepR,r,s,hs,hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hcases,hs1"));
 const closure=input.import_closure,seen=new Set(closure.accepted_base_modules);
 test("Minimal unaccepted closure3/full14",closure.module_count===3&&closure.full_endpoint_count===14&&closure.ordered_modules.length===3&&closure.ordered_modules.reduce((n,r)=>n+r.full_endpoint_count,0)===14);
 for(const row of closure.ordered_modules){const src=row.module===M?S:refs.find(x=>x.module===row.module&&x.role==="source").content,imports=src.match(/^import .+$/gm).map(x=>x.slice(7));test("Exact topological import closure "+row.module,eq(imports,row.imports)&&imports.every(x=>seen.has(x))&&row.native_acceptance===false);seen.add(row.module);}
 test("Copied donors do not widen imports",closure.copied_donor_modules_not_imported.every(x=>!node.direct_imports.includes(x)&&!input.api.direct_dependencies.includes(x))&&eq(input.api.direct_dependencies,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"]));
 for(const row of input.paired_cell_examples){
  test("Fixed port dimensions "+row.name,row.source.length===4&&row.target.length===4&&row.low.length===5&&row.high.length===5&&row.low[0]===0&&row.source.every(x=>x>=0&&x<=18)&&[...row.low,...row.high].every(x=>x===0||x===1));
  for(let i=0;i<4;i++){const x=row.source[i],lo=row.low[i],hi=row.high[i],a=row.low[i+1],b=row.high[i+1],y=row.target[i];const quot=a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10);const emit=row.growth==="nongrowing"?y+10*(a+hi)===2*x+lo+b:i===0?y===(x+lo)%10+1:y===(x+lo)%10+(row.source[i-1]+hi)%10;test("Stated fixed "+row.growth+" cell "+row.name+"/"+i,quot&&emit);}
 }
 test("Only eight already-stated fixed profiles evaluated",input.paired_cell_examples.length===8&&input.paired_cell_examples.filter(x=>x.growth==="growing").length===1);
 const inc=extractDecl(S,"actual196_one_five_thirteen_nine_incoming");
 test("Three cuts use the SAME actual predecessor",["actual196_ten_thirteen_eighteen_impossible","actual196_ten_four_nine_zero_impossible","actual196_ten_four_eighteen_zero_impossible"].every(x=>inc.includes(x+" (k-1) (W-1) p hcanP")));
 test("All four reflected bits retained until selection",["let a := carry q ((W-1)-1)","let b := carry q ((W-1)-2)","let c := carry q ((W-1)-3)","let t := carry q ((W-1)-4)"].every(x=>inc.includes(x)));
 test("Third wrap correlations precede actual cuts",inc.includes("⟨hp2,hab',hcb'⟩")&&inc.includes("⟨hp3,hct⟩")&&inc.includes("have ht1 : t = 1 := by omega"));
 test("Target short widths and predecessor central parity handled",S.includes("W = 5 ∨ W = 6 ∨ W = 7")&&inc.includes("have hWeq : W = 8")&&inc.includes("change q 3 % 2 = 0 at hcentral")&&inc.includes("rw [hp39] at hcentral"));
 test("The NG x4/x9 wrap is tested before exclusion",S.includes("change p 2 = 4+5*s at hp2")&&S.includes("have hs0 : s = 0 := by")&&S.includes("ng_one_zero_zero_impossible _ _ _ (by simpa only [hs1] using hc3)"));
 test("G10490 positive reflected fourth contribution",S.includes("have hright : 3 ≤ (4+9*a+b)%10")&&S.includes("growing_ten_four_nine_third_scalar"));
 test("Three actual NG clocks in10490 cut",extractDecl(S,"actual196_ten_four_nine_zero_impossible").includes("(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1"));
 test("Zero-eighteen cut takes a real third predecessor",extractDecl(S,"actual196_ten_four_eighteen_zero_impossible").includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
 test("All8 qualified source and audit axiom commands",Object.keys(node.raw_public_types).every(n=>S.includes("#print axioms "+n)&&A.includes("#print axioms "+n)));
 test("No new compilation or acceptance claim",input.scope.status==="SOURCE_ONLY_UNCOMPILED"&&input.scope.source_api_genuine===false&&input.scope.native_acceptance===false&&input.scope.lean_processes===0&&input.scope.original_requests===0&&input.scope.ref_mutations===0&&input.scope.workflow_actions===0);
 test("No scalar or graph census and no accepted replay",input.scope.new_scalar_census===0&&input.scope.new_graph_census===0&&input.scope.accepted_proof_replays===0);
 test("Terminal actual return remains open",input.next_actual_ports.length===1&&eq(input.next_actual_ports[0].prefix,[2,11,9,1])&&input.next_actual_ports[0].excluded===false);
 const failures=tests.filter(x=>!x.pass);
 return {schema:"p196-task42-source-author-checks-v1",status:failures.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",checks_passed:tests.length-failures.length,checks_failed:failures.length,checks:tests,failures,source_commit:input.source_commit,source:input.source_hash,audit:input.audit_hash,full_endpoint_count:8,source_api_genuine:false,native_acceptance:false,lean_processes:0,new_scalar_census:0,new_graph_census:0,accepted_proof_replays:0,original_requests:0,original196_status:"UNDECIDED"};
}
