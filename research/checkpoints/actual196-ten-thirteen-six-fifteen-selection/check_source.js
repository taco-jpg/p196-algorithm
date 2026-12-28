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
function decl(text,name){
 const re=/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm;
 const starts=[...text.matchAll(re)];const i=starts.findIndex(m=>m[1]===name);
 if(i<0)throw Error("Missing "+name);
 let s=text.slice(starts[i].index,i+1<starts.length?starts[i+1].index:text.indexOf("\nend ",starts[i].index)).trimEnd();
 s=s.replace(/\n\/--[\s\S]*?\*\/\s*$/,"").trimEnd();
 return s+"\n\n";
}
function checkTask38(input,H){
 const base=buildInventoryNode({module:input.module,source_text:input.source,audit_text:input.audit,api_text:JSON.stringify(input.api),source:input.api.source,audit:input.api.audit,task:38,role:"SOURCE_ONLY"},H);
 const checks=base.checks.slice(),s=input.source;
 const ok=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const imports=[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ok("exact five direct imports",JSON.stringify(imports)===JSON.stringify(input.api.direct_dependencies)&&imports.length===5);
 ok("twenty-eight private and two public declarations",[...s.matchAll(/^private (?:theorem|def|abbrev) /gm)].length===28&&Object.keys(base.node.raw_public_types).length===2);
 ok("no unsupported proof shortcuts",!/(?:\bnative_decide\b|\bnorm_num\b|\bunsafe\b|\bpartial_fixpoint\b)/.test(s));
 for(const supplier of input.suppliers){
  ok("whole source "+supplier.module,pin(supplier.source_text,supplier.source));
  ok("whole audit "+supplier.module,pin(supplier.audit_text,supplier.audit));
  if(supplier.api_document)ok("whole API "+supplier.module,pin(supplier.api_text,supplier.api_document.hash));
  if(supplier.review){
   ok("whole genuine "+supplier.module,pin(supplier.review_text,supplier.review.hash));
   const r=JSON.parse(supplier.review_text);
   ok("separate genuine status "+supplier.module,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  }
 }
 const donor=input.suppliers.find(x=>x.module.endsWith(".ZeroArmHighSecondChainObstruction"));
 for(const h of input.helper_manifest)ok("literal donor "+h.name,decl(s,h.name)===decl(donor.source_text,h.name)&&pin(decl(s,h.name),h.hash));
 ok("nineteen literal donor declarations",input.helper_manifest.length===19);
 const parent=input.suppliers.find(x=>x.module.endsWith(".TenFourEightOneReturnFrontier"));
 const ext=input.type_extension;
 ok("whole parent type authority",parent.complete_interface.raw_public_types[ext.parent_endpoint]===ext.parent_raw_type);
 ok("unique parent insertion anchor",ext.parent_raw_type.split(ext.frame.before).length===2);
 ok("complete forward parent extension",ext.parent_raw_type.replace(ext.frame.before,ext.frame.after)===ext.child_raw_type);
 ok("complete inverse parent recovery",ext.child_raw_type.replace(ext.frame.after,ext.frame.before)===ext.parent_raw_type);
 ok("exact3389 plus2777 equals6166",H(ext.parent_raw_type).bytes===3389&&H(ext.child_raw_type).bytes===6166&&H(ext.child_raw_type).bytes-H(ext.parent_raw_type).bytes===2777);
 const childName=input.module+".actual196_ten_four_eight_one_high_second_frontier";
 ok("extended type equals actual whole child",base.node.raw_public_types[childName]===ext.child_raw_type);
 const t=input.conclusion_transport;
 const transformed=t.standalone_conclusion.trim().replace(/\b(k|W|d|p|q|r)\b/g,w=>t.substitutions[w]);
 ok("complete standalone conclusion transport",transformed===t.expanded_conditional_payload);
 ok("transport inserted whole under a1",ext.frame.after.includes("(a = 1 →\n        "+transformed+")"));
 const child=decl(s,"actual196_ten_four_eight_one_high_second_frontier");
 const obtained=child.match(/obtain ⟨([\s\S]*?)⟩ :=\n    TenFourEightOneReturnFrontier/)[1].split(",").map(x=>x.trim());
 const returned=child.match(/refine ⟨([\s\S]*?)⟩/)[1].split(",").map(x=>x.trim());
 ok("all51 original tuple entries retained",obtained.length===51&&returned.length===52&&JSON.stringify(returned.slice(0,-1))===JSON.stringify(obtained)&&returned.at(-1)==="?_");
 ok("same s canonical caller and width",child.includes("((((k-1)-1)-1)-1) (W-1) b c s hcanS (by omega) hbb hcb hs.1"));
 ok("only high-second conditional",child.includes("intro ha1")&&child.includes("[ha1,Nat.mul_one,Nat.reduceAdd]"));
 ok("full raw2478 and6166 sizes",Object.values(base.node.raw_public_types).map(x=>H(x).bytes).join(",")==="2478,6166");
 ok("complete13 and9 caller audits",Object.values(base.node.explicit_argument_counts).join(",")==="13,9");
 const pub=decl(s,"actual196_ten_thirteen_six_fifteen_frontier");
 for(const row of input.selected_rows){
  ok("actual canonical selected row "+row.v,pub.includes("Canonical (orbit 196 ("+row.clock+")) "+row.v+" W"));
  ok("full selected join "+row.v,pub.includes("nextColumns (columnSum "+row.v+" W) W i = columnSum "+row.target+" W i"));
  ok("complete selected exterior "+row.v,pub.includes(row.prefix));
  ok("both selected carry vectors "+row.v,pub.includes(row.low)&&pub.includes(row.high));
 }
 ok("all three SAME width substitutions",pub.includes("subst L")&&pub.includes("subst J")&&pub.includes("subst M"));
 ok("one-six13 actual bound uses SAME r",pub.includes("TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2"));
 ok("one-six14 actual bound uses SAME r",pub.includes("ZeroArmHighSecondChainObstruction.actual196_one_six_fourteen_fourth_ge_eight\n    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2"));
 ok("b0 and c0 cases bounded before rejection",s.includes("(b = 0 → x ≤ 1) ∧ (c = 0 → x ≤ 2)")&&pub.includes("hsmallB hb0")&&pub.includes("hsmallC hc0"));
 ok("both fourth4/9 wraps retained",s.includes("x = 4+5*a ∧ t = 0")&&pub.includes("obtain ⟨hr3wrap,hhigh4⟩ := hwrap hb1 hc1"));
 ok("actual bound selects low carry1 and fourth9",pub.includes("have hlow41 : carry (columnSum r W) 4 = 1 := by omega")&&pub.includes("have hr39 : columnSum r W 3 = 9 := by omega"));
 ok("correct three-element terminal prefix projection",s.includes("[p 0,p 1,p 2] = [1,6,13+b]")&&pub.includes("using hr.2.2")&&!pub.includes("using hr.2.2.1"));
 ok("a0 parent remains",input.scope.a_zero_arm_retained&&input.api.scope.a_zero_arm_retained);
 ok("exact6-module19-endpoint closure",input.import_closure.with_candidate_module_count===6&&input.import_closure.with_candidate_endpoint_count===19);
 const supplied=new Map(input.suppliers.map(x=>[x.module,x]));
 const accepted=new Set(input.import_closure.accepted_provider_metadata.map(x=>x.module)),seen=new Set(accepted);
 for(const module of input.import_closure.unaccepted_supplier_order){
  const node=supplied.get(module);
  ok("topological source import "+module,node.complete_interface.direct_imports.every(x=>seen.has(x)||x==="Std"));
  seen.add(module);
 }
 ok("pending Task30 and Task37 not upgraded",input.suppliers.filter(x=>x.module.endsWith(".TenThirteenEightReturnObstruction")||x.module.endsWith(".TenFourEightOneReturnFrontier")).every(x=>!x.review&&!x.native_acceptance));
 const correction=input.source_correction;
 let original=s;
 for(const f of correction.frames){ok("unique private binder correction "+f.after.split("\n")[0],original.split(f.after).length===2);original=original.replace(f.after,f.before);}
 ok("exact original full source recovered",pin(original,correction.original_source_hash));
 ok("exact current full source after two underscores",pin(s,correction.current_source_hash)&&H(s).bytes===H(original).bytes+2);
 ok("no public type or audit correction",correction.public_types_changed===false&&correction.audit_changed===false);
 ok("source-only candidate and current gate unchanged",!input.scope.source_api_genuine&&!input.scope.native_acceptance&&!input.scope.current_native_gate_changed);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-source-check-v1",status:failed.length?"AUTHOR_SOURCE_CHECK_FAIL":"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,full_type_count:2,explicit_imported_types:2,argument_counts:[13,9],raw_type_bytes:[2478,6166],literal_donor_declarations:19,parent_raw_bytes:3389,extension_bytes:2777,source_api_genuine:false,lean_compilation_performed:false,native_acceptance:false,checks};
}
