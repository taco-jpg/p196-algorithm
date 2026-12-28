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
function checkTask37(input,H){
 const base=buildInventoryNode({module:input.module,source_text:input.source,audit_text:input.audit,api_text:JSON.stringify(input.api),source:input.api.source,audit:input.api.audit,task:37,role:"SOURCE_ONLY"},H);
 const checks=base.checks.slice();
 const ok=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const s=input.source,imports=[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ok("exact two accepted direct imports",JSON.stringify(imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ok("thirty private and two public declarations",[...s.matchAll(/^private (?:theorem|def|abbrev) /gm)].length===30&&Object.keys(base.node.raw_public_types).length===2);
 ok("no unsupported proof shortcut",!/(?:\bnative_decide\b|\bnorm_num\b|\bunsafe\b|\bpartial_fixpoint\b)/.test(s));
 for(const donor of input.donors){
  ok("whole donor source "+donor.module,pin(donor.source_text,donor.source));
  ok("whole donor audit "+donor.module,pin(donor.audit_text,donor.audit));
  ok("whole genuine report "+donor.module,pin(donor.review_text,donor.review.hash));
  const review=JSON.parse(donor.review_text);
  ok("separate source-only genuine "+donor.module,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  for(const name of donor.used_declarations)ok("literal existing declaration "+name,decl(s,name)===decl(donor.source_text,name));
 }
 ok("exact seventeen donor declarations",input.helper_manifest.length===17&&input.donors.reduce((n,d)=>n+d.used_declarations.length,0)===17);
 for(const p of input.ng_profiles){
  const b=decl(s,p.name);
  ok("complete source profile "+p.name,b.includes("[p 0,p 1,p 2,p 3] = ["+p.source.join(",")+"]"));
  ok("complete low vector "+p.name,b.includes("= ["+p.low.join(",")+"]"));
  ok("complete high vector "+p.name,b.includes("["+p.high.join(",")+"]"));
  ok("four paired cells "+p.name,[...b.matchAll(/\(ng_cell p L /g)].length===4);
  ok("correct existing or new NG gate "+p.name,b.includes("have hng := "+p.ng));
 }
 const t1=base.node.raw_public_types[input.module+".actual196_one_five_ten_fourteen_incoming"];
 const t2=base.node.raw_public_types[input.module+".actual196_ten_four_eight_one_four_step_frontier"];
 ok("complete 1226 and 3389 type sizes",H(t1).bytes===1226&&H(t2).bytes===3389);
 ok("both complete nine-caller audits",Object.values(base.node.explicit_argument_counts).every(n=>n===9));
 ok("terminal growing prefix exact",t1.includes("[10,4+9*a,6+9*b,8+9*c]"));
 ok("terminal low/high bits retained",t1.includes("[0,1,a,b,c]")&&t1.includes("[1,a,b,c,t]"));
 ok("terminal same clock and width",t1.includes("Canonical (orbit 196 (k-1)) p (W-1)"));
 ok("both width-eight parity guards",t1.includes("(W = 8 → c = 0)")&&t2.includes("(W = 8 → c = 0)"));
 ok("source-width boundary cases use actual symmetry",s.includes("L = 4 ∨ L = 5 ∨ L = 6")&&s.includes("ha.2.2.2.1 0")&&s.includes("ha.2.2.2.1 1")&&s.includes("ha.2.2.2.1 2"));
 ok("width-eight central parity uses same source",s.includes("change q 3 % 2 = 0 at hcentral")&&s.includes("rw [hp3] at hcentral"));
 for(const r of input.four_step_rows){
  const w=r.width==="W"?"W":"(W-1)";
  ok("actual canonical row "+r.v,t2.includes("Canonical (orbit 196 ("+r.clock+")) "+r.v+" "+w));
  ok("actual complete join "+r.v,t2.includes("nextColumns (columnSum "+r.v+" "+w+") "+w+" i = columnSum "+r.target+" "+r.targetWidth+" i"));
  ok("retained prefix "+r.v,t2.includes(r.prefix));
  ok("retained low/high "+r.v,t2.includes(r.low)&&t2.includes(r.high));
 }
 ok("same terminal actual theorem invocation",s.includes("actual196_one_five_ten_fourteen_incoming (((k-1)-1)-1) W r hcanR hW"));
 ok("all three same-width substitutions",s.includes("subst L")&&s.includes("subst J")&&s.includes("subst M"));
 ok("all consecutive clocks are explicit",t2.includes("((k-1)-1) < (k-1)")&&t2.includes("(((k-1)-1)-1) < ((k-1)-1)")&&t2.includes("((((k-1)-1)-1)-1) < (((k-1)-1)-1)"));
 ok("new growing third scalar exact",s.includes("10 = (x+a)%10+(4+9*a+b)%10")&&s.includes("x = 6+9*b"));
 ok("new growing fourth scalar exact",s.includes("14 = (x+b)%10+(6+9*b+c)%10")&&s.includes("x = 8+9*c"));
 ok("first growing arm excludes fourth one by lower two",s.includes("have hright : 2 ≤ (3+9*a+b)%10 := by omega"));
 ok("minimal one-module two-endpoint closure",input.import_closure.supplier_module_count===0&&input.import_closure.with_candidate_module_count===1&&input.import_closure.with_candidate_endpoint_count===2);
 ok("existing donors copied not imported",input.donors.every(d=>d.literal_copy_only&&!d.whole_donor_imported&&!imports.includes(d.module)));
 ok("bounded consultation not whole-source review",input.scalar_consultation.source_api_genuine===false&&input.scalar_consultation.native_acceptance===false);
 ok("source-only actual-history scope",input.scope.actual_orbit&&input.scope.complete_same_history&&!input.scope.source_api_genuine&&!input.scope.native_acceptance&&!input.scope.current_native_gate_changed);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-source-check-v1",status:failed.length?"AUTHOR_SOURCE_CHECK_FAIL":"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,full_type_count:2,explicit_imported_types:2,argument_counts:[9,9],raw_type_bytes:[1226,3389],literal_donor_declarations:17,source_api_genuine:false,lean_compilation_performed:false,native_acceptance:false,checks};
}
