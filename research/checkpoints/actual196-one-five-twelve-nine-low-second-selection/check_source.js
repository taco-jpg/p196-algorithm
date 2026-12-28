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

function checkSelection(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const r=buildInventoryNode({module:I.module,source_text:I.source,audit_text:I.audit,api_text:JSON.stringify(I.api),source:I.api.source,audit:I.api.audit},H);
 checks.push(...r.checks);
 const E=I.type_extension,old=E.parent_raw_public_type,now=E.child_raw_public_type,F=E.frame;
 add("full1225-byte parent",H(old).bytes===1225&&old===I.parent.complete_interface.raw_public_types[I.parent.endpoint]);
 add("literal parent audit type",E.parent_raw_expanded_type===old);
 add("full1235-byte child",H(now).bytes===1235&&now===Object.values(r.node.raw_public_types)[0]);
 add("one exact10-byte extension",H(now).bytes-H(old).bytes===10&&old.split(F.before).length===2&&now.split(F.after).length===2&&old.replace(F.before,F.after)===now);
 add("whole parent recovered by inverse",now.replace(E.inverse.before,E.inverse.after)===old);
 add("every original witness retained",eq(E.preserved_witnesses,["p","a","b","c","t"])&&E.preserved_actual_clock==="k-1"&&E.preserved_width==="W-1");
 add("remaining bits not selected away",eq(E.remaining_bits,["b","c","t"])&&E.new_guard==="a = 0"&&E.preserved_parent_guard==="a = 1 → b = 1");
 const tuple=I.source.match(/obtain ⟨([\s\S]*?)⟩ :=/),returned=I.source.match(/refine ⟨([\s\S]*?)⟩/);
 add("all21 parent tuple entries obtained",!!tuple&&eq(tuple[1].split(",").map(s=>s.trim()),I.tuple_order)&&I.tuple_order.length===21);
 add("identical tuple returned plus new guard",!!returned&&eq(returned[1].split(",").map(s=>s.trim()),[...I.tuple_order,"?_"]));
 add("exact9-caller parent",I.source.includes("TenThirteenEightReturnObstruction.actual196_one_five_twelve_nine_high_second_selection\n      k W d hcanon hW h0 h1 h2 h3"));
 add("existing guard supplies b1",I.source.includes("have ha1 : a = 1 := by omega\n  have hb1 : b = 1 := hselect ha1"));
 add("same actual p and width at cut",I.source.includes("TenThirteenSeventeenReturnObstruction.actual196_ten_thirteen_seventeen_one_or_ten_impossible\n    (k-1) (W-1) c p hcanP (by omega) hc hp.1"));
 add("same p prefix supplies all columns",I.source.includes("have hp := hpreP\n  simp only [List.cons.injEq,and_true] at hp")&&I.source.includes("(by simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hp.2.1)")&&I.source.includes("(by simpa only [hb1,Nat.mul_one,Nat.reduceAdd] using hp.2.2.1)")&&I.source.includes("    hp.2.2.2"));
 add("whole direct parent source",pin(H(I.parent.source_text),I.parent.source));
 add("whole direct parent audit",pin(H(I.parent.audit_text),I.parent.audit));
 add("whole new cut source",pin(H(I.cut.source_text),I.cut.source));
 add("whole new cut audit",pin(H(I.cut.audit_text),I.cut.audit));
 add("Task30 whole genuine gap retained",I.parent.whole_module_genuine==="UNHELD");
 add("Task34 current source-only scope retained",I.cut.whole_module_genuine==="PENDING"&&I.cut.native_acceptance===false);
 add("only exact two imports",eq(r.node.direct_imports,[I.parent.module,I.cut.module]));
 const C=I.import_closure,index=new Map(C.supplier_order.map((m,i)=>[m,i])),accepted=new Set(C.accepted_modules);
 add("nine suppliers24 endpoints",C.supplier_nodes.length===9&&index.size===9&&C.supplier_nodes.reduce((a,n)=>a+n.endpoint_count,0)===24);
 for(const n of C.supplier_nodes)add("topological import "+n.module,n.direct_imports.every(d=>accepted.has(d)||(index.has(d)&&index.get(d)<index.get(n.module))));
 add("full selection slice10 modules25 endpoints",C.with_candidate_module_count===10&&C.with_candidate_endpoint_count===25&&eq(C.with_candidate_order,[...C.supplier_order,I.module]));
 add("no private donor or scalar reproving",!/^private (theorem|def|abbrev) /m.test(I.source)&&I.scope.private_donor_proofs===0&&I.scope.scalar_census===0);
 add("candidate unreviewed and uncompiled",I.scope.source_api_genuine===false&&I.scope.native_acceptance===false&&I.scope.current_three_target_gate_modified===false);
 return{schema:"p196-full-parent-selection-author-check-v1",status:checks.every(c=>c.pass)?"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,full_type_count:1,explicit_imported_types:1,explicit_argument_counts:[9],full_parent_bytes:1225,full_child_bytes:1235,extension_bytes:10,source_api_genuine:false,lean_compilation_performed:false,native_acceptance:false,checks};
}
