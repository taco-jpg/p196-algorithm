function extractDecl(src,name){const re=/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm;const all=[...src.matchAll(re)],i=all.findIndex(m=>m[1]===name);if(i<0)throw Error("missing "+name);let out=src.slice(all[i].index,i+1<all.length?all[i+1].index:src.indexOf("\nend ",all[i].index));out=out.replace(/\n\/--(?:(?!\/--)[\s\S])*?-\/\s*$/,"\n");return out.trimEnd()+"\n\n";}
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

function checkSource(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass,category="source_api")=>checks.push({name,pass:!!pass,category});
 const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const C=I.candidate,S=C.source_text,A=C.audit_text,api=JSON.parse(C.api_text),R=I.references;
 const inv=buildInventoryNode(C,H);
 for(const c of inv.checks)add(c.name,c.pass);
 for(const[id,f]of Object.entries(R))add(id+" whole ordinary reference pin",f.complete===true&&typeof f.content==="string"&&pin(f.content,f.hash),"ordinary_binding");
 const donor=R.donor24.content,donorReview=JSON.parse(R.donor24_review.content);
 add("Fifteen copied helper records",I.literal_helpers.length===15);
 for(const h of I.literal_helpers)add("Literal helper "+h.name,extractDecl(S,h.name)===extractDecl(donor,h.name)&&pin(extractDecl(S,h.name),h.hash));
 add("Held Task24 genuine is scoped to exact donor",donorReview.schema==="p196-independent-source-api-review-v1"&&donorReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorReview.source_origin_commit===R.donor24.ref&&donorReview.source.git_blob===R.donor24.hash.git_blob&&donorReview.native_acceptance===false,"provenance");
 add("Held genuine123 is not current compiler acceptance",donorReview.checks_passed===123&&I.current_scope.donor_genuine_checks_attributed===123&&!I.current_scope.native_acceptance,"provenance");
 const partial=R.partial_source.content,oldNames=[...partial.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 add("Twenty-four complete standalone declarations retained",oldNames.length===24&&I.preserved_declarations.length===24);
 for(const n of oldNames)add("Preserved standalone declaration "+n,extractDecl(S,n)===extractDecl(partial,n));
 const P=R.parent_source.content,PA=R.parent_audit.content,papi=JSON.parse(R.parent_api.content);
 const parentName=I.type_extension.parent.module+"."+I.type_extension.parent.name,childName=C.module+"."+I.type_extension.child.name;
 const extractRaw=(src,n)=>{const q=n.split(".").at(-1),m="theorem "+q,start=src.indexOf(m);if(start<0)throw Error("Missing declaration "+n);return src.slice(start+m.length,src.indexOf(":= by",start));};
 const parentRaw=extractRaw(P,parentName),childRaw=extractRaw(S,childName),E=I.type_extension,frame=E.frames[0];
 add("Complete parent raw4664 equals source and API",H(parentRaw).bytes===4664&&parentRaw===E.parent.raw&&parentRaw===papi.raw_public_types[parentName]);
 add("Parent audit has the same complete type",PA.includes("example"+parentRaw+":= by\n"));
 add("Parent current source and original audit origins",R.parent_source.ref==="c6b70837e51d03fb0a1c9619579eb038e4d5c77c"&&R.parent_audit.ref==="b21da7e0675c9cfe3cbb675f3dfe22622711fa0d","ordinary_binding");
 add("Parent source-only qualification retained",JSON.parse(R.parent_status.content).native_acceptance===false&&JSON.parse(R.parent_status.content).source_api_genuine===false,"provenance");
 add("Full child raw6625 equals source and API",H(childRaw).bytes===6625&&childRaw===E.child.raw&&childRaw===api.raw_public_types[childName]);
 add("Exactly one forward frame",E.frames.length===1&&parentRaw.split(frame.before).length===2&&parentRaw.replace(frame.before,frame.after)===childRaw);
 add("Complete parent recovered by exact inverse",childRaw.split(frame.after).length===2&&childRaw.replace(frame.after,frame.before)===parentRaw);
 add("Type addition exactly1961 bytes",H(childRaw).bytes-H(parentRaw).bytes===1961&&E.net_added_bytes===1961);
 const singleName=C.module+"."+E.standalone_supplier.name,singleRaw=extractRaw(S,singleName);
 add("Standalone raw1903 unchanged",H(singleRaw).bytes===1903&&singleRaw===extractRaw(partial,singleName));
 const marker="(h3 : columnSum d W 3 = 7+9*b) :\n    ";
 const concl=singleRaw.split(marker)[1].trimEnd(),map=E.standalone_supplier.simultaneous_identifier_substitution;
 const transported=concl.replace(/\b(k|W|d|p|L)\b/g,k=>map[k]);
 add("Whole standalone conclusion preserved",concl===E.standalone_supplier.complete_conclusion);
 add("Simultaneous SAME-clock transport exact",eq(map,{k:"(k-1)",W:"L",d:"p",p:"q",L:"N"})&&transported===E.standalone_supplier.transported_complete_conclusion);
 add("Complete transported conclusion inside original G binder",frame.after.includes("("+transported.split("\n").map((s,i)=>i?"          "+s:s).join("\n")+")")&&frame.before.includes("[1,1,a,b,c]"));
 const continuation="        (carry (columnSum p L) L = 0 →";
 add("Whole original NG continuation literal",childRaw.slice(childRaw.indexOf(continuation))===parentRaw.slice(parentRaw.indexOf(continuation)));
 const proof=extractDecl(S,E.child.name).split(":= by\n")[1];
 add("Full parent application exact nine callers",proof.includes(E.parent.module+"."+E.parent.name+"\n      k W d hcanon hW h0 h1 h2 h3"));
 add("Same p L a b passed to full supplier",proof.includes("(k-1) L a b p hcanP (by omega) hab hbb\n      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2"));
 add("Original NG alternative returned intact",proof.includes("exact Or.inl hcase"));
 add("Original NG continuation returned intact",proof.includes("hnextP,hjoinP,?_,hngContinuation"));
 add("Original G ports and entire supplier conclusion returned",proof.includes("exact Or.inr ⟨hplus,hgrow,a,b,c,hab,hbb,hcb,hpre,hlow,hhigh,hfollow⟩"));

 add("Complete caller maps13 and9",eq(Object.values(api.explicit_argument_counts),[13,9]));
 add("Both source and audit have two axiom print sites",(S.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2);
 add("No unsupported/bypass tactics in current source",!/\b(?:sorry|admit|axiom|native_decide|norm_num|by_contra)\b/.test(S.replace(/^#print axioms .*$/gm,"")));
 add("No standalone closed-goal decide",!(/^\s*decide\s*$/m.test(S)));
 const wellParen=s=>{let n=0;for(const c of s){if(c==="(")n++;if(c===")"&&--n<0)return false;}return n===0;};
 add("Both full types have balanced round grouping",Object.values(api.raw_public_types).every(wellParen));
 add("Exact complete NG ports retained",singleRaw.includes("[4,17,1+4*a,3+10*a+5*b]")&&singleRaw.includes("[0,0,1,0,a]")&&singleRaw.includes("[0,1,0,a,1-b]"));
 add("Exact complete G ports retained",singleRaw.includes("[18,5+9*u,7+9*v,9*b+9*w]")&&singleRaw.includes("[0,1,u,v,w]")&&singleRaw.includes("[1,u,v,w,t]"));
 add("Both fourth-source wrap relations retained",singleRaw.includes("(b = 0 → w ≤ v ∧ w ≤ t)")&&singleRaw.includes("(b = 1 → v ≤ w ∧ t ≤ w)"));
 add("Both width7 boundary guards retained",singleRaw.includes("(L = 7 → b = 1)")&&singleRaw.includes("(L = 7 → w = b ∧ t = v)"));
 add("Actual predecessor at k-1 and full join",singleRaw.includes("Canonical (orbit 196 (k-1)) p L")&&singleRaw.includes("nextColumns (columnSum p L) L i = columnSum d W i"));
 add("New actual q at exact preceding clock",childRaw.includes("Canonical (orbit 196 ((k-1)-1)) q N")&&childRaw.includes("nextColumns (columnSum q N) N i = columnSum p L i"));
 const closure=I.import_closure,union=JSON.parse(R.union.content);
 add("Two-module five-endpoint closure",closure.module_count===2&&closure.full_endpoint_count===5&&closure.ordered_modules.length===2&&closure.ordered_modules[0].full_endpoint_count===3&&closure.ordered_modules[1].full_endpoint_count===2,"import_binding");
 add("Current actual imports exact",eq(inv.node.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",E.parent.module]),"import_binding");
 add("Parent actual imports accepted bases only",eq(P.match(/^import .+$/gm).map(x=>x.slice(7)),closure.accepted_base_modules),"import_binding");
 for(const n of closure.accepted_base_modules)add("Frozen accepted base provider "+n,union.providers.some(x=>x.module===n&&x.accepted_key),"import_binding");
 add("Copied Task24 is not imported",!inv.node.direct_imports.includes("P196.Actual196NongrowthAdjacency.NineFourteenIncomingObstructions"),"import_binding");
 add("Future source closure source pins exact",closure.ordered_modules[1].source.commit===I.actual_binding.core_commit&&closure.ordered_modules[1].source.git_blob===C.source.git_blob&&closure.ordered_modules[1].audit.git_blob===C.audit.git_blob,"import_binding");
 const B=I.actual_binding;
 add("Actual full core sole partial parent",B.core.commit.parents.length===1&&B.core.commit.parents[0].sha===B.partial_commit&&B.core.commit.tree.sha===B.core_tree,"actual_binding");
 add("Actual partial sole Task43 final parent",B.partial.commit.parents.length===1&&B.partial.commit.parents[0].sha===B.parent&&B.parent==="648d47726db4471fb5ce8a8b43a8c09942325c86","actual_binding");
 for(const[k,pinInfo]of[["source",C.source],["audit",C.audit]]){
   const path=B[k].path.slice(B.prefix.length+1),leaf=B.core.entries.find(e=>e.relative_path===path);
   add("Actual "+k+" leaf and full readback",B[k].commit===B.core_commit&&leaf?.sha===pinInfo.git_blob&&B.whole_source_core_readbacks.some(f=>f.path===B[k].path&&eq(f.hash,pinInfo)&&f.complete),"actual_binding");
 }
 add("All eleven core files whole-read",B.whole_source_core_readbacks.length===11&&B.core.entries.length===11,"actual_binding");
 add("No native or independent acceptance inferred",I.current_scope.native_acceptance===false&&I.current_scope.source_api_genuine===false&&I.current_scope.author_only===true,"provenance");
 add("Bounded scalar assistance disclosed",I.scalar_consultation.agent==="/root/native117_retry"&&I.scalar_consultation.scope.includes("no source/API review"),"provenance");
 const failed=checks.filter(x=>!x.pass),categories={};for(const c of checks){categories[c.category]??={passed:0,failed:0};categories[c.category][c.pass?"passed":"failed"]++;}
 return {schema:"p196-nine-fourteen-three-twelve-source-author-checks-v1",status:failed.length?"SOURCE_AUTHOR_FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",author:I.author,module:C.module,source_commit:B.core_commit,source:C.source,audit:C.audit,checks_passed:checks.length-failed.length,checks_failed:failed.length,categories,checks,full_endpoint_count:2,raw_type_bytes:[1903,6625],explicit_callers:[13,9],native_acceptance:false,source_api_genuine:false,prior_checks_attributed_only:{partial_author:28,parent_author:205,donor_genuine:123},scope:"Source/API, exact complete statement transport, copied-body identity and ordinary immutable binding. No Lean/native execution or scalar census."};
}
