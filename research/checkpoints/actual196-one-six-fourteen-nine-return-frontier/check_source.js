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
function checkTask40(input,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const spec={module:input.module,source_text:input.source,audit_text:input.audit,api_text:JSON.stringify(input.api),source:{commit:input.source_commit,path:input.checkpoint_prefix+"/"+input.api.source.path},audit:{commit:input.source_commit,path:input.checkpoint_prefix+"/"+input.api.audit.path}};
 const own=buildInventoryNode(spec,H);checks.push(...own.checks.map(c=>({...c,name:"current "+c.name})));
 ok("current source whole pin",pin(input.source,input.source_hash));ok("current imported audit whole pin",pin(input.audit,input.audit_hash));
 const names=Object.keys(input.api.raw_public_types),expected=["admissible_one_five_thirteen_fourth_ge_eight","actual196_one_five_thirteen_fourth_ge_eight","no_admissible_into_five_seven_nine_zero","actual196_ten_fourteen_eighteen_zero_impossible","actual196_one_six_fourteen_nine_incoming","actual196_ten_five_nine_zero_return_frontier","actual196_one_six_fourteen_nine_return_frontier"];
 ok("all seven exact endpoints",names.length===7&&expected.every((n,i)=>names[i]===input.module+"."+n));
 ok("exact seven caller counts",JSON.stringify(Object.values(input.api.explicit_argument_counts))==="[7,8,8,9,9,9,9]");
 ok("exact seven raw type byte counts",JSON.stringify(names.map(n=>H(input.api.raw_public_types[n]).bytes))==="[197,211,207,224,1139,3894,5455]");
 ok("source only intended imports",JSON.stringify(input.source.match(/^import .+$/gm).map(x=>x.slice(7)))===JSON.stringify(input.api.direct_dependencies));
 ok("seven complete source axiom requests",(input.source.match(/^#print axioms /gm)||[]).length===7);
 ok("seven complete audit axiom requests",(input.audit.match(/^#print axioms /gm)||[]).length===7);
 ok("no unsupported tactic or proof bypass",!(/\b(sorry|admit|axiom|native_decide|norm_num)\b/.test(input.source)));
 const refs=new Map(input.ordinary_references.map(r=>[r.ref+":"+r.path,r]));
 for(const r of input.ordinary_references)ok("whole ordinary input "+r.role+" "+r.module,pin(r.content,r.hash)&&r.complete===true);
 for(const h of input.helpers){
   const donor=refs.get(h.source.commit+":"+h.source.path);if(!donor)throw Error("missing full donor "+h.name);
   const original=extractDecl(donor.content,h.name),current=extractDecl(input.source,h.name);
   ok("full literal origin "+h.name,pin(original,h.original_hash));
   let expectedText=original;
   if(h.adaptation){ok("unique private binder adaptation "+h.name,original.split(h.adaptation.old).length===2);expectedText=original.replace(h.adaptation.old,h.adaptation.new);ok("private adaptation preserves proof body",original.slice(original.indexOf(":= by"))===expectedText.slice(expectedText.indexOf(":= by")));}
   ok("current donor binding "+h.name,current===expectedText&&pin(current,h.hash));
 }
 ok("twenty-eight literal plus one private binder adaptation",input.helpers.length===29&&input.helpers.filter(x=>x.adaptation).length===1);
 for(const n of expected.slice(0,5)){
   ok("complete earlier proof retained "+n,extractDecl(input.source,n)===extractDecl(input.first_stage.source,n));
   ok("complete earlier type retained "+n,input.api.raw_public_types[input.module+"."+n]===input.first_stage.api.raw_public_types[input.module+"."+n]);
 }
 const supplierByName=new Map();
 for(const s of input.import_closure.suppliers){
   const sr=refs.get(s.source.commit+":"+s.source.path),ar=refs.get(s.audit.commit+":"+s.audit.path),gr=refs.get(s.genuine.ref+":"+s.genuine.path);
   if(!sr||!ar||!gr)throw Error("incomplete supplier "+s.module);
   const g=JSON.parse(gr.content),rec=buildInventoryNode({module:s.module,source_text:sr.content,audit_text:ar.content,api_text:gr.content,source:s.source,audit:s.audit},H);
   ok("supplier full API and audit "+s.module,rec.checks.every(c=>c.pass));
   const node=rec.node||rec.inventory||rec;
   supplierByName.set(s.module,node);
   ok("supplier four complete type maps "+s.module,["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>JSON.stringify(node[k])===JSON.stringify(s[k])));
   ok("supplier genuine status distinct from native "+s.module,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&!s.native_acceptance);
 }
 for(const d of input.direct_type_bindings){
   const m=d.endpoint.slice(0,d.endpoint.lastIndexOf(".")),s=supplierByName.get(m);
   ok("whole consumed type "+d.endpoint,s.raw_public_types[d.endpoint]===d.raw_public_type&&s.raw_expanded_types[d.endpoint]===d.raw_expanded_type&&d.raw_public_type===d.raw_expanded_type);
   ok("consumed full caller order "+d.endpoint,JSON.stringify(s.argument_order[d.endpoint])===JSON.stringify(d.argument_order)&&s.explicit_argument_counts[d.endpoint]===d.argument_count);
 }
 const base=new Set(input.import_closure.accepted_base_modules),rows=new Map(input.import_closure.suppliers.map(x=>[x.module,x]));
 rows.set(input.module,input.import_closure.candidate);const order=[],visited=new Set();
 function visit(n){if(base.has(n)||visited.has(n))return;const s=rows.get(n);if(!s)throw Error("missing source import "+n);visited.add(n);for(const d of s.direct_imports)visit(d);order.push(n);}
 visit(input.module);
 ok("exact current unaccepted import closure",JSON.stringify(order)===JSON.stringify(input.import_closure.topological_order)&&order.length===5);
 ok("whole module endpoint closure nineteen",order.reduce((n,m)=>n+rows.get(m).full_type_count,0)===19&&input.import_closure.unaccepted_full_endpoint_count===19);
 ok("donor research imports not added",!input.api.direct_dependencies.some(x=>x.endsWith(".FiveTwoNineReturnFrontier")||x.endsWith(".OneSixFifteenReturnFrontier")||x.endsWith(".TenFourEightOneReturnFrontier")));
 const ext=input.type_extension,parent=input.api.raw_public_types[ext.parent_endpoint],child=input.api.raw_public_types[ext.child_endpoint];
 ok("whole growing parent equals earlier complete public type",parent===ext.parent_raw_type&&parent===input.first_stage.api.raw_public_types[ext.parent_endpoint]);
 ok("exact parent inverse",child===ext.child_raw_type&&child.endsWith(ext.appended_text)&&child.slice(0,-ext.appended_text.length)+ext.parent_trailing_separator===parent);
 ok("exact complete 4316-byte extension",H(parent).bytes===1139&&H(child).bytes===5455&&H(child).bytes-H(parent).bytes===4316);
 const replacements=ext.simultaneous_capture_avoiding_substitution;
 ok("whole standalone conclusion shifted without projection",ext.whole_return_source_conclusion.replace(/\b(k|W|d|p|q|r)\b/g,m=>replacements[m])===ext.whole_return_shifted_conclusion&&child.includes(ext.whole_return_shifted_conclusion));
 const rawReturn=input.api.raw_public_types[input.module+".actual196_ten_five_nine_zero_return_frontier"];
 ok("complete source return conclusion bound",rawReturn.endsWith(ext.whole_return_source_conclusion+" "));
 const first=extractDecl(input.source,"actual196_one_six_fourteen_nine_incoming"),returned=extractDecl(input.source,"actual196_ten_five_nine_zero_return_frontier"),final=extractDecl(input.source,"actual196_one_six_fourteen_nine_return_frontier");
 ok("actual width-five six seven boundaries retained",input.source.includes("W = 5 ∨ W = 6 ∨ W = 7")&&input.source.includes("ha.2.2.2.2 3")&&first.includes("hW8"));
 ok("regular eighteen arms use SAME actual source",first.includes("actual196_ten_five_eighteen_impossible\n          (k-1) (W-1) p hcanP")&&first.includes("actual196_ten_fourteen_eighteen_zero_impossible\n            (k-1) (W-1) p hcanP")&&first.includes("actual196_ten_fourteen_eighteen_nine_impossible\n            (k-1) (W-1) p hcanP"));
 ok("both return arms and distinct clocks retained",rawReturn.includes("[2,11,9,4]")&&rawReturn.includes("[1,5,13,9]")&&rawReturn.includes("Canonical (orbit 196 ((k-1)-1)) q W")&&rawReturn.includes("Canonical (orbit 196 (((k-1)-1)-1)) r W")&&rawReturn.includes(") ∨"));
 ok("all actual nongrowing joins retained",(rawReturn.match(/nextWidth /g)||[]).length===4&&(rawReturn.match(/nextColumns /g)||[]).length===4);
 ok("lower-bound selection keeps second wrap",returned.includes("have hv0 : v = 0")&&returned.includes("have hl41 : carry (columnSum r W) 4 = 1")&&returned.includes("have hr39 : columnSum r W 3 = 9"));
 ok("full parent tuple and return passed directly",final.includes("hjoinP,hpreP,hlowP,hhighP,hreturn")&&final.includes("actual196_ten_five_nine_zero_return_frontier (k-1) (W-1) p"));
 function cell(x,lo,hi,y,a,b){return x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;}
 for(const r of input.paired_cell_examples)ok("listed paired-cell identity "+r.name,r.source.every((x,i)=>cell(x,r.low[i],r.high[i],r.target[i],r.low[i+1],r.high[i+1])));
 ok("both zero-one-nine wrap cells retained",cell(9,0,1,9,0,1)&&cell(14,0,1,9,1,1));
 ok("both one-zero-nine wrap cells retained",cell(4,1,0,9,0,0)&&cell(9,1,0,9,1,0));
 ok("one-zero-ten wrap rejected by its high quotient",cell(4,1,0,10,0,1)&&!cell(9,1,0,10,1,1)&&Math.floor((9+1)/10)!==0);
 ok("one-five-thirteen reflected contributions",[[0,0],[1,0],[1,1]].every(([b,c])=>(9+9*b+c)%10>=8));
 ok("current candidate has no approval or occurrence claim",Object.values(input.scope).every(x=>x===false));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-author-source-check-v1",status:failed.length?"AUTHOR_SOURCE_CHECK_FAIL":"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,full_type_count:7,explicit_imported_types:7,raw_type_bytes:[197,211,207,224,1139,3894,5455],argument_counts:[7,8,8,9,9,9,9],literal_donor_declarations:28,adapted_private_binders:1,unaccepted_module_count:5,unaccepted_full_endpoint_count:19,source_api_genuine:false,lean_compilation_performed:false,native_acceptance:false,checks};
}
