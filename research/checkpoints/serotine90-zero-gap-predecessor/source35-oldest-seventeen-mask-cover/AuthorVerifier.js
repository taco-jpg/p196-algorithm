"use strict";
function retainedTerms(expr) {
 function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,mark){let d=0,b=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(d===0&&b===0&&s[i]===mark){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function binderNames(s){let names=[],i=0;for(;;){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;if(s[i]==="("){let start=++i,d=1;for(;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d)break;}names.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}else{names.push(...s.slice(i).split(":")[0].trim().split(/\s+/));break;}}return names;}
 function walk(s){s=unwrap(s);if(s.startsWith("∃")){let d=0,p=-1;for(let i=1;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===","&&d===0){p=i;break;}}if(p<0)throw Error("existential comma");return [...binderNames(s.slice(1,p)).map(name=>({kind:"witness",name})),...walk(s.slice(p+1))];}
 if(s.startsWith("∀"))return [{kind:"fact",type:s}];const parts=splitTop(s,"∧");if(parts.length>1)return [{kind:"fact",type:unwrap(parts[0])},...walk(parts.slice(1).join("∧"))];return [{kind:"fact",type:s}];}
 return walk(expr);
}
function verifyOriginal18MaskCover(input) {
 const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const c=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},F=Object.fromEntries(input.files.map(f=>[f.key,f]));
 const api=JSON.parse(F.api.body),ty=JSON.parse(F.types.body),cl=JSON.parse(F.closure.body),s=F.source.body,a=F.audit.body,t=api.targets[0],iv=input.inverse;
 c("whole utility",same(id(input.utility.body),input.utility.identity));
 c("six whole artifact bodies",input.files.length===6);
 for(const f of input.files)c("artifact "+f.key,same(id(f.body),f.identity));
 c("one original18 caller",same(api.scope,{new_modules:1,full_endpoints:1,total_explicit_arguments:18})&&api.targets.length===1&&t.arity===18);
 const M=new Map(input.sources.map(r=>[r.module,r])),edges=[];
 c("seventy distinct source modules",input.sources.length===70&&M.size===70);
 for(const r of input.sources){
  c("complete source "+r.module,same(id(r.body),{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256}));
  const imports=[...r.body.matchAll(/^import\s+(P196\S*)\s*$/gm)].map(m=>m[1]);
  c("literal import set "+r.module,same(imports,r.imports.filter(m=>m.startsWith("P196"))));
  for(const dep of imports){c("resolved "+r.module+" -> "+dep,M.has(dep));edges.push({from:r.module,to:dep});}
 }
 c("complete70/109 source closure",cl.project_nodes===70&&cl.project_edges===109&&edges.length===109&&same(edges,cl.edges));
 c("whole source inventory",same(cl.nodes,input.sources.map(({body,...r})=>r)));
 const order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));c("complete order",order.size===70);
 for(const e of edges)c("topological "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 c("all68 parent sources unchanged",input.parent_selection.length===68&&input.parent_selection.every(r=>{const f=M.get(r.module);return f&&f.bytes===r.bytes&&f.computed_git_blob===r.computed_git_blob&&f.sha256===r.sha256;}));
 const h=t.full_header,parent=ty.actual_parent_header,name=t.endpoint.split(".").pop(),oldName=parent.match(/^theorem (\w+)/)[1],publicType=ty.types[0];
 c("literal source full18 statement",s.includes(h+" := by"));
 c("literal type artifact",publicType.full_header===h&&same(publicType.arguments,t.arguments));
 c("same18 argument order",t.arguments.join(" ")==="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne");
 c("entire parent type retained",h.replace(ty.same_witness_extension,"").replace("theorem "+name,"theorem "+oldName)===parent);
 c("full imported header",publicType.full_imported_header===h.replace("theorem "+name,"example")&&a.includes(publicType.full_imported_header+" := by"));
 c("full18 explicit audit",a.replace(/\s+/g," ").includes("exact @"+t.endpoint+" "+t.arguments.join(" ")));
 c("both axiom prints",s.includes("#print axioms "+name)&&a.includes("#print axioms "+t.endpoint));
 const marker="\n    (∃ d : Nat → Nat,",before=retainedTerms(parent.slice(parent.lastIndexOf(marker))),after=retainedTerms(h.slice(h.lastIndexOf(marker)));
 c("all264 parent terms retained",before.length===264&&after.length===265&&same(before,after.slice(0,264)));
 c("SAME35 witnesses",before.filter(x=>x.kind==="witness").length===35&&after.filter(x=>x.kind==="witness").length===35);
 const values=[...after[264].type.matchAll(/sa \+ 2\*sb \+ 4\*sc \+ 8\*sd \+ 16\*se \+ 32\*sf = (\d+)/g)].map(m=>Number(m[1]));
 const expected=[0,2,4,8,12,16,18,20,24,32,34,36,40,44,50,52,56];
 c("one exact17-value necessary field",same(values,expected)&&same(api.conclusion.necessary_values,expected)&&(after[264].type.match(/∨/g)||[]).length===16);
 c("same prior early condition",before[262].type==="sb = 1 → (sc = 0 ∧ sd = 0)");
 c("same prior double condition",before[263].type==="sc = 1 → sd = 1 → (sb = 0 ∧ se = 0)");
 c("same prior tail condition",before.some(x=>x.kind==="fact"&&x.type==="sb = 0 → sc = 0 → sd = 0 → se+sf ≤ 1"));
 c("exact original18 parent application",s.includes("original88_retained_oldest_growing_middle_bits\n      "+t.arguments.join(" ")));
 c("one arithmetic supplier call",(s.match(/\.retained_six_bits_seventeen_mask_cover/g)||[]).length===1);
 c("same bits bounds and sa zero",s.includes("sa sb sc sd se sf hFirstBitZero hsb hsc hsd hse hsf"));
 c("all three retained implications",s.includes("hEarlyBits hTailRestriction hMiddleBits"));
 c("no additional row or caller",api.retention.new_caller_premises===0&&api.retention.new_canonical_rows===0&&!s.includes("canonical_predecessor")&&!s.includes("Classical.choose"));
 c("necessary-only conclusion",api.conclusion.converse===false&&api.conclusion.occurrence===false&&api.conclusion.temporal_closure===false);
 c("Std safe source",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 c("six complete creations",iv.creation_pairs.length===6);
 for(const p of iv.creation_pairs){const f=input.files.find(x=>x.path===p.path);c("whole creation "+p.path,p.before===""&&p.after===f.body&&same(id(p.before),p.before_identity)&&same(id(p.after),p.after_identity));}
 c("four full interface transforms",iv.interface_transforms.length===4);
 for(const[i,x]of iv.interface_transforms.entries()){
  c("interface whole identities "+i,same(id(x.before),x.before_identity)&&same(id(x.after),x.after_identity));
  c("interface forward "+i,x.before.slice(x.position,x.position+x.replaced.length)===x.replaced&&x.before.slice(0,x.position)+x.replacement+x.before.slice(x.position+x.replaced.length)===x.after);
  c("interface inverse "+i,x.after.slice(x.position,x.position+x.replacement.length)===x.replacement&&x.after.slice(0,x.position)+x.replaced+x.after.slice(x.position+x.replacement.length)===x.before);
 }
 const ctor=iv.interface_transforms[3];c("entire parent constructor with one final proof",s.includes(ctor.after)&&iv.unchanged_parent.body.includes(ctor.before)&&ctor.replacement===", hMaskCover");
 c("whole parent source",M.get(iv.unchanged_parent.module).body===iv.unchanged_parent.body&&same(id(iv.unchanged_parent.body),iv.unchanged_parent.identity)&&iv.unchanged_parent.identity.computed_git_blob==="81cffc6196993682e487a075f6c461625abf7b03");
 c("exact arithmetic supplier source",iv.supplier.identity.computed_git_blob==="749dad0deacc4385fa17298a6395ffa83d19ee8f"&&M.get(iv.supplier.module).body===iv.supplier.body);
 c("complete full15 supplier type",iv.supplier.body.includes(ty.supplier_full15_header+" := by")&&iv.supplier.full15_header===ty.supplier_full15_header);
 c("complete original supplier audit",same(id(iv.supplier.audit.raw),iv.supplier.audit.identity)&&iv.supplier.audit.identity.computed_git_blob==="4b1f99f340980748ef0ec76ac0a66a6d400b20d2"&&iv.supplier.audit.raw.includes(ty.supplier_full15_header.replace(/^theorem \S+/,"theorem full_type")+" :=\n"));
 c("arithmetic supplier imports Foundation only",same(M.get(iv.supplier.module).imports,["P196.Foundations.LychrelDigitSums"]));
 c("supplier author metadata not fabricated",api.supplier.author_index===null&&iv.supplier.author_index===null&&M.get(iv.supplier.module).path===null);
 c("explicit previous source overlays retained",cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="8cc6e7dfcddb5c8533a8f54c7543486291f64aed")&&cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="0764ab529d7f04721c5b10f4c234f387e6c7ee31"));
 c("one exact RowID820f",input.sources.filter(x=>x.module==="P196Research82.Source35OriginalRowIdentification").length===1&&M.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 c("runtime identities unbound",api.native===null&&api.runtime===null&&api.base_commit===null&&t.object===null&&cl.native===null&&cl.base_commit===null);
 return {schema:"p196-original18-mask-cover-author-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,scope:api.scope,retention:api.retention,project_nodes:70,project_edges:109,native_execution:false,graph_enumeration:false,qualification:"Whole source/type/retention/closure/inverse checks only. No Lean execution, graph rerun, actual occurrence or accepted-object transfer."};
}
