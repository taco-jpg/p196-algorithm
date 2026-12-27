"use strict";
function retainedTerms(expr) {
 function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,mark){let d=0,b=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(d===0&&b===0&&s[i]===mark){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function binderNames(s){let names=[],i=0;for(;;){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;if(s[i]==="("){let start=++i,d=1;for(;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d)break;}names.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}else{names.push(...s.slice(i).split(":")[0].trim().split(/\s+/));break;}}return names;}
 function walk(s){s=unwrap(s);if(s.startsWith("∃")){let d=0,p=-1;for(let i=1;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===","&&d===0){p=i;break;}}if(p<0)throw Error("existential comma");return [...binderNames(s.slice(1,p)).map(name=>({kind:"witness",name})),...walk(s.slice(p+1))];}
 if(s.startsWith("∀"))return [{kind:"fact",type:s}];const parts=splitTop(s,"∧");if(parts.length>1)return [{kind:"fact",type:unwrap(parts[0])},...walk(parts.slice(1).join("∧"))];return [{kind:"fact",type:s}];}
 return walk(expr);
}
function verifyOriginal18MiddleBits(input) {
 const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const c=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const files=Object.fromEntries(input.files.map(x=>[x.key,x])),api=JSON.parse(files.api.body),types=JSON.parse(files.types.body),cl=JSON.parse(files.closure.body),s=files.source.body,a=files.audit.body,t=api.targets[0],iv=input.inverse;
 c("utility identity",same(id(input.utility.body),input.utility.identity));
 c("six complete artifact bodies",input.files.length===6);
 for(const f of input.files)c("full artifact "+f.key,same(id(f.body),f.identity));
 c("one unchanged full18 caller",same(api.scope,{new_modules:1,full_endpoints:1,total_explicit_arguments:18})&&api.targets.length===1&&t.arity===18);
 c("sixty-eight distinct source modules",input.sources.length===68&&new Set(input.sources.map(x=>x.module)).size===68);
 const map=new Map(input.sources.map(x=>[x.module,x])),edges=[];
 for(const row of input.sources){
  c("whole selected source "+row.module,same(id(row.body),{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
  const imports=[...row.body.matchAll(/^import\s+(P196\S*)\s*$/gm)].map(m=>m[1]);
  c("literal imports "+row.module,same(imports,row.imports.filter(m=>m.startsWith("P196"))));
  for(const dep of imports){c("resolved import "+row.module+" -> "+dep,map.has(dep));edges.push({from:row.module,to:dep});}
 }
 c("complete68-node106-edge closure",cl.project_nodes===68&&cl.project_edges===106&&edges.length===106&&same(edges,cl.edges));
 c("whole node inventory",same(cl.nodes,input.sources.map(({body,...rest})=>rest)));
 const order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));c("complete build order",order.size===68);
 for(const e of edges)c("topological "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 c("all66 parent sources preserved",input.parent_selection.length===66&&input.parent_selection.every(x=>{const r=map.get(x.module);return r&&r.computed_git_blob===x.computed_git_blob&&r.bytes===x.bytes&&r.sha256===x.sha256;}));
 const ty=types.types[0],header=t.full_header,parent=types.actual_parent_header,name=t.endpoint.split(".").pop(),oldName=parent.match(/^theorem (\w+)/)[1];
 c("entire source public statement",s.includes(header+" := by"));
 c("entire type artifact",ty.full_header===header&&same(ty.arguments,t.arguments));
 c("all18 original arguments",t.arguments.join(" ")==="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne");
 c("complete parent statement unchanged",header.replace(types.same_witness_extension,"").replace("theorem "+name,"theorem "+oldName)===parent);
 c("complete imported type",ty.full_imported_header===header.replace("theorem "+name,"example")&&a.includes(ty.full_imported_header+" := by"));
 c("entire imported application",a.replace(/\s+/g," ").includes("exact @"+t.endpoint+" "+t.arguments.join(" ")));
 c("both complete endpoint prints",s.includes("#print axioms "+name)&&a.includes("#print axioms "+t.endpoint));
 const marker="\n    (∃ d : Nat → Nat,",before=retainedTerms(parent.slice(parent.lastIndexOf(marker))),after=retainedTerms(header.slice(header.lastIndexOf(marker)));
 c("all263 parent terms literal",before.length===263&&after.length===264&&same(before,after.slice(0,263)));
 c("SAME35 witnesses",before.filter(x=>x.kind==="witness").length===35&&after.filter(x=>x.kind==="witness").length===35);
 c("one correlated middle-bit field",after[263].type==="sc = 1 → sd = 1 → (sb = 0 ∧ se = 0)");
 c("retained actual early-bit implication",before[262].type==="sb = 1 → (sc = 0 ∧ sd = 0)");
 for(const [label,span] of [
 ["parent full18 application","original88_retained_oldest_growing_early_bits\n      "+t.arguments.join(" ")],
 ["only conclusion guards","have hMiddleBits : sc = 1 → sd = 1 → (sb = 0 ∧ se = 0) := by\n    intro hcOne hdOne"],
 ["derive sb zero from early-bit theorem","by_cases hbOne : sb = 1\n      · have hcZero := (hEarlyBits hbOne).1\n        omega\n      · omega"],
 ["same row head","have hS0 : columnSum s S 0 = 10"],
 ["retained sa zero","simpa only [hFirstBitZero,Nat.mul_zero,Nat.add_zero] using hS1Raw"],
 ["derived sb zero","simpa only [hbZero,Nat.mul_zero,Nat.add_zero] using hS2Raw"],
 ["guarded sc one","simpa only [hcOne,Nat.mul_one] using hS3Raw"],
 ["guarded sd one","simpa only [hdOne,Nat.mul_one] using hS4Raw"],
 ["same free sixth bit","have hS5 : columnSum s S 5 = 7+9*se"],
 ["same four rows and se","(columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2)\n        (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S se"],
 ["all actual admissibilities","hs4Adm hs3Adm hs2Adm hs1Adm"],
 ["all width joins","hs4Width hs3Width hs2Width hs1Width"],
 ["all full joins","hs4Join hs3Join hs2Join hs1Join"],
 ["all room bit and six head inputs","(by omega) hse hS0 hS1 hS2 hS3 hS4 hS5"],
 ["correlated conclusion","exact ⟨hbZero,heZero⟩"]
 ])c(label,s.includes(span));
 for(let j=0;j<6;j++)c("actual coefficient projection "+j,s.includes("(fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients"));
 c("exact specialised target heads",s.includes("have hS2 : columnSum s S 2 = 6")&&s.includes("have hS3 : columnSum s S 3 = 15")&&s.includes("have hS4 : columnSum s S 4 = 13"));
 c("room retained without new premise",before.some(x=>x.kind==="fact"&&x.type==="22 ≤ S")&&api.physical_application.room==="22<=S implies7<=S");
 c("no new rows or caller",api.retention.new_caller_premises===0&&api.retention.new_canonical_rows===0&&!s.includes("canonical_predecessor")&&!s.includes("Classical.choose"));
 c("seventh remains free",api.physical_application.target_seventh==="unrestricted; no constraint on sf is introduced"&&!types.same_witness_extension.includes("sf"));
 c("no proof hole or unsafe execution",!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(s));
 c("six complete file creations",iv.creation_pairs.length===6);
 for(const p of iv.creation_pairs){const f=input.files.find(x=>x.path===p.path);c("whole creation "+p.path,p.before===""&&p.after===f.body&&same(id(p.before),p.before_identity)&&same(id(p.after),p.after_identity));}
 c("four complete interface stages",iv.interface_transforms.length===4);
 for(const [i,x] of iv.interface_transforms.entries()){
  c("interface identity "+i,same(id(x.before),x.before_identity)&&same(id(x.after),x.after_identity));
  c("interface forward "+i,x.before.slice(x.position,x.position+x.replaced.length)===x.replaced&&x.before.slice(0,x.position)+x.replacement+x.before.slice(x.position+x.replaced.length)===x.after);
  c("interface inverse "+i,x.after.slice(x.position,x.position+x.replacement.length)===x.replacement&&x.after.slice(0,x.position)+x.replaced+x.after.slice(x.position+x.replacement.length)===x.before);
 }
 const ctor=iv.interface_transforms[3];c("entire prior constructor plus one field",s.includes(ctor.after)&&iv.unchanged_parent.body.includes(ctor.before)&&ctor.replacement===", hMiddleBits");
 c("literal unchanged parent source",map.get(iv.unchanged_parent.module).body===iv.unchanged_parent.body&&same(id(iv.unchanged_parent.body),iv.unchanged_parent.identity)&&iv.unchanged_parent.identity.computed_git_blob==="cb07e6fc6e247d04f28789c00aec5ca154ff878a");
 c("selected full31 supplier",iv.supplier.identity.computed_git_blob==="9004e7b8edf4694d12c615b54ad865fe5803e371"&&map.get(iv.supplier.module).body===iv.supplier.body);
 c("full31 complete header coupling",iv.supplier.body.includes(types.supplier_full31_header+" := by")&&types.supplier_full31_header===iv.supplier.full31_header);
 c("complete full31 supplied audit",same(id(iv.supplier.audit.raw),iv.supplier.audit.identity)&&iv.supplier.audit.identity.computed_git_blob==="ed4f2dc30090563e935726d511e5d5187fad9187"&&iv.supplier.audit.raw.includes(types.supplier_full31_header.replace(/^theorem \S+/,"example")+" := by"));
 c("selected N2 and N3 historical overlays",cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="8cc6e7dfcddb5c8533a8f54c7543486291f64aed")&&cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="0764ab529d7f04721c5b10f4c234f387e6c7ee31"));
 c("single exact RowID820f",input.sources.filter(x=>x.module==="P196Research82.Source35OriginalRowIdentification").length===1&&map.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 c("all new runtime authority unbound",api.native===null&&api.runtime===null&&api.base_commit===null&&t.object===null&&cl.native===null&&cl.base_commit===null);
 return {schema:"p196-original18-middle-bits-author-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,scope:api.scope,retention:api.retention,project_nodes:68,project_edges:106,native_execution:false,graph_enumeration:false,qualification:"Complete literal source, public-interface, retention and inverse checks. No Lean compilation, accepted-proof replay or occurrence claim."};
}
