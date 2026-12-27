"use strict";
function retainedTerms(expr) {
 function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,mark){let d=0,b=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(d===0&&b===0&&s[i]===mark){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function binderNames(s){let names=[],i=0;for(;;){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;if(s[i]==="("){let start=++i,d=1;for(;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d)break;}names.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}else{names.push(...s.slice(i).split(":")[0].trim().split(/\s+/));break;}}return names;}
 function walk(s){s=unwrap(s);if(s.startsWith("∃")){let d=0,p=-1;for(let i=1;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===","&&d===0){p=i;break;}}if(p<0)throw Error("existential comma");return [...binderNames(s.slice(1,p)).map(name=>({kind:"witness",name})),...walk(s.slice(p+1))];}
 if(s.startsWith("∀"))return [{kind:"fact",type:s}];const parts=splitTop(s,"∧");if(parts.length>1)return [{kind:"fact",type:unwrap(parts[0])},...walk(parts.slice(1).join("∧"))];return [{kind:"fact",type:s}];}
 return walk(expr);
}
function verifyOriginal18EarlyBits(input) {
 const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function c(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const files=Object.fromEntries(input.files.map(x=>[x.key,x])),api=JSON.parse(files.api.body),types=JSON.parse(files.types.body),cl=JSON.parse(files.closure.body),s=files.source.body,a=files.audit.body,t=api.targets[0],inv=input.inverse;
 c("utility identity",same(id(input.utility.body),input.utility.identity));
 c("six complete artifact bodies",input.files.length===6);
 for(const f of input.files)c("full artifact "+f.key,same(id(f.body),f.identity));
 c("one full18 target",same(api.scope,{new_modules:1,full_endpoints:1,total_explicit_arguments:18})&&api.targets.length===1&&t.arity===18);
 c("sixty-six distinct sources",input.sources.length===66&&new Set(input.sources.map(x=>x.module)).size===66);
 const map=new Map(input.sources.map(x=>[x.module,x])),edges=[];
 for(const row of input.sources){
  c("source identity "+row.module,same(id(row.body),{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
  const imports=[...row.body.matchAll(/^import\s+(P196\S*)\s*$/gm)].map(m=>m[1]);
  c("literal imports "+row.module,same(imports,row.imports.filter(x=>/^P196/.test(x))));
  for(const dep of imports){c("resolved import "+row.module+" -> "+dep,map.has(dep));edges.push({from:row.module,to:dep});}
 }
 c("complete66/102 closure",cl.project_nodes===66&&cl.project_edges===102&&edges.length===102&&same(edges,cl.edges));
 c("whole node records",same(cl.nodes,input.sources.map(({body,...rest})=>rest)));
 const ord=new Map(cl.topological_build_order.map((m,i)=>[m,i]));c("complete topological order",ord.size===66);
 for(const e of edges)c("topological "+e.from+" -> "+e.to,ord.get(e.to)<ord.get(e.from));
 c("all64 parent selections preserved",input.parent_selection.length===64&&input.parent_selection.every(x=>{const r=map.get(x.module);return r&&r.computed_git_blob===x.computed_git_blob&&r.bytes===x.bytes&&r.sha256===x.sha256;}));
 const ty=types.types[0],header=t.full_header,parent=types.actual_parent_header,name=t.endpoint.split(".").pop(),oldName=parent.match(/^theorem (\w+)/)[1];
 c("complete source header",s.includes(header+" := by"));
 c("complete public type",ty.full_header===header&&same(ty.arguments,t.arguments));
 c("explicit full18 original caller",t.arguments.join(" ")==="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne");
 const withoutExtension=header.replace(types.same_witness_extension,"").replace("theorem "+name,"theorem "+oldName);
 c("whole parent header retained",withoutExtension===parent);
 c("full imported header",ty.full_imported_header===header.replace("theorem "+name,"example")&&a.includes(ty.full_imported_header+" := by"));
 c("full explicit imported application",a.replace(/\s+/g," ").includes("exact @"+t.endpoint+" "+t.arguments.join(" ")));
 c("source and audit print complete endpoint",s.includes("#print axioms "+name)&&a.includes("#print axioms "+t.endpoint));
 const marker="\n    (∃ d : Nat → Nat,",before=retainedTerms(parent.slice(parent.lastIndexOf(marker))),after=retainedTerms(header.slice(header.lastIndexOf(marker)));
 c("literal262 terms retained",before.length===262&&after.length===263&&same(before,after.slice(0,262)));
 c("same35 witnesses",before.filter(x=>x.kind==="witness").length===35&&after.filter(x=>x.kind==="witness").length===35);
 c("guarded correlated early bits",after[262].type==="sb = 1 → (sc = 0 ∧ sd = 0)");
 for(const [label,span] of [
 ["parent full18 once","original88_retained_oldest_growing_first_edge_clock\n      "+t.arguments.join(" ")],
 ["conclusion guard only","have hEarlyBits : sb = 1 → (sc = 0 ∧ sd = 0) := by\n    intro hbOne"],
 ["same row head","have hS0 : columnSum s S 0 = 10"],
 ["same first-bit reduction","simpa only [hFirstBitZero,Nat.mul_zero,Nat.add_zero] using hS1Raw"],
 ["same second-bit reduction","simpa only [hbOne,Nat.mul_one] using hS2Raw"],
 ["same fourth coefficient","have hS3 : columnSum s S 3 = 6+9*sc"],
 ["same fifth coefficient","have hS4 : columnSum s S 4 = 4+9*sd"],
 ["same four rows and two bits","(columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2)\n        (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S sc sd"],
 ["all actual admissibilities","hs4Adm hs3Adm hs2Adm hs1Adm"],
 ["all width joins","hs4Width hs3Width hs2Width hs1Width"],
 ["all full joins","hs4Join hs3Join hs2Join hs1Join"],
 ["complete room bits and heads","(by omega) hsc hsd hS0 hS1 hS2 hS3 hS4"]
 ])c(label,s.includes(span));
 c("target third is15",s.includes("have hS2 : columnSum s S 2 = 15 := by"));
 c("no new canonical predecessor or assumption",!s.includes("canonical_predecessor")&&!s.includes("Classical.choose")&&!s.includes("obtain ⟨s5"));
 c("no proof holes or unsafe decision",!/\b(sorry|admit|native_decide|axiom)\b/.test(s));
 c("six whole creations",inv.creation_pairs.length===6);
 for(const p of inv.creation_pairs){const f=input.files.find(x=>x.path===p.path);c("creation "+p.path,p.before===""&&p.after===f.body&&same(id(p.after),p.after_identity));}
 c("four complete interface stages",inv.interface_transforms.length===4);
 for(const [i,x] of inv.interface_transforms.entries()){
  c("interface forward "+i,x.before.slice(x.position,x.position+x.replaced.length)===x.replaced&&x.before.slice(0,x.position)+x.replacement+x.before.slice(x.position+x.replaced.length)===x.after);
  c("interface inverse "+i,x.after.slice(x.position,x.position+x.replacement.length)===x.replacement&&x.after.slice(0,x.position)+x.replaced+x.after.slice(x.position+x.replacement.length)===x.before);
 }
 const ctor=inv.interface_transforms[3];c("entire old constructor plus one result",s.includes(ctor.after)&&inv.unchanged_parent.body.includes(ctor.before)&&ctor.replacement===", hEarlyBits");
 c("literal whole parent source",map.get(inv.unchanged_parent.module).body===inv.unchanged_parent.body&&same(id(inv.unchanged_parent.body),inv.unchanged_parent.identity));
 c("selected full32 supplier",inv.supplier.identity.computed_git_blob==="33a66f183d07ce8a219b345ea4e3015cdb785efc"&&map.get(inv.supplier.module).body===inv.supplier.body&&!inv.supplier.body.includes("by_contra"));
 c("complete supplier full32 header",inv.supplier.body.includes(types.supplier_full32_header+" := by")&&types.supplier_full32_header===inv.supplier.full32_header);
 c("selected N2 and N3 overlays",cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="8cc6e7dfcddb5c8533a8f54c7543486291f64aed")&&cl.source_selection_overlays.some(x=>x.selected.computed_git_blob==="0764ab529d7f04721c5b10f4c234f387e6c7ee31"));
 c("single RowID820f",input.sources.filter(x=>x.module==="P196Research82.Source35OriginalRowIdentification").length===1&&map.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 c("all runtime identities unbound",api.native===null&&api.runtime===null&&api.base_commit===null&&t.object===null&&cl.native===null&&cl.base_commit===null);
 return {schema:"p196-original18-early-bits-author-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,scope:api.scope,retention:api.retention,project_nodes:66,project_edges:102,native_execution:false,graph_enumeration:false,qualification:"Literal source/interface/retention/inverse checks, not Lean compilation or accepted proof replay."};
}
