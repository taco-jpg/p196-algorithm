"use strict";
return function review(I) {
 const H=new Function(I.hash_library.content)();
 const checks=[],calls=[],apiHeaders=[];
 function need(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pin(body,p,id){const h=H.pin(body);need(id,eq(h,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),{expected:p,actual:h});return h;}
 function compact(s){return s.replace(/\s+/g,"");}
 function strip(s){s=s.trim();while(s[0]==="("){const b=balanced(s,0);if(b.end!==s.length)break;s=b.inner.trim();}return s;}
 function balanced(s,a){const opens="([{⟨",closes=")]}⟩",stack=[];for(let i=a;i<s.length;i++){const o=opens.indexOf(s[i]),c=closes.indexOf(s[i]);if(o>=0)stack.push(o);else if(c>=0){if(stack.pop()!==c)throw Error("mismatched delimiters");if(!stack.length)return {inner:s.slice(a+1,i),end:i+1};}}throw Error("unclosed delimiter");}
 function splitTop(s,token,quantStop=false){s=strip(s);let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;else if(")]}⟩".includes(s[i]))depth--;if(depth===0&&quantStop&&("∀∃".includes(s[i])))break;if(depth===0&&s.startsWith(token,i)){out.push(s.slice(start,i).trim());start=i+token.length;i+=token.length-1;}}out.push(s.slice(start).trim());return out;}
 function conjunctions(s){return splitTop(s,"∧",true);}
 function existential(s){s=strip(s);if(!s.startsWith("∃"))throw Error("not existential");let depth=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;else if(")]}⟩".includes(s[i]))depth--;if(depth===0&&s[i]===",")return {binders:s.slice(1,i).trim(),body:s.slice(i+1).trim()};}throw Error("existential comma");}
 function terms(s){const out=[];let i=0;while(i<s.length){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i===s.length)break;const a=i;if("([{⟨".includes(s[i]))i=balanced(s,i).end;else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(a,i));}return out;}
 function args(h){let i=h.indexOf("("),out=[];while(i>=0&&h[i]==="("){const b=balanced(h,i),v=b.inner,c=v.indexOf(":");if(c<0)throw Error("untyped binder");for(const name of v.slice(0,c).trim().split(/\s+/))out.push({name,type:v.slice(c+1).trim()});i=b.end;while(i<h.length&&/\s/.test(h[i]))i++;}return out;}
 function imports(s){return [...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);}
 function theorem(s,n){const m=new RegExp("^(private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error("theorem absent "+n);const end=s.indexOf(" := by",m.index);if(end<0)throw Error("theorem header end");return s.slice(m.index,end);}
 function defDecl(s,n){const m=new RegExp("^def "+n+"\\b","m").exec(s);if(!m)throw Error("def absent "+n);const tail=s.slice(m.index),end=/\n(?:(?:private )?theorem |def |end |#print )/.exec(tail);return tail.slice(0,end?end.index:tail.length).trim();}
 function bodyOf(d){const k=d.indexOf(":=");if(k<0)throw Error("definition delimiter");return d.slice(k+2).trim();}
 function axiomQueries(s){return [...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);}
 const M=JSON.parse(I.subject_packet.content);
 pin(I.subject_packet.content,I.subject_packet.pin,"subject-packet-whole-pin");
 need("18-payloads",Object.keys(M.paths).length===18&&Object.keys(I.files).length===18);
 for(const [p,d] of Object.entries(M.paths)){need("payload-present:"+p,typeof I.files[p]?.content==="string");if(I.files[p]){pin(I.files[p].content,d,"payload-pin:"+p);need("payload-descriptor:"+p,eq(I.files[p].pin,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));}}
 const get=p=>I.files[p].content,S=get("BTwelveSecondThirteenNineAncestry.lean"),F=get("BTwelveSecondThirteenNineAncestry.full_audit.lean"),Q=get("BTwelveSecondThirteenNineAncestry.imported_audit.lean");
 const A=JSON.parse(get("author_inputs.json")),C=JSON.parse(get("public_contracts.json")),P=JSON.parse(get("dependency_plan.json"));
 const refs=Object.fromEntries(A.references.map(r=>[r.key,r]));
 const module="P196.Direct196Overflow.BTwelveSecondThirteenNineAncestry",ns="Direct196Overflow.BTwelveSecondThirteenNineAncestry";
 const names=["previous_twelve_second_thirteen_nine","refine_thirteen_five_nine_fifteen_two_predecessors","previous_thirteen_five_nine_fifteen_two_predecessors"];
 const pnames=["TwelveSecondThirteenNineEarlierAt","ThirteenFiveNineFifteenTwoPredecessorsAt"];
 const countArgs=[10,5,8];
 const selectedNames={source:"BTwelveSecondThirteenNineAncestry.lean",audit:"BTwelveSecondThirteenNineAncestry.full_audit.lean",importedAudit:"BTwelveSecondThirteenNineAncestry.imported_audit.lean",contracts:"public_contracts.json",plan:"dependency_plan.json"};
 for(const [key,path] of Object.entries(selectedNames)){pin(A.selected[key].content,A.selected[key].pin,"embedded-selected:"+key);need("embedded-selected-equals-leaf:"+key,A.selected[key].content===get(path));}
 need("public-theorems-exact",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
 need("private-theorem-count",([...S.matchAll(/^private theorem /gm)]).length===7);
 need("public-predicates-exact",eq([...S.matchAll(/^def (\w+)/gm)].map(m=>m[1]),pnames));
 need("strict-settings",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"].every(x=>S.includes(x)));
 need("no-admitted-proof",!/\b(sorry|admit|native_decide|sorryAx)\b|^axiom\s/m.test(S));
 need("standard-private-name-api",(S.match(/Lean\.mkPrivateNameCore/g)||[]).length===2);
 need("only-selected-project-import",eq(imports(S),["Lean","P196.Direct196Overflow.BThirteenFiveNineFifteenReturn"]));
 need("audit-project-import",eq(imports(F),[module])&&eq(imports(Q),[module]));
 const queries=names.concat(pnames).map(n=>ns+"."+n);
 for(const [kind,s]of[["source",S],["full",F],["imported",Q]])need("axiom-query-set:"+kind,eq(axiomQueries(s),queries));
 const examples=[...F.matchAll(/^example /gm)].map(m=>m.index);
 need("full-audit-example-count",examples.length===5);
 for(let j=0;j<3;j++){const n=names[j],h=theorem(S,n),parameters=h.slice(("theorem "+n).length).trim(),chunk=F.slice(examples[j]+8,examples[j+1]),end=chunk.indexOf(" :="),eh=chunk.slice(0,end).trim();
  need("full-type:"+n,compact(parameters)===compact(eh));
  need("contract-type:"+n,compact(parameters)===compact(C.theorems[n]));
  const as=args(h);need("explicit-arity:"+n,as.length===countArgs[j],{arguments:as});
  const applied=chunk.slice(end+3).trim();need("full-audit-call:"+n,compact(applied)===compact("_root_."+ns+"."+n+" "+as.map(x=>x.name).join(" ")));
 }
 const definitions={};
 for(let j=0;j<2;j++){const n=pnames[j],decl=defDecl(S,n),body=bodyOf(decl),chunk=F.slice(examples[j+3]+8,j===0?examples[4]:F.indexOf("#print axioms",examples[j+3]));
  const assign=chunk.indexOf(" :="),lhs=chunk.slice(0,assign),rhs=chunk.slice(assign+3).trim(),start=lhs.indexOf("=\n");
  need("predicate-rfl:"+n,rhs==="by\n  rfl");need("predicate-audit-body:"+n,start>=0&&compact(strip(lhs.slice(start+1)))===compact(body));
  need("predicate-contract-declaration:"+n,decl===C.predicates[n].declaration);
  need("predicate-contract-body:"+n,body===C.predicates[n].body);definitions[n]=body;
 }
 const original=get("history/original_complete_source.lean.txt"),N=JSON.parse(get("history/author_normalization.json"));
 let successor=original, inverse=S;
 for(let i=0;i<2;i++){need("normalization-before-once:"+i,original.split(N.exact_before[i]).length===2);need("normalization-after-once:"+i,S.split(N.exact_after[i]).length===2);successor=successor.replace(N.exact_before[i],N.exact_after[i]);inverse=inverse.replace(N.exact_after[i],N.exact_before[i]);}
 need("normalization-exact-forward",successor===S);need("normalization-exact-inverse",inverse===original);
 need("normalization-minus-ten-bytes",H.pin(original).bytes-H.pin(S).bytes===10);
 for(const n of names)need("normalization-public-type-unchanged:"+n,theorem(original,n)===theorem(S,n));
 for(const n of pnames)need("normalization-predicate-unchanged:"+n,defDecl(original,n)===defDecl(S,n));
 need("normalization-imports-unchanged",eq(imports(original),imports(S)));
 for(const r of A.references){pin(r.content,r.pin,"complete-api-source:"+r.key);
  for(const a of r.apis){need("api-literal-header:"+r.key+":"+a.name,r.content.includes(a.header));
   if(a.kind==="theorem")need("api-complete-header:"+r.key+":"+a.name,compact(theorem(r.content,a.name))===compact(a.header));
   apiHeaders.push({module:r.module,source:r.pin,header:a.header,private:a.private});
  }
 }
 need("ten-complete-api-sources",A.references.length===10);
 need("27-api-headers",apiHeaders.length===27);
 const tenNames=[...new Set([...S.matchAll(/reuseWTwoTen\[(\w+)\]/g)].map(m=>m[1]))],oldNames=[...new Set([...S.matchAll(/reuseWTwoOld\[(\w+)\]/g)].map(m=>m[1]))];
 for(const n of tenNames)need("ten-private-alias:"+n,refs.ten.apis.some(a=>a.name===n&&a.private));
 for(const n of oldNames)need("old-private-alias:"+n,refs.old135915.apis.some(a=>a.name===n&&a.private));
 const tick=String.fromCharCode(96);
 need("ten-macro-module",S.includes("let supplier := "+tick+refs.ten.module)&&S.includes("let space := "+tick+"Direct196Overflow.BTenEighteenZeroNineReturn"));
 need("old-macro-module",S.includes("let supplier := "+tick+refs.old135915.module)&&S.includes("let space := "+tick+"Direct196Overflow.BThirteenFiveNineFifteenReturn"));

 const core=conjunctions(definitions[pnames[0]]),ex=existential(core[6]),shared=conjunctions(ex.body),branches=splitTop(shared[36],"∨"),ng=conjunctions(branches[0]),growOuter=conjunctions(branches[1]),gx=existential(growOuter[3]),grow=conjunctions(gx.body);
 need("core-top-6-plus-existential",core.length===7);
 need("core-witness-binders",compact(ex.binders)===compact("(y : Nat → Nat) (K b : Nat) (z : Nat → Nat) (R : Nat)"));
 need("core-shared-36-plus-branch",shared.length===37);
 need("core-exact-two-modes",branches.length===2);
 need("core-NG-22-fields",ng.length===22);
 need("core-G-mode-three-fields",growOuter.length===4&&compact(growOuter.slice(0,3).join("∧"))==="a=1∧R+1=K∧carry(columnSumzR)R=1");
 need("core-G-five-SAME-cut-witnesses",compact(gx.binders)==="pjcfh:Nat");
 need("core-G-26-fields",grow.length===26);
 const groups={top:core.slice(0,6),shared:shared.slice(0,36),nongrowing:ng,growing:grow};
 for(const [key,fields]of Object.entries(groups)){need("author-field-count:"+key,A.core_fields[key].length===fields.length);fields.forEach((field,i)=>need("parsed-field:"+key+":"+i,compact(field)===compact(A.core_fields[key][i])));}
 need("core-minimal-public-guards",compact(C.theorems[names[0]])==="(tnau:Nat)(d:Nat→Nat)(room:5≤n)(abit:a<2)(ubit:u<2)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)5=[12,3+9*a,13,9,1+2*u]):TwelveSecondThirteenNineEarlierAttnaud");
 const parentName="ThirteenFiveNineFifteenEarlierAt",parentBody=bodyOf(defDecl(refs.old135915.content,parentName)),oldOuter=conjunctions(parentBody),oldEx=existential(oldOuter[5]),oldFields=conjunctions(oldEx.body);
 const attached=conjunctions(definitions[pnames[1]]),attachedEx=existential(attached[5]),attachedPair=conjunctions(attachedEx.body);
 need("old-and-new-lead-five-fields",oldOuter.length===6&&attached.length===6&&eq(oldOuter.slice(0,5),attached.slice(0,5)));
 need("old-and-new-identical-witness-binders",oldEx.binders===attachedEx.binders);
 need("retained-inner-one-literal-conjunct",attachedPair.length===2&&strip(attachedPair[0])===oldEx.body.trim());
 need("old-inner-86-fields",oldFields.length===86);
 need("same-W-append-exact",compact(attachedPair[1])==="TwelveSecondThirteenNineEarlierAt(t-3)Wauw");
 const inv=JSON.parse(get("definition_inverse.json"));
 need("inverse-86-body",inv.unchanged_inner.trim()===oldEx.body.trim());
 need("inverse-append",compact(inv.appended)===compact(attachedPair[1]));
 const refineStart=S.indexOf("theorem "+names[1]),refineEnd=S.indexOf("theorem "+names[2]),refiner=S.slice(refineStart,refineEnd);
 const unpack=/obtain ⟨(aBit,[\s\S]*?)⟩ := oldBody/.exec(refiner);
 const unpackNames=unpack?splitTop(unpack[1],",").map(x=>x.trim()):[];
 need("whole-old-unpack-86",unpackNames.length===86);
 for(let j=0;j<86;j++){need("old-field-binding:"+j,compact(oldFields[j])===compact(inv.field_bindings[j].literal_field)&&unpackNames[j]===inv.field_bindings[j].name&&inv.field_bindings[j].index===j);}
 const important={0:"a<2",2:"11≤W",55:"Canonical (orbit 196 (t-3)) w W",62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]"};
 for(const [j,f] of Object.entries(important))need("SAME-W-used-field:"+j,compact(oldFields[Number(j)])===compact(f));
 need("old-proof-value-retained",refiner.includes("have retained := oldBody"));
 need("same-old-existential-elimination",compact(refiner).includes("obtain⟨can,head,ubit,width,clock,y,K,z,R,w,W,a,k,oldBody⟩:=history"));
 need("same-old-existential-reconstruction",compact(refiner).includes("exact⟨can,head,ubit,width,clock,y,K,z,R,w,W,a,k,retained,continuation⟩"));
 need("no-independent-reselection-in-refiner",!refiner.includes("previous_columns")&&refiner.split("previous_twelve_second_thirteen_nine").length===2);
 const sharedNames=["bbit","guard","canY","adY","sameY","by omega","by omega","nextY","mapsY","zeroY","sourceY","rawY","yl1","yf1","yl2","yf2","yl3","yf3","yl4","yf4","yl5","yf5","ycut1","ycut2","ycut3","ycut4","ycut5","terminalY","sixthY","reverseY6","canZ","adZ","roomR","clockZ","nextZ","mapsZ"];
 const construct=/refine ⟨can,head,abit,ubit,wide,by omega,y,K,b,z,R,([\s\S]*?),\?_⟩/.exec(S);
 const suppliedShared=construct?splitTop(construct[1],","):[];
 need("core-constructor-shared-36",suppliedShared.length===36&&suppliedShared.every((x,j)=>compact(x)===compact(sharedNames[j])));
 const ngConstruct=/exact ⟨sameZ,zeroZ,sourceZ,([\s\S]*?),reverseZ6⟩/.exec(S);
 const expectedNG=["sameZ","zeroZ","sourceZ","zl1","zf1","zl2","zf2","zl3","zf3","zl4","zf4","zl5","zf5","rawZ","terminalZ","zcut1","zcut2","zcut3","zcut4","zcut5","sixthZ","reverseZ6"];
 const actualNG=ngConstruct?splitTop("sameZ,zeroZ,sourceZ,"+ngConstruct[1]+",reverseZ6",","):[];
 need("NG-constructor-22",eq(actualNG,expectedNG));
 const gConstruct=/exact ⟨aOne,sameZ,oneZ,g0,g1,g2,g3,g4,([\s\S]*?),reverseZ6⟩/.exec(S);
 const actualG=gConstruct?splitTop(gConstruct[1]+",reverseZ6",","):[];
 const expectedG=["h0","h1","h2","h3","h4","order","sourceZ","zl1","zf1","zl2","zf2","zl3","zf3","zl4","zf4","zl5","zf5","terminalZ","rawZ","zcut1","zcut2","zcut3","zcut4","zcut5","sixthZ","reverseZ6"];
 need("G-constructor-26",eq(actualG,expectedG));
 const B=JSON.parse(A.parent_plans.literal124.content),OP=JSON.parse(A.parent_plans.original135915.content);
 pin(A.parent_plans.literal124.content,A.parent_plans.literal124.pin,"literal124-plan");
 pin(A.parent_plans.original135915.content,A.parent_plans.original135915.pin,"original135915-plan");
 need("124-original-provider-set",eq(Object.keys(P.providers),Object.keys(B.providers))&&Object.keys(P.providers).length===124);
 for(const [m,r]of Object.entries(P.providers)){need("whole-provider-row:"+m,eq(r,B.providers[m]));need("provider-graph:"+m,eq(P.graph[m],r.imports));}
 const pending=Object.values(P.pending_providers),target=P.targets[0];
 need("one-pending-one-target",pending.length===1&&P.targets.length===1);
 need("pending-original-source",eq(pending[0].source,H.pin(refs.old135915.content)));
 need("pending-literal-original-target",eq(pending[0].original_target_row,OP.targets[refs.old135915.module]));
 need("pending-original-status-preserved",pending[0].status==="SOURCE_ONLY_UNCOMPILED"&&pending[0].object===null);
 need("target-uncompiled-null",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 need("target-source-audit-bindings",eq(target.source,H.pin(S))&&eq(target.audit,H.pin(F))&&eq(target.imported_audit,H.pin(Q)));
 need("target-counts",target.full_theorems===3&&target.predicate_bodies===2);
 need("pending-source-imports",eq(imports(refs.old135915.content),pending[0].imports));
 need("target-source-imports",eq(imports(S),target.imports));
 need("pending-graph",eq(P.graph[pending[0].module],pending[0].imports));
 need("target-graph",eq(P.graph[target.module],target.imports));
 const nodes=new Set(Object.keys(P.graph)),rows={...P.providers,...P.pending_providers,[target.module]:target},standards=new Set(P.standard_roots),ord=new Map(P.topological_order.map((m,j)=>[m,j]));
 need("graph-node-126",nodes.size===126&&Object.keys(rows).length===126&&P.node_count===126&&P.reachable_node_count===126);
 need("graph-topological-126",ord.size===126&&P.topological_order.length===126&&[...nodes].every(m=>ord.has(m)));
 let projectEdges=0,standardEdges=0;
 for(const [m,deps]of Object.entries(P.graph)){need("graph-has-row:"+m,!!rows[m]);for(const d of deps){if(nodes.has(d)){projectEdges++;need("topological-edge:"+m+"->"+d,ord.get(d)<ord.get(m));}else{standardEdges++;need("only-recorded-standard-root:"+m+"->"+d,standards.has(d));}}}
 need("194-project-edges",projectEdges===194&&P.project_import_edges===194);
 const reachable=new Set();function visit(m){if(reachable.has(m))return;reachable.add(m);for(const d of P.graph[m])if(nodes.has(d))visit(d);}visit(module);
 need("minimal-full-target-closure",reachable.size===126&&eq(P.minimal_target_closures[module],P.topological_order.filter(m=>reachable.has(m))));
 need("no-other-unreachable-provider",eq([...nodes].sort(),[...reachable].sort()));
 for(const r of A.references){need("consulted-source-in-closure:"+r.key,!!rows[r.module]&&rows[r.module].source.git_blob===r.pin.git_blob);need("consulted-full-import-header:"+r.key,eq(imports(r.content),rows[r.module].imports));}

 function call(id,callee,refkey,apiName,actualText) {
  const h=refkey==="self"?theorem(S,apiName):refs[refkey].apis.find(a=>a.name===apiName).header;
  const formals=args(h),actual=terms(actualText);
  need("call-source:"+id,compact(S).includes(compact(callee+" "+actualText)));
  need("call-arity:"+id,actual.length===formals.length,{callee,expected:formals.length,actual:actual.length});
  const bindings=formals.map((x,j)=>({formal:x.name,type:x.type,actual:actual[j]??null}));
  calls.push({id,callee,supplier_header:h,bindings});
 }
 call("actual-first-predecessor","ZeroGapASecondActual.previous_columns","previous","previous_columns","t n d positive can");
 call("actual-second-predecessor","ZeroGapASecondActual.previous_columns","previous","previous_columns","(t-1) K y positiveY canY");
 call("own-width-corner","reuseWTwoOld[oldest_width_corners]","old135915","oldest_width_corners","v n u a (carry v (n-5)) ad room ubit head lowV5 rfl");
 call("first-ng-physical","first_nongrowing_ports","self","first_nongrowing_ports","p K a u adY roomK abit ubit zeroY imageY");
 call("second-ng-physical","second_nongrowing_ports","self","second_nongrowing_ports","q R a b u adZ (by omega) abit bbit ubit guard zeroZ imageZ");
 call("second-G-physical","second_growing_ports","self","second_growing_ports","q R b u adZ (by omega) bbit ubit oneZ adjusted");
 call("growing-equal","growing_actual_equal_balance","slice05","growing_actual_equal_balance","q K 1 6 1 ad (by decide) (by omega) one (by decide) (by simpa using q0) low1 upper1 out1");
 call("growing-interior2","growing_actual_interior_balance","slice03","growing_actual_interior_balance","q K 2 0 6 p ad (by decide) (by omega) one (by decide) (by decide) pbit (by simpa using q1) low2 upper2 out2");
 call("growing-interior3","growing_actual_interior_balance","slice03","growing_actual_interior_balance","q K 3 6 (3+5*b) j ad (by decide) (by omega) one (by omega) (by omega) jbit (by simpa using q2) low3 upper3 (out3.trans balance3)");
 call("growing-interior4","growing_actual_interior_balance","slice03","growing_actual_interior_balance","q K 4 (3+5*b) (7+u-5*b) c ad (by decide) (by omega) one (by omega) (by omega) cbit (by simpa using q3) low4 upper4 (out4.trans balance4)");
 call("parent-W-continuation","previous_twelve_second_thirteen_nine","self","previous_twelve_second_thirteen_nine","(t-3) W a u w (by omega) aBit ubit canW headW");
 call("parent-original-history","_root_.Direct196Overflow.BThirteenFiveNineFifteenReturn.previous_thirteen_five_nine_fifteen","old135915","previous_thirteen_five_nine_fifteen","t n u d room ubit can head");
 call("parent-refiner","refine_thirteen_five_nine_fifteen_two_predecessors","self","refine_thirteen_five_nine_fifteen_two_predecessors","t n u d history");
 const yn=[["0","0"],["0","(1-a)"],["(1-a)","1"],["b","a"],["a","(1-b)"]];
 const zn=[["0","0"],["0","(1-a)"],["(1-a)","0"],["0","(1-a*b)"],["(1-a*b)","u"]];
 for(let i=0;i<5;i++){
  call("Y-NG-cut"+(i+1),"reuseWTwoTen[nongrowing_next_cut]","ten","nongrowing_next_cut","p K "+i+" "+yn[i].join(" ")+" zeroY yl"+(i+1)+" yf"+(i+1));
  call("Z-NG-cut"+(i+1),"reuseWTwoTen[nongrowing_next_cut]","ten","nongrowing_next_cut","q R "+i+" "+zn[i].join(" ")+" zeroZ zl"+(i+1)+" zf"+(i+1));
 }
 const gs=[["1","g0","((15+g0)%10)"],["g0","g1","((9*g0+g1)%10)"],["g1","g2","((6+9*g1+g2)%10)"],["g2","g3","((3+5*b+9*g2+g3)%10)"],["g3","g4","((7+u-5*b+9*g3+g4)%10)"]];
 for(let i=0;i<5;i++)call("Z-G-cut"+(i+1),"reuseWTwoTen[growing_next_cut]","ten","growing_next_cut","q R "+i+" "+gs[i].join(" ")+" adZ (by omega) oneZ zl"+(i+1)+" zf"+(i+1)+" (by rw [z"+i+"])");
 call("Y-sixth-emission","folded_emission_no_overflow","foundation","folded_emission_no_overflow","p K 5 (by omega) adY.2.2.2.1 zeroY");
 call("Z-NG-sixth-emission","folded_emission_no_overflow","foundation","folded_emission_no_overflow","q R 5 (by omega) adZ.2.2.2.1 zeroZ");
 call("Z-G-sixth-emission","reuseWTwoTen[growing_emission]","ten","growing_emission","q R 5 adZ (by decide) (by omega) oneZ");
 for(const [label,row,width,ad]of[["Y","p","K","adY"],["Z","q","R","adZ"]])for(const i of [4,5])call(label+"-actual-reflection"+i,"folded_carry_transition","foundation","folded_carry_transition",row+" "+width+" "+i+" (by omega) "+ad+".2.2.2.1");
 call("G-local-reverse1","folded_carry_transition","foundation","folded_carry_transition","q K 1 (by omega) ad.2.2.2.1");
 call("G-local-terminal5","folded_carry_transition","foundation","folded_carry_transition","q K 4 (by omega) ad.2.2.2.1");
 call("current-positive-clock","actual_width_four_positive","slice01","actual_width_four_positive","t n d (by omega) can");
 call("first-positive-clock","actual_width_four_positive","slice01","actual_width_four_positive","(t-1) K y (by omega) canY");
 call("second-clock-three","actual_width_five_three","slice02","actual_width_five_three","(t-2) R z (by omega) canZ");
 need("two-actual-maps-created-once",(S.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===2);
 need("clock-two-predecessors-exact",S.includes("have timeZ : (t-1)-1=t-2 := by omega")&&S.includes("simpa only [timeZ] using canZ0"));
 const required=[
 "have lowV5 : carry v 5=0 := by",
 "have upperY : n≤K+1 := by",
 "have sameY : K=n := by simpa [nextWidth,zeroY] using nextY",
 "have upperZ : K≤R+1 := by",
 "have roomR : 9≤R := by omega",
 "have sameZ : R=K := by simpa [nextWidth,zeroZ] using nextZ",
 "have sameZ : R+1=K := by simpa [nextWidth,oneZ] using nextZ",
 "have index : K-1-4=K-5 := by omega",
 "have index : K-1-5=K-6 := by omega",
 "have index : R-1-4=R-5 := by omega",
 "have index : R-1-5=R-6 := by omega",
 "exact (mapsY 5 (by omega)).symm.trans emission",
 "exact (mapsZ 5 (by omega)).symm.trans emission",
 "change (9*p+j)/10=p at reverse1",
 "have balance4 : 10+u=(3+5*b)+(7+u-5*b) := by omega"
 ];
 required.forEach((s,j)=>need("physical-proof-binding:"+j,S.includes(s)));
 need("new-all-branches-present",["second_ng_a_zero","second_ng_a_one_b_zero","second_ng_a_one_b_one","growing_six_one_impossible"].every(n=>S.includes("private theorem "+n)));
 need("zero-mode-split",S.includes("by_cases zeroZ : carry q R=0")&&S.includes("apply Or.inl")&&S.includes("apply Or.inr"));
 need("a-zero-only-G-impossible",compact(S).includes("exactFalse.elim(growing_six_one_impossibleu_raw)"));
 need("no-false-public-result",names.every(n=>!/\bFalse\b/.test(C.theorems[n])));
 pin(I.previous_independent_local.packet.content,I.previous_independent_local.packet.pin,"previous-independent-packet");
 pin(I.previous_independent_local.profiles.content,I.previous_independent_local.profiles.pin,"previous-independent-96-data");
 const D=JSON.parse(A.saved_diagnostic.content),prior=JSON.parse(I.previous_independent_local.profiles.content);
 pin(A.saved_diagnostic.content,A.saved_diagnostic.pin,"author-saved-diagnostic");
 need("four-saved-outer-bit-records",D.records.length===4);
 need("prior-96-rows",prior.rows.length===96);
 const authorG=[];
 const natSub=(a,b)=>Math.max(0,a-b),div=x=>Math.floor(x/10);
 for(const record of D.records){
  const {a,u}=record;need("saved-current-head:"+a+":"+u,eq(record.W,[12,3+9*a,13,9,1+2*u]));
  need("saved-first-G-empty:"+a+":"+u,record.first.G.length===0);
  for(const row of record.first.NG){const b=(row.q[3]-9)/5;
   need("saved-first-NG-family:"+a+":"+u+":"+b,Number.isInteger(b)&&b>=0&&b<2&&(a!==0||b===1)&&eq(row.q,[6,1+5*a,16-10*a,9+5*b,10*a+u])&&eq(row.low,[0,0,0,1-a,b,a])&&eq(row.far,[0,0,1-a,1,a,1-b]));
  }
  for(const second of record.second){const b=(second.Q.q[3]-9)/5;need("saved-second-NG-unique:"+a+":"+u+":"+b,second.NG.length===1);
   for(const row of second.NG)need("saved-second-NG-family:"+a+":"+u+":"+b,eq(row.q,[3,3*a,18-15*a,natSub(6+3*a*b,2*a),natSub(10+5*a,10*a*b)])&&eq(row.low,[0,0,0,1-a,0,1-a*b])&&eq(row.far,[0,0,1-a,0,1-a*b,u]));
   need("saved-second-G-count:"+a+":"+u+":"+b,second.G.length===(a===0?0:24));
   for(const row of second.G){const [p,j,c,f,h]=row.far.slice(1),source=[15,9*p,6+9*j,3+5*b+9*c,natSub(7+u,5*b)+9*f];
    need("saved-G-formula:"+a+":"+u+":"+b+":"+authorG.length,eq(row.q,source)&&eq(row.low,[0,1,p,j,c,f])&&p<=j&&div(source[4]+h)===f);
    authorG.push({q3:9+5*b,u,p:row.q,far:row.far.slice(1),low:row.low.slice(1),output:[6,6,6,9+5*b,10+u]});
   }
  }
 }
 const key=r=>JSON.stringify([r.q3,r.u,r.p,r.far,r.low,r.output]);
 need("saved-G-96-exact-independent-set",authorG.length===96&&eq(authorG.map(key).sort(),prior.rows.map(key).sort()));
 const checksFailed=checks.filter(x=>!x.pass);
 return {
 schema:"p196-oldest-W-two-predecessor-independent-check-result-v1",
 status:checksFailed.length?"FAIL":"PASS",
 counts:{passed:checks.length-checksFailed.length,failed:checksFailed.length,api_sources:apiHeaders.length?A.references.length:0,api_headers:apiHeaders.length,ordered_calls:calls.length,ordered_arguments:calls.reduce((s,x)=>s+x.bindings.length,0),original_inner_fields:oldFields.length,predicate_fields:{top:6,shared:36,nongrowing:22,growing:26},project_nodes:nodes.size,project_edges:projectEdges,standard_edges:standardEdges,saved_G_profiles:authorG.length},
 checks,ordered_calls:calls,api_headers:apiHeaders,scope:I.scope,
 qualification:"Independent whole source/API and exact metadata checks. Saved local profiles were compared, not re-enumerated. No Lean compilation, kernel replay, object admission, native gate, accepted-provider execution or global orbit exclusion."
 };
};
