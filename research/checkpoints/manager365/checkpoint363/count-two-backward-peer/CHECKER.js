"use strict";
return function review(I,M){
 const get=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];},obj=k=>JSON.parse(get(k));
 const Z=obj("FIXED_HELPERS"),H=Function(Z.H)(),R=Function(Z.R+";return{maskLeanPreservingLength};")();
 const E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return{apiDecl,binderArgs};")(),P=Function(get("PARSER"))();
 const clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});},yes=(id,v)=>eq(id,!!v,true);
 const cache=new Map(),ident=s=>{if(!cache.has(s))cache.set(s,H.ident(s));return cache.get(s);};
 for(const x of M.inputs){const a=ident(get(x.role));for(const f of["bytes","sha256","git_blob"])eq("input."+x.role+"."+f,a[f],x.identity[f]);}
 const A=obj("API"),PA=obj("PARENT_API"),GA=obj("GENERIC_API"),G=obj("GENERATOR"),V=obj("INVERSE"),source=get("SOURCE");
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 eq("selected.source",A.source,ident(source));eq("selected.public",A.public,ident(get("PUBLIC")));eq("selected.full",A.full,ident(get("FULL")));
 const pool=new Map();let shared=0;
 for(const[provider,api]of[["PARENT_API",PA],["GENERIC_API",GA]])for(const d of[...api.declarations,...api.used_contracts]){
  const key=d.owner+"."+d.qualified;if(pool.has(key)){shared++;for(const f of fields)eq("inherited.shared."+d.qualified+"."+f,pool.get(key).record[f],d[f]);}else pool.set(key,{provider,record:d});
 }
 eq("inventory",[A.declarations.length,A.inherited_contract_refs.length,pool.size,shared],[4,301,301,26]);
 eq("refs.unique",new Set(A.inherited_contract_refs.map(x=>x.owner+"."+x.qualified)).size,301);
 const all=A.declarations.slice();
 for(const ref of A.inherited_contract_refs){const resolved=pool.get(ref.owner+"."+ref.qualified);yes("ref.exists."+ref.qualified,!!resolved);if(!resolved)continue;
  eq("ref.provider."+ref.qualified,ref.provider,resolved.provider);eq("ref.complete_record."+ref.qualified,ref.record_identity,ident(JSON.stringify(resolved.record)));
  eq("ref.record_fields."+ref.qualified,Object.keys(resolved.record),fields);all.push(resolved.record);
 }
 eq("inventory.total",all.length,305);eq("inventory.owners",new Set(all.map(d=>d.owner)).size,68);
 const own=A.declarations,byName=n=>{const ds=all.filter(d=>d.name===n);if(ds.length!==1)throw Error(n+":"+ds.length);return ds[0];},roleByPin=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 for(const d of own){const parsed=E.apiDecl(source,d.name,A.source.git_blob,d.kind);parsed.body=clean(parsed.body);parsed.declaration=clean(parsed.declaration);for(const f of fields)eq("fresh."+d.name+"."+f,parsed[f],d[f]);eq("fresh."+d.name+".source_slice",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const fresh=M.fresh_interfaces;eq("fresh.interfaces",fresh.length,16);
 for(const name of fresh){const d=byName(name),role=roleByPin.get(d.owner);yes("interface."+name+".whole_owner",!!role);const body=get(role),parsed=E.apiDecl(body,d.name,d.owner,d.kind);parsed.body=clean(parsed.body);parsed.declaration=clean(parsed.declaration);for(const f of fields)eq("interface."+name+"."+f,parsed[f],d[f]);yes("interface."+name+".literal",body.includes(d.declaration));}
 const main=byName("seventeen_high_eighteen_kappa_zero_count_two_backward_phase"),parent=byName("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_nine"),local=byName("supplied_count_two_backward_phase"),oldLocal=byName("supplied_count_two_predecessor"),data=byName("SeventeenHighEighteenKappaZeroCountTwoBackwardPhaseData"),oldData=byName("SeventeenHighEighteenKappaZeroCountTwoPredecessorData"),record=byName("KappaZeroCountTwoBackwardPhaseAt"),generic=byName("earlier_q_one_backward_phase");
 eq("endpoint.binders",main.binders,parent.binders);eq("endpoint.arguments",main.args,parent.args);eq("endpoint.arity",main.arity,17);eq("local.arity",local.arity,29);eq("generic.arity",generic.arity,20);
 eq("endpoint.whole_parent",main.type,"("+parent.type+") ∧\n    "+data.name+" L W P a r u v q h p g b");
 eq("endpoint.guard_declaration",data.declaration,oldData.declaration.replace(oldData.name,data.name).replace("KappaZeroCountTwoPredecessorAt",record.name));
 eq("local.existing_binders",local.binders,oldLocal.binders.replace("(entry : KappaZeroCountTwoEntryAt","(entry : KappaZeroCountTwoPredecessorAt"));
 eq("record.complete_body",record.body,"KappaZeroCountTwoPredecessorAt L W P a r u v q h p g s ∧\n  EarlierQOnePreviousHistoryAt L W P a r u v q h p g (s - 6) ∧\n  EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (s - 6) ∧\n  (q (s - 8) = 1 → HighNineU11EarlierQOneAt W P q h p g (s - 8))");
 function strip(s){s=s.trim();while(s[0]==="("){let n=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;else if(s[i]===")"){n--;if(n===0){end=i;break;}}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function pair(s){s=strip(s);const p=P.top(s,"∧");if(p<0)throw Error("Missing conjunction");return[s.slice(0,p).trim(),s.slice(p+1).trim()];}
 function project(s,path){for(const n of path)s=pair(s)[n-1];return strip(s);}
 const target=project(parent.type,[1,1,1,1,1,1,1,1,1,1,2]);
 eq("projection.typed_type",target,oldData.name+" L W P a r u v q h p g b");
 eq("projection.api",A.original17_projection,{projection:"retained.1.1.1.1.1.1.1.1.1.1.2",type:target});
 yes("projection.body",main.body.includes("have originalCountTwo : "+target+" :=\n    "+A.original17_projection.projection));
 eq("projection.Older_first",project(byName("EightSeventeenOlderData").body,[1,1]),"EightSeventeenCarryData L W P a r u v q h p g b");
 eq("projection.Carry_System",project(byName("EightSeventeenCarryData").body,[1]),"EightEntrySystem L W P a r u v q h p g");
 eq("projection.Incoming_first",project(byName("HighEighteenZeroIncomingAt").body,[1]),"HighEighteenAncestralZeroInletAt L W P a r u v q h p g s");
 eq("projection.Zero_first",project(byName("HighEighteenAncestralZeroInletAt").body,[1]),"HighEighteenAncestralCutAt L W P a r u v q h p g s");
 eq("projection.Cut_window_s",project(byName("HighEighteenAncestralCutAt").body,[2,2,1]),"ActualAGrowingWindow L W a r s");
 eq("projection.window_room",project(byName("ActualAGrowingWindow").body,[2,1]),"s + 1 < L");
 yes("projection.endpoint_room",main.body.includes("have lastA := incoming.1.1.2.2.1\n  have room := lastA.2.1"));
 const split=s=>{const out=[];s=strip(s);while(P.top(s,"∧")>=0){const p=pair(s);out.push(p[0]);s=p[1];}out.push(s);return out;};
 const entry=split(byName("KappaZeroCountTwoEntryAt").body);eq("entry.fields",entry.length,6);
 const middle=split(entry[3]),far=split(entry[4]),farA=split(entry[5]);eq("entry.middle.Q8",middle[1],"q (s - 5) = 8");eq("entry.middle.Flat",middle[0],"FlatNineAt P h p g (s - 5)");eq("entry.far_count",far.length,12);
 eq("entry.far_Q1",far[0],"q (s - 6) = 1");eq("entry.far_R",far.slice(1,4),["r (s - 6) = 9","carry r (s - 6) = 0","carry r (W - (s - 6)) = 1"]);
 eq("entry.far_UV",far.slice(4,10),["u (s - 6) = 9","v (s - 6) = 0","carry u (s - 6) = 1","carry v (s - 6) = 0","carry u (W - (s - 6)) = 1","carry v (W - (s - 6)) = 0"]);
 eq("entry.far_A",farA,["a (s - 7) = 1 + 9 * carry a (s - 6)","carry a (L - (s - 7)) = carry a (s - 6)"]);
 eq("actual_ports.complete_body",byName("EarlierQOneActualPorts").body,"5 ≤ w ∧ w < L ∧\n  u w = 9 ∧ v w = 0 ∧\n  carry u w = 1 ∧ carry v w = 0 ∧\n  carry u (W - w) = 1 ∧ carry v (W - w) = 0 ∧\n  r w = 9 ∧ carry r w = 0 ∧ carry r (W - w) = 1 ∧\n  a (w - 1) = 1 + 9 * carry a w ∧\n  carry a (L - (w - 1)) = carry a w");
 const exactConstructor="exact ⟨by omega, by omega, uNine, vZero, uOrdinary, vOrdinary,\n      uReflected, vReflected, rNine, rOrdinary, rReflected, farA.1, farA.2⟩";yes("local.actual_constructor",local.body.includes(exactConstructor));
 for(const token of["have previous : s - 6 - 1 = s - 7 := by omega","have atIndex : 4 + (i - 6) = s - 6 := by omega","have nextIndex : 5 + (i - 6) = s - 5 := by omega","have previousIndex : 3 + (i - 6) = s - 7 := by omega","have earlierIndex : s - 6 - 2 = s - 8 := by omega","old.1.1.1 before (by omega) qOneAt qEightAt flatAt actualAt","rw [atIndex, previousIndex] at shared","rw [earlierIndex] at shared","exact ⟨retainedEntry, shared.1.1.2, shared.1.2, shared.2⟩"])yes("local.same_supply."+token,local.body.includes(token));
 eq("local.single_generic_call",local.body.split("earlier_q_one_backward_phase").length-1,1);eq("endpoint.single_parent_call",main.body.split("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_nine").length-1,1);
 eq("generic.history_projection",project(generic.type,[1,1,2]),"EarlierQOnePreviousHistoryAt L W P a r u v q h p g (4 + n)");
 eq("generic.boundary_projection",project(generic.type,[1,2]),"EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (4 + n)");
 yes("generic.Q1_projection",project(generic.type,[2]).includes("q (4 + n - 2) = 1 →"));
 yes("boundary.no_R9",byName("EarlierQOneBackwardBoundaryAt").body.includes("¬ EarlierQOneActualPorts L W a r u v (w - 2)"));
 yes("boundary.flat_equivalence",byName("EarlierQOneBackwardBoundaryAt").body.includes("(OneTenPhaseAt W P q h p g u v (w - 2) 0 1\n      (carry v (W - (w - 2))) ↔ FlatNineAt P h p g (w - 2))"));
 yes("scope.no_R9_cast",!local.body.includes("EarlierQOneActualPorts L W a r u v (s - 8)"));
 function span(label,a,b,r){eq(label+".before",r.before,ident(a));eq(label+".after",r.after,ident(b));for(const[direction,from,to]of[["forward",a,b],["inverse",b,a]]){const op=r[direction];eq(label+"."+direction+".old",from.slice(op.offset,op.offset+op.before.length),op.before);eq(label+"."+direction+".exact",from.slice(0,op.offset)+op.after+from.slice(op.offset+op.before.length),to);}}
 span("construction.source","",source,V.source_creation);span("construction.local",oldLocal.declaration,local.declaration,V.local_adapter);span("construction.data",oldData.declaration,data.declaration,V.data_adapter);span("construction.header",parent.header,main.header,V.original17_header);span("construction.endpoint",byName("seventeen_high_eighteen_kappa_zero_count_two_predecessor").body,main.body,V.original17_body_from_existing_count_two);
 function rows(s){const masked=R.maskLeanPreservingLength(s),starts=[...masked.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((start,n)=>{let x=s.slice(start,starts[n+1]??s.length),m=R.maskLeanPreservingLength(x),stop=m.search(/^(?:#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/m);if(stop>=0)x=x.slice(0,stop);return clean(x);});}
 function parseExample(row){return P.blocks(row+"\n#print axioms ReviewPlaceholder\n")[0];}
 const rootRows=rows(get("PARENT_FULL")),genericRows=rows(get("GENERIC_FULL")),fullRows=rows(get("FULL")),publicRows=rows(get("PUBLIC")),uniqueRoot=new Set(rootRows),newGeneric=genericRows.filter(x=>!uniqueRoot.has(x));
 eq("audit.inventory_assertions",[rootRows.length,newGeneric.length,publicRows.length,fullRows.length],[650,8,3,661]);
 eq("generator.public",G.public_prefix+G.public_examples.join("\n\n")+"\n\n"+G.public_queries.join("\n")+"\n",get("PUBLIC"));
 eq("generator.full",G.full_prefix+get("PARENT_FULL")+G.full_suffix,get("FULL"));eq("generator.new_generic",G.new_generic_assertions,newGeneric);
 for(let n=0;n<rootRows.length;n++)eq("audit.parent_literal."+n,fullRows[n],rootRows[n]);
 for(let n=0;n<newGeneric.length;n++)eq("audit.generic_literal."+n,fullRows[650+n],newGeneric[n]);
 const qs=s=>[...s.matchAll(/^#print axioms ([^\s]+)[ \t]*$/gm)].map(x=>x[1]),fullQueries=qs(get("FULL")),querySet=new Set(fullQueries);
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));eq("public.count",publicOwn.length,3);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],p=parseExample(publicRows[n]),expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type;
  eq("audit.own."+d.name+".binders",p.binders,d.binders);eq("audit.own."+d.name+".arguments",p.args,d.args);
  eq("audit.own."+d.name+".type",p.type.replace(/\s+/g," ").trim(),expected.replace(/\s+/g," ").trim());
  eq("audit.own."+d.name+".proof",p.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  eq("audit.own."+d.name+".literal_addition",fullRows[658+n],publicRows[n]);
  eq("audit.own."+d.name+".query",G.public_queries[n],"#print axioms "+d.qualified);yes("audit.own."+d.name+".query_coverage",querySet.has(d.qualified));
  for(const role of["PUBLIC","FULL"]){const body=get(role),off=body.indexOf(publicRows[n]);yes("audit.own."+d.name+"."+role+".namespace",body.slice(0,off).includes("open "+d.namespace+"\n"));}
 }
 for(let n=0;n<newGeneric.length;n++){const p=parseExample(newGeneric[n]),match=p.proof.match(/^exact (Direct196Nongrowth\.[^\s]+)/),qualified=match?match[1]:p.type.match(/Direct196Nongrowth\.[^\s]+/)?.[0],ds=all.filter(d=>d.qualified===qualified);
  if(ds.length===0&&n<3){const names=["ten_phase_nine_departure_to_existing_exit","ten_phase_to_existing_exit_with_nine","seventeen_fifteen_nine_departure"],owner=get("LEGACY_AUDIT_OWNER"),d=E.apiDecl(owner,names[n],ident(owner).git_blob,"theorem");d.body=clean(d.body);d.declaration=clean(d.declaration);eq("audit.legacy."+n+".qualified",d.qualified,qualified);yes("audit.legacy."+n+".whole_declaration",owner.includes(d.declaration));ds.push(d);}
  eq("audit.generic."+n+".owner_count",ds.length,1);const d=ds[0];if(!d)continue;
  eq("audit.generic."+n+".binders",p.binders,d.binders);eq("audit.generic."+n+".args",p.args,d.args);
  const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  eq("audit.generic."+n+".type",p.type.replace(/\s+/g," ").trim(),expected.replace(/\s+/g," ").trim());
  yes("audit.generic."+n+".axiom_query",querySet.has(qualified));
 }
 function counts(rs){let args=0,terminal=0,recursive=0,constructor=0;for(const r of rs){const b=parseExample(r);args+=b.args.length;if(["exact Iff.rfl","exact rfl"].includes(b.proof))terminal++;else if(b.proof.startsWith("funext "))recursive++;else if(b.proof.startsWith("constructor"))constructor++;}return[rs.length,args,terminal+recursive+constructor,terminal,recursive,constructor];}
 eq("audit.public_counts",counts(publicRows),[3,41,2,2,0,0]);eq("audit.full_counts",counts(fullRows),[661,7449,384,378,5,1]);
 eq("scope.imports",source.split("\n").filter(x=>x.startsWith("import ")),["import P196."+PA.module,"import P196."+GA.module]);
 for(const role of["SOURCE","PUBLIC","FULL"]){const masked=R.maskLeanPreservingLength(get(role));eq("mask."+role+".length",masked.length,get(role).length);yes("scope."+role+".no_admission",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(masked));yes("scope."+role+".autoImplicit",/^set_option autoImplicit false$/m.test(masked));}
 const pp=obj("PARENT_PEER"),pm=obj("PARENT_PEER_INPUTS"),gp=obj("GENERIC_PEER");eq("parent.closed",pp.source_review,"CLOSED_WITH_NO_CANDIDATE_CORRECTION");
 for(const[a,b]of[["SOURCE","PARENT_SOURCE"],["API","PARENT_API"],["FULL","PARENT_FULL"]])eq("parent.binding."+a,pm.roles[a],ident(get(b)));
 eq("generic.closed",gp.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");for(const[a,b]of[["source","GENERIC_SOURCE"],["api","GENERIC_API"],["full","GENERIC_FULL"]])eq("generic.binding."+a,gp.selected[a],ident(get(b)));
 const author=obj("AUTHOR_COMPLETE");eq("custody.author_members",author.members.length,15);for(const m of author.members)eq("custody.author."+m.path,ident(m.body),m.identity);
 const ar=obj("AUTHOR_REPORT"),repro=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.passed,ar.total,ar.failures.length],[1464,1464,0]);eq("author.byte_exact",repro.byte_exact,true);eq("author.report_hash",repro.observed_report,ident(get("AUTHOR_REPORT")));
 const math=obj("REVIEW_MATH");eq("math.topics",math.topics.length,28);eq("math.findings",math.findings,[]);yes("math.source_pass",math.topics.every(x=>x.status==="PASS_SOURCE_INSPECTION"));
 const failures=checks.filter(x=>!x.pass);return{schema:"FD700_INDEPENDENT_REPORT_V1",status:failures.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,new_contracts:4,fresh_actual_interfaces:16,complete_inherited_records:301,shared_parent_records:shared,total_contracts:305,source_owners:68,inherited_original17_assertions:650,added_generic_assertions:8,own_public_assertions:3,full_assertions:661,full_arguments:7449,complete_bodies:384,terminal_rfl_subset:378,mathematical_topics:28},checks,failures,scope:"Four new declarations and16 actual interfaces inspected; both full parent APIs resolved exactly. Closed1dcf/e5/8c/18ec mathematics reused. Actual count-two Q1/H4-or-H9 and Q10 conditional-flatness obligations remain; no R9 cast atD or recurrence.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};