function verifyOneEightCore(manifest,blobs,helperText){
const{H,P}=Function(helperText)();const checks=[];const ck=(name,ok)=>checks.push({name,passed:ok===true});const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b));
const ids=Object.fromEntries(manifest.inputs.map(x=>[x.role,x.identity]));const b=r=>{const p=ids[r]?.git_blob;if(!p||typeof blobs[p]!=="string")throw Error("Missing "+r);return blobs[p];};const j=r=>JSON.parse(b(r));
for(const x of manifest.inputs)eq("identity."+x.role,H.ident(b(x.role)),x.identity);eq("helper.identity",H.ident(helperText),ids.helpers);
const s=b("source"),a=j("api"),ps=b("parent_source"),pa=j("parent_api"),pub=b("public"),full=b("full"),pf=b("parent_full"),gen=j("generator"),inv=j("inverse");
const ds=a.declarations,pds=pa.declarations,used=a.used_contracts,own=ds.filter(d=>!d.header.startsWith("private "));
eq("count.own",ds.length,8);eq("count.public",own.length,5);eq("count.inherited",used.length,59);eq("count.total",ds.length+used.length,67);eq("count.owners",new Set(ds.concat(used).map(d=>d.owner)).size,21);
for(const k of["source","public","full","generator"])eq("selected."+k,a[k],ids[k]);
const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
for(const d of ds){const v=P.apiDecl(s,d.name,ids.source.git_blob);for(const k of fields)eq("fresh."+d.name+"."+k,d[k],v[k]);eq("slice."+d.name,s.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
pds.concat(pa.used_contracts).forEach((d,i)=>eq("inherited.literal."+i+"."+d.qualified,used[i],d));
for(const c of a.copied_private){const d=ds.find(x=>x.name===c.name),p=pds.find(x=>x.name===c.name);eq("copy.literal."+c.name,d.declaration,p.declaration);eq("copy.metadata."+c.name,c.declaration,d.declaration);eq("copy.parent_offset."+c.name,c.parent_offset,p.offset);eq("copy.offset."+c.name,c.selected_offset,d.offset);eq("copy.owner."+c.name,c.owner,ids.parent_source);}
eq("copies.count",a.copied_private.length,3);
const end=ds.at(-1),pe=pds.at(-1);eq("original20.binders",end.binders,pe.binders);eq("original20.args",end.args,pe.args);eq("original20.arity",end.arity,20);eq("original20.parent.record",a.original20_parent.endpoint,pe);eq("original20.parent.source",a.original20_parent.source,ids.parent_source);eq("original20.parent.api",a.original20_parent.api,ids.parent_api);eq("inverse.old_type",inv.original20.old_type,pe.type);eq("inverse.new_type",inv.original20.new_type,end.type);ck("original20.parent_first",end.type.startsWith("("+pe.type+") ∧\n"));
eq("inverse.source",inv.source,ids.source);eq("inverse.parent",inv.parent,ids.parent_source);ck("inverse.parent_unchanged",inv.parent_unchanged===true);eq("inverse.source_reconstruction",inv.source_parts.map(x=>x.kind==="literal"?x.text:pds.find(d=>d.name===x.name).declaration).join(""),s);

eq("generator.public",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix,pub);eq("generator.full",gen.full_prefix+pf+gen.full_suffix,full);eq("generator.parent",gen.parent_full,ids.parent_full);eq("generator.source",gen.source,ids.source);eq("generator.examples",gen.public_examples,own.map(d=>({qualified:d.qualified,text:P.publicExample(d)})));eq("inverse.full",inv.audit.full_prefix+pf+inv.audit.full_suffix,full);
const ab=P.assertionBlocks(pub),fb=P.assertionBlocks(full),pb=P.assertionBlocks(pf);eq("public.assertions",ab.length,5);eq("full.assertions",fb.length,489);eq("parent.assertions",pb.length,484);pb.forEach((x,i)=>eq("parent.assertion."+i,fb[i],x));own.forEach((d,i)=>{eq("public.contract."+d.name,ab[i],P.publicExample(d));eq("full.contract."+d.name,fb[pb.length+i],P.publicExample(d));});
function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}
eq("public.counts",auditCounts(pub,P),{assertions:5,arguments:83,terminal:1,recursive:0,constructor:0,complete_bodies:1});eq("full.counts",auditCounts(full,P),{assertions:489,arguments:5128,terminal:267,recursive:5,constructor:1,complete_bodies:273});
function header(t){let closed=false,leading=0,late=0;for(const x of P.scanLean(t).split("\n")){const l=x.trim();if(!l)continue;if(/^import\s/.test(l)){if(closed)late++;else leading++;}else if(l!=="prelude")closed=true;}return{leading,late};}
eq("header.source",header(s),{leading:1,late:0});eq("header.public",header(pub),{leading:1,late:0});eq("header.full",header(full),{leading:80,late:0});
for(const[name,t]of[["source",s],["public",pub],["full",full]]){ck(name+".autoImplicit_false",/^set_option autoImplicit false$/m.test(t));ck(name+".async_false",/^set_option Elab\.async false$/m.test(t));}
const ns=s.match(/^namespace (.+)$/m)[1],pns=ps.match(/^namespace (.+)$/m)[1];eq("namespace.api",a.namespace,ns);eq("module.api",a.module,"P196."+ns);eq("module.path",a.module_path,"P196."+ns);ck("namespace.end",s.trimEnd().endsWith("end "+ns));eq("import.literal",s.match(/^import (.+)$/m)[1],"P196."+pns);eq("import.record",a.direct_imports[0].module,"P196."+pns);eq("import.namespace",a.direct_imports[0].namespace,pns);eq("import.owner",a.direct_imports[0].source,ids.parent_source);
ck("public.namespace_before_assertion",pub.indexOf("open "+ns+"\n")<pub.indexOf("\nexample "));ck("full.namespace_before_own",gen.full_suffix.indexOf("open "+ns+"\n")<gen.full_suffix.indexOf("\nexample "));
for(const[label,src,api]of[["source",s,a],["parent_source",ps,pa]]){const clean=P.scanLean(src),namespace=src.match(/^namespace (.+)$/m)[1],opens=src.split("\n").filter(l=>l.startsWith("open ")).flatMap(l=>l.slice(5).trim().split(/\s+/)),ownNames=new Set(api.declarations.map(d=>d.name));for(const d of api.used_contracts){if(ownNames.has(d.name))continue;const name=d.name.replace(/[{}.*+?^$()|[\]\\]/g,"\\$&");if(!new RegExp("(^|[^A-Za-z0-9_'.])"+name+"(?![A-Za-z0-9_'])").test(clean))continue;ck("namespace.direct."+label+"."+d.name,opens.includes(d.namespace)||namespace===d.namespace||namespace.startsWith(d.namespace+".")||d.namespace==="");}}
const queries=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);eq("query.source",queries(s),own.map(d=>d.qualified));eq("query.public",queries(pub),own.map(d=>d.qualified));eq("query.full",queries(full),queries(pf).concat(own.map(d=>d.qualified)));ck("source.no_placeholder_or_unsupported",!/\b(?:sorry|admit|axiom|by_contra|native_decide)\b/.test(P.scanLean(s)));

const lower=ds.find(d=>d.name==="actual_earlier_seventeen_one_twelve_lower_bound"),proof=ds.find(d=>d.name==="actual_earlier_seventeen_one_twelve_one_eight_impossible"),local=ds.find(d=>d.name==="actual_earlier_seventeen_one_twelve_one_eight_excluded");
eq("lower.arity",lower.arity,15);eq("impossible.arity",proof.arity,19);eq("actual.arity",local.arity,17);eq("predicate.arity",ds.find(d=>d.name==="EarlierSeventeenOneTwelveOneEightExcludedAt").arity,12);
for(const t of["have qFour : q 4 = 8 := ports.2.2.2.2.2.2.2.2.1","have notSeven : w ≠ 7 := by","have eFour : w - 3 = 4 := by omega","have notEight : w ≠ 8 := by","have tFour : w - 4 = 4 := by omega"])ck("lower.anchor."+t,lower.body.includes(t));
const anchors=["have selected :","have sQOuter : W - (w - 5) + 1 = W - (w - 6) := by omega","have zPositive : 0 < w - 6 := by omega","have yPositive : 0 < w - 7 := by omega","have xPositive : 0 < w - 8 := by omega","have aZForward := actual_growing_eq L a (w - 6) aa endA zPositive zRoomA","rcases aYPrior with ⟨aYOrd, aYRef⟩","have rZUpper : r (w - 6) ≤ 9 := by omega","have actualZ :","have qZLower : 14 ≤ q (w - 6) := by omega","have qZUpper : q (w - 6) ≤ 17 := by omega","have hSModes : h (w - 5) = 9 ∨ h (w - 5) = 12 ∨ h (w - 5) = 14 := by omega","rw [GrowingAdjacentTransition, sNext, sPrevious, sQOuter, sQInner, qSEight] at qS","have qZFifteen : q (w - 6) = 15 := by omega","have uZLowZero : carry u (w - 6) = 0 := by omega","have aYForward := actual_growing_eq L a (w - 7) aa endA yPositive yRoomA","rcases aXPrior with ⟨aXOrd, aXRef⟩","have uYEighteen : u (w - 7) = 18 := by omega","rw [mapU (w - 7) yRoomW, yNext, uZLowZero, uYEighteen] at uY"];
anchors.forEach(t=>ck("actual.anchor."+t,proof.body.includes(t)));
for(const[x,y]of[["have zPositive","have aZForward"],["have yPositive","have aYForward"],["have xRoomA","have aXPrior"],["have aYPrior","have actualZ"],["have aXPrior","have uYEighteen"],["have sQOuter","have qS :="]])ck("actual.order."+x+"."+y,proof.body.indexOf(x)>=0&&proof.body.indexOf(x)<proof.body.indexOf(y));
for(const t of["refine ⟨retained, ?_⟩","have known := retained.2 earlierOne qTwelve","have previous := retained.1","have base := previous.1.1.1.1","have lowerOld : 7 ≤ 4 + n := base.1.2.1","have lower := actual_earlier_seventeen_one_twelve_lower_bound","have sInside : n - 4 < k := by omega","have sIndex : 3 + (n - 4) = 4 + n - 5 := by omega","have atS := before (n - 4) sInside","system lower actual.2.1 known atS"])ck("original20.anchor."+t,end.body.includes(t));
eq("original20.parent_call_once",end.body.split("have retained := earlier_q_one_backward_seventeen_one_twelve_bands").length-1,1);ck("original20.lower_before_band",end.body.indexOf("have lower :=")<end.body.indexOf("have atS :="));ck("local.known_first",local.body.includes("refine ⟨known, lower, ?_⟩"));
for(const[name,obj]of[["api",a],["inverse",inv],["manifest",manifest]])for(const k of(name==="manifest"?["native","lean","host","provider","ref","enumeration"]:["native","lean","host","provider","ref"])){ck("execution.required."+name+"."+k,Object.hasOwn(obj.execution,k));eq("execution.zero."+name+"."+k,obj.execution[k],0);}
const failed=checks.filter(c=>!c.passed);return{schema:"p196-one-eight-exclusion-independent-core-report-v1",status:failed.length?"FAIL_SOURCE_INTERFACE_CHECKS":"PASS_SOURCE_API_CHECKS_UNCOMPILED",source:ids.source,parent_source:ids.parent_source,passed:checks.length-failed.length,total:checks.length,failed,checks,counts:{fresh:8,inherited:59,total_contracts:67,owners:21,public:[5,83,1],full:[489,5128,273],terminal_subset:267},execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},qualification:"Source/API/identity comparisons, not Lean elaboration or a numerical sweep."};
}