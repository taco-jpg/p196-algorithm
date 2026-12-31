return function(I){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(Z.X+";return assertionBlocks;")();
const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,""),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),U=JSON.parse(I.SUPPLY),C=JSON.parse(I.CONTRACTS);
function assertions(text){
 const bs=X(text),qs=[...text.matchAll(/^#print axioms ([^\s]+)[ \t]*$/gm)].map(m=>m[1]);if(bs.length!==qs.length)throw Error("Unpaired independent assertions");
 return bs.map((b,i)=>{const assign=R.topBoundary(b,"assign"),hd=b.slice(7,assign).trim(),colon=R.topBoundary(hd,"colon");if(assign<0||colon<0)throw Error("Independent assertion boundary "+qs[i]);const binders=hd.slice(0,colon).trim(),type=hd.slice(colon+1).trim(),proof=b.slice(assign+2).trim().replace(/^by\s+/,"");return{query:qs[i],block:b,binders,type,proof,args:E.binderArgs(binders),offset:text.indexOf(b)};});
}
const PB=assertions(I.PUBLIC),FB=assertions(I.FULL),FM=new Map(FB.map(b=>[b.query,b]));
const ownNames=[...I.SOURCE.matchAll(/^(?:(?:private|protected|noncomputable) )*(?:def|theorem|abbrev|lemma|structure) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
const D=ownNames.map(n=>{const d=E.apiDecl(I.SOURCE,n,A.selected.source.git_blob);return{...d,body:clean(d.body),declaration:clean(d.declaration)};});
const publicD=D.filter(d=>!/^private\b/.test(d.header));
for(const role of ["source","public","full"])ck("selected."+role,eq(H.ident(I[role.toUpperCase()]),A.selected[role]));
ck("source.declarations",D.length===21);ck("source.public",publicD.length===8);ck("source.private",D.length-publicD.length===13);
ck("source.imports",eq([...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),A.direct_imports.map(x=>x.module)));
ck("source.options",I.SOURCE.includes("set_option autoImplicit false\n")&&I.SOURCE.includes("set_option Elab.async false\n"));
const masked=R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms[^\n]*/gm,"");
ck("source.no-unproved-or-unavailable-local-tactic",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(masked)&&!/\bNat\.find(?:_spec|_min')?\b/.test(masked));
for(const d of D){
 const a=A.declarations.find(x=>x.name===d.name),c=C.own.find(x=>x.name===d.name);
 for(const field of ["header","binders","type","body","declaration","qualified","arity","offset"])ck("api.own."+d.name+"."+field,a&&a[field]===d[field]);
 ck("api.own."+d.name+".args",a&&eq(a.args,d.args));
 ck("review.contract."+d.name,c&&["header","binders","type","body","declaration","qualified","arity","offset"].every(f=>c[f]===d[f])&&eq(c.args,d.args));
}
function expectedType(d){return d.kind==="theorem"||d.kind==="lemma"?d.type:d.qualified+" "+d.args.join(" ")+" "+(d.type==="Prop"?"↔":"=")+" ("+d.body+")";}
function expectedProof(d){return d.kind==="theorem"||d.kind==="lemma"?"exact"+d.qualified+d.args.join(""):d.type==="Prop"?"exactIff.rfl":"exactrfl";}
for(const d of publicD)for(const [label,B,body]of [["public",PB,I.PUBLIC],["full",FB,I.FULL]]){
 const b=B.find(x=>x.query===d.qualified);ck("audit."+label+"."+d.name+".present",!!b);
 ck("audit."+label+"."+d.name+".binders",b&&norm(b.binders)===norm(d.binders));
 ck("audit."+label+"."+d.name+".complete-type",b&&norm(b.type)===norm(expectedType(d)));
 ck("audit."+label+"."+d.name+".ordered-arguments",b&&eq(b.args,d.args));
 ck("audit."+label+"."+d.name+".complete-proof",b&&norm(b.proof).replace(/^exact@/,"exact")===expectedProof(d));
 ck("audit."+label+"."+d.name+".own-namespace",b&&body.indexOf("open "+d.namespace+"\n")>=0&&body.indexOf("open "+d.namespace+"\n")<b.offset);
 for(const op of [...I.SOURCE.matchAll(/^open (.+)$/gm)].map(m=>m[1]))ck("audit."+label+"."+d.name+".open."+op,b&&body.indexOf("open "+op+"\n")>=0&&body.indexOf("open "+op+"\n")<b.offset);
}
for(const x of A.direct_imports)ck("import.identity."+x.module,eq(H.ident(I.OWNERS[x.source.git_blob]),x.source));
for(const d of A.used_contracts){
 const owner=I.OWNERS[d.owner],raw=E.apiDecl(owner,d.name,d.owner),actual={...raw,body:clean(raw.body),declaration:clean(raw.declaration)},b=FM.get(d.qualified),c=C.used.find(x=>x.qualified===d.qualified);
 ck("used."+d.qualified+".whole-owner",eq(H.ident(owner),d.owner_identity));
 for(const f of ["qualified","header","binders","type","body","declaration","offset","arity"])ck("used."+d.qualified+"."+f,actual[f]===d[f]);
 ck("used."+d.qualified+".args",eq(actual.args,d.args));
 ck("used."+d.qualified+".review-contract",c&&c.declaration===actual.declaration&&eq(c.args,actual.args));
 ck("used."+d.qualified+".audit-binders",b&&norm(b.binders)===norm(d.binders));
 ck("used."+d.qualified+".audit-full-type",b&&norm(b.type)===norm(expectedType(d)));
 ck("used."+d.qualified+".audit-arguments",b&&eq(b.args,d.args));
 ck("used."+d.qualified+".audit-full-proof",b&&norm(b.proof).replace(/^exact@/,"exact")===expectedProof(d));
}
for(const b of V.borrowed){
 const owner=I.OWNERS[b.owner.git_blob];
 ck("copy."+b.name+".owner",eq(H.ident(owner),b.owner));
 ck("copy."+b.name+".donor-span",owner.slice(b.owner_offset_utf16,b.owner_offset_utf16+b.declaration.length)===b.declaration);
 ck("copy."+b.name+".selected-span",I.SOURCE.slice(b.selected_offset_utf16,b.selected_offset_utf16+b.declaration.length)===b.declaration);
 ck("copy."+b.name+".identity",eq(H.ident(b.declaration),b.identity));
}
const inserts=V.new_file.spans;let forward="",reverse=I.SOURCE;
for(const z of inserts){ck("inverse.precondition."+z.offset_utf16,forward.slice(z.offset_utf16,z.offset_utf16+z.before.length)===z.before);forward=forward.slice(0,z.offset_utf16)+z.after+forward.slice(z.offset_utf16+z.before.length);}
for(const z of [...inserts].reverse()){ck("inverse.reverse-span."+z.offset_utf16,reverse.slice(z.offset_utf16,z.offset_utf16+z.after.length)===z.after);reverse=reverse.slice(0,z.offset_utf16)+z.before+reverse.slice(z.offset_utf16+z.after.length);}
ck("inverse.whole-forward",forward===I.SOURCE);ck("inverse.whole-reverse",reverse==="");ck("inverse.empty-identity",eq(H.ident(reverse),{bytes:V.new_file.preimage.bytes,sha256:V.new_file.preimage.sha256,git_blob:V.new_file.preimage.git_blob}));ck("inverse.selected",eq(H.ident(forward),V.new_file.selected));
const inherited=new Map();let overlaps=0;
for(const role of ["PARENT_FULL","CLUSTER_FULL","Q6_FULL"]){
 const bs=assertions(I[role]);
 for(const b of bs){
  const a=FM.get(b.query);ck("inherited."+role+"."+b.query+".binders",a&&norm(a.binders)===norm(b.binders));
  ck("inherited."+role+"."+b.query+".type",a&&norm(a.type)===norm(b.type));
  ck("inherited."+role+"."+b.query+".arguments",a&&eq(a.args,b.args));
  ck("inherited."+role+"."+b.query+".proof",a&&norm(a.proof)===norm(b.proof));
  if(inherited.has(b.query))overlaps++;else inherited.set(b.query,b);
 }
 for(const line of [...new Set(I[role].split("\n").filter(x=>/^(?:import|open) /.test(x)))])ck("inherited.environment."+role+"."+line,I.FULL.slice(0,I.FULL.indexOf("example")).split("\n").includes(line));
}
ck("full.exact-union-count",FB.length===inherited.size+publicD.length);
ck("full.unique-queries",FM.size===FB.length);
ck("full.query-inventory",eq(FB.map(b=>b.query),A.full_query_inventory));
for(const [label,B,body]of [["public",PB,I.PUBLIC],["full",FB,I.FULL]]){
 const got={assertions:B.length,ordered_arguments:B.reduce((n,b)=>n+b.args.length,0),full_body_checks:B.filter(b=>/\brfl\b|\bconstructor\b/.test(b.proof)).length};
 ck("inventory."+label,eq(got,A.counts[label]));
 for(const b of B)ck("query."+label+"."+b.query,body.includes("#print axioms "+b.query+"\n"));
}
const G=Function(I.GENERATOR)()({HASH:I.HASH,SCANNER:I.SCANNER,PARSER:I.PARSER,SOURCE:I.SOURCE,PARENT_FULL:I.PARENT_FULL,CLUSTER_FULL:I.CLUSTER_FULL,Q6_FULL:I.Q6_FULL});
ck("audit-generator.public-byte-exact",G.PUBLIC===I.PUBLIC);ck("audit-generator.full-byte-exact",G.FULL===I.FULL);ck("audit-generator.manifest",eq(G.manifest,V.audit_construction.inherited));
for(const [current,parent]of [["high_ten_with_six_cluster","high_ten_to_existing_exit"],["direct_flat_high_with_six_cluster","direct_flat_high_to_existing_exit"]]){
 const d=D.find(x=>x.name===current),p=E.apiDecl(I.OWNERS["eac1f74a7b521bca512c9fd89c3519f4d7717e35"],parent,"eac1f74a7b521bca512c9fd89c3519f4d7717e35");
 ck("caller."+current+".literal22",d.arity===22&&d.binders===p.binders&&eq(d.args,p.args));ck("caller."+current+".whole-parent-first",norm(d.type).startsWith("("+norm(p.type)+")∧"));
}
for(const d of publicD){const s=U.contract.find(x=>x.name===d.name);ck("supply."+d.name,s&&s.binders===d.binders&&s.type===d.type&&eq(s.args,d.args));}
const pc=A.primitive_carry;ck("primitive-carry.namespace",pc.declared_namespace==="DecimalDigits");ck("primitive-carry.literal-owner",I.OWNERS[pc.source.git_blob].slice(pc.offset_utf16,pc.end_utf16)===pc.body);ck("primitive-carry.query",FM.has("DecimalDigits.carry")&&!I.FULL.includes("FoldedDecimal.carry"));
const refine=D.find(x=>x.name==="refine_high_exit_with_six_cluster").body,departure=D.find(x=>x.name==="high_middle_six_departure").body;
ck("composition.last-count",refine.includes("walk (count - 1)")&&refine.includes("i + 2 * (count - 1) + 1 = s - 1"));
ck("composition.parent-first",refine.includes("refine ⟨retained, ?_⟩"));
ck("composition.next-room-before-cells",refine.indexOf("have nextRoom")<refine.indexOf("physical_cells W P q h p g u v (s + 1)"));
ck("composition.later-room-before-alias",refine.indexOf("have laterRoom")<refine.indexOf("actual_nine_after_six_impossible"));
ck("composition.one-cluster-call",(refine.match(/cluster_to_classified_terminal/g)||[]).length===1);
ck("composition.actual-UV-entry",refine.includes("cells.2.2.1, Or.inr qChoices"));
ck("composition.original-j-and-before",refine.includes("cluster_to_classified_terminal W P q h p g u v (s + 1) j")&&refine.includes("clusterStart exited beforeNext"));
ck("composition.band-supplier",departure.includes("nine_band_step P g (s - 1)")&&departure.includes("have currentBand : NineBandAt P g s"));
ck("composition.low-Q9-retained",D.find(x=>x.name==="HighSixLowAt").body.includes("q t = 9"));
ck("composition.UV1/1",D.find(x=>x.name==="HighSixDepartureAt").body.includes("carry u s = 1 ∧ carry v s = 1"));
ck("composition.no-old-phase-cast",!I.SOURCE.includes("TenCarryPhaseAt")&&!I.SOURCE.includes("six_uv_ports"));
const symbolic=JSON.parse(I.SYMBOLIC),sum={};for(const[k,v]of Object.entries(symbolic.vectors.uEmission))sum[k]=(sum[k]??0)+2*v;for(const[k,v]of Object.entries(symbolic.vectors.vEmission))sum[k]=(sum[k]??0)+v;for(const k of Object.keys(sum))if(sum[k]===0)delete sum[k];const sort=o=>Object.entries(o).sort(([a],[b])=>a.localeCompare(b));ck("symbolic.UV-combination",eq(sort(sum),sort(symbolic.vectors.expected)));
const author=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
ck("custody.author-complete",eq(H.ident(I.AUTHOR_COMPLETE),receipt.complete));
for(const m of author.records){ck("custody.author."+m.path,eq(H.ident(m.body),m.identity));const rr=receipt.members.find(x=>x.path===m.path);ck("custody.author-receipt."+m.path,rr&&eq(rr.expected,m.identity)&&eq(rr.actual,m.identity)&&rr.pass);}
ck("custody.author18",author.records.length===18);
for(const r of JSON.parse(I.AUTHOR_INPUTS).records){const body=r.role==="OWNER"?I.OWNERS[r.owner_pin]:I[r.role];ck("custody.original-input."+r.role+"."+(r.owner_pin??""),eq(H.ident(body),r.identity));}
const reproduced=Function(I.AUTHOR_CHECKER)()(I);ck("author.saved-1768-reproduced",reproduced.total===1768&&reproduced.passed===1768&&JSON.stringify(reproduced,null,2)+"\n"===I.AUTHOR_REPORT);
for(const dep of I.DEPENDENCY_PEERS){
 const dc=JSON.parse(dep.complete_body),dd=JSON.parse(dep.decision_body),dr=JSON.parse(dep.receipt_body),members=dc.members??dc.records;
 ck("peer."+dep.scope+".complete",eq(H.ident(dep.complete_body),dep.complete));
 ck("peer."+dep.scope+".decision",eq(H.ident(dep.decision_body),dep.decision));
 ck("peer."+dep.scope+".receipt",eq(H.ident(dep.receipt_body),dep.receipt));
 ck("peer."+dep.scope+".selected-source",eq(dd.selected.source??dd.selected,dep.source));
 ck("peer."+dep.scope+".source-only",dd.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const m of members)ck("peer."+dep.scope+".member."+m.path,eq(H.ident(m.body),m.identity));
 ck("peer."+dep.scope+".receipt-complete",eq(dr.complete,dep.complete));
}
return {schema:"p196.r434.independent-source-api-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"SOURCE_API_REVIEW_FINDING",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,inventory:{public:[PB.length,PB.reduce((n,b)=>n+b.args.length,0),PB.filter(b=>/\brfl\b|\bconstructor\b/.test(b.proof)).length],full:[FB.length,FB.reduce((n,b)=>n+b.args.length,0),FB.filter(b=>/\brfl\b|\bconstructor\b/.test(b.proof)).length],inherited_unique:inherited.size,consistent_overlap_occurrences:overlaps},scope:"Independent exact-text/type/body/identity checks plus separately recorded manual mathematics. No Lean parser or kernel execution.",execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
};